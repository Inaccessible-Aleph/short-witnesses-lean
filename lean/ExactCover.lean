import IntervalTransfer

/- Exact optimum for zero short errors. The word code is arbitrary and
   injective. Ordinary binary digits are one example. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Optimum
open Finset Witness TraceBias Coding
open scoped Classical
set_option maxHeartbeats 1200000

variable {I K L : Type} [Fintype I] [Field K] [Fintype L]
variable (A : I → I → K) (enc : K → L → Bool)

def Isolates (x : K) (s : Finset L) : Prop :=
  ∀ y, (∀ j ∈ s, enc y j = enc x j) → y = x

omit [Field K] in
theorem exists_set (inj : Function.Injective enc) (x : K) :
    ∃ m : ℕ, ∃ s : Finset L, s.card = m ∧ Isolates enc x s :=
  ⟨_,univ,rfl,fun _ h ↦ inj (funext fun j ↦ h j (mem_univ _))⟩

def cost (inj : Function.Injective enc) (x : K) : ℕ :=
  Nat.find (exists_set enc inj x)

def FitsRow (s : I → Finset L) (x y : I → K) : Prop :=
  ∀ i j, j ∈ s i → enc (y i) j = enc (x i) j

def Good (T : ℕ) (x : I → K) : Prop :=
  ∃ s : I → Finset L, (∑ i, (s i).card) ≤ T ∧
     ∀ y, FitsRow enc s x y → quad A y = 0

def Eligible (inj : Function.Injective enc) (T : ℕ) (x : I → K) : Prop :=
  quad A x = 0 ∧ ((∑ i, cost enc inj (x i)) ≤ T ∨
    ∃ i, quad A (x + spike i 1) = 0 ∧
      (∑ j ∈ univ.erase i, cost enc inj (x j)) ≤ T)

theorem criterion (inj : Function.Injective enc) (zero : ∀ i, A i i = 0)
    (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) (T : ℕ) (x : I → K) :
    Good A enc T x ↔ Eligible A enc inj T x := by
  constructor
  · rintro ⟨s,small,ok⟩
    have hx := ok x (fun _ _ _ ↦ rfl)
    have one (i : I) (a : K) (ha : ∀ l ∈ s i, enc a l = enc (x i) l) :
        FitsRow enc s x (x+spike i (a-x i)) := by
      intro j l h
      by_cases e : j = i
      · subst j
        simpa [spike] using ha l h
      · simp [spike,e]
    have pay (i : I) (h : Isolates enc (x i) (s i)) :
        cost enc inj (x i) ≤ (s i).card :=
      Nat.find_min' (exists_set enc inj (x i)) ⟨_,rfl,h⟩
    refine ⟨hx,?_⟩
    by_cases all : ∀ i, Isolates enc (x i) (s i)
    · exact Or.inl ((sum_le_sum fun i _ ↦ pay i (all i)).trans small)
    push Not at all
    obtain ⟨i,free⟩ := all
    unfold Isolates at free
    push Not at free
    obtain ⟨a,ha,na⟩ := free
    have ax := ok _ (one i a ha)
    have line : quad A (x + spike i 1) = 0 := by
      rw [affine A x i (zero i),hx,zero_add,sub_zero] at ax
      exact (mul_eq_zero.mp ax).resolve_left (sub_ne_zero.mpr na)
    refine Or.inr ⟨i,line,?_⟩
    apply le_trans _ ((sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
      (fun j _ _ ↦ Nat.zero_le (s j).card)).trans small)
    apply sum_le_sum
    intro j hj
    have ne : i ≠ j := (mem_erase.mp hj).1.symm
    apply pay
    intro b hb
    by_contra nb
    have bx := ok _ (one j b hb)
    have ax' := ok _ (one i a ha)
    have ab : quad A (x + spike i (a-x i) + spike j (b-x j)) = 0 := by
      apply ok
      intro k l hl
      by_cases e : k = j
      · subst k
        simpa [spike,ne.symm] using hb l hl
      · simpa [spike,e] using one i a ha k l hl
    have h := difference A x i j (a-x i) (b-x j)
    rw [ab,ax',bx,hx,sub_zero,sub_zero,add_zero] at h
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr na) (sub_ne_zero.mpr nb))
      (mix i j ne)) h.symm
  · rintro ⟨hx,h⟩
    choose s size key using fun i ↦ Nat.find_spec (exists_set enc inj (x i))
    rcases h with h | ⟨i,line,low⟩
    · refine ⟨s,by simp only [size]; exact h,?_⟩
      intro y hy
      rw [show y = x from funext fun j ↦ key j _ (hy j),hx]
    let r := fun j ↦ if j = i then ∅ else s j
    refine ⟨r,?_,?_⟩
    · rw [← add_sum_erase _ _ (mem_univ i)]
      have ri : r i = ∅ := by simp [r]
      rw [ri,card_empty,zero_add]
      apply le_trans _ low
      apply sum_le_sum
      intro j hj
      rw [show r j = s j from ite_eq_right (mem_erase.mp hj).1]
      exact (size j).le
    intro y hy
    have eq : y = x + spike i (y i-x i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [spike]
      · simp [spike,hj]
        exact key j _ (fun l hl ↦ hy j l (by simp [r,hj,hl]))
    rw [eq,affine A x i (zero i),line,hx]
    ring

theorem attained [Fintype K] (inj : Function.Injective enc) (zero : ∀ i, A i i = 0)
    (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) (T : ℕ) :
    ∃ (V : Type) (G : Graph (I × L) V), Finite V ∧ DAG G ∧
      ∀ x, G.Short T (bits Prod.fst (coded enc) x) ↔ Eligible A enc inj T x := by
  obtain ⟨V,G,f,d,h⟩ := realize (T:=T) (Good A enc T) enc (by
    rintro x ⟨s,small,ok⟩
    refine ⟨s,small,fun y hy ↦ ⟨s,small,?_⟩⟩
    exact fun z hz ↦ ok z fun i l hl ↦ (hz i l hl).trans (hy i l hl))
  exact ⟨V,G,f,d,fun x ↦ (h x).trans (criterion A enc inj zero mix T x)⟩

theorem necessary (inj : Function.Injective enc) (zero : ∀ i, A i i = 0)
    (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) (T : ℕ)
    {V : Type} (G : Graph (I × L) V)
    (sound : ∀ y, G.Short T (bits Prod.fst (coded enc) y) → quad A y = 0)
    (x : I → K) (hx : G.Short T (bits Prod.fst (coded enc) x)) :
    Eligible A enc inj T x := by
  apply (criterion A enc inj zero mix T x).mp
  obtain ⟨w,path,fit,len⟩ := hx
  let u := (w.map Prod.fst).toFinset
  let s (i : I) := univ.filter fun l ↦ (i,l) ∈ u
  refine ⟨s,?_,?_⟩
  · have h : (∑ i, (s i).card) = u.card := by
      have a : (∑ t : I × L, if t ∈ u then (1:ℕ) else 0) = u.card := by
        rw [← sum_filter,show univ.filter (fun t ↦ t ∈ u) = u by ext; simp]
        simp
      rw [Fintype.sum_prod_type] at a
      simpa [s,← sum_filter] using a
    rw [h]
    exact (List.toFinset_card_le _).trans (by simpa using len)
  intro y hy
  refine sound y ⟨w,path,?_,len⟩
  intro l hl
  have hu : l.1 ∈ u := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
  exact (hy l.1.1 l.1.2 (mem_filter.mpr ⟨mem_univ _,hu⟩)).trans (fit l hl)

open HarmonicBound
/-- One DAG simultaneously attains the optimum. The other direction even
    permits arbitrary vertex types, and uses only soundness through T. -/
theorem standard {n q w : ℕ} [Fact q.Prime] (odd : 2 < q) (room : q ≤ 2^w) (T : ℕ) :
    let F := Eligible (sylvester q n) (digits w) (binary_injective room) T
    (∃ (V : Type) (G : Graph (Fin n × Fin w) V), Finite V ∧ DAG G ∧
      ∀ x, G.Short T (bits Prod.fst binary x) ↔ F x) ∧
    ∀ (V : Type) (G : Graph (Fin n × Fin w) V),
      (errors (sylvester q n) Prod.fst binary G T).card = 0 →
      ∀ x, G.Short T (bits Prod.fst binary x) → F x := by
  let M := sylvester q n
  have z : ∀ i, M i i = 0 := by simp [M,sylvester]
  refine ⟨attained M (digits w) (binary_injective room) z (sylvester_mix odd) T,?_⟩
  intro V G nil
  apply necessary M (digits w) (binary_injective room) z (sylvester_mix odd) T G
  intro x hx
  by_contra h
  have bad : x ∈ errors M Prod.fst binary G T := wrong.mpr ⟨h,hx⟩
  exact (Nat.ne_of_gt (card_pos.mpr ⟨x,bad⟩)) nil

/-- Bits on which there is a legal Hamming neighbour. -/
def forced (w q x : ℕ) : Finset (Fin w) :=
  univ.filter fun i ↦ (x ^^^ (2 ^ i.val)) < q

theorem hit {w q x : ℕ} {i : Fin w} (l : x < q) (h : x.testBit i.val = true) :
    i ∈ forced w q x := by
  refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (Nat.le_of_testBit ?_) l⟩
  intro j t
  by_cases eq : i.val = j
  · rwa [← eq]
  · simpa [Nat.testBit_xor,Nat.testBit_two_pow,eq] using t

theorem cost_formula {q w : ℕ} [Fact q.Prime] (room : q ≤ 2^w) (x : ZMod q) :
    cost (digits w) (binary_injective room) x = (forced w q x.val).card := by
  have hx := ZMod.val_lt x
  apply Nat.le_antisymm
  · refine Nat.find_min' (exists_set (digits w) (binary_injective room) x) ⟨_,rfl,?_⟩
    intro y eq
    change ∀ i ∈ forced w q x.val, y.val.testBit i.val = x.val.testBit i.val at eq
    have above (j : ℕ) (hj : w ≤ j) (z : ZMod q) : z.val.testBit j = false :=
      Nat.testBit_lt_two_pow ((ZMod.val_lt z).trans_le
        (room.trans (Nat.pow_le_pow_right (by decide) hj)))
    have included (j : ℕ) (b : x.val.testBit j = true) : y.val.testBit j = true := by
      by_cases h : j < w
      · exact (eq ⟨j,h⟩ (hit hx b)).trans b
      · rw [above j (by omega) x] at b
        contradiction
    apply ZMod.val_injective
    apply Nat.le_antisymm _ (Nat.le_of_testBit included)
    apply Nat.le_of_testBit
    intro j b
    by_cases h : j < w
    · have lt : (x.val ^^^ 2^j) < q := by
        refine lt_of_le_of_lt (Nat.le_of_testBit ?_) (ZMod.val_lt y)
        intro k t
        by_cases e : j = k
        · rwa [← e]
        · exact included k (by simpa [Nat.testBit_xor,Nat.testBit_two_pow,e] using t)
      exact (eq ⟨j,h⟩ (mem_filter.mpr ⟨mem_univ _,lt⟩)).symm.trans b
    · rw [above j (by omega) y] at b
      contradiction
  · obtain ⟨s,r,hs⟩ := Nat.find_spec (exists_set (digits w) (binary_injective room) x)
    refine le_trans (b := s.card) (card_le_card ?_) r.le
    intro i hi
    by_contra out
    let y : ZMod q := ((x.val ^^^ 2^i.val : ℕ) : ZMod q)
    have val : y.val = x.val ^^^ 2^i.val :=
      ZMod.val_natCast_of_lt (mem_filter.mp hi).2
    have h : y = x := by
      apply hs
      intro k hk
      have ne : i.val ≠ k.val := fun t ↦ out ((show i = k from Fin.ext t).symm ▸ hk)
      change y.val.testBit k.val = x.val.testBit k.val
      simp [val,Nat.testBit_xor,ne]
    rw [h] at val
    have d := congrArg (fun t : ℕ ↦ t.testBit i.val) val
    cases b : x.val.testBit i.val <;> simp [Nat.testBit_xor,b] at d

private theorem ordered {a b : ℕ} (k : ℕ) (x : a.testBit k = false)
    (y : b.testBit k = true) (z : ∀ j, k < j → a.testBit j = b.testBit j) : a < b := by
  induction k generalizing a b with
  | zero =>
    have e : a/2 = b/2 := by
      apply Nat.eq_of_testBit_eq
      intro j
      simpa [Nat.testBit_succ] using z (j+1) (by omega)
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at x
    rw [Nat.testBit_zero, decide_eq_true_eq] at y
    omega
  | succ k ih =>
    rw [Nat.testBit_succ] at x y
    have h := ih x y (fun j hj ↦ by
      simpa [Nat.testBit_succ] using z (j+1) (by omega))
    omega

def ones (w a : ℕ) : Finset (Fin w) := univ.filter fun i ↦ a.testBit i.val = true

theorem top_forced {w q : ℕ} (h : 0 < q) : forced w q (q-1) = ones w (q-1) := by
  ext i
  constructor
  · intro t
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have small := (mem_filter.mp t).2
    by_contra b
    have bi : (q-1).testBit i.val = false := Bool.eq_false_iff.mpr b
    have a := ordered i.val bi
      (b := (q-1) ^^^ 2^i.val) (by simp [Nat.testBit_xor,bi]) (by
        intro j hj
        simp [Nat.testBit_xor,hj.ne])
    omega
  · exact fun t ↦ hit (by omega) (mem_filter.mp t).2

theorem cheapest {w q x : ℕ} (room : q ≤ 2^w) (odd : q % 2 = 1) (lt : x < q) :
    (ones w (q-1)).card ≤ (forced w q x).card := by
  by_cases top : x = q-1
  · rw [top,top_forced (by omega)]
  let a := q-1
  have la : a < 2^w := by unfold a; omega
  let d := univ.filter fun i : Fin w ↦ x.testBit i.val ≠ a.testBit i.val
  have dn : d.Nonempty := by
    by_contra emp
    apply top
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases e : j < w
    · by_contra no
      exact emp ⟨⟨j,e⟩,mem_filter.mpr ⟨mem_univ _,no⟩⟩
    · have r := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt e)
      exact (Nat.testBit_lt_two_pow (lt.trans_le (room.trans r))).trans
        (Nat.testBit_lt_two_pow (la.trans_le r)).symm
  let k := d.max' dn
  have ne : x.testBit k.val ≠ a.testBit k.val := (mem_filter.mp (d.max'_mem dn)).2
  have above (j : ℕ) (e : k.val < j) : x.testBit j = a.testBit j := by
    by_cases b : j < w
    · by_contra no
      have z : (⟨j,b⟩ : Fin w) ≤ k := le_max' d _ (mem_filter.mpr ⟨mem_univ _,no⟩)
      exact (not_lt.mpr z) e
    · have r := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt b)
      exact (Nat.testBit_lt_two_pow (lt.trans_le (room.trans r))).trans
        (Nat.testBit_lt_two_pow (la.trans_le r)).symm
  have low : x.testBit k.val = false ∧ a.testBit k.val = true := by
    cases b : x.testBit k.val <;> cases c : a.testBit k.val
    · exact False.elim (ne (b.trans c.symm))
    · exact ⟨rfl,rfl⟩
    · have z := ordered k.val c b (fun j e ↦ (above j e).symm)
      unfold a at z
      omega
    · exact False.elim (ne (b.trans c.symm))
  have force (i : Fin w) (l : i.val < k.val) : i ∈ forced w q x := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,lt_trans (b:=a) ?_ (by unfold a; omega)⟩
    refine ordered k.val ?_ low.2 ?_
    · rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne l.ne,low.1]; rfl
    · intro j e
      rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne (lt_trans l e).ne,above j e]
      simp
  have zer : a.testBit 0 = false := by
    rw [Nat.testBit_zero, decide_eq_false_iff_not]
    unfold a
    omega
  have kp : 0 < k.val := by
    by_contra! eq
    have z := low.2
    rw [show k.val = 0 by omega,zer] at z
    contradiction
  let z : Fin w := ⟨0,lt_trans kp k.isLt⟩
  have nz : z ∉ (ones w a).erase k := by
    intro hz
    exact Bool.false_ne_true (zer.symm.trans (mem_filter.mp (mem_of_mem_erase hz)).2)
  have incl : insert z ((ones w a).erase k) ⊆ forced w q x := by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact force _ kp
    · rcases lt_or_gt_of_ne (ne_of_mem_erase h) with l|l
      · exact force _ l
      · apply hit lt
        exact (above _ l).trans (mem_filter.mp (mem_of_mem_erase h)).2
  have h := card_le_card incl
  have hk : k ∈ ones w a := mem_filter.mpr ⟨mem_univ _,low.2⟩
  rw [card_insert_of_notMem nz,card_erase_add_one hk] at h
  exact h

theorem no_short {n q w : ℕ} [Fact q.Prime] (odd : 2 < q) (room : q ≤ 2^w)
    {T : ℕ} (lt : T < (n-1) * (ones w (q-1)).card)
    {V : Type} (G : Graph (Fin n × Fin w) V)
    (zero : (errors (sylvester q n) Prod.fst binary G T).card = 0) (x : Fin n → ZMod q) :
    ¬ G.Short T (bits Prod.fst binary x) := by
  intro hx
  have h := (standard (n:=n) odd room T).2 V G zero x hx
  have lb (s : Finset (Fin n)) :
      s.card * (ones w (q-1)).card ≤ ∑ i ∈ s, cost (digits w) (binary_injective room) (x i) := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun i _ ↦ ?_
    rw [cost_formula room]
    obtain ⟨b,hb⟩ := Nat.Prime.odd_of_ne_two (Fact.out : q.Prime) odd.ne'
    exact cheapest room (by omega) (ZMod.val_lt _)
  rcases h.2 with all|⟨i,_,rest⟩
  · have le := (lb univ).trans all
    rw [card_univ,Fintype.card_fin] at le
    exact (not_lt.mpr ((Nat.mul_le_mul_right _ (Nat.sub_le n 1)).trans le)) lt
  · have eq : (fun a b : Fin n ↦ Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
    rw [eq] at rest
    have le := (lb (univ.erase i)).trans rest
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at le
    exact lt.not_ge le

open HarmonicBound.Separation Real Filter
open scoped Topology

theorem gap_min {w q k : ℕ} (pos : 0 < q) (room : q ≤ 2^w)
    (near : 2^w < q + 2^k) : w ≤ (ones w (q-1)).card + k := by
  let v := (univ : Finset (Fin w)) \ ones w (q-1)
  have small : ∀ i ∈ v, i.val < k := by
    intro i hi
    by_contra! e
    have g : 2^w-q < 2^i.val := by
      have r := Nat.pow_le_pow_right (by decide : 0 < 2) e
      omega
    apply (mem_sdiff.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [show q-1 = 2^w-(2^w-q+1) by omega,
        Nat.testBit_two_pow_sub_succ (by omega : 2^w-q < 2^w)]
    simp [i.isLt,Nat.testBit_lt_two_pow g]
  have u : v.card ≤ k := by
    calc
      _ = (v.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (range k).card := card_le_card (by
        intro t ht
        obtain ⟨i,h,rfl⟩ := mem_image.mp ht
        exact mem_range.mpr (small i h))
      _ = k := card_range _
  unfold v at u
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at u
  omega

theorem empty_edge {θ : ℝ} (hp : 0 ≤ θ) {n q w : ℕ} [Fact q.Prime] (odd : 2 < q) (room : q ≤ 2^w)
    (near : (2:ℝ)^w ≤ (q:ℝ) + 2^(θ*w)) (size : w ≤ n)
    {T : ℕ} {δ : ℝ} (margin : 3 ≤ (1-θ-δ)*w) (budget : (T:ℝ) ≤ δ*n*w)
    {V : Type} (G : Graph (Fin n × Fin w) V)
    (zero : (errors (sylvester q n) Prod.fst binary G T).card = 0) (x : Fin n → ZMod q) :
    ¬ G.Short T (bits Prod.fst binary x) := by
  let k := ⌊θ*w⌋₊ + 1
  have a : θ*w < k := by
    unfold k; push_cast; exact Nat.lt_floor_add_one _
  have b : (k:ℝ) ≤ θ*w+1 := by
    unfold k; push_cast; exact add_le_add_left (Nat.floor_le (by positivity)) _
  have gap : 2^w < q+2^k := by
    have st := rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) a
    rw [rpow_natCast] at st
    exact_mod_cast (near.trans_lt (add_lt_add_right st (q:ℝ)))
  let u := (ones w (q-1)).card
  have lo : (w:ℝ) ≤ (u:ℝ)+k := by exact_mod_cast gap_min (by omega : 0<q) room gap
  have hi : u ≤ n := by
    have c := card_le_univ (ones w (q-1))
    rw [Fintype.card_fin] at c
    exact c.trans size
  have pos : 0 < n := by
    by_contra! e
    rw [show w=0 by omega] at room
    norm_num at room
    omega
  have lb : δ*w+2 ≤ (u:ℝ) := by linarith
  have h := mul_le_mul_of_nonneg_left lb (show (0:ℝ) ≤ n by positivity)
  apply no_short odd room _ G zero x
  change T < (n-1)*u
  have he : (T:ℝ) < ((n-1:ℕ):ℝ)*u := by
    rw [Nat.cast_sub pos,Nat.cast_one]
    have hu : (u:ℝ) ≤ n := by exact_mod_cast hi
    have nz : (0:ℝ) < n := by exact_mod_cast pos
    linarith
  exact_mod_cast he

theorem empty_transfer {θ : ℝ} (hp : 0 ≤ θ) (lt : θ < 1)
    (input : Transfer.LeftInterval θ) (δ : ℝ) (small : δ < 1-θ) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := lastPrime n
      ∃ _prime : Fact q.Prime, n < q ∧ q < 2*n ∧
        (∀ p : ℕ, p < 2*n → p.Prime → p ≤ q) ∧
        ∀ (T : ℕ) (V : Type) (G : Graph (Fin n × Fin (d+1)) V),
          (T:ℝ) ≤ δ*n*(d+1:ℝ) →
          (errors (sylvester q n) Prod.fst binary G T).card = 0 →
          ∀ x : Fin n → ZMod q, ¬ G.Short T (bits Prod.fst binary x) := by
  filter_upwards [Transfer.greatest lt input, eventual_cost (c:=3) (sub_pos.mpr small)] with d h l
  obtain ⟨pr,big,low,high,last,near⟩ := h
  let n := 2^d
  let q := lastPrime n
  have hi : q < 2*n := high
  have w : 2^(d+1) = 2*n := by rw [pow_succ]; exact Nat.mul_comm _ _
  let : Fact q.Prime := ⟨pr⟩
  refine ⟨⟨pr⟩,low,high,last,?_⟩
  intro T V G budget zero x
  have enough : d+1 ≤ n := Nat.lt_two_pow_self
  refine empty_edge hp (q:=q) (δ:=δ) (by unfold q n; omega) (by omega) ?_ enough ?_ ?_ G zero x
  · simpa only [Nat.cast_add,Nat.cast_one] using near
  · push_cast; linarith
  · simpa only [Nat.cast_add,Nat.cast_one] using budget

theorem empty_last (bhp : PrimeInterval) (δ : ℝ) (small : δ < 19/40) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := lastPrime n
      ∃ _prime : Fact q.Prime, n < q ∧ q < 2*n ∧
        (∀ p : ℕ, p < 2*n → p.Prime → p ≤ q) ∧
        ∀ (T : ℕ) (V : Type) (G : Graph (Fin n × Fin (d+1)) V),
          (T:ℝ) ≤ δ*n*(d+1:ℝ) →
          (errors (sylvester q n) Prod.fst binary G T).card = 0 →
          ∀ x : Fin n → ZMod q, ¬ G.Short T (bits Prod.fst binary x) := by
  exact empty_transfer (θ:=21/40) (by norm_num) (by norm_num) bhp δ (by linarith)

/-- The legal positives meeting the explicit single-bit test. -/
def priced (n q w T : ℕ) [Fact q.Prime] : Finset (Fin n → ZMod q) :=
  univ.filter fun x : Fin n → ZMod q ↦
    quad (sylvester q n) x = 0 ∧
    ((∑ i, (forced w q (x i).val).card) ≤ T ∨
      ∃ i, quad (sylvester q n) (x + spike i 1) = 0 ∧
        (∑ j ∈ univ.erase i, (forced w q (x j).val).card) ≤ T)

/-- The actual extremal set in the field-input model, with the original
    short-error constraint on the realizing graph and on every competitor. -/
theorem optimal {n q w : ℕ} [Fact q.Prime] (odd : 2 < q) (room : q ≤ 2^w) (T : ℕ) :
    (∃ (V : Type) (G : Graph (Fin n × Fin w) V), Finite V ∧ DAG G ∧
      (errors (sylvester q n) Prod.fst binary G T).card = 0 ∧
      correct (sylvester q n) Prod.fst binary G T = priced n q w T) ∧
    ∀ (V : Type) (G : Graph (Fin n × Fin w) V),
      (errors (sylvester q n) Prod.fst binary G T).card = 0 →
      correct (sylvester q n) Prod.fst binary G T ⊆ priced n q w T := by
  have form (x : Fin n → ZMod q) :
      x ∈ priced n q w T ↔ Eligible (sylvester q n) (digits w) (binary_injective room) T x := by
    unfold priced Eligible
    simp only [mem_filter,mem_univ,true_and,cost_formula room]
    have e : (show DecidableEq (Fin n) from fun a b => Classical.propDecidable (a = b)) =
        instDecidableEqFin n := Subsingleton.elim _ _
    rw [e]
  obtain ⟨⟨V,G,f,g,h⟩,u⟩ := standard (n:=n) odd room T
  constructor
  · refine ⟨V,G,f,g,?_,?_⟩
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨ne,acc⟩ := wrong.mp hx
      exact ne ((h x).mp acc).1
    · ext x
      rw [right,form]
      exact ⟨fun a ↦ (h x).mp a.2,fun a ↦ ⟨a.1,(h x).mpr a⟩⟩
  · intro W D empty x hx
    exact (form x).mpr (u W D empty x (right.mp hx).2)

end Branching.Program.Paper.Encoded.Optimum
end
