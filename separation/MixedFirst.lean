import CombinedBounds

/-! A referee's extension of Proposition 9. Coordinates in a fixed set use the
tail book. Outside that set we test whole words, including both completion slots.
This auxiliary file uses the submitted interfaces and does not change them. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Referee40
open Finset Witness TraceBias Real Filter Coding
open scoped Classical Topology
set_option maxHeartbeats 1200000

variable {I K L B : Type} [Fintype I] [Fintype K] [Fintype L] [Field K]
  {d r : ℕ}

/-- The same encoder is used at all sites. Only the certificate length varies.
The certificate realization and two-coordinate completion are from the submission. -/
theorem mixed_on (A : I → I → K) [Fintype B] (b : Book K L B d)
    (i j : I) (ne : i ≠ j) (z : A j j = 0) (a : A i j + A j i ≠ 0)
    (hr : r ≤ Fintype.card I - 2) :
    onCode A b.enc (r*d + (Fintype.card I-r)*Fintype.card L)
      (Fintype.card B ^ r * Fintype.card K ^ (Fintype.card I-r-2)) 0 := by
  let R := ((univ : Finset I).erase i).erase j
  have sz : R.card = Fintype.card I - 2 := by simp [R, card_erase_of_mem, ne.symm]; omega
  obtain ⟨U,sub,szU⟩ := exists_subset_card_eq (hr.trans_eq sz.symm)
  let X := R \ U
  have szX : X.card = Fintype.card I-r-2 := by
    unfold X
    rw [card_sdiff_of_subset sub, sz, szU]
    omega
  let T := r*d + (Fintype.card I-r)*Fintype.card L
  let P (x : I → K) := quad A x = 0 ∧ ∀ u : ↥U, ∃ v, x u.val = b.val v
  have cert (x) (px : P x) : ∃ s : I → Finset L, (∑ k, (s k).card) ≤ T ∧
      ∀ y, (∀ k l, l ∈ s k → b.enc (y k) l = b.enc (x k) l) → P y := by
    choose v hv using px.2
    let s (k) := if h : k ∈ U then b.readSet (v ⟨k,h⟩) else univ
    refine ⟨s,?_,?_⟩
    · have H (k : I) : (s k).card ≤
          (if k ∈ U then d else 0) + (if k ∈ Uᶜ then Fintype.card L else 0) := by
        by_cases e : k ∈ U
        · simpa [s,e] using b.cost (v ⟨k,e⟩)
        · simp [s,e]
      apply (sum_le_sum (s:=univ) (fun k _ ↦ H k)).trans
      unfold T
      rw [sum_add_distrib, ← sum_filter, ← sum_filter,
          show univ.filter (fun j ↦ j ∈ U) = U by ext; simp,
          show univ.filter (fun j ↦ j ∈ Uᶜ) = Uᶜ by ext; simp,
          sum_const, sum_const, card_compl, szU, smul_eq_mul, smul_eq_mul]
    · intro y fit
      have eq : y = x := by
        funext k
        by_cases e : k ∈ U
        · let u : ↥U := ⟨k,e⟩
          have hh : x k = b.val (v u) := hv u
          rw [hh]
          apply b.isolate
          intro l hl
          rw [← hh]
          exact fit _ _ (by simpa only [s, dite_eq_left e] using hl)
        · exact b.inj (funext fun l ↦ fit k l (by simp [s,e]))
      exact eq.symm ▸ px
  obtain ⟨V,G,fin,dag,ok⟩ := realize P b.enc cert
  refine ⟨V,G,b.inj,fin,dag,?_,?_⟩
  · let A₀ := (↥U → B) × (↥X → K)
    let assign (x : A₀) (u : ↥R) := if h : u.val ∈ U then b.val (x.1 ⟨u.val,h⟩)
        else x.2 ⟨u.val,mem_sdiff.mpr ⟨u.property,h⟩⟩
    choose g good keep using fun x : A₀ ↦ finish_two A z a R
      (by simp [R]) (by simp [R]) (assign x)
    have cheap (x) (u : ↥U) : g x u.val = b.val (x.1 u) :=
      (keep x ⟨u.val,sub u.property⟩).trans (by simp [assign,u.property])
    have full (x) (u : ↥X) : g x u.val = x.2 u := by
      have v := mem_sdiff.mp u.property
      exact (keep x ⟨u.val,v.1⟩).trans (by simp [assign,v.2])
    let F (x : A₀) : ↥(correct A Prod.fst (coded b.enc) G T) :=
      ⟨g x,right.mpr ⟨good x,(ok _).mpr ⟨good x,fun u ↦ ⟨_,cheap x u⟩⟩⟩⟩
    have inj : Function.Injective F := by
      intro x y e
      have ge : g x = g y := congrArg Subtype.val e
      apply Prod.ext
      · funext u
        apply b.val.injective
        rw [← cheap x u, ← cheap y u, ge]
      · funext u
        rw [← full x u, ← full y u, ge]
    simpa [A₀,Fintype.card_prod,Fintype.card_fun,szU,szX] using
      Fintype.card_le_of_injective F inj
  · apply le_of_eq
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem (fun x h ↦ (wrong.mp h).1 ((ok x).mp (wrong.mp h).2).1)

variable {n q k w : ℕ} {δ η ε : ℝ}

/-- Choose the minimum number of cheap words. Each step saves at most w tests. -/
theorem budget_mix (h : 2 ≤ n) (wp : 1 ≤ w) (wn : w ≤ n) (du : δ < 1)
    (fit : (k:ℝ)+3 ≤ δ*w) :
    ∃ r : ℕ, r ≤ n-2 ∧
      ((r*(k+1)+(n-r)*w:ℕ) : ℝ) ≤ δ*(n*w:ℕ) ∧
      δ*(n*w:ℕ) ≤ ((r*(k+1)+(n-r)*w:ℕ) : ℝ)+w := by
  let cost (i : ℕ) : ℝ := ((i*(k+1)+(n-i)*w:ℕ) : ℝ)
  have enough : cost (n-2) ≤ δ*(n*w:ℕ) := by
    unfold cost
    rw [Nat.sub_sub_self h,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h]
    push_cast
    have b : (w:ℝ) ≤ n := by exact_mod_cast wn
    linarith [mul_le_mul_of_nonneg_right fit (Nat.cast_nonneg (α:=ℝ) n),
      Nat.cast_nonneg (α:=ℝ) k]
  have ok : ∃ i, cost i ≤ δ*(n*w:ℕ) := ⟨n-2, enough⟩
  let r := Nat.find ok
  have hr : r ≤ n-2 := Nat.find_min' ok enough
  have pay : cost r ≤ δ*(n*w:ℕ) := Nat.find_spec ok
  have pos : 0 < r := by
    by_contra! bad
    have nm : (0:ℝ) < ((n*w:ℕ):ℝ) := by exact_mod_cast (show 0 < n*w by exact Nat.mul_pos (by omega) wp)
    have bad' := mul_lt_mul_of_pos_right du nm
    simp only [cost,show r = 0 by omega,zero_mul,Nat.sub_zero,zero_add] at pay
    linarith
  have more : δ*(n*w:ℕ) < cost (r-1) :=
    lt_of_not_ge (Nat.find_min ok (show r-1 < r by omega))
  refine ⟨r,hr,pay,more.le.trans ?_⟩
  unfold cost
  rw [show n-(r-1) = n-r+1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_sub pos]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) k]

/-- The cheap alphabet uses at most two tests more than the base-two
logarithm of its size. This also covers the one-symbol tail. -/
theorem ceiling_gap {b : ℕ} (hb : 0 < b) :
    (Nat.clog 2 b:ℝ) - 1 ≤ logb 2 (b:ℝ) := by
  have l : 2^(Nat.clog 2 b - 1) ≤ b := by
    by_cases e : 1 < b
    · exact (Nat.pow_pred_clog_lt_self (by decide) e).le
    · simp [show b = 1 by omega]
  have m : ((Nat.clog 2 b - 1:ℕ):ℝ) ≤ logb 2 (b:ℝ) := by
    apply (le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr hb)).mpr
    rw [rpow_natCast]
    exact_mod_cast l
  refine le_trans ?_ m
  by_cases e : 1 ≤ Nat.clog 2 b
  · rw [Nat.cast_sub e, Nat.cast_one]
  · simp [show Nat.clog 2 b = 0 by omega]

/-- The two completion slots and one rounding step cost at most three words. -/
theorem cover_mix (big : 3 ≤ n) (nw : w ≤ n) (hr : r ≤ n-2)
    (size : 10 ≤ ε*(w:ℝ)) (lo : n < q)
    (kp : (k:ℝ)-1 ≤ logb 2 ((q-n:ℕ):ℝ)) (width : Nat.clog 2 q = w)
    (pay : δ*(n*w:ℕ) ≤ ((r*(k+1)+(n-r)*w:ℕ) : ℝ)+w) :
    (1-(1-δ+ε))*((n*w:ℕ):ℝ) ≤ logb 2 (((q-n)^r * q^(n-r-2):ℕ):ℝ) := by
  have q₁ : 0 < q-n := by omega
  have q₂ : 0 < q := by omega
  have qm := ceiling_gap q₂
  rw [width] at qm
  rw [Nat.cast_mul, Nat.cast_mul, logb_mul (by positivity) (by positivity), Nat.cast_pow,
      Nat.cast_pow, logb_pow, logb_pow, Nat.cast_sub (by omega : 2 ≤ n-r),
      Nat.cast_sub (by omega : r ≤ n)]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : r ≤ n)] at pay
  push_cast at pay ⊢
  have x : (w:ℝ) ≤ n := by exact_mod_cast nw
  have y : (r:ℝ)+2 ≤ n := by exact_mod_cast (show r+2 ≤ n by omega)
  linarith [mul_le_mul_of_nonneg_left kp (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_left qm (by linarith : (0:ℝ) ≤ n-r-2),
    mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (α:=ℝ) n)]

/-- It suffices to upper bound the gap. No lower bound of the same magnitude
is necessary, even when q is the first prime at least n. -/
theorem from_upper [Fact q.Prime] (p : n = 2^d) (big : 3 ≤ n) (lo : n < q)
    (upper : q ≤ n+2^k) (kd : k ≤ d) (du : δ < 1)
    (size : 10 ≤ ε*((d:ℝ)+1)) (fit : (k:ℝ)+3 ≤ δ*((d:ℝ)+1)) :
    BinaryAchieved q n δ η (1-δ+ε) True := by
  let m := Nat.clog 2 (q-n)
  have mk : m ≤ k := Nat.clog_le_of_le_pow (by omega)
  have room : q ≤ 2*n := by
    have g := Nat.pow_le_pow_right (by decide : 0<2) kd
    omega
  have width := word_width p lo room
  have wn : d+1 ≤ n := by rw [p]; exact Nat.lt_two_pow_self
  have fee : (m:ℝ)+3 ≤ δ*((d+1:ℕ):ℝ) := by
    push_cast
    linarith [show (m:ℝ) ≤ k by exact_mod_cast mk]
  obtain ⟨s,hs,low,high⟩ := budget_mix (by omega : 2 ≤ n) (by omega) wn du fee
  have hi : q ≤ 2^d+2^m := by
    have h : q-n ≤ 2^m := Nat.le_pow_clog (by decide) _
    omega
  obtain ⟨b,hb⟩ := tailBook (q:=q) (k:=m) (d:=d) (by rwa [← p]) hi (mk.trans kd)
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have e : i ≠ j := by simp [i,j]
  have g := mixed_on (sylvester q n) b i j e (by simp [sylvester])
    (sylvester_mix (by omega) i j e) (r:=s) (by simpa only [Fintype.card_fin] using hs)
  simp only [hb,Fintype.card_fin,ZMod.card,← p] at g
  have gt : 0 < q-n := by omega
  refine realize_digits big lo width g
    (Nat.mul_pos (pow_pos gt _) (pow_pos (Fact.out : q.Prime).pos _)) low (fun _ ↦ rfl)
    (by simp; positivity) ?_
  exact cover_mix big wn hs (by push_cast; exact size) lo (ceiling_gap gt) width high

/-- Proposition 9(ii) at the least prime with the same explicit external premise. -/
theorem binary_first (bhp : PrimeInterval) (δ η ε : ℝ)
    (dl : 21/40 < δ) (du : δ < 1) (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := first n
      ∃ _prime : Fact q.Prime, 3 ≤ n ∧ n < q ∧ q < 2*n ∧
        (∀ p : ℕ, n ≤ p → p.Prime → q ≤ p) ∧
        BinaryAchieved q n δ η (1-δ+ε) True ∧
        BinaryAchieved q n δ η (min (1-δ) η+ε) (1-δ ≤ η) := by
  have err : ∀ᶠ d : ℕ in atTop, η < 1-δ → ∀ q : ℕ, ∀ [Fact q.Prime],
      2^d < q → q ≤ 2*2^d → BinaryAchieved q (2^d) δ η (η+ε) False := by
    by_cases h : η < 1-δ
    · filter_upwards [error_digits δ η ε hp (by linarith) (by linarith) ep] with d a
      exact fun _ ↦ a
    · exact Eventually.of_forall (fun _ e ↦ (h e).elim)
  filter_upwards [digit_scale dl du ep,select_prime bhp,err,eventually_ge_atTop 3] with d s p e hd
  obtain ⟨k,kd,kp,size,fee,_,scale⟩ := s
  obtain ⟨q',prime,lo,hi,_⟩ := p k kd kp scale
  let n := 2^d
  let q := first n
  obtain ⟨le,pr⟩ := first_spec n
  let : Fact q.Prime := ⟨pr⟩
  have dn : d < n := Nat.lt_two_pow_self
  have bot : n < q := by
    refine lt_of_le_of_ne le ?_
    intro he
    have v := (pr.pow_eq_iff.mp (show 2^d = first n from he)).2
    omega
  have high : q ≤ n+2^k := (first_le lo.le prime).trans hi
  have top : q < 2*n := by
    have a : 2^k ≤ n := Nat.pow_le_pow_right (by decide) kd
    by_contra! bad
    have z : 2^(d+1)=first n := by
      rw [pow_succ]
      change n*2 = q
      omega
    have v := (pr.pow_eq_iff.mp z).2
    omega
  have ex := from_upper (η:=η) (d:=d) rfl (by omega) bot high kd du size fee
  refine ⟨inferInstanceAs (Fact q.Prime),by omega,bot,top,fun _ h h' ↦ first_le h h',ex,?_⟩
  by_cases l : 1-δ ≤ η
  · rw [min_eq_left l,eq_true l]; exact ex
  · rw [min_eq_right (lt_of_not_ge l).le,eq_false l]
    exact e (lt_of_not_ge l) q bot top.le

#check binary_first
#print axioms mixed_on
#print axioms budget_mix
#print axioms ceiling_gap
#print axioms cover_mix
#print axioms from_upper
#print axioms binary_first
end Branching.Program.Paper.Encoded.HarmonicBound.Referee40
end
