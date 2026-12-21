import BinaryVolume
import MixedFirst

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

variable {I J K V : Type} [Fintype I] [Fintype J] [Field K] [Fintype K]
variable (A : I → I → K)

variable (owner : J → I) (code : J → K → Bool) (G : Graph J V) (T : ℕ)

/-- A charge for every deletion, keeping both kinds of changes. -/
theorem deletions {I : Type} [Fintype I] {q : ℕ}
    (b c : I → ℕ) (hc : ∀ i, 0 < c i) (sub : ∀ i, c i ≤ b i)
    (cap : ∀ i, b i ≤ q) (big : q * 2 ^ Fintype.card I < ∏ i, b i) :
    ∀ i, Fintype.card I ≤ ∑ j ∈ univ.erase i, (c j - 1) + ∑ j, (b j - c j) := by
  let e (i : I) := b i - c i
  let a (i : I) := c i - 1
  have cost (i : I) : b i ≤ c i * 2 ^ e i := by
    have hi : e i + 1 ≤ 2 ^ e i := Nat.lt_two_pow_self
    have he := Nat.mul_le_mul_left (c i) hi
    rw [Nat.mul_add,Nat.mul_one] at he
    have h := Nat.le_mul_of_pos_left (e i) (hc i)
    unfold e at *
    omega
  have all : ∏ i, b i ≤ (∏ i, c i) * 2 ^ (∑ i, e i) := by
    have s := prod_le_prod (s:=univ) fun i _ ↦ cost i
    rwa [prod_mul_distrib,prod_pow_eq_pow_sum] at s
  have base (j : I) : c j ≤ 2 ^ a j := by
    have := Nat.lt_two_pow_self (n:=a j)
    unfold a at this ⊢
    omega
  intro i
  have p : (∏ j ∈ univ.erase i, c j) ≤ 2 ^ (∑ j ∈ univ.erase i, a j) := by
    have z := prod_le_prod (s:=univ.erase i) fun j _ ↦ base j
    rwa [prod_pow_eq_pow_sum] at z
  rw [← mul_prod_erase _ c (mem_univ i)] at all
  have z := big.trans_le (all.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul ((sub i).trans (cap i)) p)))
  rw [mul_assoc,← pow_add] at z
  have t : Fintype.card I < (∑ j ∈ univ.erase i, a j) + ∑ i, e i := by
    by_contra! bad
    exact z.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bad))
  exact t.le

theorem tangent {I : Type} [Fintype I] [Nonempty I] (a : I → ℕ) (S P u : ℝ)
    (hu : 0 ≤ u) (hp : 0 ≤ P)
    (budget : ∀ i, (Fintype.card I:ℝ) ≤ ∑ j ∈ univ.erase i, (a j:ℝ) + S)
    (pairs_le : ∑ i, ∑ j ∈ univ.erase i, ((a i:ℝ) * a j) ≤ P) :
    (2*u-u^2) * (Fintype.card I:ℝ)^2 ≤ 2*u*(Fintype.card I:ℝ)*S + P := by
  let n := (Fintype.card I : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  change (2*u-u^2)*n^2 ≤ 2*u*n*S + P
  rcases le_total S n with hs | hs
  · let t := fun i ↦ ∑ j ∈ univ.erase i, (a j:ℝ)
    have r (i) : n-S ≤ t i := sub_le_iff_le_add.mpr (budget i)
    have y : n-S ≤ ∑ i, (a i:ℝ) :=
      (r (Classical.arbitrary I)).trans (sum_le_sum_of_subset_of_nonneg
        (erase_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _)
    simp_rw [← mul_sum] at pairs_le
    have p := sum_le_sum (s:=univ) (fun i _ ↦
      mul_le_mul_of_nonneg_left (r i) (Nat.cast_nonneg (α:=ℝ) (a i)))
    rw [← sum_mul] at p
    have z := ((mul_le_mul_of_nonneg_right y (sub_nonneg.mpr hs)).trans p).trans pairs_le
    nlinarith only [z,_root_.sq_nonneg ((n-S)-u*n)]
  · have d := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*u*n by positivity)
    nlinarith only [d,hp,_root_.sq_nonneg (u*n)]

variable [Nonempty I]

theorem joint_charge (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0)
    {u : ℝ} (hu : 0 ≤ u) {x : I → K} (hx : x ∈ correct A owner code G T \
      small A owner code G T (cutoff (Fintype.card I) (Fintype.card K))) :
    (2*u-u^2)*(Fintype.card I:ℝ)^2 ≤ 2*u*(Fintype.card I:ℝ)*singles A (errors A owner code G T) x +
      pairs A (errors A owner code G T) x := by
  let E := errors A owner code G T
  obtain ⟨good,out⟩ := mem_sdiff.mp hx
  obtain ⟨ok,w,path,fit,len⟩ := right.mp good
  let s := (w.map Prod.fst).toFinset
  let B := side owner code s x
  have mem (i : I) : x i ∈ B i := mem_filter.mpr ⟨mem_univ _,fun _ _ _ ↦ rfl⟩
  have err (y : I → K) (hy : ∀ i, y i ∈ B i) (bad : quad A y ≠ 0) : y ∈ E := by
    refine wrong.mpr ⟨bad,w,path,?_,len⟩
    intro l hl
    have j : l.1 ∈ s := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    exact ((mem_filter.mp (hy (owner l.1))).2 l.1 j rfl).trans (fit l hl)
  have large : Fintype.card K * 2 ^ Fintype.card I < ∏ i, (B i).card := by
    apply lt_of_not_ge
    intro h
    exact out (mem_filter.mpr ⟨good,s,(List.toFinset_card_le _).trans (by simpa using len),h⟩)
  let C (i : I) := (B i).filter fun u ↦ quad A (x+spike i (u-x i)) = 0
  have cm (i) : x i ∈ C i := by
    have z : spike i (x i - x i) = 0 := by funext j; simp [spike]
    exact mem_filter.mpr ⟨mem i,by rw [z,add_zero,ok]⟩
  have sub (i) : C i ⊆ B i := filter_subset _ _
  have d := deletions (fun i ↦ (B i).card) (fun i ↦ (C i).card)
    (fun i ↦ card_pos.mpr ⟨_,cm i⟩) (fun i ↦ card_le_card (sub i))
    (fun i ↦ card_le_univ _) large
  apply tangent (fun i ↦ (C i).card-1) _ _ _ hu
  · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  · intro i
    have h : (Fintype.card I:ℝ) ≤ ∑ j ∈ univ.erase i, (((C j).card - 1:ℕ):ℝ) +
        ∑ j, (((B j).card - (C j).card:ℕ):ℝ) := by
      exact_mod_cast d i
    exact h.trans (add_le_add le_rfl (sum_le_sum fun j _ ↦ single_mass A zero E x ok B mem err j))
  · exact sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦
      double_mass A zero mix E x ok C cm
        (fun y hy ↦ err y fun k ↦ sub k (hy k))
        (fun _ _ hu ↦ (mem_filter.mp hu).2) i j (mem_erase.mp hj).1.symm

/-- Same threshold and hypotheses as six_split. The charge coefficient is φ². -/
theorem golden_split (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    ((correct A owner code G T).card:ℝ) ≤
      (small A owner code G T (cutoff (Fintype.card I) (Fintype.card K))).card +
      ((3+√(5:ℝ))/2) * (errors A owner code G T).card := by
  let E := errors A owner code G T
  let P := correct A owner code G T
  let L := small A owner code G T (cutoff (Fintype.card I) (Fintype.card K))
  let H := P \ L
  have h : H.card + L.card = P.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have s : ∑ x ∈ H, singles A E x ≤ (Fintype.card I:ℝ)*E.card := by
    unfold singles
    rw [sum_comm]
    simpa using sum_le_sum (s:=univ) (fun i _ ↦ mass_sum A E H {i})
  have p : ∑ x ∈ H, pairs A E x ≤ (Fintype.card I:ℝ) * (((Fintype.card I-1:ℕ):ℝ)*E.card) := by
    unfold pairs
    rw [sum_comm]
    have r (i : I) : ∑ x ∈ H, ∑ j ∈ univ.erase i, mass A E {i,j} x ≤
        ((Fintype.card I - 1 : ℕ):ℝ) * E.card := by
      rw [sum_comm]
      simpa [card_erase_of_mem] using sum_le_sum (s:=univ.erase i) (fun j _ ↦ mass_sum A E H {i,j})
    simpa using sum_le_sum (s:=univ) (fun i _ ↦ r i)
  let u := (√(5:ℝ)-1)/2
  have eq : (√(5:ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √(5:ℝ) := by nlinarith [Real.sqrt_nonneg (5:ℝ)]
  have h2 : √(5:ℝ) < 3 := by nlinarith
  have up : 0 < u := by unfold u; linarith
  have up' : 0 < 2*u-u^2 := by nlinarith [show u < 1 by unfold u; linarith]
  have ue : (2*u-u^2)*((3+√(5:ℝ))/2) = 2*u+1 := by
    unfold u
    linear_combination -(√(5:ℝ) - 3)/8 * eq
  have a := sum_le_sum (s:=H) (fun _ hx ↦ joint_charge A owner code G T zero mix up.le hx)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at a
  let n := (Fintype.card I:ℝ)
  have np : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have pc : ∑ x ∈ H, pairs A E x ≤ n * (n * E.card) :=
    p.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg _)) np.le)
  have z := a.trans (add_le_add (mul_le_mul_of_nonneg_left s (by positivity)) pc)
  change (P.card:ℝ) ≤ L.card + ((3+√(5:ℝ))/2) * E.card
  rw [← h,Nat.cast_add,add_comm]
  apply add_le_add_right
  apply le_of_mul_le_mul_right _ (mul_pos up' (pow_pos np 2))
  apply z.trans
  apply le_of_eq
  unfold n
  linear_combination -((Fintype.card I:ℝ)^2 * E.card) * ue

theorem golden_all_codes (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    ((correct A owner code G T).card:ℝ) ≤
      (Fintype.card K:ℝ)*2^Fintype.card I*monomials (Fintype.card J) T +
      ((3+√(5:ℝ))/2) * (errors A owner code G T).card := by
  apply (golden_split A owner code G T zero mix).trans
  apply add_le_add_left
  unfold cutoff
  exact_mod_cast small_count A owner code G T (Fintype.card K*2^Fintype.card I)

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

variable {n q w : ℕ} [Fact q.Prime] {V : Type}
variable (A : Fin n → Fin n → ZMod q) (G : Graph (Fin n × Fin w) V) (T : ℕ)
variable [Nonempty (Fin n)]

/-- The harmonic, linear-remainder and improved constant-error options
    all apply to the same graph at the same cutoff. -/
theorem golden_digits (zero : ∀ i, A i i = 0)
    (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) (room : q ≤ 2^w) :
    ((correct A Prod.fst binary G T).card:ℝ) ≤ min
      ((q:ℝ)*2^T * min ((harmonicSum q)^(n-1)) (2^n) + factor n q * (errors A Prod.fst binary G T).card)
      ((q:ℝ)*2^(T+2*n) + ((3+√(5:ℝ))/2) * (errors A Prod.fst binary G T).card) := by
  have qpos := (Fact.out : q.Prime).pos
  apply le_min
  · have r := split_count A Prod.fst binary G T zero mix
    unfold light at r
    rw [ZMod.card,Fintype.card_fin] at r
    have hb := r.trans (add_le_add_left (small_binary A G T room q qpos) _)
    have ha := HarmonicBound.ordinary A G T zero mix
    rw [mul_min_of_nonneg _ _ (by positivity),← min_add_add_right,mul_assoc (q:ℝ) (2^T) (2^n),← pow_add]
    exact le_min ha hb
  · have r := golden_split A Prod.fst binary G T zero mix
    rw [ZMod.card,Fintype.card_fin] at r
    apply r.trans
    apply add_le_add_left
    apply (small_binary A G T room (cutoff n q) (by unfold cutoff; positivity)).trans
    unfold cutoff
    push_cast
    rw [mul_assoc,← pow_add,show n+(T+n)=T+2*n by omega]

theorem golden_moment (zero : ∀ i, A i i = 0)
    (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) (room : q ≤ 2^w)
    {b : ℕ → ℕ} {s : ℝ} {c : ℕ} (hs : 0 ≤ s) (fit : FitsBits q b)
    (cap : moment w q b s ≤ (2:ℝ)^(w+c)) :
    ((correct A Prod.fst binary G T).card:ℝ) ≤
      (2:ℝ)^(((n*w:ℕ):ℝ) - s*(((n*w:ℕ):ℝ)-T) + (s*(w+n:ℝ)+c*n)) +
      ((3+√(5:ℝ))/2)*(errors A Prod.fst binary G T).card := by
  have r := golden_split A Prod.fst binary G T zero mix
  rw [ZMod.card,Fintype.card_fin] at r
  apply r.trans
  apply add_le_add_left
  apply moment_count _ hs cap
  apply budget fit
  rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_natCast,rpow_natCast]
  unfold cutoff
  exact_mod_cast Nat.mul_le_mul_right (2^n) room

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Referee40
open Finset Witness TraceBias Real Filter Coding
open scoped Classical Topology
set_option maxHeartbeats 1200000
variable {d n q k w r : ℕ} {δ : ℝ}

/-- Explicit rounding loss, without an asymptotic epsilon. -/
theorem numerator (hr : r ≤ n-2) (big : 3 ≤ n) (lo : n < q)
    (kp : (k:ℝ)-1 ≤ logb 2 ((q-n:ℕ):ℝ)) (width : Nat.clog 2 q = w)
    (pay : δ*(n*w:ℕ) ≤ ((r*(k+1)+(n-r)*w:ℕ) : ℝ)+w) :
    δ*(n*w:ℕ)-2*n-3*w+4 ≤ logb 2 (((q-n)^r * q^(n-r-2):ℕ):ℝ) := by
  have q₁ : 0 < q-n := by omega
  have q₂ : 0 < q := by omega
  have qm := ceiling_gap q₂
  rw [width] at qm
  rw [Nat.cast_mul, Nat.cast_mul, logb_mul (by positivity) (by positivity), Nat.cast_pow,
      Nat.cast_pow, logb_pow, logb_pow, Nat.cast_sub (by omega : 2 ≤ n-r),
      Nat.cast_sub (by omega : r ≤ n)]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : r ≤ n)] at pay
  push_cast at pay ⊢
  have y : (r:ℝ)+2 ≤ n := by exact_mod_cast (show r+2 ≤ n by omega)
  linarith [mul_le_mul_of_nonneg_left kp (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_left qm (by linarith : (0:ℝ) ≤ n-r-2)]

theorem finite_lower [Fact q.Prime] (p : n = 2^d) (big : 3 ≤ n) (lo : n < q)
    (upper : q ≤ n+2^k) (kd : k ≤ d) (du : δ < 1)
    (fit : (k:ℝ)+3 ≤ δ*((d:ℝ)+1)) :
    ∃ (V : Type) (G : Graph (Fin n × Fin (d+1)) V) (T : ℕ),
      Finite V ∧ DAG G ∧ (T:ℝ) ≤ δ*(n*(d+1):ℕ) ∧
      (errors (sylvester q n) Prod.fst binary G T).card = 0 ∧
      0 < (correct (sylvester q n) Prod.fst binary G T).card ∧
      δ*(n*(d+1):ℕ)-2*n-3*((d+1:ℕ):ℝ)+4 ≤
        logb 2 ((correct (sylvester q n) Prod.fst binary G T).card:ℝ) := by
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
  obtain ⟨V,G,_,fin,dag,matchH,matchE⟩ := g
  have hp : 0 < (q-n)^s*q^(n-s-2) := Nat.mul_pos (pow_pos gt _) (pow_pos (Fact.out : q.Prime).pos _)
  refine ⟨V,G,_,fin,dag,low,Nat.eq_zero_of_le_zero matchE,hp.trans_le matchH,?_⟩
  exact (numerator hs big lo (ceiling_gap gt) width high).trans
    ((Real.logb_le_logb (by norm_num) (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr (hp.trans_le matchH))).mpr (Nat.cast_le.mpr matchH))
end Branching.Program.Paper.Encoded.HarmonicBound.Referee40
end
