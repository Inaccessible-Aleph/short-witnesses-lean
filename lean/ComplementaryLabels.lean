import ProtectionComparison
import EntropyCurve

/-! Two opposite first choices, each paid on only one value of a fair bit. -/

noncomputable section
namespace Branching.Program.Complementary
open ClockEntropy History Finset Real
open scoped Classical

/-- On the first half the first certificate tests for true, on the rest for false. -/
def pair (r : ℕ) : Model 1 (r+r) where
  X := univ
  U := univ
  f i x := if x 0 = decide (i.val < r) then 0 else 1
  c i j _ := if j = 0 then some (decide (i.val < r)) else none
  ne := univ_nonempty
  right := by
    intro i x _ v e
    rw [Subsingleton.elim v 0]
    split <;> simp_all
  later := by
    intro i x _ y _ h
    refine ⟨0,decide (i.val < r),?_⟩
    split_ifs at * <;> simp_all

/-- Each input pays for exactly half of the labels, all at its sole coordinate. -/
theorem load (r : ℕ) (x : W 1) : (pair r).load x = r ∧ (pair r).degree x 0 = r := by
  have d : ∑ i : Fin (r+r), (if x 0 = decide (i.val < r) then 1 else 0 : ℕ) = r := by
    rw [Fin.sum_univ_add]
    cases x 0 <;> simp
  constructor
  · unfold Model.load
    refine Eq.trans (sum_congr rfl ?_) d
    intro i _
    by_cases h : x 0 = decide (i.val < r) <;> simp [pair,h]
  · unfold Model.degree Model.marks
    congr 1
    rw [card_eq_sum_ones, sum_filter]
    refine Eq.trans (sum_congr rfl ?_) d
    intro i _
    by_cases h : x 0 = decide (i.val < r) <;> simp [pair,h]

private theorem cells (r : ℕ) (D : List (Fin 1)) (B : List (Fin (r+r))) (x : W 1) :
    (pair r).Y D B x =
      if 0 ∈ D ∧ ∀ i : Fin (r+r), i ∈ B then univ else {x} := by
  have e (i : Fin (r+r)) (y : W 1) : (pair r).f i y = (pair r).f i x → y 0 = x 0 := by
    cases hx : x 0 <;> cases hy : y 0 <;> by_cases h : i.val < r <;> simp [pair,h,hx,hy]
  ext y
  rw [(pair r).memY (show x ∈ (pair r).X from mem_univ x)]
  split
  · next h =>
      exact iff_of_true ⟨mem_univ _,fun i hi ↦ (hi (h.2 i)).elim, fun k hk ↦
        (hk ((Subsingleton.elim 0 k) ▸ h.1)).elim⟩ (mem_univ _)
  · next h =>
      rw [mem_singleton]
      refine ⟨fun a ↦ ?_, by rintro rfl; exact ⟨mem_univ _,by simp⟩⟩
      funext v
      rw [Subsingleton.elim v 0]
      by_contra u
      exact h ⟨Classical.byContradiction fun hd ↦ u (a.2.2 _ hd),
        fun i ↦ Classical.byContradiction fun hi ↦ u (e i y (a.2.1 i hi))⟩

private theorem exact_mean (r : ℕ) (s t : ℝ) (ht : 0 < t)
    (f : Finset (W 1) → W 1 → ℝ) (zero : ∀ x, f {x} x = 0) :
    (E t (pair r).U.toList fun D ↦ E (exp (-s)) (allL (r+r)) fun B ↦
      av (pair r).X (fun x ↦ f ((pair r).Y D B x) x)) / (pair r).size t =
      av univ (f univ) * exp (-(2*r*s)) := by
  let c := av univ (f univ)
  have h (D : List (Fin 1)) (B : List (Fin (r+r))) :
      av (pair r).X (fun x ↦ f ((pair r).Y D B x) x) =
        (if 0 ∈ D then (1:ℝ) else 0) * (c *
          if ∀ i ∈ (univ : Finset (Fin (r+r))), i ∈ B then 1 else 0) := by
    by_cases a : 0 ∈ D <;> by_cases b : ∀ i : Fin (r+r), i ∈ B <;>
      simp [cells,a,b,zero,c,show (pair r).X = univ from rfl,av]
  have z := inclusion (exp (-s)) _ (allND (r+r)) univ (by simp [allL])
  have u := inclusion t _ (pair r).U.nodup_toList {0} (by simp [pair])
  simp only [mem_singleton,forall_eq,card_singleton,pow_one] at u
  have ez (D : List (Fin 1)) :
      (E (exp (-s)) (allL (r+r)) fun B ↦
        av (pair r).X (fun x ↦ f ((pair r).Y D B x) x)) =
      (if 0 ∈ D then 1 else 0) * (c * exp (-s)^(univ : Finset (Fin (r+r))).card) := by
    rw [← z,← times,← times]
    apply eqE
    intro B _
    rw [h]
    split_ifs <;> rfl
  simp_rw [ez]
  simp_rw [mul_comm (ite _ (1:ℝ) 0),times]
  have u' : (E t (pair r).U.toList fun D ↦ if 0 ∈ D then 1 else 0) = t := by
    refine Eq.trans ?_ u
    exact eqE _ _ fun D _ ↦ by split_ifs <;> rfl
  rw [u']
  rw [card_univ,Fintype.card_fin,← exp_nat_mul]
  have size : (pair r).size t = t := by simp [Model.size,pair]
  rw [size, mul_div_cancel_right₀ _ ht.ne']
  have ee : ↑(r+r:ℕ)*(-s) = -(2*(r:ℝ)*s) := by push_cast; ring
  rw [ee]

/-- Exact plain entropy for all positive retention probabilities. -/
theorem entropy (r : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    (pair r).F s t = exp (-(2*r*s)) := by
  have h := exact_mean r s t ht (fun Y _ ↦ bits Y) (by simp [bits])
  have a : bits (univ : Finset (W 1)) = 1 := by
    simp [bits,W]
  rw [av_const univ_nonempty,a,one_mul] at h
  exact h

/-- With reports the multiplier is the conditional entropy of the fair bit. -/
theorem reported (r : ℕ) (L : ℝ) (m : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    Protection.F (pair r) L m s t =
      av univ (Protection.joint (pair r) L m univ) * exp (-(2*r*s)) := by
  refine exact_mean r s t ht (Protection.joint (pair r) L m) ?_
  intro x
  unfold Protection.joint Protection.avgR
  simp only [Protection.remH,Protection.vol,sum_singleton,sub_self,mul_zero]
  have e := Protection.re_sub (L:=L) (m:=m) (l:=(pair r).U.toList)
    (w:=fun _ ↦ 1) (f:=fun _ ↦ 0) (g:=fun _ ↦ 0)
  simpa only [sub_self] using e

/-- The report multiplier is strictly positive. -/
theorem positive (r : ℕ) (L : ℝ) (m : ℕ) :
    0 < av univ (Protection.joint (pair r) L m univ) := by
  have z := Protection.Zpos L m
  have e := Protection.fromPlain (pair r) L m (s:=0) (t:=1) le_rfl zero_lt_one le_rfl
  rw [entropy _ _ (by positivity),reported _ _ _ _ zero_lt_one] at e
  simp only [mul_zero,neg_zero,exp_zero,mul_one] at e
  exact lt_of_lt_of_le (by positivity) e

/-- The plain and protected gaps vanish identically. -/
theorem gaps (r : ℕ) (L : ℝ) (m : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    (pair r).G s t = 0 ∧ Protection.G (pair r) L m s t = 0 := by
  have u : 0 < (pair r).U.card := by simp [pair]
  have a := (pair r).derivative u s (log t)
  have b := Protection.derivative (pair r) L m u s (log t)
  rw [exp_log ht] at a b
  simp_rw [entropy _ _ (exp_pos _)] at a
  simp_rw [reported _ _ _ _ (exp_pos _)] at b
  exact ⟨a.unique (hasDerivAt_const _ _),b.unique (hasDerivAt_const _ _)⟩

open Filter
open scoped Topology

/-- A step valid on the paired labels with a first-order negligible additive cost
    must charge at least twice the degree, even when there is no marginal gap. -/
theorem coefficient {r : ℕ} (hr : 0 < r) (L : ℝ) (m : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t)
    (c : ℝ) (a : ℝ → ℝ)
    (small : Tendsto (fun h ↦ a h / h) (𝓝[>] 0) (𝓝 0))
    (step : ∀ᶠ h in 𝓝[>] (0:ℝ), (1-c*r*h)*Protection.F (pair r) L m s t - a h ≤
      Protection.F (pair r) L m (s+h) t) :
    2 ≤ c := by
  let p := av univ (Protection.joint (pair r) L m univ)
  let f := fun u ↦ Protection.F (pair r) L m u t
  have fp : 0 < f s := by
    unfold f
    rw [reported _ _ _ _ ht]
    exact mul_pos (positive r L m) (exp_pos _)
  have d : HasDerivAt f (-(2*r)*f s) s := by
    have e : f = fun v ↦ p * exp (-(2*r*v)) := funext fun v ↦ reported r L m v ht
    rw [e]
    convert (((hasDerivAt_id' s).const_mul (2*(r:ℝ))).neg.exp.const_mul p) using 1
    simp only [Pi.neg_apply]
    ring
  have h : Tendsto (fun _ ↦ -c*r*f s) (𝓝[>] (0:ℝ)) (𝓝 (-c*r*f s)) := tendsto_const_nhds
  have bound : -c*r*f s - 0 ≤ -(2*r)*f s := by
    refine le_of_tendsto_of_tendsto (h.sub small) d.tendsto_slope_zero_right ?_
    filter_upwards [step,self_mem_nhdsWithin] with u hu pos
    change 0 < u at pos
    change (1-c*r*u)*f s - a u ≤ f (s+u) at hu
    simp only [smul_eq_mul,inv_mul_eq_div]
    rw [le_div_iff₀ pos,sub_mul,div_mul_cancel₀ _ pos.ne']
    linarith
  have rp : 0 < (r:ℝ)*f s := mul_pos (Nat.cast_pos.mpr hr) fp
  apply le_of_mul_le_mul_right _ rp
  linarith

end Branching.Program.Complementary
end

noncomputable section
namespace Branching.Program.OrderedSlots
open scoped Classical

/-- Counting subsets when at most one out of every r positions is available. -/
theorem choose_bound {m n r : ℕ} (pr : 1 ≤ r) (cap : r*m ≤ n) (j : ℕ) :
    r^j * m.choose j ≤ n.choose j := by
  have h (k : ℕ) : r^k * m.descFactorial k ≤ n.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have c : r * (m-k) ≤ n-k := by
        rw [Nat.mul_sub_left_distrib]
        have : k ≤ r*k := Nat.le_mul_of_pos_left _ pr
        omega
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ]
      rw [show r^k*r*((m-k)*m.descFactorial k) =
        (r*(m-k))*(r^k*m.descFactorial k) by ring]
      exact Nat.mul_le_mul c ih
  have v := h j
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
      mul_left_comm] at v
  exact le_of_mul_le_mul_left v (Nat.factorial_pos _)

/-- One coordinate for each h-set, repeated c times. -/
def positions {p : ℕ} (h c : ℕ) (B : Finset (Fin p)) :=
  B.powersetCard h ×ˢ (Finset.univ : Finset (Fin c))

/-- A red slot reports the bit at every coordinate assigned to that slot. -/
def unchanged {p c : ℕ} (B : Finset (Fin p)) (D : Finset (Finset (Fin p) × Fin c)) : Prop :=
  ∀ i ∉ B, ∀ x ∈ D, i ∉ x.1

/-- The allowed changes are precisely the subsets supported entirely on blue slots. -/
theorem returns {p c h : ℕ} (B : Finset (Fin p)) (j : ℕ) :
    (((positions h c (Finset.univ : Finset (Fin p))).powersetCard j).filter
      (unchanged B)) = (positions h c B).powersetCard j := by
  ext D
  simp only [Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨sub,card⟩,red⟩
    refine ⟨?_,card⟩
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_product.mp (sub hx)
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨?_,(Finset.mem_powersetCard.mp a).2⟩,b⟩
    exact fun i hi ↦ by_contra fun h ↦ red i h x hx hi
  · rintro ⟨sub,card⟩
    refine ⟨⟨?_,card⟩,?_⟩
    · intro x hx
      obtain ⟨a,b⟩ := Finset.mem_product.mp (sub hx)
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp a).2⟩,b⟩
    · intro i hi x hx u
      exact hi ((Finset.mem_powersetCard.mp (Finset.mem_product.mp (sub hx)).1).1 u)

/-- Even perfect balance does not remove the h log h cost of a small blue set. -/
theorem obstruction {p h : ℕ} (B : Finset (Fin p)) (c j : ℕ)
    (ph : 1 ≤ h) (cap : h*B.card ≤ p) :
    h^(h*j) * ((((positions h c (Finset.univ : Finset (Fin p))).powersetCard j).filter
      (unchanged B)).card) ≤ (p.choose h * c).choose j := by
  rw [returns, Finset.card_powersetCard, positions, Finset.card_product,
    Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,pow_mul]
  apply choose_bound (Nat.one_le_pow _ _ ph)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (choose_bound ph cap h)


/-- Sampling without replacement can only decrease the probability of
    drawing exclusively from a designated set. -/
theorem choose_ratio {m n r s : ℕ} (mn : m ≤ n) (cap : r*m ≤ s*n) (j : ℕ) :
    r^j * m.choose j ≤ s^j * n.choose j := by
  have h (k : ℕ) : r^k * m.descFactorial k ≤ s^k * n.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have c : r * (m-k) ≤ s * (n-k) := by
        by_cases rs : r ≤ s
        · exact Nat.mul_le_mul rs (Nat.sub_le_sub_right mn _)
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        have : s*k ≤ r*k := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ]
      convert Nat.mul_le_mul c ih using 1 <;> ring
  have v := h j
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm, mul_left_comm (s^j)] at v
  exact le_of_mul_le_mul_left v (Nat.factorial_pos _)

/-- A test at index k is in old interval i and new interval b. -/
def meets {p : ℕ} (L : ℕ) (start len : Fin p → ℕ) (i b : Fin p) : Prop :=
  ∃ k, i.val*L ≤ k ∧ k < (i.val+1)*L ∧ start b ≤ k ∧ k < start b + len b

/-- Original slots that meet at least one of the blue intervals. -/
def touched {p : ℕ} (L : ℕ) (start len : Fin p → ℕ) (B : Finset (Fin p)) :=
  B.biUnion fun b ↦ Finset.univ.filter fun i ↦ meets L start len i b

/-- A new interval of length at most twice the old length touches at most
    three old intervals, also when the cuts are misaligned. -/
theorem touched_card {p L : ℕ} (pos : 0 < L) (start len : Fin p → ℕ)
    (cap : ∀ b, len b ≤ 2*L) (B : Finset (Fin p)) :
    (touched L start len B).card ≤ 3 * B.card := by
  unfold touched
  refine le_trans Finset.card_biUnion_le ?_
  rw [mul_comm,← Nat.nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro b _
  let I := Finset.univ.filter fun i ↦ meets L start len i b
  have sub : I.image Fin.val ⊆ Finset.Icc (start b / L) (start b / L + 2) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨k,hk,up,lo,hd⟩ := (Finset.mem_filter.mp hi).2
    have a := (Nat.div_lt_iff_lt_mul pos).mpr (lo.trans_lt up)
    have u : i.val*L < (start b / L + 3)*L := by
      rw [add_mul]
      have v := Nat.mod_add_div (start b) L
      rw [mul_comm L] at v
      have bnd := Nat.mod_lt (start b) pos
      have z := cap b
      omega
    have v := lt_of_mul_lt_mul_right u (by omega : 0 ≤ L)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have a := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at a
  change I.card ≤ 3
  omega

/-- Every old slot containing a changed position meets a blue interval.
    This necessary condition allows any placement inside its original slot. -/
def confined {p c : ℕ} (L : ℕ) (start len : Fin p → ℕ) (B : Finset (Fin p))
    (D : Finset (Finset (Fin p) × Fin c)) : Prop :=
  ∀ x ∈ D, ∀ i ∈ x.1, ∃ b ∈ B, meets L start len i b

/-- Counting changes after an arbitrary contiguous recutting, with empty
    intervals allowed. The same bound holds if the location in each old slot
    is specified instead of being chosen existentially. -/
theorem recutting {p h L : ℕ} (pos : 0 < L) (start len : Fin p → ℕ)
    (cap : ∀ b, len b ≤ 2*L) (B : Finset (Fin p)) (c j : ℕ) (blue : h*B.card ≤ p) :
    h^(h*j) * ((((positions h c (Finset.univ : Finset (Fin p))).powersetCard j).filter
      (confined L start len B)).card) ≤ 3^(h*j) * (p.choose h * c).choose j := by
  let R := touched L start len B
  have red : ∀ D : Finset (Finset (Fin p) × Fin c), confined L start len B D → unchanged R D := by
    intro D u i hi x hx mem
    obtain ⟨b,hb,meet⟩ := u x hx i mem
    exact hi (Finset.mem_biUnion.mpr ⟨b,hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _,meet⟩⟩)
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card
    (Finset.monotone_filter_right _ (fun D _ ↦ red D)))) ?_
  rw [returns, Finset.card_powersetCard, positions, Finset.card_product,
    Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,pow_mul,pow_mul]
  have rp : R.card ≤ p := by simpa using Finset.card_le_univ R
  have a : h*R.card ≤ 3*p := by
    refine (Nat.mul_le_mul_left h (touched_card pos start len cap B)).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ blue
  apply choose_ratio (Nat.mul_le_mul_right c (Nat.choose_le_choose h rp))
  rw [←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul_right _ (choose_ratio rp a h)

end Branching.Program.OrderedSlots
end
