import MidpointEntropy

/-!
# Certification of low load

The coloring estimate uses the average sum of squared support sizes.
A certificate may depend on the queried bit. Two independent masks turn
local certificates into an entropy lower bound on large subclasses.
-/

/-! ## Weighted changes of the common coloring -/

noncomputable section
namespace Branching.ThreeReturns
open Finset Program.ClockEntropy Real
open scoped Classical
variable {p : ℕ}

/-- Charge only the changed groups, with nonuniform prices. -/
def bill (w : Fin p → ℝ) (x y : Fin p → Fin 3) :=
  ∑ j, if x j = y j then 0 else w j

/-- The weighted cost separates into the first color change and the remaining changes. -/
theorem bill_cons (w : Fin (p+1) → ℝ) (i j : Fin 3) (x y : Fin p → Fin 3) :
    bill w (Fin.cons i x) (Fin.cons j y) =
      (if i = j then 0 else w 0) + bill (fun k ↦ w k.succ) x y := by
  simp [bill,Fin.sum_univ_succ]

/-- A uniform coloring splits into its three equally likely first colors. -/
theorem coloring_split (f : (Fin (p+1) → Fin 3) → ℝ) :
    avg f = (avg (fun x ↦ f (Fin.cons 0 x)) + avg (fun x ↦ f (Fin.cons 1 x)) +
      avg (fun x ↦ f (Fin.cons 2 x))) / 3 := by
  let e := Fin.consEquiv (n:=p) (fun _ ↦ Fin 3)
  have eq := Fintype.sum_equiv e (fun x ↦ f (Fin.cons x.1 x.2)) f (fun _ ↦ rfl)
  simp only [avg_eq,← eq,Fintype.sum_prod_type,Fin.sum_univ_three,Fintype.card_fun,
    Fintype.card_fin,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Squared coordinate costs bound the variance of a function of a uniform coloring. -/
theorem weighted_variance (w : Fin p → ℝ) (wn : ∀ j, 0 ≤ w j)
    (f : (Fin p → Fin 3) → ℝ) (lip : ∀ x y, f x ≤ f y + bill w x y) :
    avg (fun x ↦ f x ^ 2) ≤ avg f ^ 2 + ∑ j, w j ^ 2 := by
  induction p with
  | zero => simp [avg_eq]
  | succ p ih =>
    let g (i : Fin 3) (x : Fin p → Fin 3) := f (Fin.cons i x)
    have a (i : Fin 3) := ih (fun j ↦ w j.succ) (fun j ↦ wn _) (g i) (by
      intro x y
      simpa [g,bill_cons] using lip (Fin.cons i x) (Fin.cons i y))
    have b (i j : Fin 3) : avg (g i) ≤ avg (g j) + w 0 := by
      rw [← avg_const (A:=Fin p → Fin 3) (w 0),← avg_add]
      apply avg_mono
      intro x
      have t := lip (Fin.cons i x) (Fin.cons j x)
      rw [bill_cons] at t
      by_cases e : i = j
      · subst i; exact le_add_of_nonneg_right (wn _)
      · simpa [g,bill,e] using t
    have c (i j : Fin 3) : (avg (g i) - avg (g j)) ^ 2 ≤ w 0 ^ 2 := by
      nlinarith [mul_nonneg (by linarith [b i j] : 0 ≤ w 0-(avg (g i)-avg (g j)))
        (by linarith [b j i] : 0 ≤ w 0+(avg (g i)-avg (g j)))]
    rw [coloring_split,coloring_split f,Fin.sum_univ_succ]
    dsimp [g] at a c
    linarith [a 0,a 1,a 2,c 0 1,c 1 2,c 0 2,_root_.sq_nonneg (w 0)]

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open Finset Program.ClockEntropy Real
open scoped Classical
variable {p : ℕ}

/-- Squared mean price of moving into a set of probability at least one eighth. -/
theorem weighted_repair (w : Fin p → ℝ) (wn : ∀ j, 0 ≤ w j)
    (B : Finset (Fin p → Fin 3)) (mass : Fintype.card (Fin p → Fin 3) ≤ 8*B.card) :
    ∃ pick : (Fin p → Fin 3) → Fin p → Fin 3, (∀ z, pick z ∈ B) ∧
      (av univ (fun z ↦ bill w z (pick z)))^2 ≤ 8 * ∑ j, w j ^ 2 := by
  have ne : B.Nonempty := card_pos.mp (by
    have : 0 < Fintype.card (Fin p → Fin 3) := Fintype.card_pos
    omega)
  choose g ok near using fun z ↦ B.exists_min_image (bill w z) ne
  let f := fun z ↦ bill w z (g z)
  refine ⟨g,ok,?_⟩
  have zero (z) (hz : z ∈ B) : f z = 0 := by
    refine le_antisymm ((near z z hz).trans (by simp [bill])) ?_
    apply sum_nonneg
    intro j _
    split
    · exact le_rfl
    · exact wn j
  have lip (x y) : f x ≤ f y + bill w x y := by
    refine (near x (g y) (ok _)).trans ?_
    unfold f bill
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    split_ifs <;> first | linarith [wn j] | grind
  let u := avg f
  have lower := sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (f:=fun z ↦ (f z - u)^2) (fun z _ _ ↦ _root_.sq_nonneg _)
  have lim : (1/8:ℝ)*u^2 ≤ avg (fun z ↦ (f z - u)^2) := by
    rw [avg_eq,le_div_iff₀ (by positivity)]
    apply le_trans _ lower
    rw [sum_congr rfl (fun z hz ↦ by rw [zero z hz,zero_sub,neg_sq] :
      ∀ z ∈ B, (f z-u)^2 = u^2),sum_const,nsmul_eq_mul]
    have m : (Fintype.card (Fin p → Fin 3):ℝ) ≤ 8*B.card := by exact_mod_cast mass
    linarith only [mul_le_mul_of_nonneg_right m (_root_.sq_nonneg u)]
  simp_rw [sub_sq] at lim
  unfold avg at lim
  rw [av_add,av_sub,av_const univ_nonempty,av_scale,av_mul] at lim
  change avg f ^ 2 ≤ _
  have val := weighted_variance w wn f lip
  unfold u avg at *
  linarith

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns
open scoped Classical
variable {N p T t : ℕ} {I : Type} [Fintype I] {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model N p}

/-- On the specified domain, equality of the codes is equality of the ordered classes. -/
def OrderedLabels (M : Model N p) (v : W N → ℕ → Word (Fin N)) : Prop :=
  ∀ i : Fin p, ∀ x ∈ M.X, ∀ y ∈ M.X, M.f i x = M.f i y ↔ v x i = v y i

namespace OrderedLabels

/-- Walk cell in a fiber of the chosen mask, with the actual visible tag. -/
def pickedCell (Ω : Finset (W N)) (v : W N → ℕ → Word (Fin N)) (A : Finset (W N))
    (pick : W N → Fin p → Fin 3) (i : Fin 3)
    (w : I ↪ Fin N) (l : Fin t ↪ I) (x : W N) :=
  ThreeReturns.Walk.cell w (A.filter fun y ↦ flags i (pick y) = flags i (pick x))
    (visible Ω v (shade (pick x)) p i) x l

variable (Z : OrderedLabels M v) (Ω : Finset (W N))
include Z

omit [Fintype I] in
/-- The posterior cell for the chosen mask is contained in an actual
walk cell. The selected coloring can be an arbitrary function of the input. -/
theorem selected_subset (B : List (Fin p)) (pick : W N → Fin p → Fin 3) (i : Fin 3)
    (w : I ↪ Fin N) (l : Fin t ↪ I) {x : W N} (hx : x ∈ M.X) :
    let b := fun y ↦ flags i (pick y)
    let z := fun y ↦ (b y,M.tag B y,M.tag (unchangedSlots B (b y)) y)
    cell M.X z (coordinates w l) x ⊆ pickedCell Ω v M.X pick i w l x := by
  intro b z y hy
  obtain ⟨ha,eq,ext⟩ := cell_iff.mp hy
  simp only [z,Prod.mk.injEq] at eq
  have sameWord (j : ℕ) (hj : j < p) (off : i ≠ shade (pick x) j) :
      v y j = v x j := by
    let k : Fin p := ⟨j,hj⟩
    refine (Z k _ ha _ hx).mp ?_
    by_cases hk : k ∈ B
    · have e := eq.2.2
      rw [eq.1] at e
      apply (M.tag_eq ha hx _).mp e k
      have away : i ≠ pick x k := by simpa [shade,hj,k] using off
      simp [unchangedSlots,hk,b,flags,away]
    · exact (M.tag_eq ha hx B).mp eq.2.1 k hk
  simp only [pickedCell,ThreeReturns.Walk.cell,mem_filter]
  refine ⟨⟨ha,eq.1⟩,?_,?_⟩
  · unfold visible
    ext h
    simp only [mem_filter]
    exact and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun hj ↦
      forall_congr' fun off ↦ by rw [sameWord j hj off]
  · intro k out
    apply ext k
    simpa [coordinates] using out

omit [Fintype I] in
/-- M.X fixed-mask upper bound on the charge for the actual visible words on a subclass
of timely witnesses. No product assumption is made on that subclass. -/
theorem selected_entropy (B : List (Fin p)) (pick : W N → Fin p → Fin 3)
    (i : Fin 3) (w : I ↪ Fin N) (l : Fin t ↪ I) :
    let D := coordinates w l
    let cost := fun x ↦ ∑ k ∈ D.toFinset,
      if M.Hit (unchangedSlots B (flags i (pick x))) x k then (3:ℝ) else 0
    av M.X (fun x ↦ bits (M.Y D B x)) - ((N:ℝ)-bits M.X) - 2*p - av M.X cost ≤
      av M.X (fun x ↦ bits (pickedCell Ω v M.X pick i w l x)) := by
  intro D cost
  let f := fun y ↦ flags i (pick y)
  have bound : (M.X.image f).card ≤ 2^p := by
    simpa [Fintype.card_fun] using card_le_univ (M.X.image f)
  have nd : D.Nodup := Finset.nodup_toList _
  refine (M.adaptive D nd B f (unchangedSlots B) ?_).trans (av_le ?_)
  · convert! bound using 3
  intro x hx
  let z := fun y ↦ (f y,M.tag B y,M.tag (unchangedSlots B (f y)) y)
  have pos : 0 < (cell M.X z D x).card := card_pos.mpr ⟨x,inside _ _ hx⟩
  exact logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast pos : (0:ℝ)<(cell M.X z D x).card)
    (Nat.cast_le.mpr (card_le_card (Z.selected_subset Ω B pick i w l hx)))

end OrderedLabels

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns
open scoped Classical
variable {N p T t : ℕ} {I : Type} [Fintype I] {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model N p}

namespace OrderedLabels

/-- Fixing a color mask fixes the visible tag on its complementary slots. -/
theorem flags_visible (Ω : Finset (W N)) (v : W N → ℕ → Word (Fin N))
    {c d : Fin p → Fin 3} {i : Fin 3}
    (eq : flags i c = flags i d) :
    visible Ω v (shade c) p i = visible Ω v (shade d) p i := by
  funext x
  unfold visible
  ext y
  simp only [mem_filter]
  apply and_congr_right
  intro _
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  have iff : i = shade c j ↔ i = shade d j := by
    simpa [shade,hj,flags] using congrFun eq ⟨j,hj⟩
  exact imp_congr (not_congr iff) Iff.rfl

variable (Z : OrderedLabels M v) (sub : M.X ⊆ Ω)
include Z sub

/-- M.X selector of bad masks on a nonempty subclass forces a strict
upper bound after averaging over injections. The bound holds for every
original disclosure, even before averaging over the original colors. -/
theorem bad_disclosure (B : List (Fin p)) (pick : W N → Fin p → Fin 3)
    (i : Fin 3) (w : Fin 3 → I ↪ Fin N)
    {a : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    {r : ℕ} (level : (r:ℝ) ≤ ((Fintype.card I:ℝ)*a/4)^(2*t))
    (bad : ∀ x ∈ M.X, scarce Ω v w p t r i x (shade (pick x))) :
    let cost := fun (D : List (Fin N)) x ↦ ∑ k ∈ D.toFinset,
      if M.Hit (unchangedSlots B (flags i (pick x))) x k then (3:ℝ) else 0
    (∑ l : Fin t ↪ I, let D := coordinates (w i) l
      (av M.X (fun x ↦ bits (M.Y D B x)) - ((N:ℝ)-bits M.X) - 2*p - av M.X (cost D)) * log 2) <
      Fintype.card (Fin t ↪ I)*(a*t) := by
  intro cost
  let f := fun y ↦ flags i (pick y)
  let Y := fun j ↦ M.X.filter fun y ↦ f y = j
  let H := fun (x : W N) (l : Fin t ↪ I) ↦
    log ((pickedCell Ω v M.X pick i (w i) l x).card:ℝ)
  have per (j) (hj : j ∈ M.X.image f) :
      (∑ x ∈ Y j, ∑ l, H x l) <
        (Y j).card * (Fintype.card (Fin t ↪ I):ℝ) * (a*t) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    have ny : (Y (f y)).Nonempty := ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
    have sy : Y (f y) ⊆ Ω := fun _ h ↦ sub (mem_filter.mp h).1
    have few (x) (hx : x ∈ Y (f y)) :
        scarce Ω v w p t r i x (shade (pick y)) := by
      have h := bad x (mem_filter.mp hx).1
      have eq := (mem_filter.mp hx).2
      refine lt_of_le_of_lt (card_le_card ?_) h
      intro d hd
      apply in_success
      · exact (success_spec hd).1
      · intro u hu hi
        have iff : i = shade (pick x) u ↔ i = shade (pick y) u := by
          simpa [f,flags,shade,hu] using congrFun eq ⟨u,hu⟩
        exact (success_spec hd).2 u hu (mt iff.mpr hi)
    refine lt_of_eq_of_lt ?_ (scarce_entropy _ _ _ _ _ hp hu ht small level _ ny sy few)
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun l _ ↦ ?_
    have eq : flags i (pick x) = flags i (pick y) := (mem_filter.mp hx).2
    unfold H pickedCell
    rw [flags_visible Ω v eq,eq]
  have total := sum_lt_sum_of_nonempty (M.ne.image f) per
  have counts := sum_fiberwise_of_maps_to (s:=M.X) (t:=M.X.image f) (g:=f)
    (fun x hx ↦ mem_image_of_mem f hx) (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at counts
  unfold Y at total
  rw [sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem f hx),← sum_mul,← sum_mul,
    counts,sum_comm] at total
  have pos : (0:ℝ) < M.X.card := by exact_mod_cast M.ne.card_pos
  rw [mul_assoc (M.X.card:ℝ),mul_comm (M.X.card:ℝ)] at total
  apply lt_of_le_of_lt _ ((div_lt_iff₀ pos).mpr total)
  rw [sum_div]
  refine sum_le_sum fun l _ ↦ ?_
  refine (mul_le_mul_of_nonneg_right (Z.selected_entropy Ω B pick i (w i) l)
    (log_pos (by norm_num : (1:ℝ)<2)).le).trans_eq ?_
  unfold av H bits
  rw [div_mul_eq_mul_div,Finset.sum_mul]
  refine congrArg (fun z : ℝ ↦ z/M.X.card) (sum_congr rfl fun x _ ↦ ?_)
  exact div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne'

end OrderedLabels

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns
open scoped Classical
variable {N p T t : ℕ} {I : Type} [Fintype I] {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model N p}

/-- Number of distinct bits used for this ordered class. -/
def supportPrice (M : Model N p) (x : W N) (j : Fin p) : ℝ :=
  (univ.filter fun k ↦ (M.c j (M.f j x) k).isSome).card

/-- The exposed literal count is bounded by three times the weighted recoloring cost. -/
theorem weighted_surcharge (M : Model N p) (i : Fin 3) (z z' : Fin p → Fin 3)
    (x : W N) (w : I ↪ Fin N) :
    (∑ u, surcharge M i z z' x (w u)) ≤ 3 * bill (supportPrice M x) z z' := by
  let L (j) := univ.filter fun k ↦ (M.c j (M.f j x) k).isSome
  let cost (j : Fin p) (k : Fin N) : ℝ := if z j = z' j then 0 else if k ∈ L j then 3 else 0
  have nn (j k) : 0 ≤ cost j k := by unfold cost; split_ifs <;> norm_num
  have bound (k) : surcharge M i z z' x k ≤ ∑ j, cost j k := by
    unfold surcharge
    split
    · rename_i hit
      unfold Model.Hit at hit
      push Not at hit
      obtain ⟨j,mark,h⟩ := hit
      have e : z j ≠ z' j := by
        intro same
        apply h
        simp [unchangedSlots,Model.concealed,flags,same,eq_comm]
        tauto
      have hl : k ∈ L j := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mark).2⟩
      refine le_trans ?_ (single_le_sum (f:=fun j ↦ cost j k) (fun _ _ ↦ nn _ _) (mem_univ j))
      simp [cost,e,hl]
    · exact sum_nonneg fun j _ ↦ nn j k
  refine (sum_le_sum (s:=univ) (fun u _ ↦ bound (w u))).trans ?_
  rw [sum_comm,bill,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases e : z j = z' j
  · simp [cost,e]
  have small := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image w))
    (f:=cost j) (fun k _ _ ↦ nn j k)
  rw [sum_image w.injective.injOn] at small
  refine small.trans ?_
  simp only [cost,ite_eq_right e,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul]
  rw [mul_comm]
  exact le_rfl

/-- Expected price of the changed groups on sampled sites. -/
theorem weighted_sample (M : Model N p) (i : Fin 3) (w : I ↪ Fin N)
    (z z' : Fin p → Fin 3) (x : W N) [Nonempty (Fin t ↪ I)] :
    av univ (fun l : Fin t ↪ I ↦ ∑ k ∈ (coordinates w l).toFinset,
      surcharge M i z z' x k) ≤
      (3 * (t:ℝ) / Fintype.card I) * bill (supportPrice M x) z z' := by
  let f := surcharge M i z z' x
  have eq (l : Fin t ↪ I) : (∑ k ∈ (coordinates w l).toFinset, f k) = ∑ j, f (w (l j)) := by
    rw [coordinates,toList_toFinset,sum_image (f:=f) (g:=fun j ↦ w (l j))
        (w.injective.comp l.injective).injOn]
  change av univ (fun l : Fin t ↪ I ↦ ∑ k ∈ (coordinates w l).toFinset, f k) ≤ _
  simp_rw [eq]
  rw [av_sum]
  have m (j : Fin t) := address_marginal j (fun u ↦ f (w u))
  simp_rw [m]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,av,card_univ]
  have a := weighted_surcharge M i z z' x w
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a
    (show 0 ≤ (Fintype.card I:ℝ) by positivity)) (show 0 ≤ (t:ℝ) by positivity)).trans ?_
  exact le_of_eq (by ring)

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns
open scoped Classical
variable {N p T t : ℕ} {I : Type} [Fintype I] {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model N p}

/-- The group second moment before normalizing by the squared pool size. -/
def squares (M : Model N p) (x : W N) := ∑ j, supportPrice M x j ^ 2

/-- The mean cost of repair is controlled by the mean sum of squared support sizes. -/
theorem repair_mean_sq (M : Model N p) (f : W N → ℝ)
    (bound : ∀ x ∈ M.X, f x ^ 2 ≤ 8 * squares M x) :
    av M.X f ^ 2 ≤ 8 * av M.X (squares M) := by
  have a := sum_mul_sq_le_sq_mul_sq M.X (fun _ ↦ (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at a
  have x : (0:ℝ) < M.X.card := by exact_mod_cast M.ne.card_pos
  refine le_trans ?_ (show av M.X (fun x ↦ f x ^ 2) ≤ _ by rw [← av_mul]; exact av_le bound)
  simp only [av,div_pow]
  rw [div_le_div_iff₀ (by positivity) x]
  exact (mul_le_mul_of_nonneg_right a x.le).trans_eq (by ring)

/-- Average the charge over the original independent colors and the random sites. -/
theorem group_charge (M : Model N p) (i : Fin 3) (w : I ↪ Fin N)
    [Nonempty (Fin t ↪ I)] {q : ℝ} (qp : 0 ≤ q) (np : 0 < Fintype.card I)
    (cheap : av M.X (squares M) ≤ 8 * ((Fintype.card I:ℝ)*q)^2)
    (pick : W N → (Fin p → Fin 3) → Fin p → Fin 3)
    (h : ∀ x ∈ M.X, (av univ (fun z ↦ bill (supportPrice M x) z (pick x z)))^2 ≤
      8 * squares M x) :
    av univ (fun z ↦ av univ fun l : Fin t ↪ I ↦ av M.X fun x ↦
      ∑ k ∈ (coordinates w l).toFinset, surcharge M i z (pick x z) x k) ≤
      24*t*q := by
  let f (x) := av univ (fun z ↦ bill (supportPrice M x) z (pick x z))
  have fs := (repair_mean_sq M f h).trans (mul_le_mul_of_nonneg_left cheap (by norm_num))
  have dist : av M.X f ≤ 8 * Fintype.card I * q := by
    apply le_of_sq_le_sq _ (by positivity)
    exact fs.trans_eq (by ring)
  simp_rw [av_commute (B:=M.X) (A:=univ (α:=Fin t ↪ I))]
  rw [av_commute _ M.X]
  refine le_trans (b:=(3 * (t:ℝ) / Fintype.card I) * av M.X f) ?_ ?_
  · rw [← av_mul]
    refine av_le fun x _ ↦ ?_
    unfold f
    rw [← av_mul]
    exact av_le (fun z _ ↦ weighted_sample M i w z (pick x z) x)
  · refine (mul_le_mul_of_nonneg_left dist (by positivity)).trans_eq ?_
    have : (Fintype.card I:ℝ) ≠ 0 := by positivity
    field_simp
    ring

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns
open scoped Classical
variable {N p T t : ℕ} {I : Type} [Fintype I] {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model N p}

namespace OrderedLabels
variable (Z : OrderedLabels M v) (sub : M.X ⊆ Ω)
include Z sub

/-- Translate the strict cell estimate to an upper bound in bits at a fixed coloring. -/
theorem scarce_at_color (i : Fin 3) (w : Fin 3 → I ↪ Fin N) [Nonempty (Fin t ↪ I)]
    (z : Fin p → Fin 3) (pick : W N → Fin p → Fin 3)
    {a : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    {r : ℕ} (level : (r:ℝ) ≤ ((Fintype.card I:ℝ)*a/4)^(2*t))
    (bad : ∀ x ∈ M.X, scarce Ω v w p t r i x (shade (pick x))) :
    av univ (fun l : Fin t ↪ I ↦ M.raw (coordinates (w i) l) (Model.concealed i z)) ≤
      (N - bits M.X + 2*p + a*t/log 2) +
        av univ fun l : Fin t ↪ I ↦ av M.X fun x ↦
          ∑ k ∈ (coordinates (w i) l).toFinset, surcharge M i z (pick x) x k := by
  let g (l : Fin t ↪ I) := M.raw (coordinates (w i) l) (Model.concealed i z)
  let cost (l : Fin t ↪ I) := av M.X fun x ↦
    ∑ k ∈ (coordinates (w i) l).toFinset, surcharge M i z (pick x) x k
  have avg : av univ (fun l ↦ (g l - (N - bits M.X) - 2*p - cost l) * log 2) < a*t := by
    rw [av,card_univ,div_lt_iff₀ (by positivity),mul_comm (a*_)]
    exact Z.bad_disclosure sub (Model.concealed i z) pick i w hp hu ht small level bad
  rw [av_scale,av_sub,av_sub,av_sub,av_const univ_nonempty,av_const univ_nonempty] at avg
  have b := (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr avg
  change av univ g ≤ _ + av univ cost
  linarith

/-- Sparse returns on a set of relative measure one eighth force a bound
for the original, independent disclosure process. -/
theorem scarce_cap (i : Fin 3) (w : Fin 3 → I ↪ Fin N) (pool : M.U = univ.map (w i))
    {a θ : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t) (tn : t ≤ Fintype.card I)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (size : Fintype.card I * θ = (t:ℝ)/2)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    {r : ℕ} (level : (r:ℝ) ≤ ((Fintype.card I:ℝ)*a/4)^(2*t))
    {q : ℝ} (qp : 0 ≤ q)
    (cheap : av M.X (squares M) ≤ 8 * ((Fintype.card I:ℝ)*q)^2)
    (bad : ∀ x ∈ M.X, Fintype.card (Fin p → Fin 3) ≤
        8 * (univ.filter fun c : Fin p → Fin 3 ↦ scarce Ω v w p t r i x (shade c)).card) :
    M.H (log 3) θ ≤
      (N - bits M.X + 2*p + a*t/log 2) + 24*t*q + 2 := by
  have : Nonempty (Fin t ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by simpa using tn)
  have ex (x : W N) : ∃ pick : (Fin p → Fin 3) → Fin p → Fin 3, x ∈ M.X →
      (∀ z, scarce Ω v w p t r i x (shade (pick z))) ∧
        (av univ (fun z ↦ bill (supportPrice M x) z (pick z)))^2 ≤ 8 * squares M x := by
    by_cases hx : x ∈ M.X
    · obtain ⟨pick,cert,dist⟩ := weighted_repair (supportPrice M x)
        (fun j ↦ by unfold supportPrice; positivity) _ (bad x hx)
      exact ⟨pick,fun _ ↦ ⟨fun z ↦ (mem_filter.mp (cert z)).2,dist⟩⟩
    exact ⟨id,fun ha ↦ (hx ha).elim⟩
  choose pick hb using ex
  have bound := av_le (X:=univ) fun z _ ↦ Z.scarce_at_color sub i w z
    (fun x ↦ pick x z) hp hu ht small level (fun x hx ↦ (hb x hx).1 z)
  rw [av_add,av_const univ_nonempty] at bound
  have m := group_charge M (t:=t) i (w i) qp (ht.trans_le tn) cheap pick (fun x hx ↦ (hb x hx).2)
  exact (M.clock_sample i (w i) pool ht tn lo hi size).trans
    (add_le_add (bound.trans (add_le_add le_rfl m)) le_rfl)


end OrderedLabels

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Finset Real History Witness.Graph
open scoped Classical
variable {N p : ℕ} (M : Model N p) {A : Finset (W N)} (V : Finset (Fin N))
    (ne : A.Nonempty) (sub : A ⊆ M.X)

/-- Use the same ordering and literal sets on a subclass of inputs. -/
def subclass : Model N p where
  X := A
  U := V
  f := M.f
  c := M.c
  ne := ne
  right i x hx := M.right i x (sub hx)
  later i x hx y hy := M.later i x (sub hx) y (sub hy)

/-- Entropy on a subclass agrees with the corresponding conditional retention experiment. -/
theorem retained_subclass (s t : ℝ) :
    (M.subclass V ne sub).H s t = M.retainedEntropy A V s t := by
  let R := M.subclass V ne sub
  change E t V.toList (fun D ↦ R.clockH D s) = _
  change E t V.toList (fun D ↦ E (exp (-s)) (allL p)
    (fun B ↦ av A (fun x ↦ bits (cell A (R.tag B) D x)))) = _
  simp_rw [eav]
  unfold retainedEntropy atMask
  apply av_eq (X:=A)
  intro x hx
  refine eqE _ _ fun D _ ↦ eqE _ _ fun B _ ↦ ?_
  apply congrArg bits
  ext y
  rw [cell_iff,cell_iff]
  refine and_congr_right fun hy ↦ ?_
  rw [R.tag_eq (show y ∈ R.X from hy) (show x ∈ R.X from hx),M.tag_eq (sub hy) (sub hx)]
  exact Iff.rfl

/-- A subclass of relative size at least one eighth inherits a second moment bound. -/
theorem subclass_squares {a : ℝ} (big : M.X.card ≤ 8 * A.card)
    (cheap : (∑ x ∈ M.X, squares M x) ≤ M.X.card * a^2) :
    av (M.subclass V ne sub).X (squares (M.subclass V ne sub)) ≤ 8 * a^2 := by
  have nn (x) : 0 ≤ squares M x := sum_nonneg fun _ _ ↦ _root_.sq_nonneg _
  change (∑ x ∈ A, squares M x) / A.card ≤ _
  have ap : (0:ℝ) < A.card := by exact_mod_cast ne.card_pos
  rw [div_le_iff₀ ap]
  have bd : (M.X.card:ℝ) ≤ 8*A.card := by exact_mod_cast big
  refine (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ ↦ nn x)).trans (cheap.trans ?_)
  exact (mul_le_mul_of_nonneg_right bd (_root_.sq_nonneg _)).trans_eq (by ring)

end Branching.Program.ClockEntropy.Model
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns
open scoped Classical
variable {N p T t : ℕ} {I : Type} [Fintype I] {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model N p}

/-- The entire coloring and return argument for arbitrary ordered groups.
Only the second moment on the original domain is charged. -/
theorem OrderedLabels.returns {Q : Type} {G : Graph (Fin N) Q}
    (Z : OrderedLabels M v) (target : W N → Prop)
    (pos : ∀ y ∈ M.X, target y) (w : Fin 3 → I ↪ Fin N)
    {a θ q : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t) (tn : t ≤ Fintype.card I)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (size : Fintype.card I * θ = (t:ℝ)/2)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    {r : ℕ} (level : (r:ℝ) ≤ ((Fintype.card I:ℝ)*a/4)^(2*t))
    (ok : ∀ c, G.compatible M.X T p v c (change (t:=t) w))
    (qp : 0 ≤ q)
    (cheap : (∑ x ∈ M.X, squares M x) ≤ M.X.card * ((Fintype.card I:ℝ)*q)^2)
    (lower : ∀ (i : Fin 3) (A : Finset (W N)), A.Nonempty → A ⊆ M.X →
      M.X.card ≤ 8*A.card →
      (N - bits A + 2*p + a*t/log 2) + 24*t*q + 2 <
        M.retainedEntropy A (univ.map (w i)) (log 3) θ) :
    G.signedMass M.X T p t r v w target := by
  let h := fun (i : Fin 3) x (c : Fin p → Fin 3) ↦
    r ≤ (success M.X v (shade c) p (change (t:=t) w) x i).card
  rcases joint_count M.X h with ⟨c,hc⟩|⟨i,large⟩
  · let B := M.X.filter fun x ↦ ∀ i, h i x c
    have bp : (M.X.card:ℝ)/4 ≤ B.card := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
      norm_cast
      convert! hc using 4
    have ret (x) (hx : x ∈ B) (j : Fin 3) := (mem_filter.mp hx).2 j
    have b := signed_of_compatible M.X B v (shade c) (change (t:=t) w) target
      (ok _) (fun y hy ↦ pos y (mem_filter.mp hy).1) (r:=r) ret
    exact ⟨shade c,(sub_le_sub (mul_le_mul_of_nonneg_right bp (by positivity)) (le_refl _)).trans b⟩
  let A := M.X.filter fun x ↦ Fintype.card (Fin p → Fin 3) ≤
    8 * (univ.filter fun c : Fin p → Fin 3 ↦ scarce M.X v w p t r i x (shade c)).card
  have big : M.X.card ≤ 8*A.card := by
    simp only [h,not_le] at large
    unfold A scarce
    convert! large using 4
    congr!
  have ne : A.Nonempty := card_pos.mp (by have := M.ne.card_pos; omega)
  have sub : A ⊆ M.X := filter_subset _ _
  let V := univ.map (w i)
  have e : OrderedLabels (M.subclass V ne sub) v :=
    fun j x hx y hy ↦ Z j x (sub hx) y (sub hy)
  have u := e.scarce_cap sub i w rfl hp hu ht tn lo hi size small level qp
    (M.subclass_squares V ne sub big cheap) (fun _ hx ↦ (mem_filter.mp hx).2)
  rw [M.retained_subclass] at u
  exact ((lower i A ne sub big).not_ge u).elim

end Branching.Program.Witness.Graph
end

/-! ## A finite bound for certifying low load -/

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open Protection LightSites
set_option exponentiation.threshold 400
variable {l y u φ q : ℝ} {k h : ℕ}

/-- Number of center-site pairs whose low load has no short certificate. -/
def missed (M : Model N k) (V : Finset (Fin N)) (h : ℕ) (l : ℝ) :=
  ∑ x ∈ M.X, (V.filter fun i ↦ ¬ certified M.X (M.lightAt l) h x i).card

/-- Increasing the allowed load cannot increase the number of uncertified pairs. -/
theorem missed_mono (M : Model N k) (V : Finset (Fin N)) (h : ℕ)
    {l l' : ℝ} (le : l ≤ l') : missed M V h l' ≤ missed M V h l := by
  refine sum_le_sum (fun x _ ↦ card_le_card ?_)
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨a,fun he ↦ b ?_⟩
  obtain ⟨C,sz,good⟩ := he
  exact ⟨C,sz,fun z hz h ↦ le_trans (good z hz h) le⟩

/-- The true deficit is bounded by the length minus the binary log cardinality. -/
theorem gap_bound (A : Finset (W N)) (ne : A.Nonempty) :
    gap A ≤ N - bits A := by
  have ap : (0:ℝ) < A.card := by exact_mod_cast ne.card_pos
  unfold gap
  rw [log_div (by positivity) ap.ne']
  refine le_trans (b:=deficit N A.card * log 2) ?_ ?_
  · convert! (deficit_nat A).symm.le using 1
    congr!
  exact mul_le_of_le_one_right (deficit_nonneg A ne)
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

/-- The auxiliary scale meets the hypotheses of the light-tail entropy estimate. -/
theorem light_scales (hy : 2^116 ≤ y) (ue : exp (2^102*y) ≤ u) :
    Window (1/2^24) y ∧
    exp (32*y/(1/2^24)^4) ≤ u ∧
    1/u ≤ exp (-(4*y*(1+8192*(1/2^24)))) ∧
    exp 352 ≤ u ∧ 1024 ≤ u := by
  have win : Window (1/2^24) y := ⟨by norm_num,le_rfl,by linarith,by linarith⟩
  have high := (exp_le_exp.mpr (show (1024:ℝ) ≤ 2^102*y by linarith)).trans ue
  have up := (exp_pos _).trans_le high
  refine ⟨win,(exp_le_exp.mpr (by norm_num; linarith)).trans ue,?_,
    (exp_le_exp.mpr (by norm_num)).trans high,by linarith [add_one_le_exp 1024]⟩
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) ((exp_le_exp.mpr (by linarith)).trans ue)

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open Protection LightSites
set_option exponentiation.threshold 400
variable {l y u φ q : ℝ} {k h : ℕ}

/-- The price of each discarded site is multiplied by the second retention rate. -/
theorem retained_price (hy : 2^116 ≤ y) (ue : exp (2^102*y) ≤ u)
    (lo : 0 < φ) (hi : φ ≤ 1) :
    (4 + Model.price (log φ - 32*y/(1/2^24)^4))*φ ≤ 20*u := by
  obtain ⟨_,cap,_,_,high⟩ := light_scales hy ue
  rw [add_mul]
  have pay : Model.price (log φ - 32*y/(1/2^24)^4)*φ =
      8 * exp (32*y/(1/2^24)^4) / log 2 := by
    unfold Model.price
    rw [exp_sub,exp_log lo]
    have := half_log_two
    have lp : 0 < log 2 := by linarith
    field_simp
  rw [pay]
  have le : 8 * exp (32*y/(1/2^24)^4) / log 2 ≤ 16*u := by
    rw [div_le_iff₀ (by linarith [half_log_two] : 0 < log 2)]
    nlinarith only [half_log_two,high,cap]
  linarith only [le,hi,high]

/-- The entropy gain exceeds the sum of disclosure and rounding costs. -/
theorem overtake {g d b e : ℝ} (up : 1024 ≤ u) (pos : 0 < t)
    (g0 : 0 ≤ g) (gd : g ≤ d) (db : d+2*k+2 ≤ (t:ℝ)/u^2)
    (cash : b*φ = (t:ℝ)/2) (gain : 1/u ≤ e) (a : ℝ)
    (pay : a*φ ≤ 20*u) :
    d + 2*k + 1/u^2*t/log 2 + 24*t*(1/u^2) + 2 <
      (55/256*b - a*g) * (φ*e) := by
  have u0 : 0 < u := by linarith
  have logcap : 1/u^2*t/log 2 ≤ 2*((t:ℝ)/u^2) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) half_log_two).trans_eq ?_
    ring
  have cost : 20*u*g ≤ (t:ℝ)/32 := by
    have e1 : g ≤ (t:ℝ)/u^2 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    refine (mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 20*u)).trans ?_
    field_simp
    nlinarith only [up,Nat.cast_nonneg (α:=ℝ) t]
  have income : (t:ℝ)/16 ≤ (55/256*b - a*g)*φ := by
    linarith only [cash,cost,mul_le_mul_of_nonneg_right pay g0,Nat.cast_nonneg (α:=ℝ) t]
  rw [← mul_assoc]
  refine lt_of_lt_of_le ?_ (mul_le_mul income gain (by positivity)
      (le_trans (by positivity) income))
  have squeeze : 27*((t:ℝ)/u^2) < t/16*(1/u) := by
    field_simp
    nlinarith only [up,show (0:ℝ) < t by positivity]
  rw [show 24*t*(1/u^2) = 24*((t:ℝ)/u^2) by ring]
  linarith only [db,logcap,squeeze]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open Protection LightSites
set_option exponentiation.threshold 400
variable {l y u φ q : ℝ} {k h : ℕ}

/-- The rounded threshold is compatible with the available length and pool size. -/
theorem return_threshold (wide : 352 ≤ u) (word : 0 < t)
    (room : 16*(t:ℝ)*u^100 ≤ n) :
    4*(t:ℝ) ≤ (n:ℝ)*(1/u^2) ∧
    ((⌈(n:ℝ)/u^3⌉₊:ℝ))^(2*t) ≤ ((n:ℝ)*(1/u^2)/4)^(2*t) := by
  have up : 1 ≤ u := by linarith [wide]
  have ph : 0 < u := by linarith
  have steps : (t:ℝ)*u^100 ≤ n := by
    linarith only [room,show (0:ℝ) ≤ t*u^100 by positivity]
  have high := pow_le_pow_right₀ up (by decide : 3 ≤ 100)
  have small : (t:ℝ)*u^3 ≤ n := (mul_le_mul_of_nonneg_left high (by positivity)).trans steps
  have high' := room
  have cap : 4 * (t:ℝ)*u^2 ≤ n := le_trans
    (mul_le_mul (by linarith : 4 * (t:ℝ) ≤ 16*t)
      (pow_le_pow_right₀ up (by decide : 2 ≤ 100)) (by positivity) (by positivity)) high'
  refine ⟨by rw [← div_eq_mul_one_div];exact (le_div_iff₀ (by positivity)).mpr cap,?_⟩
  have lb : 1 ≤ (n:ℝ)/u^3 := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ t by exact_mod_cast word) (by positivity)) small
  apply pow_le_pow_left₀ (by positivity)
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  refine le_trans (show (n:ℝ)/u^3+1 ≤ 2*((n:ℝ)/u^3) by linarith) ?_
  field_simp
  nlinarith only [wide,Nat.cast_nonneg (α:=ℝ) n]

/-- A length chosen from the actual deficit leaves room for the first thinning. -/
theorem guarded_length (hi : 1024 ≤ u) {d : ℝ} (dp : 0 ≤ d)
    (hp : 0 < h) (cash : u^256*h*(1+d+k) ≤ D) :
    ∃ t : ℕ, 0 < t ∧ d+2*k+6 ≤ (t:ℝ)/u^2 ∧
      (t:ℝ)*u^128 ≤ D ∧ 512*t*h ≤ (D:ℝ) := by
  let t := ⌈(d+2*k+6)*u^2⌉₊
  have u1 : 1 ≤ u := by linarith
  have u0 : 0 < u := by linarith
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have lo : (d+2*k+6)*u^2 ≤ t := Nat.le_ceil _
  have bd : (t:ℝ) ≤ 7 * u^2 * (1+d+k) := by
    have r : (t:ℝ) < (d+2*k+6)*u^2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [r,one_le_pow₀ u1 (n:=2),mul_nonneg dp (_root_.sq_nonneg u),
      show (0:ℝ) ≤ k*u^2 by positivity]
  have cost : (t:ℝ)*u^128*h ≤ D := by
    apply le_trans _ cash
    calc
      _ ≤ (7 * u^2 * (1+d+k))*u^128*h := by gcongr
      _ = (7*u^130)*h*(1+d+k) := by ring
      _ ≤ (u*u^130)*h*(1+d+k) := by gcongr; linarith
      _ ≤ _ := by rw [← pow_succ']; gcongr; norm_num
  refine ⟨t,by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (d+2*k+6)*u^2) lo),?_,?_,?_⟩
  · exact (le_div_iff₀ (by positivity)).mpr lo
  · exact (le_mul_of_one_le_right (by positivity) h1).trans cost
  · rw [mul_comm (512:ℝ)]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show 512 ≤ u^128 from le_trans (by linarith)
        (le_self_pow₀ u1 (by decide))) (by positivity)) (by positivity)) cost

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open Protection LightSites
set_option exponentiation.threshold 400
variable {l y u φ q : ℝ} {k h : ℕ}

/-- A lower bound under the original mask, with no observation of the first sample. -/
theorem certified_income (M : Model N k) (V : Finset (Fin N)) (ne : A.Nonempty)
    (sub : A ⊆ M.X) (big : M.X.card ≤ 8*A.card)
    (hp : 0 < h) (few : 32*missed M V h l ≤ M.X.card*V.card)
    (hy : 2^116 ≤ y) (ly : l*log 3 ≤ y) (ue : exp (2^102*y) ≤ u)
    (ht : 0 < t) (db : N-bits A + 2*k + 2 ≤ (t:ℝ)/u^2)
    (pos : 0 < φ) (hi : φ ≤ 1) (cash : (V.card:ℝ)/(64*h)*φ = (t:ℝ)/2) :
    N - bits A + 2*k + 1/u^2*t/log 2 + 24*t*(1/u^2) + 2 <
      M.retainedEntropy A V (log 3) (φ*(1/(64*h))) := by
  let C := Fin (64*h)
  let c : C := ⟨0, by omega⟩
  let d : ℝ := 1/2^24
  let a := log φ - 32*y/d^4
  let e := exp (-(4*y*(1+8192*d)))
  obtain ⟨win,_,gain,_,high⟩ := light_scales hy ue
  have lp : 0 < log 3 := log_pos (by norm_num)
  have room : a+32*y/d^4 ≤ 0 := by
    rw [show a+32*y/d^4 = log φ by exact sub_add_cancel _ _]
    exact log_nonpos pos.le hi
  have low : 32 * missed M V h (y/log 3) ≤ M.X.card * V.card :=
    (Nat.mul_le_mul_left 32 (missed_mono M V h ((le_div_iff₀ lp).mpr ly))).trans few
  have mass := M.certified_entropy win lp room V c h (by simp [C]) low ne sub big
  have transfer := M.original_mask c ne lp.le (exp_pos _) (exp_le_one_iff.mpr room)
    (M.lightAt (y/log 3)) (Model.price a) e (exp_pos _).le mass.1 mass.2
  rw [show a+32*y/d^4 = log φ by exact sub_add_cancel _ _,exp_log pos] at transfer
  simp only [C,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at transfer
  have nn : 0 ≤ gap A := by
    unfold gap
    apply log_nonneg
    rw [le_div_iff₀ (by exact_mod_cast ne.card_pos : (0:ℝ) < A.card),one_mul]
    apply Nat.cast_le.mpr
    convert! card_le_univ A using 1
    congr!
  refine lt_of_lt_of_le ?_ transfer
  rw [mul_div_assoc (55/256:ℝ)]
  exact overtake high ht nn (gap_bound A ne) db cash gain _ (retained_price hy ue pos hi)

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open Protection LightSites
set_option exponentiation.threshold 400
variable {l y u φ q : ℝ} {k h : ℕ}

/-- Enough pairs with short certificates force a signed contribution at the old deadline. -/
theorem guarded_splice (M : Model N k) (v : W N → ℕ → Word (Fin N))
    (Z : OrderedLabels M v) (w : Fin 3 → Fin n ↪ Fin N) (target : W N → Prop)
    (pos : ∀ x ∈ M.X, target x)
    (ok : ∀ c, G.compatible M.X T k v c (change (t:=t) w))
    (hy : 2^116 ≤ y) (ly : l*log 3 ≤ y) (ue : exp (2^102*y) ≤ u)
    (ht : 0 < t) (hp : 0 < h) (small : 32*(t:ℝ)*h ≤ n)
    (gap : 16*(t:ℝ)*u^100 ≤ n)
    (db : deficit N M.X.card + 2*k + 6 ≤ (t:ℝ)/u^2)
    (cheap : (∑ x ∈ M.X, squares M x) ≤ M.X.card * ((n:ℝ)*(1/u^2))^2)
    (few : ∀ i, 32*missed M (univ.map (w i)) h l ≤ M.X.card*n) :
    G.signedMass M.X T k t (⌈(n:ℝ)/u^3⌉₊^(2*t)) v w target := by
  have hi := (light_scales hy ue).2.2.2.2
  have base : 352 ≤ u := by linarith
  have up : 1 ≤ u := by linarith
  have up' : 0 < u := by linarith
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have tn : (t:ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α:=ℝ) t]
  have np : 0 < n := ht.trans_le (by exact_mod_cast tn)
  let φ := (t:ℝ)/2/n*(64*h)
  have pp : 0 < φ := by unfold φ; positivity
  have ph : φ ≤ 1 := by
    unfold φ
    field_simp
    linarith
  have eq : φ*(1/(64*h)) = (t:ℝ)/2/n := by
    unfold φ
    field_simp
  have sel := return_threshold base ht gap
  apply Z.returns target pos w (a:=1/u^2) (θ:=(t:ℝ)/2/n) (q:=1/u^2) (by positivity)
    ((div_le_one (by positivity)).mpr (one_le_pow₀ up)) ht
    (by simpa using (show t ≤ n by exact_mod_cast tn)) (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith)) _ _ _ ok (by positivity) _ _
  · rw [Fintype.card_fin,mul_div_cancel₀ _ (by positivity)]
  · simpa only [Fintype.card_fin] using sel.1
  · simpa only [Fintype.card_fin,Nat.cast_pow] using sel.2
  · simpa only [Fintype.card_fin] using cheap
  intro i A ne sub big
  have loss := eighth_loss ne M.ne big
  change N - bits M.X + 2*k + 6 ≤ (t:ℝ)/u^2 at db
  rw [← eq]
  refine certified_income M _ ne sub big hp ?_ hy ly ue ht (by linarith only [db,loss]) pp ph ?_
  · simpa only [card_map,card_univ,Fintype.card_fin] using few i
  rw [card_map,card_univ,Fintype.card_fin]
  unfold φ
  field_simp

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open Protection LightSites
set_option exponentiation.threshold 400
variable {l y u φ q : ℝ} {k h : ℕ}

/-- Second moment of the lengths of the certificates, divided by the squared pool size. -/
def groupMoment (M : Model N k) :=
  (∑ x ∈ M.X, squares M x) / (M.X.card * ((N/5:ℕ):ℝ)^2)

/-- The bound is uniform over all ordered labels with the mixing property. -/
theorem guard_budget (M : Model N k) (v : W N → ℕ → Word (Fin N))
    (Z : OrderedLabels M v) (hn : 5 ≤ N) (hd : D ≤ N)
    (pos : ∀ x ∈ M.X, quartic N x = b)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (ok : ∀ t c, G.compatible M.X T k v c (change (t:=t) (threePools N)))
    (lp : 0 ≤ l) (hp : 0 < h)
    (few : ∀ i, 32*missed M (univ.map (threePools N i)) h l ≤ M.X.card*(N/5))
    (cheap : groupMoment M ≤ exp (-(2^228*(1+l)))) :
    (D:ℝ) < exp (2^228*(1+l))*h*(1+deficit N M.X.card+k) := by
  let y : ℝ := 2^116 * (1+l)
  let u : ℝ := exp (2^220*(1+l))
  have hy : 2^116 ≤ y := by unfold y; linarith
  have ly : l*log 3 ≤ y := by
    unfold y
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)) lp]
  have ue : exp (2^102*y) ≤ u := by
    unfold u y
    rw [exp_le_exp]
    linarith
  have ub := (light_scales hy ue).2.2.2
  have up : 0 < u := by unfold u; positivity
  have base : 352 ≤ u := by linarith [ub.2]
  have high : u^256 = exp (2^228*(1+l)) := by
    unfold u
    rw [← exp_nat_mul]
    norm_num
    ring
  rw [← high]
  by_contra! cash
  obtain ⟨t,ht,loss,cost,small⟩ := guarded_length ub.2 (deficit_nonneg M.X M.ne) hp cash
  have cc : (t:ℝ)*u^128 ≤ 2*D := by linarith only [cost,Nat.cast_nonneg (α:=ℝ) D]
  obtain ⟨gap,far⟩ := sample_space base hd hn cc
  have dn : (D:ℝ) ≤ 9*((N/5:ℕ):ℝ) := by exact_mod_cast (show D ≤ 9*(N/5) by omega)
  have ready : 32*(t:ℝ)*h ≤ ((N/5:ℕ):ℝ) := by linarith
  have tn : t ≤ N/5 := by
    have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
    have le : (t:ℝ) ≤ ((N/5:ℕ):ℝ) := by nlinarith only [ready,h1,Nat.cast_nonneg (α:=ℝ) t]
    exact_mod_cast le
  have a : deficit N M.X.card ≤ t := by
    apply le_trans _ (div_le_self (Nat.cast_nonneg t) (one_le_pow₀ (by linarith : 1 ≤ u) (n:=2)))
    linarith only [loss,Nat.cast_nonneg (α:=ℝ) k]
  have bad := signed_obstruction G b M.X M.ne v hn ht tn ub.1 (by linarith)
    gap a err far (p:=k) (r:=⌈((N/5:ℕ):ℝ)/u^3⌉₊^(2*t))
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _)
  apply bad
  refine guarded_splice M v Z _ _ pos (ok t) hy ly ue ht hp ready gap loss ?_ few
  have ap : (0:ℝ) < M.X.card := by exact_mod_cast M.ne.card_pos
  have np : 0 < N/5 := ht.trans_le tn
  rw [groupMoment,exp_neg,← high,← one_div,div_le_iff₀ (by positivity)] at cheap
  refine cheap.trans ?_
  have uu : 1/u^256 ≤ 1/u^4 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by linarith : 1 ≤ u) (by decide)
  refine (mul_le_mul_of_nonneg_right uu (by positivity)).trans_eq ?_
  ring

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open Protection LightSites
set_option exponentiation.threshold 400
variable {l y u φ q : ℝ} {k h : ℕ}

/-- Choose an endpoint class first. Groups and ordered certificates, including
those with repeated labels at different slots, are quantified afterwards. -/
theorem endpoint_guards [Fintype Q] (ne : L.Nonempty) (hp : 0 < p)
    (hn : 5 ≤ N) (hd : D ≤ N) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∀ (k : ℕ) (g : ℕ → ℕ) (M : Model N k) (v : W N → ℕ → Word (Fin N)),
    M.X = P.domain → OrderedLabels M v → (∀ j < p, g j < k) →
    (∀ t c, (fun x ↦ v x ∘ g) = P.word ∨ G.mixed P.domain (fun x ↦ v x ∘ g) (c ∘ g)
      (change (t:=t) (threePools N)) G.source P.lengths P.endpoints) →
    ∀ (h : ℕ) (l : ℝ), 0 < h → 0 ≤ l →
    (∀ i, 32*missed M (univ.map (threePools N i)) h l ≤ P.domain.card*(N/5)) →
    groupMoment M ≤ exp (-(2^228*(1+l))) →
    (D:ℝ) < exp (2^228*(1+l))*h*(1+deficit N P.domain.card+k) := by
  obtain ⟨P,sz⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) hp
  refine ⟨P,sz,?_⟩
  intro k g M v dom Z inside rel h l hp lp few cheap
  rw [← dom] at few ⊢
  refine guard_budget M v Z hn hd ?_ err ?_ lp hp few cheap
  · rw [dom]
    exact fun x hx ↦ (ok x (P.sub hx)).1
  · rw [dom]
    exact fun t c ↦ group_compatible inside (partition_compatible P (rel t c))

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open Protection LightSites
set_option exponentiation.threshold 400
variable {l y u φ q : ℝ} {k h : ℕ}

/-- The original ordering is used without any change to the witness selection. -/
abbrev originalLines (P : Partition G L T p) : Model N p :=
  P.model univ P.nonempty (Subset.refl _)

/-- The capacity times the total deadline bounds the sum of squared word sizes. -/
theorem original_prices (P : Partition G L T p) {x : W N} (hx : x ∈ P.domain) :
    squares (originalLines P) x ≤ (((T+p-1)/p:ℕ):ℝ)*T := by
  let M := originalLines P
  let m : ℝ := ((T+p-1)/p:ℕ)
  have cost := P.charges univ P.nonempty (Subset.refl _) hx
  have total : ∑ j, supportPrice M x j ≤ (T:ℝ) := by
    unfold supportPrice
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr cost.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total (show 0 ≤ m by unfold m; positivity))
  unfold squares
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cost.2 j))
    (by unfold supportPrice; positivity)

/-- The choice of the number of slots gives the required second moment at the load scale. -/
theorem original_scale (time : (T:ℝ) ≤ l * n) (lp : 0 ≤ l) (hp : 0 < p) (fit : p ≤ n)
    (big : exp (2*(2^228*(1+l))) ≤ (p:ℝ)) :
    (((T+p-1)/p:ℕ):ℝ)*T ≤ exp (-(2^228*(1+l)))*(n:ℝ)^2 := by
  let z := exp (2^228*(1+l))
  have zp : 0 < z := exp_pos _
  have sz : z*z ≤ p := by simpa [z,two_mul,exp_add] using big
  have cheap : (1+l)*(1+l) ≤ z := by
    refine (mul_self_le_mul_self (by positivity : 0 ≤ 1+l)
      (show 1+l ≤ exp l by linarith [add_one_le_exp l])).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have cap : (((T+p-1)/p:ℕ):ℝ)*p ≤ (1+l)*n := by
    have bound : (((T+p-1)/p:ℕ):ℝ)*p ≤ (T:ℝ)+p := by
      exact_mod_cast (Nat.div_mul_le_self (T+p-1) p).trans (Nat.sub_le _ _)
    linarith [show (p:ℝ) ≤ n by exact_mod_cast fit]
  have max : (T:ℝ) ≤ (1+l)*n := by linarith
  rw [exp_neg,le_inv_mul_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < p by positivity)
  calc
    _ = z * ((((T+p-1)/p:ℕ):ℝ)*p * T) := by unfold z; ring
    _ ≤ z * ((1+l)*n*((1+l)*n)) := by gcongr
    _ = (n:ℝ)^2 * (z*((1+l)*(1+l))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left cheap zp.le).trans sz)
      (by positivity)

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open Protection LightSites
set_option exponentiation.threshold 400
variable {l y u φ q : ℝ} {k h : ℕ}

/-- Count light sites for which no certificate of the indicated size exists. -/
def unrecognized (M : Model N k) (V : Finset (Fin N)) (h : ℕ) (l : ℝ) :=
  ∑ x ∈ M.X, (V.filter fun i ↦ M.lightAt l x i ∧ ¬ certified M.X (M.lightAt l) h x i).card

/-- Few sites can exceed the load threshold on one input. -/
theorem overloaded (P : Partition G L T p) (V : Finset (Fin N)) {x : W N}
    (hx : x ∈ P.domain) (lp : 0 < l) (time : 64*(T:ℝ) ≤ l * n) :
    64 * (V.filter fun i ↦ ¬ (originalLines P).lightAt l x i).card ≤ n := by
  let M := originalLines P
  let U := V.filter fun i ↦ ¬ M.lightAt l x i
  have sum : (U.card:ℝ)*l ≤ T := by
    have s : U ⊆ M.U := subset_univ _
    have c := P.charges univ P.nonempty (Subset.refl _) hx
    refine le_trans ?_ ((M.load_le x).trans (Nat.cast_le.mpr c.1))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg s (fun i _ _ ↦ ?_))
    · simpa using (sum_le_sum (s:=U) (fun i hi ↦
        (lt_of_not_ge ((mem_filter.mp hi).2 : ¬ M.degree x i ≤ l)).le))
    · unfold Model.degree
      positivity
  have cap : (64:ℝ)*U.card ≤ n := by
    apply le_of_mul_le_mul_right _ lp
    linarith only [sum,time]
  exact_mod_cast cap

/-- If few light sites lack certificates, then the full count of failures is small. -/
theorem recognize_or_pay (P : Partition G L T p) (V : Finset (Fin N))
    (lp : 0 < l) (time : 64*(T:ℝ) ≤ l * n)
    (small : 64 * unrecognized (originalLines P) V h l ≤ P.domain.card*n) :
    32 * missed (originalLines P) V h l ≤ P.domain.card*n := by
  let M := originalLines P
  have s (x) (hx : x ∈ P.domain) :
      64 * (V.filter fun i ↦ ¬ certified M.X (M.lightAt l) h x i).card ≤
      n + 64 * (V.filter fun i ↦ M.lightAt l x i ∧ ¬ certified M.X (M.lightAt l) h x i).card := by
    let U := V.filter fun i ↦ ¬ M.lightAt l x i
    let B := V.filter fun i ↦ M.lightAt l x i ∧ ¬ certified M.X (M.lightAt l) h x i
    have inc : (V.filter fun i ↦ ¬ certified M.X (M.lightAt l) h x i) ⊆ U ∪ B := by
      intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      by_cases e : M.lightAt l x j
      · exact mem_union_right _ (mem_filter.mpr ⟨a,e,b⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨a,e⟩)
    have v := Nat.mul_le_mul_left 64 ((card_le_card inc).trans (card_union_le U B))
    rw [Nat.mul_add] at v
    exact v.trans (Nat.add_le_add_right (overloaded P V hx lp time) _)
  have h' := sum_le_sum s
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at h'
  change 64 * missed M V h l ≤ P.domain.card*n + 64 * unrecognized M V h l at h'
  change 32 * missed M V h l ≤ _
  change 64 * unrecognized M V h l ≤ _ at small
  omega

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open Protection LightSites
set_option exponentiation.threshold 400
variable {l y u φ q : ℝ} {k h : ℕ}

/-- A finite obstruction for the words themselves. The choice of partition
and of a valid word ordering is universal. Only timely errors appear. -/
theorem hard_to_recognize [Fintype Q] (ne : L.Nonempty) (hn : 5 ≤ N) (hd : D ≤ N)
    (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card)
    (hp : 0 < h) (lp : 0 < l) (time : 64*(T:ℝ) ≤ l * ((N/5:ℕ):ℝ))
    (big : exp (2*(2^228*(1+l))) ≤ (p:ℝ))
    (room : exp (2^228*(1+l))*h*p*(S+deficit N L.card+2) ≤ D) :
    ∃ i, P.domain.card*(N/5) < 64 * unrecognized (originalLines P)
        (univ.map (threePools N i)) h l := by
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  have sp := nonnegativeSpace G space
  have dn := deficit_nonneg L ne
  have fit : p ≤ N/5 := by
    have z : 5 ≤ exp (2^228*(1+l)) := by
      linarith [add_one_le_exp (2^228*(1+l))]
    have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
    have val : 5 * (p:ℝ) ≤ D := by
      apply le_trans _ room
      refine (mul_le_mul_of_nonneg_right (z.trans (le_mul_of_one_le_right
        (exp_pos _).le h1)) (Nat.cast_nonneg _)).trans ?_
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
    rw [Nat.mul_comm]
    exact (show 5*p ≤ D by exact_mod_cast val).trans hd
  let M := originalLines P
  have cost : groupMoment M ≤ exp (-(2^228*(1+l))) := by
    have ap : (0:ℝ) < M.X.card := by exact_mod_cast P.nonempty.card_pos
    have np : 0 < N/5 := pp.trans_le fit
    rw [groupMoment,div_le_iff₀ (by positivity)]
    have h := sum_le_sum (s:=P.domain) fun x hx ↦ original_prices P hx
    rw [sum_const,nsmul_eq_mul] at h
    refine h.trans ?_
    rw [mul_left_comm (exp _)]
    exact mul_le_mul_of_nonneg_left (original_scale (T:=T)
      (by linarith only [time,Nat.cast_nonneg (α:=ℝ) T]) lp.le pp fit big) (by positivity)
  by_contra! fail
  have labels : OrderedLabels M P.word :=
    fun j _ hx _ hy ↦ P.label_eq univ P.nonempty (Subset.refl _) j hx hy
  have bill := guard_budget M _ labels hn hd (fun x hx ↦ (ok x (P.sub hx)).1) err
    (fun _ _ ↦ partition_compatible P (Or.inl rfl)) lp.le hp
    (fun i ↦ recognize_or_pay P _ lp time (fail i)) cost
  apply bill.not_ge
  refine le_trans ?_ room
  rw [mul_assoc _ (p:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change 1 + deficit N P.domain.card + p ≤ _
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast pp
  linarith only [endpoint_loss ne P space size,le_mul_of_one_le_left dn p1,p1]

end Branching.Program.SuperlinearTime
end
