import WitnessCovers

/-!
# Three simultaneous returns and a row moment bound

The coloring repairs, random signs, three applications of Cauchy--Schwarz
and the walk moment all refer to one and the same signed splice average.
The last step uses the three explicit pools of the canonical quartic.
-/

noncomputable section
namespace Branching.ThreeReturns
open Finset Program.ClockEntropy
open scoped Classical
variable {p : ℕ}

/-- The recursion on lists gives the uniform average on the finite cube. -/
theorem palette_mean (p : ℕ) (f : Coloring → ℝ) :
    mean p f = av univ (fun z : Fin p → Fin 3 ↦ f (List.ofFn z)) := by
  induction p generalizing f with
  | zero => simp [av,mean]
  | succ n ih =>
    let e := Fin.consEquiv (n:=n) (fun _ ↦ Fin 3)
    have eq := Fintype.sum_equiv e (fun x ↦ f (x.1 :: List.ofFn x.2))
      (fun z ↦ f (List.ofFn z)) (by
        intro x
        simp [e,List.ofFn_succ])
    rw [mean,ih,ih,ih]
    simp only [av,card_univ]
    rw [← eq,Fintype.sum_prod_type,Fin.sum_univ_three]
    simp only [Fintype.card_fun,Fintype.card_fin,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
    ring

/-- A change pays for a slot only once, even when the word repeats tests. -/
theorem palette_dist (z z' : Fin p → Fin 3) :
    dist (List.ofFn z) (List.ofFn z') =
      ∑ j, if z j = z' j then (0:ℝ) else 1 := by
  induction p with
  | zero => simp [dist]
  | succ n ih => rw [List.ofFn_succ,List.ofFn_succ,dist,Fin.sum_univ_succ,ih]

/-- Repair a uniformly sampled coloring into any event of density at least one eighth. -/
theorem palette_repair (B : Finset (Fin p → Fin 3))
    (mass : Fintype.card (Fin p → Fin 3) ≤ 8*B.card) :
    ∃ pick : (Fin p → Fin 3) → Fin p → Fin 3, (∀ z, pick z ∈ B) ∧
      av univ (fun z ↦ ∑ j, if z j = pick z j then (0:ℝ) else 1) ≤ Real.sqrt (8*p) := by
  have large : 1/8 ≤ mean p (fun x ↦ if x ∈ B.image List.ofFn then 1 else 0) := by
    rw [palette_mean,av_filter,card_univ]
    have eq : (univ.filter fun z : Fin p → Fin 3 ↦ List.ofFn z ∈ B.image List.ofFn) = B := by
      ext z
      simp [List.ofFn_injective.eq_iff]
    rw [eq,div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
    exact_mod_cast mass
  obtain ⟨g,ok,bound⟩ := nearest _ _ large
  choose pick hp he using fun z : Fin p → Fin 3 ↦ mem_image.mp (ok (List.ofFn z)).1
  refine ⟨pick,hp,?_⟩
  rw [palette_mean] at bound
  simp_rw [← he,palette_dist] at bound
  exact le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt bound))

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.Program.ClockEntropy
open Finset Function
open scoped Classical
variable {I J : Type}

/-- Exchange two finite uniform choices, including restrictions of the ambient spaces. -/
theorem av_commute (A : Finset I) (B : Finset J) (f : I → J → ℝ) :
    av A (fun i ↦ av B (f i)) = av B (fun j ↦ av A fun i ↦ f i j) := by
  simp only [av,← sum_div]
  rw [sum_comm,div_right_comm]

/-- Relabeling a uniform choice preserves its mean. -/
theorem av_relabel [Fintype I] (e : Equiv.Perm I) (f : I → ℝ) :
    av univ (fun i ↦ f (e i)) = av univ f := by
  unfold av
  rw [Fintype.sum_equiv e _ f (fun _ ↦ rfl)]

variable [Fintype I]

/-- Two enumerations of distinct addresses differ by a permutation of the pool. -/
theorem address_permutation (x y : J ↪ I) : ∃ e : Equiv.Perm I, ∀ j, e (x j) = y j := by
  let a := Equiv.ofInjective _ x.injective
  let b := Equiv.ofInjective _ y.injective
  let e := a.symm.trans b
  refine ⟨e.extendSubtype,fun j ↦ ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ ⟨j,rfl⟩]
  change (b (a.symm (a j))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Random relabeling makes any list of distinct addresses a uniform injection. -/
theorem address_average [Fintype J] (x : J ↪ I) (f : (J ↪ I) → ℝ) :
    av univ (fun e : Equiv.Perm I ↦ f (x.trans e.toEmbedding)) = av univ f := by
  have : Nonempty (J ↪ I) := ⟨x⟩
  let g (y : J ↪ I) (e : Equiv.Perm I) := f (y.trans e.toEmbedding)
  have a (y : J ↪ I) : av univ (g y) = av univ (g x) := by
    obtain ⟨u,h⟩ := address_permutation x y
    refine Eq.trans (av_eq ?_) (av_relabel (Equiv.mulRight u) (g x))
    intro v _
    change f (y.trans v.toEmbedding) = f (x.trans (v*u).toEmbedding)
    congr 1
    ext j
    change v (y j) = v (u (x j))
    rw [h]
  have b (e : Equiv.Perm I) : av univ (fun y ↦ g y e) = av univ f :=
    av_relabel (Equiv.embeddingCongr (Equiv.refl J) e) f
  have t := av_commute univ univ g
  simp_rw [a,b] at t
  rw [av_const univ_nonempty,av_const univ_nonempty] at t
  exact t

/-- Each position of a random injection is uniform on the pool. -/
theorem address_marginal [Fintype J] [Nonempty (J ↪ I)] (j : J) (f : I → ℝ) :
    av univ (fun y : J ↪ I ↦ f (y j)) = av univ f := by
  let x := Classical.arbitrary (J ↪ I)
  have : Nonempty I := ⟨x j⟩
  let g (i : I) (e : Equiv.Perm I) := f (e i)
  have a (i : I) : av univ (g i) = av univ (g (x j)) := by
    let u := Equiv.swap (x j) i
    refine Eq.trans (av_eq ?_) (av_relabel (Equiv.mulRight u) (g (x j)))
    intro v _
    change f (v i) = f (v (u (x j)))
    simp [u]
  have t := av_commute univ univ g
  have b (e : Equiv.Perm I) : av univ (fun i ↦ g i e) = av univ f := av_relabel _ _
  simp_rw [a,b] at t
  rw [av_const univ_nonempty,av_const univ_nonempty] at t
  rw [← address_average x]
  exact t

end Branching.Program.ClockEntropy
end

noncomputable section
namespace Branching.Program.ClockEntropy
open Finset Function
open scoped Classical
variable {X I : Type}

/-- The second moment around an arbitrary origin, before the origin is optimized. -/
theorem length_centered (θ : ℝ) (D : List X) (u : ℝ) :
    E θ D (fun d ↦ ((d.length:ℝ) - u)^2) =
      D.length * θ * (1-θ) + (D.length * θ - u)^2 := by
  induction D generalizing u with
  | nil => simp [e0]
  | cons x d ih =>
    rw [ec,ih]
    have eq (l : List X) : (((x::l).length:ℝ) - u)^2 =
        ((l.length:ℝ) - (u-1))^2 := by simp; ring
    simp_rw [eq,ih,List.length_cons]
    push_cast
    ring

/-- With mean size half the sample budget, overflow costs at most two bits. -/
theorem length_overflow (D : List X) {t : ℕ} (ht : 0 < t) (θ : ℝ)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (size : D.length * θ = (t:ℝ)/2)
    {f : List X → ℝ} {b : ℝ} (pos : 0 ≤ b) (cap : ∀ d, f d ≤ d.length)
    (le : ∀ d : List X, d.length ≤ t → f d ≤ b) : E θ D f ≤ b+2 := by
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  let g (d : List X) := b + 4*((d.length:ℝ) - (t:ℝ)/2)^2/t
  have bound (d : List X) : f d ≤ g d := by
    by_cases h : d.length ≤ t
    · exact (le d h).trans (le_add_of_nonneg_right (by positivity))
    refine (cap d).trans (le_add_of_nonneg_of_le pos ?_)
    rw [le_div_iff₀ tp]
    have a : (t:ℝ) ≤ d.length := by exact_mod_cast (le_of_not_ge h)
    nlinarith [mul_nonneg (sub_nonneg.mpr a)
      (show 0 ≤ 4*(d.length:ℝ)-t by linarith)]
  refine (monoE lo hi D (g:=g) (fun d _ ↦ bound d)).trans ?_
  unfold g
  rw [plus,con,ratio,times,length_centered,size,sub_self]
  apply add_le_add le_rfl
  rw [div_le_iff₀ tp]
  nlinarith [mul_nonneg tp.le lo]

/-- Apply a deterministic relabeling after retention. -/
theorem push_E (θ : ℝ) (D : List I) (w : I → X) (f : List X → ℝ) :
    E θ (D.map w) f = E θ D (fun d ↦ f (d.map w)) := by
  induction D generalizing f with
  | nil => rfl
  | cons i d ih => rw [List.map_cons,ec,ec,ih,ih]; rfl

variable [Fintype I]

/-- An unordered sample of at most t sites can be padded to an injection. -/
theorem extend_sample (D : List I) {t : ℕ} (hd : D.length ≤ t) (hi : t ≤ Fintype.card I) :
    ∃ l : Fin t ↪ I, ∀ i ∈ D, ∃ j, l j = i := by
  obtain ⟨A,sub,eq⟩ := exists_superset_card_eq ((List.toFinset_card_le D).trans hd) hi
  let e := (equivFinOfCardEq eq).symm
  refine ⟨⟨fun j ↦ (e j).val, Subtype.val_injective.comp e.injective⟩,fun i h ↦ ?_⟩
  let a : A := ⟨i,sub (List.mem_toFinset.mpr h)⟩
  exact ⟨e.symm a,congrArg Subtype.val (e.apply_symm_apply a)⟩

/-- Hide the names of the sites by a uniformly random permutation. -/
theorem scramble (w : I ↪ X) (θ : ℝ) (f : List X → ℝ)
    (inc : ∀ a b : List X, (∀ i ∈ a, i ∈ b) → f a ≤ f b) :
    E θ (univ.map w).toList f = E θ (univ : Finset I).toList
      (fun d ↦ av univ (fun e : Equiv.Perm I ↦ f (d.map fun i ↦ w (e i)))) := by
  let g (d : List I) (e : Equiv.Perm I) := f (d.map fun i ↦ w (e i))
  have eq (e : Equiv.Perm I) : E θ (univ : Finset I).toList (fun d ↦ g d e) =
      E θ (univ.map w).toList f := by
    unfold g
    rw [← push_E]
    refine perm_E _ ?_ f (fun a b h ↦ le_antisymm (inc a b (fun _ ↦ h.mem_iff.mp))
      (inc b a (fun _ ↦ h.mem_iff.mpr)))
    apply (List.perm_ext_iff_of_nodup
      ((nodup_toList univ).map (w.injective.comp e.injective)) (nodup_toList _)).mpr
    intro x
    simp only [List.mem_map,mem_toList,mem_map,mem_univ,true_and]
    exact ⟨fun ⟨i,h⟩ ↦ ⟨e i,h⟩, fun ⟨i,h⟩ ↦ ⟨e.symm i,by simpa using h⟩⟩
  rw [eav]
  exact ((av_eq (fun e _ ↦ eq e)).trans (av_const univ_nonempty _)).symm

end Branching.Program.ClockEntropy
end

noncomputable section
namespace Branching.Program.ClockEntropy
open Finset Real Witness.Graph.Partition
open scoped Classical
variable {I : Type} [Fintype I] {N p t : ℕ} {θ : ℝ}

/-- Replace independent sampling by exactly t distinct sites for any monotone
entropy bounded by the number of sampled sites. -/
theorem sample_comparison (w : I ↪ Fin N) (f : List (Fin N) → ℝ)
    (ht : 0 < t) (tn : t ≤ Fintype.card I)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (size : Fintype.card I * θ = (t:ℝ)/2)
    (nn : ∀ d, 0 ≤ f d) (cap : ∀ d, f d ≤ d.length)
    (inc : ∀ a b : List (Fin N), (∀ i ∈ a, i ∈ b) → f a ≤ f b) :
    E θ (univ.map w).toList f ≤ av univ (fun l : Fin t ↪ I ↦ f (coordinates w l)) + 2 := by
  rw [scramble w θ f inc]
  apply length_overflow _ ht _ lo hi (by simpa using size)
    (av_nonneg _ _ (fun _ _ ↦ nn _))
  · intro d
    exact av_bound univ_nonempty fun e _ ↦ (cap _).trans_eq (by rw [List.length_map])
  intro d hd
  obtain ⟨l,ext⟩ := extend_sample d hd tn
  rw [← address_average l]
  apply av_le
  intro e _
  apply inc
  intro i hi
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨j,rfl⟩ := ext a ha
  exact mem_toList.mpr (mem_image.mpr ⟨j,mem_univ _,rfl⟩)

namespace Model
variable (M : Model N p)

/-- More unrevealed sites only enlarge a posterior cell. -/
theorem raw_more (B : List (Fin p)) {a b : List (Fin N)}
    (inc : ∀ i ∈ a, i ∈ b) : M.raw a B ≤ M.raw b B := by
  apply av_le
  intro x hx
  have nonempty : (M.Y a B x).Nonempty := ⟨x,inside _ _ hx⟩
  have sub : M.Y a B x ⊆ M.Y b B x := by
    intro y hy
    obtain ⟨mem,eq,fixed⟩ := (M.memY hx).mp hy
    exact (M.memY hx).mpr ⟨mem,eq,fun k out ↦ fixed k (mt (inc k) out)⟩
  exact logb_le_logb_of_le (by norm_num) (by exact_mod_cast nonempty.card_pos)
    (Nat.cast_le.mpr (card_le_card sub))

/-- The exact hidden list at the common color i. -/
def concealed (i : Fin 3) (z : Fin p → Fin 3) := (allL p).filter fun j ↦ decide (z j = i)

/-- Averaging over the common coloring coincides with survival to time ln 3. -/
theorem palette_clock (i : Fin 3) (D : List (Fin N)) :
    av univ (fun z ↦ M.raw D (concealed (p:=p) i z)) = M.clockH D (log 3) := by
  have a := select_color i (allL p) (List.nodup_finRange _) (M.raw D)
  simp only [av,concealed,clockH]
  rw [card_univ,div_eq_iff (by positivity),mul_comm _ (Fintype.card (Fin p → Fin 3):ℝ),
    exp_neg,exp_log (by norm_num)]
  simp only [Fintype.card_fin,Nat.cast_ofNat,one_div] at a
  convert! a using 1 <;> congr!

/-- The same density bound holds at a prescribed walk length, up to two bits. -/
theorem clock_sample (i : Fin 3) (w : I ↪ Fin N) (pool : M.U = univ.map w)
    (ht : 0 < t) (tn : t ≤ Fintype.card I)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (size : Fintype.card I * θ = (t:ℝ)/2) :
    M.H (log 3) θ ≤ av univ (fun z ↦ av univ fun l : Fin t ↪ I ↦
      M.raw (coordinates w l) (concealed i z)) + 2 := by
  unfold H
  simp_rw [pool,← M.palette_clock i]
  rw [eav,← av_const (X:=univ (α:=Fin p → Fin 3)) univ_nonempty 2,← av_add]
  refine av_le (fun z _ ↦ sample_comparison w (fun d ↦ M.raw d (concealed i z))
    ht tn lo hi size (fun d ↦ M.entropy_nn _ _)
    (fun d ↦ entropy_cap _ M.ne (M.tag _) d) (fun _ _ inc ↦ M.raw_more _ inc))

end Model
end Branching.Program.ClockEntropy
end

noncomputable section
namespace Branching.Program.Witness.Graph.Partition
open Finset Real ClockEntropy ThreeReturns
open scoped Classical
variable {I : Type} [Fintype I] {N p t T : ℕ}

/-- Cost of exposing a newly visible label at one address. -/
def surcharge (M : Model N p) (i : Fin 3) (z z' : Fin p → Fin 3) (x : W N) (k : Fin N) :=
  if M.Hit (unchangedSlots (Model.concealed i z) (flags i z')) x k then (3:ℝ) else 0

/-- A recolored slot is charged only for coordinates in its actual certificate. -/
theorem surcharge_sum (M : Model N p) (i : Fin 3) (z z' : Fin p → Fin 3) (x : W N)
    (w : I ↪ Fin N) {m : ℕ}
    (limit : ∀ j, (univ.filter fun k ↦ (M.c j (M.f j x) k).isSome).card ≤ m) :
    (∑ u, surcharge M i z z' x (w u)) ≤
      3 * m * ∑ j, if z j = z' j then (0:ℝ) else 1 := by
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
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases e : z j = z' j
  · simp [cost,e]
  have small := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image w))
    (f:=cost j) (fun k _ _ ↦ nn j k)
  rw [sum_image w.injective.injOn] at small
  refine small.trans ?_
  simp only [cost,ite_eq_right e,mul_one,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (limit j)) (by norm_num)

variable {Q : Type} {G : Graph (Fin N) Q} {s A : Finset (W N)}
    (P : Partition G s T p) (U : Finset (Fin N)) (ne : A.Nonempty) (sub : A ⊆ P.domain)

/-- Integrate the repair cost over addresses without replacement. -/
theorem sampled_cost (i : Fin 3) (w : I ↪ Fin N) (z z' : Fin p → Fin 3) {x : W N}
    (hx : x ∈ A) [Nonempty (Fin t ↪ I)] :
    av univ (fun l : Fin t ↪ I ↦ ∑ k ∈ (coordinates w l).toFinset,
      surcharge (P.model U ne sub) i z z' x k) ≤
      t * (3 * (((T+p-1)/p:ℕ):ℝ) / Fintype.card I) *
        ∑ j, if z j = z' j then (0:ℝ) else 1 := by
  let f := surcharge (P.model U ne sub) i z z' x
  have eq (l : Fin t ↪ I) : (∑ k ∈ (coordinates w l).toFinset, f k) = ∑ j, f (w (l j)) := by
    rw [coordinates,toList_toFinset,sum_image (f:=f) (g:=fun j ↦ w (l j))
        (w.injective.comp l.injective).injOn]
  change av univ (fun l : Fin t ↪ I ↦ ∑ k ∈ (coordinates w l).toFinset, f k) ≤ _
  simp_rw [eq]
  rw [av_sum]
  have m (j : Fin t) := address_marginal j (fun u ↦ f (w u))
  simp_rw [m]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,av,card_univ]
  have a := surcharge_sum _ i z z' x w (P.charges U ne sub hx).2
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right a
    (show 0 ≤ (Fintype.card I:ℝ) by positivity)) (show 0 ≤ (t:ℝ) by positivity)).trans ?_
  exact le_of_eq (by ring)

end Branching.Program.Witness.Graph.Partition
end

noncomputable section
namespace Branching.Program.Witness.Graph.Partition
open Finset Real ClockEntropy ThreeReturns
open scoped Classical
variable {I : Type} [Fintype I] {N p t T : ℕ}
    {Q : Type} {G : Graph (Fin N) Q} {s A : Finset (W N)}
    (P : Partition G s T p) (U : Finset (Fin N)) (ne : A.Nonempty) (sub : A ⊆ P.domain)

/-- The charge from reassigning the color of slots with bounded length. -/
def repairBill (n T p t : ℕ) := (t:ℝ) * (3 * (((T+p-1)/p:ℕ):ℝ) / n) * sqrt (8*p)

/-- Distance to the bad event is averaged separately at each input.
The outside coloring and the ordered sample are shared by all inputs. -/
theorem repair_mean (i : Fin 3) (w : I ↪ Fin N) [Nonempty (Fin t ↪ I)]
    (pick : W N → (Fin p → Fin 3) → Fin p → Fin 3)
    (h : ∀ x ∈ A, av univ (fun z ↦ ∑ j, if z j = pick x z j then (0:ℝ) else 1) ≤
      sqrt (8*p)) :
    av univ (fun z ↦ av univ fun l : Fin t ↪ I ↦ av A fun x ↦
      ∑ k ∈ (coordinates w l).toFinset, surcharge (P.model U ne sub) i z (pick x z) x k) ≤
      repairBill (Fintype.card I) T p t := by
  simp_rw [av_commute (B:=A) (A:=univ (α:=Fin t ↪ I))]
  rw [av_commute _ A]
  apply av_bound ne
  intro x hx
  refine (av_le (fun z _ ↦ P.sampled_cost U ne sub (t:=t) i w z (pick x z) hx)).trans ?_
  rw [av_mul]
  exact mul_le_mul_of_nonneg_left (h x hx) (by positivity)

/-- Translate the strict cell estimate to an upper bound in bits at a fixed coloring. -/
theorem scarce_at_color (i : Fin 3) (w : Fin 3 → I ↪ Fin N) [Nonempty (Fin t ↪ I)]
    (z : Fin p → Fin 3) (pick : W N → Fin p → Fin 3)
    {a : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    {r : ℕ} (level : (r:ℝ) ≤ ((Fintype.card I:ℝ)*a/4)^(2*t))
    (bad : ∀ x ∈ A, scarce P.domain P.word w p t r i x (shade (pick x))) :
    let M := P.model U ne sub
    av univ (fun l : Fin t ↪ I ↦ M.raw (coordinates (w i) l) (Model.concealed i z)) ≤
      (N - bits A + 2*p + a*t/log 2) +
        av univ fun l : Fin t ↪ I ↦ av A fun x ↦
          ∑ k ∈ (coordinates (w i) l).toFinset, surcharge M i z (pick x) x k := by
  intro M
  let g (l : Fin t ↪ I) := M.raw (coordinates (w i) l) (Model.concealed i z)
  let cost (l : Fin t ↪ I) := av A fun x ↦
    ∑ k ∈ (coordinates (w i) l).toFinset, surcharge M i z (pick x) x k
  have avg : av univ (fun l ↦ (g l - (N - bits A) - 2*p - cost l) * log 2) < a*t := by
    rw [av,card_univ,div_lt_iff₀ (by positivity),mul_comm (a*_)]
    exact P.bad_disclosure U ne sub (Model.concealed i z) pick i w hp hu ht small level bad
  rw [av_scale,av_sub,av_sub,av_sub,av_const univ_nonempty,av_const univ_nonempty] at avg
  have b := (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr avg
  change av univ g ≤ _ + av univ cost
  linarith

/-- Sparse returns on a set of relative measure one eighth force a bound
for the original, independent disclosure process. -/
theorem scarce_cap (i : Fin 3) (w : Fin 3 → I ↪ Fin N) (pool : U = univ.map (w i))
    {a θ : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t) (tn : t ≤ Fintype.card I)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (size : Fintype.card I * θ = (t:ℝ)/2)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    {r : ℕ} (level : (r:ℝ) ≤ ((Fintype.card I:ℝ)*a/4)^(2*t))
    (bad : ∀ x ∈ A, Fintype.card (Fin p → Fin 3) ≤
        8 * (univ.filter fun c : Fin p → Fin 3 ↦
            scarce P.domain P.word w p t r i x (shade c)).card) :
    (P.model U ne sub).H (log 3) θ ≤
      (N - bits A + 2*p + a*t/log 2) + repairBill (Fintype.card I) T p t + 2 := by
  have : Nonempty (Fin t ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by simpa using tn)
  have ex (x : W N) : ∃ pick : (Fin p → Fin 3) → Fin p → Fin 3, x ∈ A →
      (∀ z, scarce P.domain P.word w p t r i x (shade (pick z))) ∧
        av univ (fun z ↦ ∑ j, if z j = pick z j then (0:ℝ) else 1) ≤ sqrt (8*p) := by
    by_cases hx : x ∈ A
    · obtain ⟨pick,cert,dist⟩ := palette_repair _ (bad x hx)
      exact ⟨pick,fun _ ↦ ⟨fun z ↦ (mem_filter.mp (cert z)).2,dist⟩⟩
    exact ⟨id,fun ha ↦ (hx ha).elim⟩
  choose pick hb using ex
  have bound := av_le (X:=univ) fun z _ ↦ P.scarce_at_color U ne sub i w z
    (fun x ↦ pick x z) hp hu ht small level (fun x hx ↦ (hb x hx).1 z)
  rw [av_add,av_const univ_nonempty] at bound
  have m := P.repair_mean U ne sub (t:=t) i (w i) pick (fun x hx ↦ (hb x hx).2)
  exact ((P.model U ne sub).clock_sample i (w i) pool ht tn lo hi size).trans
    (add_le_add (bound.trans (add_le_add le_rfl m)) le_rfl)

end Branching.Program.Witness.Graph.Partition
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset Real ClockEntropy Partition
open scoped Classical
variable {N p T t r : ℕ} {I Q : Type} [Fintype I] {G : Graph (Fin N) Q}
    {s : Finset (W N)} (P : Partition G s T p)

/-- The signed test at the original deadline, with a single coloring. -/
def Partition.Splice (target : W N → Prop) (w : Fin 3 → I ↪ Fin N) (t r : ℕ) : Prop :=
  ∃ c : Fin p → Fin 3, (P.domain.card:ℝ)/4 * r^3 -
    (univ.filter (fun y ↦ G.Short T y ∧ ¬target y)).card *
      (Fintype.card (Fin (2*t) → I):ℝ)^3 ≤
      ∑ y, (if target y then (1:ℝ) else -1)*
        (triples P.domain P.word (shade c) p (change (t:=t) w) y).card

/-- A lower bound on residual entropy for each large subclass gives returns
on a common set of centers. No assumption on how a scarce coloring depends
on a center is needed. -/
theorem Partition.common_return (target : W N → Prop)
    (pos : ∀ y ∈ P.domain, target y) (w : Fin 3 → I ↪ Fin N)
    (sep : ∀ i k, i ≠ k → ∀ u b, w i u ≠ w k b)
    {a θ : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t) (tn : t ≤ Fintype.card I)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (size : Fintype.card I * θ = (t:ℝ)/2)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    (level : (r:ℝ) ≤ ((Fintype.card I:ℝ)*a/4)^(2*t))
    (lower : ∀ (i : Fin 3) (A : Finset (W N)) (ne : A.Nonempty) (sub : A ⊆ P.domain),
      P.domain.card ≤ 8*A.card →
      (N - bits A + 2*p + a*t/log 2) + repairBill (Fintype.card I) T p t + 2 <
        (P.model (univ.map (w i)) ne sub).H (log 3) θ) :
    P.Splice target w t r := by
  rcases return_dichotomy P.domain P.word w target P.budget P.length P.valid sep pos
    hp hu ht small level with good | ⟨i,large,_⟩
  · unfold Splice
    convert! good using 1
    congr!
  let A := P.domain.filter fun x ↦ Fintype.card (Fin p → Fin 3) ≤
    8 * (univ.filter fun c : Fin p → Fin 3 ↦ scarce P.domain P.word w p t r i x (shade c)).card
  have le : P.domain.card ≤ 8*A.card := large
  have ne : A.Nonempty := card_pos.mp (by have := P.nonempty.card_pos; omega)
  have sub : A ⊆ P.domain := filter_subset _ _
  exact ((lower i A ne sub le).not_ge (P.scarce_cap _ ne sub i w rfl hp hu ht tn
    lo hi size small level (fun _ hx ↦ (mem_filter.mp hx).2))).elim

/-- Conditioning on a subclass of relative size at least one eighth costs
at most three bits. -/
theorem eighth_loss {A B : Finset (W N)} (ne : A.Nonempty)
    (nb : B.Nonempty) (big : B.card ≤ 8 * A.card) : bits B ≤ 3 + bits A := by
  have a : (0:ℝ) < A.card := by exact_mod_cast ne.card_pos
  have eq : (3:ℝ) = logb 2 (8:ℝ) := by
    rw [show (8:ℝ) = 2^(3:ℕ) by norm_num,logb_pow]
    norm_num
  rw [bits,bits,eq,← logb_mul (by norm_num) a.ne']
  exact logb_le_logb_of_le (by norm_num) (by exact_mod_cast nb.card_pos) (by exact_mod_cast big)

/-- The one-batch entropy estimate now supplies the lower bound without a
support, mask, or pointwise load hypothesis on the input graph. -/
theorem Partition.square_return (target : W N → Prop)
    (pos : ∀ y ∈ P.domain, target y) (w : Fin 3 → I ↪ Fin N)
    (sep : ∀ i k, i ≠ k → ∀ u b, w i u ≠ w k b)
    {a θ H : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t) (tn : t ≤ Fintype.card I)
    (lo : 0 < θ) (hi : θ ≤ 1) (size : Fintype.card I * θ = (t:ℝ)/2)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    (level : (r:ℝ) ≤ ((Fintype.card I:ℝ)*a/4)^(2*t))
    (hH : 0 < H) (time : (T:ℝ) ≤ H*Fintype.card I) (scale : 1 ≤ 16 * H * log 3)
    (room : 8 * ((N:ℝ) - bits P.domain + 3) ≤ (t:ℝ)/2 * exp (-(2^274*(H*log 3)^2)))
    (gain : (N - bits P.domain + 3 + 2*p + a*t/log 2) + repairBill (Fintype.card I) T p t + 2 <
      (t:ℝ)/2 * exp (-(2^155*(H*log 3)^2))) : P.Splice target w t r := by
  apply P.common_return target pos w sep hp hu ht tn lo.le hi size small level
  intro i A ne sub big
  let U := univ.map (w i)
  have m : U.card = Fintype.card I := by simp [U]
  have loss := eighth_loss ne P.nonempty big
  have bound := P.residual U ne sub (H:=H) (a:=log 3)
    (by rw [m]; omega) hH (by rw [m]; exact time) scale lo hi
    (by rw [m,size]; unfold bits at *; linarith)
  change _ ≤ _ / ((U.card:ℝ)*θ) at bound
  rw [m,size,le_div_iff₀ (by positivity)] at bound
  exact lt_of_lt_of_le (by linarith only [loss,gain]) bound

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.ThreeReturns
open Finset Program.ClockEntropy
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- The finite uniform mean. The eighth moment below uses the same mean
on all copies of a direction. -/
def avg (f : A → ℝ) := av univ f

/-- The normalized sum is the uniform average. -/
theorem avg_eq (f : A → ℝ) : avg f = (∑ a, f a) / Fintype.card A := by
  rw [avg,av,card_univ]

/-- A constant has its own value as average over a nonempty set. -/
theorem avg_const [Nonempty A] (c : ℝ) : avg (fun _ : A ↦ c) = c := av_const univ_nonempty c

/-- Pointwise equal functions have equal averages. -/
theorem avg_congr {f g : A → ℝ} (e : ∀ i, f i = g i) : avg f = avg g :=
  av_eq (fun i _ ↦ e i)

/-- A pointwise upper bound passes to the average. -/
theorem avg_mono {f g : A → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  av_le (fun i _ ↦ h i)

/-- A uniform upper bound on a nonempty space bounds its average. -/
theorem avg_bound [Nonempty A] {f : A → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : avg f ≤ c :=
  av_bound univ_nonempty (fun i _ ↦ h i)

/-- Averaging commutes with addition. -/
theorem avg_add (f g : A → ℝ) :
    avg (fun i ↦ f i + g i) = avg f + avg g := av_add _ _ _

/-- A constant on the left factors out of an average. -/
theorem avg_mul (c : ℝ) (f : A → ℝ) :
    avg (fun i ↦ c * f i) = c * avg f := av_mul _ _ _

/-- A constant on the right factors out of an average. -/
theorem avg_factor (f : A → ℝ) (c : ℝ) :
    avg (fun i ↦ f i * c) = avg f * c := av_scale _ _ _

/-- Two finite averages commute. -/
theorem avg_swap (f : A → B → ℝ) :
    avg (fun a ↦ avg (f a)) = avg (fun b ↦ avg fun a ↦ f a b) :=
  av_commute _ _ f

/-- An average over a product is the iterated average. -/
theorem avg_pair (f : A × B → ℝ) :
    avg f = avg (fun a ↦ avg fun b ↦ f (a,b)) := by
  simp only [avg_eq,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  rw [div_mul_eq_div_div,div_right_comm]

/-- Two independent copies represent the square of a mean. -/
theorem avg_square (f : A → ℝ) : (avg f)^2 = avg (fun a ↦ avg fun b ↦ f a*f b) := by
  simp_rw [avg_mul,avg_factor,pow_two]

/-- The square of the mean is at most the second moment. -/
theorem square_le_avg (f : A → ℝ) : (avg f)^2 ≤ avg (fun a ↦ f a ^ 2) := by
  have u := sum_mul_sq_le_sq_mul_sq univ (fun _ : A ↦ (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,card_univ,mul_one] at u
  simp only [avg_eq,div_pow]
  rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card A)).eq_or_lt with h|h
  · simp [← h]
  rw [div_le_div_iff₀ (by positivity) h]
  exact (mul_le_mul_of_nonneg_right u h.le).trans_eq (by ring)

/-- The fourth power of the mean is at most the fourth moment. -/
theorem fourth_le_avg (f : A → ℝ) : (avg f)^4 ≤ avg (fun a ↦ f a ^ 4) := by
  simp only [show 4 = 2*2 by rfl,pow_mul]
  exact (pow_le_pow_left₀ (_root_.sq_nonneg _) (square_le_avg f) 2).trans (square_le_avg _)

/-- The eighth power of the mean is at most the eighth moment. -/
theorem eighth_le_avg (f : A → ℝ) : (avg f)^8 ≤ avg (fun a ↦ f a ^ 8) := by
  simp only [show 8 = 4*2 by rfl,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (fourth_le_avg f) 2).trans (square_le_avg _)

/-- One Cauchy--Schwarz elimination. The factor being removed need only
be bounded, and may see every coordinate of the base input. -/
theorem cut (w : B → ℝ) (k : A → B → ℝ) (h : ∀ b, (w b)^2 ≤ 1) :
    (avg fun b ↦ w b * avg fun a ↦ k a b)^2 ≤
      avg (fun a ↦ avg fun d ↦ avg fun b ↦ k a b * k d b) := by
  refine (square_le_avg _).trans ?_
  have est (b) : (w b * avg (fun a ↦ k a b))^2 ≤
      avg (fun a ↦ avg fun d ↦ k a b * k d b) := by
    rw [← avg_square,mul_pow]
    exact mul_le_of_le_one_left (_root_.sq_nonneg _) (h b)
  refine (avg_mono est).trans_eq ?_
  rw [avg_swap]
  exact avg_congr (fun _ ↦ avg_swap _)

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open Finset
open scoped Classical
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Multiplication preserves the unit bound on squares. -/
theorem small_product {a b : ℝ} (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) : (a*b)^2 ≤ 1 := by
  rw [mul_pow]
  exact (mul_le_of_le_one_left (_root_.sq_nonneg _) ha).trans hb

/-- Eliminate the weights on the two sides of a rectangle. -/
theorem rectangle (g : C → ℝ) (h : B → ℝ) (k : B → C → ℝ)
    (hg : ∀ c, (g c)^2 ≤ 1) (hh : ∀ b, (h b)^2 ≤ 1) :
    (avg fun b ↦ avg fun c ↦ g c * h b * k b c)^4 ≤
      avg (fun b ↦ avg fun d ↦ (avg fun c ↦ k b c * k d c)^2) := by
  have e : (avg fun b ↦ avg fun c ↦ g c * h b * k b c) =
      avg fun c ↦ g c * avg fun b ↦ h b * k b c := by
    rw [avg_swap]
    simp only [mul_assoc,avg_mul]
  rw [e,show 4 = 2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (_root_.sq_nonneg _) (cut g (fun b c ↦ h b * k b c) hg) 2).trans ?_
  refine (square_le_avg _).trans (avg_mono fun b ↦ (square_le_avg _).trans ?_)
  apply avg_mono
  intro d
  have a (c) : h b * k b c * (h d * k d c) = h b * h d * (k b c * k d c) := by ring
  simp_rw [a,avg_mul]
  rw [mul_pow]
  exact mul_le_of_le_one_left (_root_.sq_nonneg _) (small_product (hh b) (hh d))

/-- Product of the four values obtained before doubling the last direction. -/
def corners (k : A → B → C → ℝ) (a d : A) (b e : B) (c : C) :=
  k a b c * k a e c * (k d b c * k d e c)

/-- A cylinder intersection with three missing directions. -/
theorem triangle_bound (f : B → C → ℝ) (g : A → C → ℝ) (h : A → B → ℝ)
    (k : A → B → C → ℝ) (hf : ∀ b c, (f b c)^2 ≤ 1)
    (hg : ∀ a c, (g a c)^2 ≤ 1) (hh : ∀ a b, (h a b)^2 ≤ 1) :
    (avg fun a ↦ avg fun b ↦ avg fun c ↦ f b c * g a c * h a b * k a b c)^8 ≤
      avg (fun a ↦ avg fun d ↦ avg fun b ↦ avg fun e ↦ (avg (corners k a d b e))^2) := by
  let l (a : A) (v : B × C) := g a v.2 * h a v.1 * k a v.1 v.2
  let u (v : B × C) := f v.1 v.2
  have eq : (avg fun a ↦ avg fun b ↦ avg fun c ↦ f b c * g a c * h a b * k a b c) =
      avg fun v ↦ u v * avg fun a ↦ l a v := by
    simp_rw [← avg_mul]
    rw [avg_swap (A:=B × C)]
    apply avg_congr
    intro a
    rw [avg_pair]
    simp [u,l,mul_assoc]
  rw [eq,show 8 = 2*4 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (_root_.sq_nonneg _) (cut u l (fun v ↦ hf _ _)) 4).trans ?_
  refine (fourth_le_avg _).trans (avg_mono fun a ↦ (fourth_le_avg _).trans ?_)
  apply avg_mono
  intro d
  have bound := rectangle (fun c ↦ g a c * g d c) (fun b ↦ h a b * h d b)
    (fun b c ↦ k a b c * k d b c) (fun c ↦ small_product (hg a c) (hg d c))
    (fun b ↦ small_product (hh a b) (hh d b))
  rw [avg_pair]
  refine le_trans (le_of_eq ?_) (bound.trans_eq ?_)
  · congr 1
    refine avg_congr fun b ↦ avg_congr fun c ↦ ?_
    unfold l
    ring
  refine avg_congr fun b ↦ avg_congr fun e ↦ ?_
  congr 1
  exact avg_congr fun c ↦ by unfold corners; ring

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open Finset TraceBias Program.ClockEntropy
open scoped Classical
variable {L X : Type} [Fintype L]

/-- Parity signs have square one. -/
theorem parity_squared (b : Bool) : parity b ^ 2 = 1 := by cases b <;> norm_num [parity]

/-- Taking the exclusive or multiplies the two parity signs. -/
theorem parity_xor (a b : Bool) : parity (a ^^ b) = parity a * parity b := by
  cases a <;> cases b <;> norm_num [parity]

/-- A random sign function tests exact equality, irrespective of the law of the labels. -/
theorem sign_test (i k : L) : avg (fun h : Bits L ↦ parity (h i) * parity (h k)) =
    if i = k then 1 else 0 := by
  by_cases e : i = k
  · subst k
    simp [← pow_two,parity_squared,avg_const]
  rw [ite_eq_right e]
  let u : Equiv.Perm (Bits L) := ⟨Cube.flip i,Cube.flip i,Cube.flip_flip i,Cube.flip_flip i⟩
  let f (h : Bits L) := parity (h i) * parity (h k)
  have s (h) : f (u h) = -1 * f h := by
    change parity (Cube.flip i h i) * parity (Cube.flip i h k) = -1 * _
    simp [Cube.flip,Ne.symm e,f]
    cases h i <;> cases h k <;> simp [parity]
  have a : avg (fun h ↦ f (u h)) = avg f := av_relabel u _
  simp_rw [s,avg_mul] at a
  change avg f = 0
  linarith

/-- One independent sign table per color. -/
abbrev Tables (L : Type) := Bits L × Bits L × Bits L

variable (s : Finset X) (l : Fin 3 → X → L)

/-- Membership and the two signs attached to one neighbor. -/
def factor (i : Fin 3) (h : Tables L) (x : X) : ℝ :=
  if x ∈ s then
    if i = 0 then parity (h.2.1 (l 1 x)) * parity (h.2.2 (l 2 x))
    else if i = 1 then parity (h.1 (l 0 x)) * parity (h.2.2 (l 2 x))
    else parity (h.1 (l 0 x)) * parity (h.2.1 (l 1 x))
  else 0

omit [Fintype L] in
/-- The factor missing one direction has modulus at most one. -/
theorem factor_bound (i : Fin 3) (h : Tables L) (x : X) : factor s l i h x ^ 2 ≤ 1 := by
  unfold factor
  split_ifs <;> norm_num [mul_pow,parity_squared]

/-- Only the other two neighbors are compared at each color. -/
def matched (x y z : X) := x ∈ s ∧ y ∈ s ∧ z ∈ s ∧
  l 0 y = l 0 z ∧ l 1 x = l 1 z ∧ l 2 x = l 2 y

/-- Averaging the three pair tests reconstructs the splice event exactly. -/
theorem test_product (x y z : X) :
    avg (fun h : Tables L ↦ factor s l 0 h x * factor s l 1 h y * factor s l 2 h z) =
      if matched s l x y z then 1 else 0 := by
  by_cases hx : x ∈ s
  case neg => simp [factor,hx,avg_const,matched]
  by_cases hy : y ∈ s
  case neg => simp [factor,hy,avg_const,matched]
  by_cases hz : z ∈ s
  case neg => simp [factor,hz,avg_const,matched]
  let w (i : Fin 3) (a b : X) (t : Bits L) := parity (t (l i a)) * parity (t (l i b))
  have e (h : Tables L) : factor s l 0 h x * factor s l 1 h y * factor s l 2 h z =
      w 0 y z h.1 * (w 1 x z h.2.1 * w 2 x y h.2.2) := by
    norm_num [factor,hx,hy,hz,w]
    ring
  rw [avg_congr e,avg_pair]
  simp only [avg_pair (A:=Bits L) (B:=Bits L),avg_mul,avg_factor]
  have eq (i a b) : avg (w i a b) = if l i a = l i b then 1 else 0 := sign_test _ _
  simp only [eq,matched,hx,hy,hz,true_and]
  split_ifs <;> simp_all only [and_self,not_true_eq_false,and_false,false_and,mul_zero,mul_one]

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open Finset
open scoped Classical
variable {A B C L X : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype L]

/-- Three independent uniform choices indexed by color. -/
theorem avg_three (f : (Fin 3 → A) → ℝ) :
    avg f = avg (fun a ↦ avg fun b ↦ avg fun c ↦ f ![a,b,c]) := by
  let e : (A × A × A) ≃ (Fin 3 → A) :=
    ⟨fun v ↦ ![v.1,v.2.1,v.2.2],fun z ↦ (z 0,z 1,z 2),fun _ ↦ rfl,
      fun z ↦ by funext i; fin_cases i <;> rfl⟩
  have eq : avg f = avg (fun v ↦ f (e v)) := by
    rw [avg_eq,avg_eq,Equiv.sum_comp e f,Fintype.card_congr e]
  rw [eq,avg_pair]
  exact avg_congr fun _ ↦ avg_pair _

/-- Exchange a conditioning variable with a triple of independent directions. -/
theorem avg_out (f : A → B → C → L → ℝ) :
    (avg fun a ↦ avg fun b ↦ avg fun c ↦ avg (f a b c)) =
      avg (fun h ↦ avg fun a ↦ avg fun b ↦ avg fun c ↦ f a b c h) := by
  rw [avg_swap (A:=L) (B:=A)]
  refine avg_congr fun _ ↦ ?_
  rw [avg_swap (A:=L) (B:=B)]
  exact avg_congr fun _ ↦ avg_swap _

/-- The two visible copies of every label must agree. The label set may
be larger than the support and may depend on all parts of the input. -/
theorem tagged_triangle (s : Finset X) (l : Fin 3 → X → L)
    (u : B → C → X) (v : A → C → X) (w : A → B → X) (k : A → B → C → ℝ) :
    (avg fun a ↦ avg fun b ↦ avg fun c ↦
      (if matched s l (u b c) (v a c) (w a b) then 1 else 0) * k a b c)^8 ≤
      avg (fun a ↦ avg fun d ↦ avg fun b ↦ avg fun e ↦ (avg (corners k a d b e))^2) := by
  simp_rw [← test_product,← avg_factor]
  rw [avg_out]
  refine (eighth_le_avg _).trans (avg_bound fun h ↦ ?_)
  exact triangle_bound (fun b c ↦ factor s l 0 h (u b c))
    (fun a c ↦ factor s l 1 h (v a c)) (fun a b ↦ factor s l 2 h (w a b)) k
    (fun _ _ ↦ factor_bound ..) (fun _ _ ↦ factor_bound ..) (fun _ _ ↦ factor_bound ..)

end Branching.ThreeReturns

namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns
open scoped Classical
variable {I : Type} [Fintype I]

/-- A finite code of the tuple in one color. -/
def bundle (v : Bits I → ℕ → Word I) (c : ℕ → Fin 3) (p : ℕ) (i : Fin 3) (x : Bits I) :=
  univ.filter fun y ↦ ∀ j < p, c j = i → v y j = v x j

/-- Bundles agree exactly when all the words of their color agree. -/
theorem bundle_eq (v : Bits I → ℕ → Word I) (c : ℕ → Fin 3) (p : ℕ) (i : Fin 3)
    (x y : Bits I) : bundle v c p i x = bundle v c p i y ↔
      ∀ j < p, c j = i → v x j = v y j := by
  constructor
  · intro e
    have a : x ∈ bundle v c p i x := mem_filter.mpr ⟨mem_univ _,fun _ _ _ ↦ rfl⟩
    exact (mem_filter.mp (e ▸ a : x ∈ bundle v c p i y)).2
  intro h
  ext z
  simp only [bundle,mem_filter,mem_univ,true_and]
  exact ⟨fun hz j u e ↦ (hz j u e).trans (h j u e),
    fun hz j u e ↦ (hz j u e).trans (h j u e).symm⟩

/-- Reexpress the quantified splice condition as the three pairwise equalities. -/
theorem splice_match (s : Finset (Bits I)) (v : Bits I → ℕ → Word I)
    (c : ℕ → Fin 3) (p : ℕ) (z : Fin 3 → Bits I) :
    spliceEvent s v c p z ↔ matched s (bundle v c p) (z 0) (z 1) (z 2) := by
  simp only [spliceEvent,matched,bundle_eq]
  constructor
  · rintro ⟨hz,h⟩
    exact ⟨hz 0,hz 1,hz 2,fun j u e ↦ h j u 1 2 (by rw [e]; decide) (by rw [e]; decide),
      fun j u e ↦ h j u 0 2 (by rw [e]; decide) (by rw [e]; decide),
      fun j u e ↦ h j u 0 1 (by rw [e]; decide) (by rw [e]; decide)⟩
  rintro ⟨x,y,w,r,g,b⟩
  refine ⟨fun i ↦ ?_,fun j u i k hi hk ↦ ?_⟩
  · fin_cases i <;> assumption
  have h : c j = 0 ∨ c j = 1 ∨ c j = 2 := by omega
  rcases h with h|h|h
  · have e := r j u h
    have a : i = 1 ∨ i = 2 := by omega
    have d : k = 1 ∨ k = 2 := by omega
    rcases a with rfl|rfl <;> rcases d with rfl|rfl <;> first | rfl | exact e | exact e.symm
  · have e := g j u h
    have a : i = 0 ∨ i = 2 := by omega
    have d : k = 0 ∨ k = 2 := by omega
    rcases a with rfl|rfl <;> rcases d with rfl|rfl <;> first | rfl | exact e | exact e.symm
  · have e := b j u h
    have a : i = 0 ∨ i = 1 := by omega
    have d : k = 0 ∨ k = 1 := by omega
    rcases a with rfl|rfl <;> rcases d with rfl|rfl <;> first | rfl | exact e | exact e.symm

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.ThreeReturns.Walk
open TraceBias
open scoped Classical
variable {I X : Type} {k t : ℕ}

/-- Action of a word of addresses from a fixed pool. -/
def move (w : I ↪ X) (a : Fin t → I) := endpoint (bitStep w) a

/-- Translation by a string commutes with a single bit flip. -/
theorem move_flip (w : I ↪ X) (a : Fin t → I) (i : X) (x : Bits X) :
    move w a (Cube.flip i x) = Cube.flip i (move w a x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    change move w (Fin.tail a) (Cube.flip _ (Cube.flip _ _)) = Cube.flip i
      (move w (Fin.tail a) (Cube.flip (w (a 0)) x))
    rw [Cube.flip_comm,ih]

/-- Translations by two strings commute. -/
theorem move_comm (u w : I ↪ X) (a : Fin k → I) (d : Fin t → I) (x : Bits X) :
    move u a (move w d x) = move w d (move u a x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change move u (Fin.tail a) (Cube.flip (u (a 0)) (move w d x)) =
      move w d (move u (Fin.tail a) (Cube.flip _ _))
    rw [← move_flip,ih]

/-- Translation by the same string twice is the identity. -/
theorem move_twice (w : I ↪ X) (a : Fin t → I) : Function.Involutive (move w a) := by
  intro x
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    change move w (Fin.tail a) (Cube.flip (w (a 0))
      (move w (Fin.tail a) (Cube.flip (w (a 0)) x))) = x
    rw [move_flip,ih,Cube.flip_flip]

/-- Shift the base input before removing the three neighbor tests. -/
def translate (w : Fin 3 → I ↪ X) (x : Bits X) (a b c : Fin t → I) :=
  move (w 1) b (move (w 0) a (move (w 2) c x))

/-- Translation by a string permutes the Boolean cube. -/
theorem translate_perm [Fintype X] (w : Fin 3 → I ↪ X) (a b c : Fin t → I)
    (f : Bits X → ℝ) :
    avg f = avg (fun x ↦ f (translate w x a b c)) := by
  let e := ((move_twice (w 2) c).toPerm _).trans
    (((move_twice (w 0) a).toPerm _).trans ((move_twice (w 1) b).toPerm _))
  exact (Program.ClockEntropy.av_relabel e f).symm

end Branching.ThreeReturns.Walk

namespace Branching.Program.Witness.Graph
open TraceBias Finset ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {I X : Type} [Fintype X] [Fintype I] {t : ℕ}

/-- A signed average over the whole cube. There is no membership test on the center. -/
def spliceMean (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (c : ℕ → Fin 3) (p : ℕ) (w : Fin 3 → I ↪ X) (t : ℕ) (f : Bits X → ℝ) :=
  (∑ x, f x * (triples s v c p (change (t:=t) w) x).card) /
    (Fintype.card (Bits X) * (Fintype.card (Fin (2*t) → I):ℝ)^3)

/-- Express the triple count as a product-space integral. -/
theorem splice_average (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (c : ℕ → Fin 3) (p : ℕ) (w : Fin 3 → I ↪ X) (t : ℕ) (f : Bits X → ℝ) :
    spliceMean s v c p w t f =
      avg fun y ↦ avg fun d : Fin 3 → Fin (2*t) → I ↦
        (if matched s (bundle v c p) (move (w 0) (d 0) y) (move (w 1) (d 1) y)
          (move (w 2) (d 2) y) then 1 else 0) * f y := by
  let ev (x : Bits X) (d : Fin 3 → Fin (2*t) → I) :=
    spliceEvent s v c p (fun i ↦ change w x i (d i))
  have inner (y : Bits X) : (avg fun d : Fin 3 → Fin (2*t) → I ↦
        (if matched s (bundle v c p) (move (w 0) (d 0) y) (move (w 1) (d 1) y)
          (move (w 2) (d 2) y) then 1 else 0) * f y) =
      f y * (triples s v c p (change (t:=t) w) y).card /
        (Fintype.card (Fin (2*t) → I):ℝ)^3 := by
    rw [avg_factor]
    have eq : (avg fun d ↦ if ev y d then (1:ℝ) else 0) =
        (triples s v c p (change (t:=t) w) y).card / (Fintype.card (Fin (2*t) → I):ℝ)^3 := by
      rw [avg_eq,sum_boole,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      rfl
    rw [mul_div_assoc,mul_comm (f y),← eq]
    congr 1
    apply avg_congr
    intro d
    unfold ev
    rw [splice_match]
    rfl
  simp_rw [inner]
  rw [avg_eq,← sum_div,div_right_comm,← div_mul_eq_div_div]
  rfl

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open TraceBias Finset ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {I X : Type} [Fintype X] [Fintype I]

/-- Translation by all three words leaves a test missing one direction
at each neighbor. No coordinate of the original input is fixed. -/
theorem splice_translate (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (c : ℕ → Fin 3) (p : ℕ) (w : Fin 3 → I ↪ X) (t : ℕ) (f : Bits X → ℝ) :
    spliceMean s v c p w t f = avg fun x ↦
      avg fun a : Fin (2*t) → I ↦ avg fun b ↦ avg fun d ↦
        (if matched s (bundle v c p) (move (w 1) b (move (w 2) d x))
          (move (w 0) a (move (w 2) d x)) (move (w 1) b (move (w 0) a x))
          then 1 else 0) * f (translate w x a b d) := by
  rw [splice_average,avg_swap,avg_three,← avg_out (L:=Bits X)]
  refine avg_congr fun a ↦ avg_congr fun b ↦ avg_congr fun d ↦ ?_
  rw [translate_perm w a b d]
  apply avg_congr
  intro x
  have h0 : move (w 0) (![a,b,d] 0) (translate w x a b d) =
      move (w 1) b (move (w 2) d x) := by
    change move (w 0) a (move (w 1) b (move (w 0) a (move (w 2) d x))) = _
    rw [move_comm (w 0) (w 1),move_twice]
  have h1 : move (w 1) (![a,b,d] 1) (translate w x a b d) =
      move (w 0) a (move (w 2) d x) := move_twice (w 1) b _
  have h2 : move (w 2) (![a,b,d] 2) (translate w x a b d) =
      move (w 1) b (move (w 0) a x) := by
    change move (w 2) d (move (w 1) b (move (w 0) a (move (w 2) d x))) = _
    rw [move_comm (w 2) (w 1),move_comm (w 2) (w 0),move_twice]
  simp only [h0,h1,h2]

/-- Conditional four-corner bias, squared in the last direction. -/
def rowBias (w : Fin 3 → I ↪ X) (f : Bits X → ℝ) {k : ℕ} (a d b e : Fin k → I) :=
  avg fun x ↦ (avg (corners (fun u v z ↦ f (translate w x u v z)) a d b e))^2

/-- Remove all membership and label tests in a single eighth moment. -/
theorem splice_elimination (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (c : ℕ → Fin 3) (p : ℕ) (w : Fin 3 → I ↪ X) (t : ℕ) (f : Bits X → ℝ) :
    (spliceMean s v c p w t f)^8 ≤
      avg (fun a : Fin (2*t) → I ↦ avg fun d ↦ avg fun b ↦ avg fun e ↦ rowBias w f a d b e) := by
  rw [splice_translate]
  refine (eighth_le_avg _).trans ?_
  have bound (x) := tagged_triangle s (bundle v c p)
    (fun b d : Fin (2*t) → I ↦ move (w 1) b (move (w 2) d x))
    (fun a d ↦ move (w 0) a (move (w 2) d x))
    (fun a b ↦ move (w 1) b (move (w 0) a x))
    (fun a b d ↦ f (translate w x a b d))
  refine (avg_mono bound).trans_eq ?_
  rw [avg_swap]
  apply avg_congr
  intro a
  exact (avg_out _).symm

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.ThreeReturns
open Finset TraceBias Real Program.ClockEntropy Walk
open scoped Classical
variable {I X : Type} [Fintype I] {t n : ℕ}

/-- The normalized moment majorant used for both genuine rows and independent signs. -/
def momentBound (n t : ℕ) := 2*exp (352*t:ℝ)*(16*(n:ℝ)*t)^(2*t) / (n:ℝ)^(4*t)

/-- Summing a multiplicative eigenfunction over all words factors the repeated draws. -/
theorem mean_word (w : I ↪ X) (f : Bits X → ℝ) (v : I → ℝ)
    (act : ∀ i x, f (Cube.flip (w i) x) = f x * v i) (x : Bits X) (k : ℕ) :
    (avg fun d : Fin k → I ↦ f (move w d x)) =
      f x * (∑ i, v i)^k / (Fintype.card I:ℝ)^k := by
  rw [avg_eq,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  unfold move
  rw [← paths_eq]
  congr 1
  induction k generalizing x with
  | zero => simp [paths]
  | succ k ih =>
    simp only [paths,advance,bitStep,ih,act,← sum_mul,← mul_sum,pow_succ]
    ring

/-- Conditioning on the unchanged column variables leaves an even row moment. -/
theorem mean_word_sq (w : I ↪ X) (f : Bits X → ℝ) (v : Bits X → I → ℝ)
    (unit : ∀ x, (f x)^2 = 1)
    (act : ∀ i x, f (Cube.flip (w i) x) = f x * v x i)
    (fixed : ∀ i x, v (Cube.flip (w i) x) = v x) (x : Bits X) (t : ℕ) :
    (avg fun d : Fin (2*t) → I ↦ f (move w d x))^2 =
      (∑ i, v x i)^(4*t) / (Fintype.card I:ℝ)^(4*t) := by
  have h (k) (y : Bits X) : paths (bitStep w) f k y = f y * (∑ i, v y i)^k := by
    induction k generalizing y with
    | zero => simp [paths]
    | succ k ih =>
      simp only [paths,advance,bitStep,ih,act,fixed,← sum_mul,← mul_sum,pow_succ]
      ring
  rw [avg_eq,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  unfold move
  rw [← paths_eq,h,div_pow,mul_pow,unit,one_mul,← pow_mul,← pow_mul,
    show 2*t*2 = 4*t by omega]

/-- Normalize the unscaled exponential-moment inequality. -/
theorem mean_moment {Z : Type} [Fintype Z] [Nonempty Z] (f : Z → ℝ)
    (h : (∑ z, (f z)^(4*t)) ≤ 2*Fintype.card Z*exp (352*t:ℝ)*(16*(n:ℝ)*t)^(2*t)) :
    avg (fun z ↦ (f z)^(4*t) / (n:ℝ)^(4*t)) ≤ momentBound n t := by
  rw [avg_eq,← sum_div,div_right_comm,momentBound]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

/-- The independent sign model controls exactly coincident directions. -/
theorem independent_moment (ht : 0 < t) (hn : 0 < n) :
    avg (fun z : Bits (Fin n) ↦ (∑ i, parity (z i))^(4*t) / (n:ℝ)^(4*t)) ≤
      momentBound n t := by
  have actions : Bias.Toggles (counting (Bits (Fin n))) id := by
    intro i
    let e := Function.Involutive.toPerm _ (Cube.flip_flip i)
    refine ⟨Cube.flip i,fun f ↦ Equiv.sum_comp e f,?_,?_⟩
    · intro x; simp [Cube.flip]
    · intro x j h; simp [Cube.flip,h.ne']
  let x := √((t:ℝ)/n)
  have xp : 0 < x := by unfold x; positivity
  have xx : x^2 = (t:ℝ)/n := sq_sqrt (by positivity)
  have h := pivot_moment _ actions x
  have h' := pivot_moment _ actions (-x)
  rw [neg_sq] at h'
  have bound := even_power xp (by omega : 0 < 4*t)
    (fun z : Bits (Fin n) ↦ ∑ i, parity (z i)) h h'
  rw [show 4*t=2*(2*t) by omega,pow_mul] at bound
  have sq : (((2*(2*t):ℕ):ℝ)/x)^2 = 16*(n:ℝ)*t := by
    rw [div_pow,xx]
    push_cast
    field_simp
    ring
  rw [sq,show 2*(2*t)=4*t by omega,xx,mul_div_cancel₀ _ (by positivity)] at bound
  apply mean_moment (fun z : Bits (Fin n) ↦ ∑ i, parity (z i))
  exact bound.trans (by gcongr; linarith [Nat.cast_nonneg (α:=ℝ) t])

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open TraceBias Finset Walk Program.ClockEntropy
open scoped Classical
variable {I X : Type} [Fintype I] {k t n : ℕ}

/-- Walsh test on the bits seen by a single pool. -/
def walsh (x z : Bits I) := ∏ i, parity (x i && z i)

/-- A Walsh character has square one. -/
theorem walsh_sq (x z : Bits I) : walsh x z ^ 2 = 1 := by
  simp [walsh,← prod_pow,parity_squared]

/-- The Walsh pairing is symmetric. -/
theorem walsh_symm (x z : Bits I) : walsh x z = walsh z x := by
  simp [walsh,Bool.and_comm]

/-- A bit flip changes the Walsh character by the sign at that bit. -/
theorem walsh_shift (i : I) (x z : Bits I) :
    walsh (Cube.flip i x) z = walsh x z * parity (z i) := by
  unfold walsh
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _
    (fun j ↦ parity (x j && z j)) (mem_univ i)]
  have e : (∏ j ∈ univ.erase i, parity (Cube.flip i x j && z j)) =
      ∏ j ∈ univ.erase i, parity (x j && z j) :=
    prod_congr rfl fun j hj ↦ by rw [show Cube.flip i x j = x j by
      simp [Cube.flip,(mem_erase.mp hj).1]]
  rw [e,show parity (Cube.flip i x i && z i) = parity (x i && z i) * parity (z i) by
    simp only [Cube.flip]
    cases x i <;> cases z i <;> norm_num [parity]]
  ring

/-- Walsh orthogonality detects equality of two directions including all repetitions. -/
theorem walsh_pair [DecidableEq I] (x y : Bits I) :
    avg (fun z ↦ walsh x z * walsh y z) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst x
    simp [← pow_two,walsh_sq,avg_const]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let e := Function.Involutive.toPerm _ (Cube.flip_flip i)
  let f (z : Bits I) := walsh x z * walsh y z
  have neg (z) : f (e z) = -1 * f z := by
    change walsh x (Cube.flip i z) * walsh y (Cube.flip i z) = -1 * _
    have u : parity (x i)*parity (y i) = -1 := by
      cases a : x i <;> cases b : y i <;> norm_num [parity] <;> simp [a,b] at hi
    rw [walsh_symm x,walsh_symm y,walsh_shift,walsh_shift,walsh_symm z x,walsh_symm z y,
      ← u]
    unfold f
    ring
  have eq : avg (fun z ↦ f (e z)) = avg f := av_relabel e f
  simp_rw [neg,avg_mul] at eq
  change avg f = 0
  linarith

omit [Fintype I] in
/-- Odd multiplicities on the pool. -/
def direction (w : I ↪ X) (a : Fin k → I) : Bits I :=
  move w a (fun _ ↦ false) ∘ w

omit [Fintype I] in
/-- Pullback along an embedding carries a flip to its preimage. -/
theorem pull_flip (w : I ↪ X) (x : Bits X) (i : I) :
    Cube.flip (w i) x ∘ w = Cube.flip i (x ∘ w) := by
  funext j
  simp [Cube.flip,w.injective.eq_iff]

/-- The second moment counts pairs having equal images. -/
theorem collision_identity [DecidableEq I] {A : Type} [Fintype A] (f : A → Bits I) :
    (avg fun a ↦ avg fun d ↦ if f a = f d then (1:ℝ) else 0) =
      avg (fun z ↦ (avg fun a ↦ walsh (f a) z)^2) := by
  simp_rw [← walsh_pair,avg_square]
  rw [avg_swap (A:=Bits I)]
  apply avg_congr
  intro a
  rw [avg_swap]

/-- Pairing of two independently sampled 2t-step directions, with no
replacement of their law by a uniform subset. -/
theorem coincidence (w : Fin n ↪ X) (ht : 0 < t) (hn : 0 < n) :
    (avg fun a : Fin (2*t) → Fin n ↦ avg fun d : Fin (2*t) → Fin n ↦
      if direction w a = direction w d then (1:ℝ) else 0) ≤ momentBound n t := by
  have eq (z : Bits (Fin n)) :
      (avg fun a : Fin (2*t) → Fin n ↦ walsh (direction w a) z)^2 =
        (∑ i, parity (z i))^(4*t) / (n:ℝ)^(4*t) := by
    have a := mean_word_sq w (fun x ↦ walsh (x ∘ w) z) (fun _ i ↦ parity (z i))
      (fun x ↦ walsh_sq _ _) (fun i x ↦ by rw [pull_flip,walsh_shift]) (fun _ _ ↦ rfl)
      (fun _ ↦ false) t
    rw [Fintype.card_fin] at a
    exact a
  rw [collision_identity]
  exact (avg_congr eq).trans_le (independent_moment ht hn)

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns.Walk
open TraceBias Finset
open scoped Classical
variable {I X : Type} {k : ℕ}

/-- The displacement of a word is independent of its starting point. -/
theorem displacement (w : I ↪ X) (a : Fin k → I) (x : Bits X) (j : X) :
    move w a x j = (x j ^^ move w a (fun _ ↦ false) j) := by
  induction k generalizing x with
  | zero => simp [move,endpoint]
  | succ k ih =>
    change move w (Fin.tail a) (Cube.flip (w (a 0)) x) j =
      (x j ^^ move w (Fin.tail a) (Cube.flip (w (a 0)) (fun _ ↦ false)) j)
    rw [ih,ih (Fin.tail a) (Cube.flip _ _)]
    by_cases h : j = w (a 0) <;> simp [Cube.flip,h]

/-- Only letters present in the word can have odd multiplicity. -/
theorem drawn (w : I ↪ X) (a : Fin k → I) (x : Bits X) {j : X}
    (h : move w a x j ≠ x j) : ∃ i, w (a i) = j := by
  induction k generalizing x with
  | zero => exact (h rfl).elim
  | succ k ih =>
    by_cases e : w (a 0) = j
    · exact ⟨0,e⟩
    have d : Cube.flip (w (a 0)) x j = x j := by simp [Cube.flip,Ne.symm e]
    obtain ⟨i,hi⟩ := ih (Fin.tail a) (Cube.flip (w (a 0)) x) (fun eq ↦ h (eq.trans d))
    exact ⟨i.succ,hi⟩

end Branching.ThreeReturns.Walk

namespace Branching.Program.Family.Chart
open TraceBias Finset ThreeReturns ThreeReturns.Walk Rename
open scoped Classical
variable {N k : ℕ} {K I : Type} (C : Chart N K)

/-- Actual odd direction in the order of the prefix block. -/
def oddDir (w : I ↪ Fin N) (a : Fin k → I) : C.parts.Dir :=
  ⟨C.parts.u.filter (extend C.point (move w a (fun _ ↦ false))), List.filter_sublist⟩

/-- A coordinate belongs to the odd set precisely when its direction bit is set. -/
theorem odd_mem (w : I ↪ Fin N) (a : Fin k → I)
    (inside : ∀ i, C.point (w i) ∈ C.parts.u) (j : I) :
    C.point (w j) ∈ (C.oddDir w a).val ↔ direction w a j = true := by
  simp [oddDir,inside,extend_on (f:=C.point) (fun e ↦ C.inj e),direction]

/-- Each coordinate of odd multiplicity occurs in the sampled string. -/
theorem odd_drawn (w : I ↪ Fin N) (a : Fin k → I) {y : K}
    (h : y ∈ (C.oddDir w a).val) : ∃ i, C.point (w (a i)) = y := by
  have pos := (List.mem_filter.mp h).2
  change extend C.point (move w a (fun _ ↦ false)) y = true at pos
  simp only [extend,decide_eq_true_eq] at pos
  obtain ⟨j,rfl,e⟩ := pos
  obtain ⟨i,rfl⟩ := drawn w a (fun _ ↦ false) (j:=j) (by rw [e]; decide)
  exact ⟨i,rfl⟩

/-- The odd set contains at most as many coordinates as the string has draws. -/
theorem odd_length (w : I ↪ Fin N) (a : Fin k → I) : (C.oddDir w a).val.length ≤ k := by
  let d := C.oddDir w a
  have h : d.val.toFinset ⊆ univ.image (fun j ↦ C.point (w (a j))) := by
    intro y hy
    obtain ⟨i,rfl⟩ := C.odd_drawn w a (List.mem_toFinset.mp hy)
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  rw [← List.toFinset_card_of_nodup (d.property.nodup C.parts.hu)]
  exact (card_le_card h).trans (card_image_le.trans (by simp))

/-- Agreement between the literal bit walk and the chart displacement. -/
theorem extend_move (w : I ↪ Fin N) (a : Fin k → I)
    (inside : ∀ i, C.point (w i) ∈ C.parts.u) (x : Bits (Fin N)) :
    extend C.point (move w a x) =
        turnList (C.oddDir w a).val (fun _ ↦ true) (extend C.point x) := by
  funext y
  by_cases h : ∃ j, C.point j = y
  · obtain ⟨j,rfl⟩ := h
    rw [extend_on (f:=C.point) (fun e ↦ C.inj e),displacement]
    by_cases e : ∃ i, w i = j
    · obtain ⟨i,rfl⟩ := e
      simp [turnList,C.odd_mem w a inside,extend_on (f:=C.point) (fun e ↦ C.inj e),direction]
      cases move w a (fun _ ↦ false) (w i) <;> simp
    have miss : C.point j ∉ (C.oddDir w a).val := by
      intro h
      obtain ⟨i,hi⟩ := C.odd_drawn w a h
      exact e ⟨a i,C.inj hi⟩
    have no : move w a (fun _ ↦ false) j = false := by
      by_contra ne
      obtain ⟨i,hi⟩ := drawn w a (fun _ ↦ false) (j:=j) ne
      exact e ⟨a i,hi⟩
    simp [turnList,miss,no,extend_on (f:=C.point) (fun e ↦ C.inj e)]
  have miss : y ∉ (C.oddDir w a).val := by
    intro e
    obtain ⟨i,hi⟩ := C.odd_drawn w a e
    exact h ⟨w (a i),hi⟩
  rw [turnList_off _ _ _ _ miss,extend_off h,extend_off h]

end Branching.Program.Family.Chart
end

noncomputable section
namespace Branching.TraceBias.Pole
open scoped Classical
variable {K : Type}

/-- Membership in the list symmetric difference, for distinct entries. -/
theorem delta_member {p q : List K} (hp : p.Nodup) (hq : q.Nodup) (v : K) :
    v ∈ delta p q ↔ ¬ (v ∈ p ↔ v ∈ q) := by
  induction p with
  | nil => simp [delta]
  | cons i p ih =>
    obtain ⟨out,hp⟩ := List.nodup_cons.mp hp
    have nd := delta_nodup p q hq
    rw [delta]
    by_cases e : v = i
    · subst v
      have same : i ∈ delta p q ↔ i ∈ q := by simpa [out] using ih hp
      unfold toggle
      split <;> simp_all [nd.mem_erase_iff]
    have eq : v ∈ toggle i (delta p q) ↔ v ∈ delta p q := by
      unfold toggle
      split <;> simp [nd.mem_erase_iff,e]
    simpa [e] using eq.trans (ih hp)

/-- Distinct pools prevent cancellation of a nonempty odd direction. -/
theorem delta_separated {p q : List K} (hp : p.Nodup) (hq : q.Nodup) (ne : p ≠ [])
    (dis : ∀ i ∈ p, i ∉ q) : delta p q ≠ [] := by
  obtain ⟨i,h⟩ := List.exists_mem_of_ne_nil _ ne
  have e := (delta_member hp hq i).mpr (fun b ↦ dis i h (b.mp h))
  exact List.ne_nil_of_mem e

end Branching.TraceBias.Pole

namespace Branching.Program.Family
open TraceBias Finset ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {K : Type} {N n k : ℕ}

/-- The two prefix pools and an enumeration of the row block. -/
structure Pools (C : Chart N K) (n : ℕ) where
  w : Fin 3 → Fin n ↪ Fin N
  apart : ∀ i j, i ≠ j → ∀ a b, w i a ≠ w j b
  first : ∀ i, C.point (w 0 i) ∈ C.parts.u
  second : ∀ i, C.point (w 1 i) ∈ C.parts.u
  rows : ∀ i, C.point (w 2 i) ∈ C.parts.y
  count : C.parts.y.length = n

/-- A contiguous pool in the actual input. -/
def window (r : ℕ) (h : r+n ≤ N) : Fin n ↪ Fin N :=
  ⟨fun i ↦ ⟨r+i.val,by omega⟩,fun i j e ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

/-- The prefix window lies in the first input block. -/
theorem Chart.prefix_pool (C : Chart N K) {r : ℕ} (h : r+n ≤ N)
    (cap : r+n ≤ N-2*(N/5)) (i : Fin n) : C.point (window r h i) ∈ C.parts.u := by
  have b : r+i.val < C.parts.u.length := by rw [C.row_count]; omega
  refine List.mem_iff_getElem.mpr ⟨_,b,?_⟩
  simp only [Chart.parts,Chart.rows,Chart.list,List.getElem_take,List.getElem_map,
    List.getElem_finRange] at b ⊢
  rfl

/-- The row window lies in the row block. -/
theorem Chart.row_pool (C : Chart N K) (i : Fin (N/5)) :
    C.point (window (N-2*(N/5)) (by omega) i) ∈ C.parts.y := by
  have b : i.val < C.parts.y.length := by rw [C.left_count]; omega
  refine List.mem_iff_getElem.mpr ⟨_,b,?_⟩
  simp only [Chart.parts,Chart.left,Chart.rest,Chart.list,List.getElem_take,List.getElem_drop,
    List.getElem_map,List.getElem_finRange] at b ⊢
  rfl

/-- The canonical disjoint allocation uses n = floor(N/5). -/
def Chart.pools (C : Chart N K) : Pools C (N/5) where
  w := ![window 0 (by omega),window (N/5) (by omega),window (N-2*(N/5)) (by omega)]
  apart := by
    intro i j h a b eq
    fin_cases i <;> fin_cases j <;> try exact h rfl
    all_goals have e := congrArg Fin.val eq
    · change 0+a.val = N/5+b.val at e; omega
    · change 0+a.val = N-2*(N/5)+b.val at e; omega
    · change N/5+a.val = 0+b.val at e; omega
    · change N/5+a.val = N-2*(N/5)+b.val at e; omega
    · change N-2*(N/5)+a.val = 0+b.val at e; omega
    · change N-2*(N/5)+a.val = N/5+b.val at e; omega
  first := C.prefix_pool (r:=0) (by omega) (by omega)
  second := C.prefix_pool (r:=N/5) (by omega) (by omega)
  rows := C.row_pool
  count := C.left_count

end Branching.Program.Family
end

noncomputable section
namespace Branching.Program.Family.Chart
open TraceBias TraceBias.Block Finset ThreeReturns ThreeReturns.Walk Rename
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] {N : ℕ} (C : Chart N K)
    (per : ∀ x : K, x^(2^degree N) = x)

omit [CharP K 2] [Field K] in
/-- Extending to field indices commutes with a flip at an embedded coordinate. -/
theorem extend_flip (x : Bits (Fin N)) (j : Fin N) :
    extend C.point (Cube.flip j x) = Cube.flip (C.point j) (extend C.point x) :=
  (extend_turn (f:=C.point) (fun h ↦ C.inj h) j true x).symm

/-- Sign of the mixed difference on a literal chart input. -/
def mixedSign (w : K → K) (x : Bits (Fin N)) :=
  parity (tr (degree N) (C.parts.interaction w (extend C.point x)))

/-- Row character evaluated on the column block of the input. -/
def rowBit (w : K → K) (x : Bits (Fin N)) (i : K) :=
  tr (degree N) (w i * poles C.parts.z (extend C.point x) i)

include per in
/-- Changing a row bit multiplies the mixed sign by its row character. -/
theorem mixed_move (w : K → K) (x : Bits (Fin N)) {j : Fin N}
    (mem : C.point j ∈ C.parts.y) :
    C.mixedSign w (Cube.flip j x) = C.mixedSign w x * parity (C.rowBit w x (C.point j)) := by
  have flip (y : Bits K) :
      Cube.flip (C.point j) y = turnList [C.point j] (fun _ ↦ true) y := by
    funext k
    simp [Cube.flip,turnList]
  unfold mixedSign rowBit
  rw [extend_flip,flip,C.parts.row_change _ (List.singleton_sublist.mpr mem),tr_add per,parity_xor]
  simp [linear]

omit [CharP K 2] in
/-- The row coefficient is independent of the row input bits. -/
theorem row_invariant (w : K → K) (x : Bits (Fin N)) {j : Fin N}
    (mem : C.point j ∈ C.parts.y) : C.rowBit w (Cube.flip j x) = C.rowBit w x := by
  funext i
  unfold rowBit
  rw [extend_flip]
  have e : poles C.parts.z (Cube.flip (C.point j) (extend C.point x)) i =
      poles C.parts.z (extend C.point x) i := by
    apply linear_congr _ _ _ _ _ (fun _ _ ↦ rfl)
    intro k hk
    simp [Cube.flip,show k ≠ C.point j by rintro rfl; exact C.parts.yz _ mem hk]
  rw [e]

include per in
/-- Realize every column translation by flipping its actual bit in the full input. -/
theorem column_action (w : K → K) (k : K) (hk : k ∈ C.parts.z.toFinset) :
    ∃ u : Equiv.Perm (Bits (Fin N)), ∀ x i, i ∈ C.parts.y.toFinset →
      C.rowBit w (u x) i = (C.rowBit w x i ^^ tr (degree N) (w i/(i+k))) := by
  have pos := List.mem_toFinset.mp hk
  have inc : k ∈ (List.finRange N).map C.point := C.parts.az pos
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp inc
  refine ⟨Function.Involutive.toPerm _ (Cube.flip_flip j),fun x i _ ↦ ?_⟩
  have step (y : Bits K) : poles C.parts.z (Cube.flip (C.point j) y) i =
      poles C.parts.z y i + 1/(i+C.point j) := by
    rw [show Cube.flip (C.point j) y = UnitRow.flip (C.point j) y by
      funext a; by_cases e : a = C.point j <;> simp [UnitRow.flip,Cube.flip,e]]
    exact UnitRow.change_pole (fun t : K ↦ t) i (C.point j) y C.parts.hz pos
  change C.rowBit w (Cube.flip j x) _ = _
  unfold rowBit
  rw [extend_flip,step,mul_add,tr_add per,← mul_div_assoc,mul_one]

end Branching.Program.Family.Chart
end

noncomputable section
namespace Branching.Program.Family.Pools
open TraceBias TraceBias.Block Finset ThreeReturns ThreeReturns.Walk Rename
open scoped Classical
variable {K : Type} {N n k : ℕ} {C : Chart N K} (W : Pools C n)

/-- Both sampled copies of the first two directions. -/
def four (a d b e : Fin k → Fin n) : C.parts.Four :=
  ((C.oddDir (W.w 1) b,C.oddDir (W.w 1) e),(C.oddDir (W.w 0) a,C.oddDir (W.w 0) d))

/-- Displacement of both copies in a single prefix pool. -/
def paired (i : Fin 3) (a d : Fin k → Fin n) :=
  Pole.delta (C.oddDir (W.w i) a).val (C.oddDir (W.w i) d).val

/-- The difference list for a pair of strings has no repetitions. -/
theorem paired_nodup (i : Fin 3) (a d : Fin k → Fin n) : (W.paired i a d).Nodup :=
  Pole.delta_nodup _ _ ((C.oddDir _ d).property.nodup C.parts.hu)

/-- The length of the difference list is bounded by the two string lengths. -/
theorem paired_length (i : Fin 3) (a d : Fin k → Fin n) : (W.paired i a d).length ≤ 2*k := by
  refine (Pole.delta_length _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add (C.odd_length _ _) (C.odd_length _ _)

/-- Each letter of a paired list lies in its pool. -/
theorem paired_letter (i : Fin 3) (a d : Fin k → Fin n) {y : K}
    (mem : y ∈ W.paired i a d) : ∃ j, C.point (W.w i j) = y := by
  by_contra no
  have out (v : Fin k → Fin n) : y ∉ (C.oddDir (W.w i) v).val := by
    intro h
    obtain ⟨j,e⟩ := C.odd_drawn _ _ h
    exact no ⟨v j,e⟩
  exact Pole.delta_out (out a) (out d) mem

/-- A paired prefix list stays in the first block. -/
theorem paired_prefix (i : Fin 3) (a d : Fin k → Fin n) {y : K}
    (mem : y ∈ W.paired i a d) : y ∈ C.parts.u := by
  by_contra h
  have off (v : Fin k → Fin n) : y ∉ (C.oddDir (W.w i) v).val :=
    fun e ↦ h ((C.oddDir _ _).property.subset e)
  exact Pole.delta_out (off a) (off d) mem

/-- Different direction vectors have a nonempty difference list. -/
theorem paired_nonempty {i : Fin 3} (inside : ∀ j, C.point (W.w i j) ∈ C.parts.u)
    {a d : Fin k → Fin n} (ne : direction (W.w i) a ≠ direction (W.w i) d) :
    W.paired i a d ≠ [] := by
  obtain ⟨j,h⟩ := Function.ne_iff.mp ne
  have e := Pole.delta_member ((C.oddDir (W.w i) a).property.nodup C.parts.hu)
    ((C.oddDir (W.w i) d).property.nodup C.parts.hu) (C.point (W.w i j))
  rw [C.odd_mem _ _ inside,C.odd_mem _ _ inside] at e
  apply List.ne_nil_of_mem (e.mpr ?_)
  intro same
  exact h (Bool.eq_iff_iff.mpr same)

/-- The two prefix pools give disjoint difference lists. -/
theorem paired_disjoint (a d b e : Fin k → Fin n) :
    ∀ y ∈ W.paired 0 a d, y ∉ W.paired 1 b e := by
  intro y hy hz
  obtain ⟨i,hi⟩ := W.paired_letter _ _ _ hy
  obtain ⟨j,hj⟩ := W.paired_letter _ _ _ hz
  exact W.apart _ _ (by decide : (0:Fin 3) ≠ 1) i j (C.inj (hi.trans hj.symm))

variable [Field K] [CharP K 2]

/-- The chart evaluation has the prescribed sign at either target bit. -/
def targetSign (C : Chart N K) (u : Bool) (x : Bits (Fin N)) : ℝ :=
  if C.bit x = u then 1 else -1

omit [CharP K 2] in
/-- The target sign is the product of the target parity and the computed sign. -/
theorem target_eq (u : Bool) (x : Bits (Fin N)) :
    targetSign C u x = parity u * parity (C.bit x) := by
  unfold targetSign
  cases u <;> cases C.bit x <;> norm_num [parity]

/-- Transfer the algebraic product identity to the four corners of the
original Boolean input. The two remaining directions are the paired words. -/
theorem mixed_corners (per : ∀ x : K, x^(2^degree N) = x)
    (u : Bool) (a d b e z : Fin k → Fin n) (x : Bits (Fin N)) :
    corners (fun r s l ↦ targetSign C u (translate W.w x r s l)) a d b e z =
      C.mixedSign (Pole.weight (W.paired 0 a d) (W.paired 1 b e)) (move (W.w 2) z x) := by
  let y := move (W.w 2) z x
  have chart (r s : Fin k → Fin n) :
      C.bit (translate W.w x r s z) = C.parts.output (degree N)
        (C.parts.shifted (C.oddDir (W.w 0) r) (C.oddDir (W.w 1) s) (extend C.point y)) := by
    unfold translate Chart.bit
    rw [C.extend_move _ _ W.second,C.extend_move _ _ W.first]
    rfl
  have sig (v : Bool) : (Polar.sign v : ℝ) = parity v := by cases v <;> norm_num [Polar.sign,parity]
  have a₀ := congrArg (fun q : ℚ ↦ (q:ℝ))
    (C.parts.product_eq per (W.four a d b e) (extend C.point y))
  simp only [Parts.product,Record.four,Record.corner,Parts.amplitude,Rat.cast_mul,sig] at a₀
  refine Eq.trans ?_ a₀
  simp only [corners,target_eq,chart,four]
  have h (r s : ℝ) : parity u * r * (parity u * s) = r * s := by
    rw [mul_mul_mul_comm,← pow_two,parity_squared,one_mul]
  rw [h,h]

end Branching.Program.Family.Pools
end

noncomputable section
namespace Branching.Program.Family.Pools
open TraceBias TraceBias.Block Finset ThreeReturns ThreeReturns.Walk Witness.Graph
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] {N n t : ℕ} {C : Chart N K}
    (W : Pools C n) (per : ∀ x : K, x^(2^degree N) = x)

omit [Field K] [CharP K 2] in
/-- The third pool exhausts the row set. -/
theorem row_set : univ.image (fun i ↦ C.point (W.w 2 i)) = C.parts.y.toFinset := by
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact List.mem_toFinset.mpr (W.rows i)
  rw [List.toFinset_card_of_nodup C.parts.hy,W.count,
    card_image_of_injective (f:=fun j ↦ C.point (W.w 2 j)) _
        (C.inj.comp (W.w 2).injective),card_univ,Fintype.card_fin]

/-- The average is unchanged by the choice of enumeration. -/
theorem avg_ext {A : Type} {i j : Fintype A} {f g : A → ℝ}
    (e : ∀ a, f a = g a) : @avg _ i f = @avg _ j g := by
  cases Subsingleton.elim i j
  exact avg_congr e

include per in
/-- An exact identity on all four sampled prefix words, including collisions. -/
theorem row_identity (u : Bool) (a d b e : Fin (2*t) → Fin n) :
    let w := Pole.weight (W.paired 0 a d) (W.paired 1 b e)
    rowBias W.w (targetSign C u) a d b e = avg (fun x ↦
      (∑ i ∈ C.parts.y.toFinset, parity (C.rowBit w x i))^(4*t) / (n:ℝ)^(4*t)) := by
  intro w
  unfold rowBias
  apply avg_ext
  intro x
  have eq := mean_word_sq (W.w 2) (C.mixedSign w)
    (fun y j ↦ parity (C.rowBit w y (C.point (W.w 2 j))))
    (fun _ ↦ parity_squared _) (fun i y ↦ C.mixed_move per w y (W.rows i))
    (fun i y ↦ by rw [C.row_invariant w y (W.rows i)]) x t
  rw [Fintype.card_fin] at eq
  have sum : (∑ i ∈ C.parts.y.toFinset, parity (C.rowBit w x i)) =
      ∑ j, parity (C.rowBit w x (C.point (W.w 2 j))) := by
    rw [← W.row_set,sum_image (g:=fun j ↦ C.point (W.w 2 j)) (C.inj.comp (W.w 2).injective).injOn]
  rw [sum,← eq]
  exact congrArg (fun y : ℝ ↦ y^2) (avg_congr fun z ↦ W.mixed_corners per u a d b e z x)

/-- At most 16t rows have vanishing weights on distinct directions. -/
theorem dead_rows (a d b e : Fin (2*t) → Fin n)
    (u : direction (W.w 0) a ≠ direction (W.w 0) d)
    (v : direction (W.w 1) b ≠ direction (W.w 1) e) :
    (C.parts.y.toFinset.filter fun i ↦
      Pole.weight (W.paired 0 a d) (W.paired 1 b e) i = 0).card ≤ 16*t := by
  let p := W.paired 0 a d
  let q := W.paired 1 b e
  have hp := W.paired_nodup 0 a d
  have hq := W.paired_nodup 1 b e
  have np := W.paired_nonempty W.first u
  have nq := W.paired_nonempty W.second v
  have nd := Pole.delta_separated hp hq np (W.paired_disjoint a d b e)
  obtain ⟨l,sub,good,len⟩ := Pole.live_rows p q C.parts.y hp hq np nq nd C.parts.hy
    (fun i hi ↦ ⟨fun h ↦ C.parts.yu _ hi (W.paired_prefix _ _ _ h),
      fun h ↦ C.parts.yu _ hi (W.paired_prefix _ _ _ h)⟩)
  have is : l.toFinset ⊆ C.parts.y.toFinset.filter (fun i ↦ Pole.weight p q i ≠ 0) := by
    intro i hi
    have e := List.mem_toFinset.mp hi
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (sub.subset e),good i e⟩
  have count := card_le_card is
  rw [List.toFinset_card_of_nodup (sub.nodup C.parts.hy)] at count
  have eq : (C.parts.y.toFinset.filter fun i ↦ Pole.weight p q i = 0).card +
      (C.parts.y.toFinset.filter fun i ↦ Pole.weight p q i ≠ 0).card = C.parts.y.toFinset.card :=
    card_filter_add_card_filter_not (fun i ↦ Pole.weight p q i = 0)
  rw [List.toFinset_card_of_nodup C.parts.hy] at eq
  have lp : p.length ≤ 2*(2*t) := W.paired_length _ _ _
  have lq : q.length ≤ 2*(2*t) := W.paired_length _ _ _
  change (C.parts.y.toFinset.filter fun i ↦ Pole.weight p q i = 0).card ≤ 16*t
  omega

include per in
/-- On noncoincident directions the moment is taken over the actual
inputs of the branching program, without a rank assumption. -/
theorem row_bound (hn : 5 ≤ N) (ht : 0 < t) (tn : t ≤ n)
    (u : Bool) (a d b e : Fin (2*t) → Fin n)
    (p : direction (W.w 0) a ≠ direction (W.w 0) d)
    (q : direction (W.w 1) b ≠ direction (W.w 1) e) :
    rowBias W.w (targetSign C u) a d b e ≤ momentBound n t := by
  let w := Pole.weight (W.paired 0 a d) (W.paired 1 b e)
  have y : C.parts.y.toFinset.card = n := by rw [List.toFinset_card_of_nodup C.parts.hy,W.count]
  have z : C.parts.z.toFinset.card = N/5 := by
    rw [List.toFinset_card_of_nodup C.parts.hz,C.right_count]
  have same : n = N/5 := W.count.symm.trans C.left_count
  have sep : Disjoint C.parts.y.toFinset C.parts.z.toFinset :=
    disjoint_left.mpr fun i hi hz ↦
      C.parts.yz _ (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hz)
  have a₀ := trace_moment per (C.rowBit w) w _ _ sep (by omega)
    (by have := needed N; omega) (by rw [y,same]; exact room hn)
    (C.column_action per w) ht (by omega) (W.dead_rows a d b e p q)
  rw [y] at a₀
  rw [W.row_identity per]
  exact mean_moment (fun x ↦ ∑ i ∈ C.parts.y.toFinset, parity (C.rowBit w x i)) a₀

end Branching.Program.Family.Pools
end

noncomputable section
namespace Branching.Program.Family.Pools
open TraceBias Finset ThreeReturns ThreeReturns.Walk Witness.Graph
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] {N n t : ℕ} {C : Chart N K}
    (W : Pools C n) (per : ∀ x : K, x^(2^degree N) = x)

omit [CharP K 2] in
/-- The row bias is at most one. -/
theorem row_cap (hn : 0 < n) (u : Bool) (a d b e : Fin (2*t) → Fin n) :
    rowBias W.w (targetSign C u) a d b e ≤ 1 := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have val (x) : targetSign C u x ^ 2 = 1 := by unfold targetSign; split <;> norm_num
  unfold rowBias
  refine le_trans (le_of_eq (avg_ext (j:=inferInstance) (fun _ ↦ rfl))) ?_
  apply avg_bound
  intro x
  refine (square_le_avg _).trans (avg_bound fun z ↦ ?_)
  simp only [corners,mul_pow,val,mul_one,le_refl]

include per in
/-- The row estimate only needs separate allowances for the first two coincidences. -/
theorem all_rows (hn : 5 ≤ N) (ht : 0 < t) (tn : t ≤ n)
    (u : Bool) (a d b e : Fin (2*t) → Fin n) :
    rowBias W.w (targetSign C u) a d b e ≤
      (if direction (W.w 0) a = direction (W.w 0) d then 1 else 0) +
      (if direction (W.w 1) b = direction (W.w 1) e then 1 else 0) + momentBound n t := by
  have low : 0 ≤ momentBound n t := by unfold momentBound; positivity
  have top := W.row_cap (ht.trans_le tn) u a d b e
  split_ifs with h k k
  · linarith
  · linarith
  · linarith
  simpa using W.row_bound per hn ht tn u a d b e h k

include per in
/-- The two coincidences and the row contribution have the same majorant.
Neither a rank estimate nor a bias estimate is assumed of the chosen directions. -/
theorem cancellation (hn : 5 ≤ N) (ht : 0 < t) (tn : t ≤ n) (u : Bool)
    (A : Finset (Bits (Fin N))) (v : Bits (Fin N) → ℕ → Witness.Word (Fin N))
    (c : ℕ → Fin 3) (p : ℕ) :
    spliceMean A v c p W.w t (targetSign C u) ^ 8 ≤ 3 * momentBound n t := by
  have np := ht.trans_le tn
  have : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  refine (splice_elimination A v c p W.w t (targetSign C u)).trans ?_
  refine (avg_mono fun a ↦ avg_mono fun d ↦ avg_mono fun b ↦ avg_mono fun e ↦
    W.all_rows per hn ht tn u a d b e).trans ?_
  simp only [avg_add,avg_const]
  have p₀ := coincidence (W.w 0) ht np
  have p₁ := coincidence (W.w 1) ht np
  linarith only [p₀,p₁]

end Branching.Program.Family.Pools

namespace Branching.Program.Family.Canonical
open TraceBias ThreeReturns Witness.Graph
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo

/-- Actual three pools, without any postulated finite-field data. -/
def threePools (N : ℕ) := (table N).pools.w

/-- Finite eighth-moment bound for the canonical function on N labeled bits. -/
theorem splice_bound {N t : ℕ} (hn : 5 ≤ N) (ht : 0 < t) (tn : t ≤ N/5) (u : Bool)
    (A : Finset (Bits (Fin N))) (v : Bits (Fin N) → ℕ → Witness.Word (Fin N))
    (c : ℕ → Fin 3) (p : ℕ) :
    spliceMean A v c p (threePools N) t (fun x ↦ if quartic N x = u then 1 else -1) ^ 8 ≤
      3 * momentBound (N/5) t := by
  rw [formula hn]
  exact (table N).pools.cancellation (UnitRow.periodic N) hn ht tn u A v c p

end Branching.Program.Family.Canonical
end
