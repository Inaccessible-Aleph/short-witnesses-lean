import MatchingPairs

/-!
# Extracting a single uniform set of flips

In the general ordered-label problem a difference need not split into two
disjoint directions. Charge a separated pair directly to its unique difference.
The incidence identity pays at most 2^j at layer j and at most another 2^j
for the choice of a common distance. This does not condition on parity.
-/
namespace Branching.Program.Information.Invisible
open TraceBias Certificate Logarithm Sample Color Branching.Program.Dyadic Witness.Graph
open scoped Classical

variable {K I : Type} {s t j p k : Nat} {x y : Bits K} {us : List K}
variable {ls : List (Bits K)}

noncomputable def changeBits (x : Bits K) (C : List K) : Bits K :=
  fun i ↦ if i ∈ C then !(x i) else x i

theorem recover_change (off : Outside us y x) : changeBits x (diffs us x y) = y := by
  funext i
  by_cases a : i ∈ us
  · simp only [changeBits,in_diffs,a,true_and]
    cases h : x i <;> cases e : y i <;> simp
  · simp only [changeBits,in_diffs,a,false_and,ite_false,off i a]

/-- Total success over inputs, with the independent uniform layer already averaged. -/
noncomputable def successes (us : List K) (ls : List (Bits K))
    (R : Bits K → Bits K → Prop) (s : Nat) :=
  Mass.count ls fun x ↦ layer us s fun C ↦ ind (R x (changeBits x C))

theorem successes_nn (us : List K) (ls : List (Bits K)) (R : Bits K → Bits K → Prop)
    (s : Nat) : 0 ≤ successes us ls R s :=
  (Mass.count ls).nonneg fun _ ↦ (layer us s).nonneg fun _ ↦ ind_pos _

private theorem subcount {X : Type} {a b : List X} (sub : a.Sublist b)
    (f : X → Rat) (nn : ∀ x, 0 ≤ f x) : Mass.count a f ≤ Mass.count b f := by
  induction sub with
  | slnil => exact Rat.le_refl
  | cons i h ih => rw [Mass.count_cons]; have := nn i; grind
  | cons_cons i h ih =>
    rw [Mass.count_cons,Mass.count_cons]
    exact sum_mono Rat.le_refl ih

theorem promote {Ω : List (Bits K)} {R S : Bits K → Bits K → Prop} (sub : ls.Sublist Ω)
    (ok : ∀ x ∈ ls, ∀ y, R x y → S x y) (s : Nat) :
    successes us ls R s ≤ successes us Ω S s := by
  unfold successes
  apply Rat.le_trans _ (subcount sub _ (fun _ ↦ (layer _ _).nonneg fun _ ↦ ind_pos _))
  exact count_le _ _ _ fun x hx ↦ (layer _ _).mono _ _ fun _ ↦ ind_mono (ok x hx _)

def band (j t : Nat) := (List.range (j+1)).filter fun s ↦ decide (2*t ≤ s)

theorem in_band : s ∈ band j t ↔ 2*t ≤ s ∧ s ≤ j := by
  simp [band]
  omega

theorem band_le (j t : Nat) : card (band j t) ≤ big j := by
  rw [big_cast]
  have e : (band j t).length ≤ j+1 := by
    apply Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl _)
  exact Rat.natCast_le_natCast.mpr (Nat.le_trans e Nat.lt_two_pow_self)

variable (T : I → Test K) (rs : List I)

def preserved (ls : List (Bits K)) (x y : Bits K) := y ∈ ls ∧ Agree T rs y x

noncomputable def point (us : List K) (ls : List (Bits K)) (x y : Bits K) (s : Nat) :=
  layer us s fun C ↦ ind (preserved T rs ls x y ∧ changeBits x C = y)

private theorem charge (nd : us.Nodup) (nj : j ≤ us.length) :
    layer us j (fun xs ↦ distant us T rs t ls xs x y) ≤
      big j * Mass.count (band j t) (point T rs us ls x y) := by
  let φ := fun xs ↦ distant us T rs t ls xs x y
  have nn (s : Nat) : 0 ≤ point T rs us ls x y s :=
    (layer _ _).nonneg fun _ ↦ ind_pos _
  by_cases h : ∃ xs : List K, xs.Sublist us ∧ xs.length = j ∧
      y ∈ cell T rs xs ls x ∧ 2*t ≤ (diffs us x y).length
  · obtain ⟨xs,sub,l,m,far⟩ := h
    obtain ⟨mem,off,ag⟩ := (cell_mem T rs xs y).mp m
    have out : Outside us y x := fun i hi ↦ off i (fun e ↦ hi (sub.subset e))
    let D := diffs us x y
    have small : D.length ≤ j := by
      unfold D
      rw [restrict_diffs nd sub off,←l]
      exact (diffs_sub xs x y).length_le
    have f : layer us j φ ≤ layer us j (fun zs ↦ ind (D ⊆ zs)) := by
      apply layer_le nj
      intro zs sb _
      apply ind_mono
      intro z
      unfold D
      rw [restrict_diffs nd sb ((cell_mem T rs zs y).mp z.1).2.1]
      exact (diffs_sub zs x y).subset
    have n := Nat.le_trans small nj
    have a : 1 ≤ ways us.length D.length * point T rs us ls x y D.length := by
      rw [point,layer_eval n,← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (ways_pos n)),
        Rat.one_mul]
      have z := sum_ge_point (choices us D.length)
        (mem_choices.mpr (show D.Sublist us ∧ D.length = D.length from ⟨diffs_sub _ _ _,rfl⟩))
        (fun C ↦ ind (preserved T rs ls x y ∧ changeBits x C = y)) (fun _ ↦ ind_pos _)
      rw [ind_on ⟨⟨mem,ag⟩,recover_change out⟩] at z
      exact z
    have b := inclusion_exact nd (diffs_sub us x y) small nj
    have c := Rat.mul_le_mul_of_nonneg_left f (ways_nonneg us.length D.length)
    have u := ways_le j D.length
    have q := sum_ge_point (band j t) (in_band.mpr ⟨far,small⟩) _ nn
    have z := Rat.mul_le_mul_of_nonneg_left a (big_nn j)
    apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left q (big_nn _))
    apply Rat.le_of_mul_le_mul_left _ (ways_pos n)
    change _ * layer us j φ ≤ _
    rw [show ways us.length D.length * layer us j (fun zs ↦ ind (D ⊆ zs)) =
        ways j D.length from b] at c
    exact Rat.le_trans (Rat.le_trans c u) (by grind)
  have z : layer us j φ = 0 := by
    rw [←(layer us j).zero]
    apply layer_eq nj
    intro xs sb l
    exact ind_off (fun u ↦ h ⟨xs,sb,l,u⟩)
  change layer us j φ ≤ _
  rw [z]
  exact Rat.mul_nonneg (big_nn _) ((Mass.count _).nonneg nn)

private theorem unique_target (nd : ls.Nodup) (x : Bits K) (C : List K) :
    Mass.count ls (fun y ↦ ind (preserved T rs ls x y ∧ changeBits x C = y)) ≤
      ind (preserved T rs ls x (changeBits x C)) := by
  let ok := fun y ↦ preserved T rs ls x y ∧ changeBits x C = y
  let ys := ls.filter (fun y ↦ decide (ok y))
  rw [←card_filter ls ok]
  have m (y : Bits K) (hy : y ∈ ys) : ok y := of_decide_eq_true (List.mem_filter.mp hy).2
  change card ys ≤ _
  by_cases h : ys = []
  · rw [h]
    exact ind_pos _
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil ys h
  rw [ind_on (show preserved T rs ls x (changeBits x C) by rw [(m y hy).2]; exact (m y hy).1)]
  exact card_single (nd.filter _) fun c hc d hd ↦ (m c hc).2.symm.trans (m d hd).2

private theorem sum_bound (nd : ls.Nodup) (nu : us.Nodup) (nj : j ≤ us.length) :
    separated us T rs ls j t ≤
      big j * Mass.count (band j t) (successes us ls (preserved T rs ls)) := by
  unfold separated successes
  rw [Mass.commute_count]
  have rev : Mass.count (band j t) (fun s ↦ Mass.count ls fun x ↦
        layer us s fun C ↦ ind (preserved T rs ls x (changeBits x C))) =
      Mass.count ls (fun x ↦ Mass.count (band j t) fun s ↦
        layer us s fun C ↦ ind (preserved T rs ls x (changeBits x C))) := by
    rw [Mass.commute_count]
  rw [rev,←Mass.scale]
  apply count_le
  intro x _
  rw [Mass.commute_count]
  apply Rat.le_trans (count_le _ _ _ (fun y _ ↦ charge T rs nu nj))
  rw [Mass.scale,Mass.commute_count]
  apply Rat.mul_le_mul_of_nonneg_left _ (big_nn _)
  apply count_le
  intro s _
  unfold point
  rw [←Mass.commute_count]
  exact (layer _ _).mono _ _ (unique_target T rs nd x)

/-- Layer entropy supplies one distance comparable to the mask size. -/
theorem distance (hk : 0 < k) (nd : ls.Nodup) (nu : us.Nodup)
    (nj : j ≤ us.length) (a : spacing (p+7) ≤ j)
    (high : (j:Rat)*card ls ≤ 4*big p*H T rs us ls k j) :
    ∃ s, 0 < s ∧ s ≤ j ∧ j ≤ spacing (p+7)*s ∧
      card ls ≤ big (2*j)*successes us ls (preserved T rs ls) s := by
  obtain ⟨t,tp,lo,hi,bulk⟩ := many_separated us T rs hk nd nu nj a high
  have two : 2 ≤ spacing (p+7) := by
    have u := p2_le (show 1 ≤ p+7+1 by omega)
    exact Nat.le_trans u (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have small : 2*t ≤ j := Nat.le_trans (Nat.mul_le_mul_right t two) lo
  have mem : j ∈ band j t := in_band.mpr ⟨small,Nat.le_refl _⟩
  let v := successes us ls (preserved T rs ls)
  obtain ⟨s,hs,z⟩ := maximize (band j t) (List.ne_nil_of_mem mem) v
  obtain ⟨lb,ub⟩ := in_band.mp hs
  refine ⟨s,by omega,ub,?_,?_⟩
  · have h := Nat.mul_le_mul_left (spacing (p+7)) lb
    grind
  have u := count_le (band j t) v (fun _ ↦ v s) z
  rw [constant] at u
  have m := Rat.mul_le_mul_of_nonneg_right (band_le j t) (successes_nn us ls (preserved T rs ls) s)
  have f := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans u m) (big_nn j)
  rw [←Rat.mul_assoc,big_prod,←Nat.two_mul] at f
  exact Rat.le_trans bulk (Rat.le_trans (sum_bound T rs nd nu nj) f)

end Branching.Program.Information.Invisible
