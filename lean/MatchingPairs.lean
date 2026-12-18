import Hamming

/-!
# Counting the actual disjoint directions

Parity is fixed just once, on the initial list of inputs. Each separated
ordered pair then admits two disjoint equal-sized sets of flips. The two
sets are sampled independently in the probability on the right.
-/
namespace Branching.Program.Information

open TraceBias Certificate Logarithm Sample Color Branching.Program.Dyadic Witness.Graph
open scoped Classical

variable {K I X : Type} {s t j p k : Nat} {x y : Bits K}
variable {ls : List (Bits K)} {P : Parts K}

theorem sum_ge_point (xs : List X) {z : X} (hz : z ∈ xs) (f : X → Rat)
    (nn : ∀ i, 0 ≤ f i) : f z ≤ Mass.count xs f := by
  induction xs with
  | nil => simp at hz
  | cons i xs ih =>
    rw [Mass.count_cons]
    rcases List.mem_cons.mp hz with rfl | he
    · have := (Mass.count xs).nonneg nn
      grind
    have := ih he
    have := nn i
    grind

theorem half_shift (off : Outside P.u y x) (e : (diffs P.u x y).length = 2*s) :
    ∃ a ∈ choices P.u s, ∃ b ∈ choices P.u s,
      (∀ i ∈ (dir P a).val, i ∉ (dir P b).val) ∧
      P.shifted (dir P a) (dir P b) x = y := by
  let D := diffs P.u x y
  let a := D.take s
  let b := D.drop s
  have sub := diffs_sub P.u x y
  have ha : a.Sublist P.u := (List.take_sublist s D).trans sub
  have hb : b.Sublist P.u := (List.drop_sublist s D).trans sub
  have da : D.length=2*s := e
  have la : a.length=s := by rw [List.length_take,da]; omega
  have lb : b.length=s := by rw [List.length_drop,da]; omega
  have ab : a++b=D := List.take_append_drop _ _
  have nd : (a++b).Nodup := ab.symm ▸ (show D.Nodup from sub.nodup P.hu)
  have apart (i : K) (h : i ∈ a) : i ∉ b :=
    fun hi ↦ (List.nodup_append.mp nd).2.2 i h i hi rfl
  refine ⟨a,mem_choices.mpr ⟨ha,la⟩,b,mem_choices.mpr ⟨hb,lb⟩,?_⟩
  rw [dir_val P _ ha,dir_val P _ hb]
  refine ⟨apart,?_⟩
  funext i
  have eq : i ∈ a ∨ i ∈ b ↔ i ∈ P.u ∧ x i ≠ y i := by
    rw [←List.mem_append,ab]
    exact in_diffs _
  unfold Parts.shifted
  rw [dir_val P _ ha,dir_val P _ hb]
  by_cases u : i ∈ a
  · have z := (eq.mp (.inl u)).2
    simp [turnList,u,apart i u]
    cases hx : x i <;> cases hy : y i <;> grind
  by_cases v : i ∈ b
  · have z := (eq.mp (.inr v)).2
    simp [turnList,u,v]
    cases hx : x i <;> cases hy : y i <;> grind
  have z : y i = x i := by
    by_cases oi : i ∈ P.u
    · apply Classical.byContradiction
      intro q
      exact (eq.mpr ⟨oi,Ne.symm q⟩).elim u v
    exact off i oi
  simp [turnList,u,v,z]

def windows (j t : Nat) := (List.range (j+1)).filter (fun s ↦ decide (t ≤ s ∧ 2*s ≤ j))

theorem in_windows : s ∈ windows j t ↔ t ≤ s ∧ 2*s ≤ j := by
  simp [windows]
  omega

theorem le_windows (j t : Nat) : card (windows j t) ≤ big j := by
  rw [big_cast]
  have e : (windows j t).length ≤ j+1 := by
    apply Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl _)
  exact Rat.natCast_le_natCast.mpr (Nat.le_trans e Nat.lt_two_pow_self)

variable (P) (T : I → Test K) (rs : List I)

noncomputable def directed (ls : List (Bits K)) (x y : Bits K) (a b : List K) :=
  ind (y ∈ ls ∧ Agree T rs y x ∧ (∀ i ∈ (dir P a).val, i ∉ (dir P b).val) ∧
    P.shifted (dir P a) (dir P b) x = y)

noncomputable def twoDraws (ls : List (Bits K)) (x y : Bits K) (s : Nat) :=
  layer P.u s fun a ↦ layer P.u s (directed P T rs ls x y a)

theorem draws_nn (ls : List (Bits K)) (x y : Bits K) (s : Nat) :
    0 ≤ twoDraws P T rs ls x y s :=
  (layer P.u s).nonneg fun _ ↦ (layer P.u s).nonneg fun _ ↦ ind_pos _

theorem payoff (h : s ≤ P.u.length) (off : Outside P.u y x)
    (e : (diffs P.u x y).length = 2*s) (mem : y ∈ ls) (agree : Agree T rs y x) :
    1 ≤ ways P.u.length s * ways P.u.length s * twoDraws P T rs ls x y s := by
  obtain ⟨a,ha,b,hb,apart,move⟩ := half_shift off e
  let f := directed P T rs ls x y
  let Z := choices P.u s
  have pos (c d : List K) : 0 ≤ f c d := ind_pos _
  have h₁ := sum_ge_point Z hb (f a) (pos a)
  have h₂ := sum_ge_point Z ha (fun c ↦ Mass.count Z (f c))
    (fun c ↦ (Mass.count Z).nonneg (pos c))
  have u : f a b = 1 := ind_on ⟨mem,agree,apart,move⟩
  have w := Rat.mul_inv_cancel _ (Rat.ne_of_gt (ways_pos h))
  unfold twoDraws
  simp only [layer_eval h,Mass.scale]
  change 1 ≤ _ * (_ * (_ * Mass.count Z (fun c ↦ Mass.count Z (f c))))
  rw [Rat.mul_assoc,←Rat.mul_assoc (ways _ _) (ways _ _)⁻¹,w,Rat.one_mul,
    ←Rat.mul_assoc,w,Rat.one_mul]
  rw [u] at h₁
  exact Rat.le_trans h₁ h₂

theorem pair_charge (h : 2*j ≤ P.u.length)
    (px : parityIn P.u x = parityIn P.u y) :
    layer P.u j (fun xs ↦ distant P.u T rs t ls xs x y) ≤
      big (3*j) * Mass.count (windows j t) (twoDraws P T rs ls x y) := by
  let φ := fun xs ↦ distant P.u T rs t ls xs x y
  have nj : j ≤ P.u.length := by omega
  by_cases h₀ : ∃ xs : List K, xs.Sublist P.u ∧ xs.length = j ∧
      y ∈ cell T rs xs ls x ∧ 2*t ≤ (diffs P.u x y).length
  · obtain ⟨xs,sub,l,m,far⟩ := h₀
    obtain ⟨mem,off,agree⟩ := (cell_mem T rs xs y).mp m
    have out : Outside P.u y x := fun i hi ↦ off i (fun e ↦ hi (sub.subset e))
    obtain ⟨s,e⟩ := even_diffs px
    have small : 2*s ≤ j := by
      rw [←e,restrict_diffs P.hu sub off,←l]
      exact (diffs_sub xs x y).length_le
    have f : layer P.u j φ ≤ layer P.u j (fun zs ↦ ind (diffs P.u x y ⊆ zs)) := by
      apply layer_le nj
      intro zs sb _
      unfold φ distant
      by_cases k : y ∈ cell T rs zs ls x
      · have a : diffs P.u x y ⊆ zs := by
          rw [restrict_diffs P.hu sb ((cell_mem T rs zs y).mp k).2.1]
          exact (diffs_sub zs x y).subset
        rw [ind_on a,ind_on ⟨k,far⟩]
        exact Rat.le_refl
      rw [ind_off (fun z ↦ k z.1)]
      exact ind_pos _
    have n : s ≤ P.u.length := by omega
    have a := payoff P T rs n out e mem agree
    have b := inclusion_price P.hu (diffs_sub P.u x y) e small h
    have c := Rat.mul_le_mul_of_nonneg_left f
      (Rat.mul_nonneg (ways_nonneg P.u.length s) (ways_nonneg P.u.length s))
    have d := Rat.mul_le_mul_of_nonneg_left a (big_nn (3*j))
    have o := Rat.mul_pos (ways_pos n) (ways_pos n)
    have q := sum_ge_point (windows j t) (in_windows.mpr (show t ≤ s ∧ 2*s ≤ j by omega))
      _ (draws_nn P T rs ls x y)
    apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left q (big_nn _))
    apply Rat.le_of_mul_le_mul_left _ o
    change _ * layer P.u j φ ≤ _
    grind
  have z : layer P.u j φ = 0 := by
    rw [←(layer P.u j).zero]
    apply layer_eq nj
    intro xs sb l
    exact ind_off (fun u ↦ h₀ ⟨xs,sb,l,u⟩)
  change layer P.u j φ ≤ _
  rw [z]
  exact Rat.mul_nonneg (big_nn _) ((Mass.count _).nonneg (draws_nn _ _ _ _ _ _))

noncomputable def oneMatch (ls : List (Bits K)) (x : Bits K) (a b : List K) :=
  let y := P.shifted (dir P a) (dir P b) x
  ind (y ∈ ls ∧ Agree T rs y x ∧ (∀ i ∈ (dir P a).val, i ∉ (dir P b).val))

theorem sum_directed (nd : ls.Nodup) (x : Bits K) (a b : List K) :
    Mass.count ls (fun y ↦ directed P T rs ls x y a b) ≤ oneMatch P T rs ls x a b := by
  let z := P.shifted (dir P a) (dir P b) x
  let ok := fun y ↦ y ∈ ls ∧ Agree T rs y x ∧ (∀ i ∈ (dir P a).val, i ∉ (dir P b).val) ∧ z=y
  let ys := ls.filter (fun y ↦ decide (ok y))
  have c : Mass.count ls (fun y ↦ directed P T rs ls x y a b) = card ys := (card_filter ls ok).symm
  rw [c]
  have m (y : Bits K) (hy : y ∈ ys) : ok y := of_decide_eq_true (List.mem_filter.mp hy).2
  by_cases h : ys = []
  · rw [h]
    exact ind_pos _
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil ys h
  obtain ⟨mem,ag,d,e⟩ := m y hy
  have r : oneMatch P T rs ls x a b = 1 := by
    change ind (z ∈ ls ∧ Agree T rs z x ∧ _) = _
    rw [e]
    exact ind_on ⟨mem,ag,d⟩
  rw [r]
  exact card_single (nd.filter _) fun c hc d hd ↦
    (m c hc).2.2.2.symm.trans (m d hd).2.2.2

noncomputable def trials (ls : List (Bits K)) (s : Nat) (x : Bits K) :=
  layer P.u s fun a ↦ layer P.u s (oneMatch P T rs ls x a)

noncomputable def hits (ls : List (Bits K)) (s : Nat) :=
  Mass.count ls (trials P T rs ls s)

theorem many_hits (nd : ls.Nodup)
    (pa : ∀ x ∈ ls, ∀ y ∈ ls, parityIn P.u x = parityIn P.u y)
    (h : 2*j ≤ P.u.length) :
    separated P.u T rs ls j t ≤ big (3*j) * Mass.count (windows j t) (hits P T rs ls) := by
  unfold separated
  rw [Mass.commute_count]
  have step (x : Bits K) (hx : x ∈ ls) :
      layer P.u j (fun xs ↦ Mass.count ls (distant P.u T rs t ls xs x)) ≤
        big (3*j)*Mass.count (windows j t) (fun s ↦ trials P T rs ls s x) := by
    rw [Mass.commute_count]
    apply Rat.le_trans (count_le ls _ _ (fun y hy ↦ pair_charge P T rs (ls:=ls)
      (t:=t) h (pa x hx y hy)))
    rw [Mass.scale,Mass.commute_count]
    apply Rat.mul_le_mul_of_nonneg_left _ (big_nn _)
    apply count_le
    intro s _
    unfold twoDraws trials
    rw [←Mass.commute_count]
    apply (layer _ _).mono
    intro a
    rw [←Mass.commute_count]
    apply (layer _ _).mono
    exact sum_directed P T rs nd x a
  apply Rat.le_trans (count_le ls _ _ step)
  rw [Mass.scale,Mass.commute_count]
  exact Rat.le_refl

theorem one_size (nd : ls.Nodup)
    (pa : ∀ x ∈ ls, ∀ y ∈ ls, parityIn P.u x = parityIn P.u y)
    (h : 2*j ≤ P.u.length) (t₁ : 0 < t) (lo : spacing p*t ≤ j)
    (hi : j ≤ 2*spacing p*t) (bulk : card ls ≤ separated P.u T rs ls j t) :
    ∃ s, 0 < s ∧ 2*s ≤ j ∧ j ≤ 2*spacing p*s ∧
        card ls ≤ big (4*j)*hits P T rs ls s := by
  have b : 2 ≤ spacing p := by
    have u := p2_le (show 1 ≤ p+1 by omega)
    have g := Nat.mul_le_mul_left (2^(p+1)) (show 1 ≤ p+1 by omega)
    rw [Nat.mul_one] at g
    exact Nat.le_trans u g
  have e := Nat.le_trans (Nat.mul_le_mul_right t b) lo
  have mem : t ∈ windows j t := in_windows.mpr ⟨Nat.le_refl _,e⟩
  obtain ⟨s,hs,z⟩ := maximize (windows j t) (List.ne_nil_of_mem mem) (hits P T rs ls)
  obtain ⟨lb,ub⟩ := in_windows.mp hs
  refine ⟨s,Nat.lt_of_lt_of_le t₁ lb,ub,Nat.le_trans hi (Nat.mul_le_mul_left _ lb),?_⟩
  have a := count_le (windows j t) (hits P T rs ls) (fun _ ↦ hits P T rs ls s) z
  rw [constant] at a
  have hn : 0 ≤ hits P T rs ls s :=
    (Mass.count ls).nonneg fun _ ↦ (layer _ _).nonneg fun _ ↦
      (layer _ _).nonneg fun _ ↦ ind_pos _
  have c := Rat.mul_le_mul_of_nonneg_right (le_windows j t) hn
  have q := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans a c) (big_nn (3*j))
  rw [←Rat.mul_assoc,big_prod,show 3*j+j=4*j by omega] at q
  exact Rat.le_trans bulk (Rat.le_trans (many_hits P T rs nd pa h) q)

theorem high_to_hits (hk : 0 < k) (nd : ls.Nodup)
    (pa : ∀ x ∈ ls, ∀ y ∈ ls, parityIn P.u x = parityIn P.u y)
    (hj : 2*j ≤ P.u.length) (a : spacing (p+7) ≤ j)
    (high : (j:Rat)*card ls ≤ 4*big p*H T rs P.u ls k j) :
    ∃ s, 0 < s ∧ 2*s ≤ j ∧ j ≤ 2*spacing (p+7)*s ∧
        card ls ≤ big (4*j)*hits P T rs ls s := by
  obtain ⟨t,u,b,c,d⟩ := many_separated P.u T rs hk nd P.hu (by omega) a high
  exact one_size P T rs nd pa hj u b c d

end Branching.Program.Information
