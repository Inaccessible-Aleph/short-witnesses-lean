import Incidence

/-!
# From average log cell size to separated pairs

A product weight bounds the near part of each cell. A dyadic logarithm
bound then certifies many ordered pairs in the remaining part. The
calculation does not require a real logarithm or a limiting argument.
-/
namespace Branching.Program.Information

open TraceBias Certificate Logarithm Sample Color Branching.Program.Dyadic Witness.Graph
open scoped Classical

variable {K I : Type} {k p j s t : Nat} {us xs : List K}
variable {ls : List (Bits K)} {x y : Bits K} {q : Rat}

def diffs (us : List K) (x y : Bits K) := us.filter (fun i ↦ decide (x i ≠ y i))

theorem diffs_sub (us : List K) (x y : Bits K) : (diffs us x y).Sublist us :=
  List.filter_sublist

theorem in_diffs (i : K) : i ∈ diffs us x y ↔ i ∈ us ∧ x i ≠ y i := by
  simp [diffs]

theorem restrict_diffs (nd : us.Nodup) (sub : xs.Sublist us) (h : Outside xs y x) :
    diffs us x y = diffs xs x y := by
  have a := recover _ _ (diffs_sub us x y) nd
  have b := recover _ _ ((diffs_sub xs x y).trans sub) nd
  have e : (fun i ↦ decide (i ∈ diffs us x y)) =
      (fun i ↦ decide (i ∈ diffs xs x y)) := by
    funext i
    by_cases t : i ∈ xs
    · simp [in_diffs,t,sub.subset t]
    simp [in_diffs,t,h i t]
  rw [e,b] at a
  exact a.symm

def onesIn (us : List K) (x : Bits K) := (us.filter x).length
def parityIn (us : List K) (x : Bits K) := decide (onesIn us x % 2 = 0)

theorem diffs_ones (us : List K) (x y : Bits K) :
    (diffs us x y).length + 2*(us.filter (fun i ↦ x i && y i)).length =
    onesIn us x + onesIn us y := by
  induction us with
  | nil => simp [diffs,onesIn]
  | cons i us ih =>
    unfold diffs onesIn at ih ⊢
    simp only [decide_not] at ih
    cases hx : x i <;> cases hy : y i <;>
      simp [hx,hy] <;> omega

theorem even_diffs (eq : parityIn us x = parityIn us y) :
    ∃ s, (diffs us x y).length = 2*s := by
  have h := diffs_ones us x y
  have e : onesIn us x % 2 = 0 ↔ onesIn us y % 2 = 0 := by
    simpa [parityIn] using eq
  exact ⟨(diffs us x y).length/2, by omega⟩

theorem card_single (nd : ls.Nodup) (uniq : ∀ y ∈ ls, ∀ z ∈ ls, y=z) :
    card ls ≤ 1 := by
  by_cases g : ls = []
  · subst ls; unfold card; simp; decide
  obtain ⟨y,h⟩ := List.exists_mem_of_ne_nil ls g
  have v := nd.length_le_of_subset (l₂:=[y])
    (fun z hz ↦ List.mem_singleton.mpr (uniq z hz y h))
  exact Rat.natCast_le_natCast.mpr v

theorem weight_capacity (x : Bits K) (hq : 0 ≤ q)
    (nd : ls.Nodup) (fix : ∀ y ∈ ls, ∀ z ∈ ls, Outside xs y z) :
    Mass.count ls (fun y ↦ q^(diffs xs x y).length) ≤ (1+q)^xs.length := by
  induction xs generalizing ls with
  | nil =>
    have a := card_single nd (fun y hy z hz ↦ funext (fun i ↦ fix y hy z hz i (by simp)))
    simp only [diffs,List.filter_nil,List.length_nil,Rat.pow_zero,constant,Rat.mul_one,a]
  | cons i xs ih =>
    let w := fun y : Bits K ↦ q^(diffs xs x y).length
    have b (e : Bool) : Mass.count (fiber ls (query i) e) w ≤ (1+q)^xs.length := by
      apply ih (nd.filter _)
      intro y hy z hz j hj
      obtain ⟨y₀,y₁⟩ := mem_fiber.mp hy
      obtain ⟨z₀,z₁⟩ := mem_fiber.mp hz
      by_cases t : j=i
      · subst j; exact y₁.trans z₁.symm
      exact fix y y₀ z z₀ j (by simp [t,hj])
    have c (e : Bool) :
        Mass.count (fiber ls (query i) e) (fun y ↦ q^(diffs (i::xs) x y).length) =
        (if x i = e then 1 else q) * Mass.count (fiber ls (query i) e) w := by
      rw [← Mass.scale]
      apply count_agree
      intro y hy
      have a : y i = e := (mem_fiber.mp hy).2
      by_cases l : x i = e
      · simp [w,diffs,a,l]
      simp [w,diffs,a,l,Rat.pow_succ,Rat.mul_comm]
    rw [split_count ls (query i),c false,c true,List.length_cons,Rat.pow_succ]
    have b₀ := b false
    have b₁ := b true
    have f₀ := Rat.mul_le_mul_of_nonneg_left b₀ hq
    have f₁ := Rat.mul_le_mul_of_nonneg_left b₁ hq
    cases x i <;> simp <;> grind

theorem power_indices {i j : Nat} (a : 1 ≤ q) (h : i ≤ j) : q^i ≤ q^j := by
  induction h with
  | refl => exact Rat.le_refl
  | @step j h ih =>
    have e := Rat.mul_le_mul_of_nonneg_left a
      (Rat.pow_nonneg (n:=j) (show 0 ≤ q by grind))
    rw [Rat.pow_succ]
    grind

theorem block_growth (p : Nat) :
    (1+tiny (p+1))^(2^p:Nat) ≤ 2 := by
  have e := two_one (p+1)
  have a := tiny_nn (p+1)
  rw [eq_exp,Rat.pow_succ,←eq_exp] at e
  have b := gap_bound (y:=1) (x:=1+tiny (p+1)) (r:=2^p) (a:=2) (g:=1)
    (by decide) (by grind) (by decide) (by decide)
    (by rw [←big_cast]; grind)
  rw [opower] at b
  grind

def spacing (p : Nat) := 2^(p+1)*(p+1)
def radiusCost (p t : Nat) := 6*(p+1)*t

theorem growth_bound (h : j ≤ 2*spacing p*t) :
    (1+tiny (p+1))^j ≤ big (4*(p+1)*t) := by
  have a : 2*spacing p*t = 2^p*(4*(p+1)*t) := by
    unfold spacing
    rw [Nat.pow_succ]
    grind
  have z := tiny_nn (p+1)
  rw [a] at h
  have b := power_indices (q:=1+tiny (p+1)) (by grind) h
  rw [←pow_pow] at b
  exact Rat.le_trans b (pow_mon _ (Rat.pow_nonneg (by grind)) (block_growth p))

theorem near_capacity (x : Bits K) (nd : ls.Nodup)
    (fix : ∀ y ∈ ls, ∀ z ∈ ls, Outside xs y z)
    (close : ∀ y ∈ ls, (diffs xs x y).length ≤ 2*t)
    (h : xs.length ≤ 2*spacing p*t) :
    card ls ≤ big (radiusCost p t) := by
  have a := weight_capacity x (tiny_nn (p+1)) nd fix
  have b := count_le ls (fun _ ↦ tiny ((p+1)*(2*t)))
    (fun y ↦ tiny (p+1)^(diffs xs x y).length)
    (fun y hy ↦ by rw [power_tiny]; exact tiny_anti (Nat.mul_le_mul_left _ (close y hy)))
  rw [constant,Rat.mul_comm] at b
  have g := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans b (Rat.le_trans a (growth_bound h))) (big_nn ((p+1)*(2*t)))
  rw [cancel,big_prod,show (p+1)*(2*t)+4*(p+1)*t=radiusCost p t by unfold radiusCost; grind] at g
  exact g

theorem log_linear (hk : 0 < k) (hq : 0 < q) : lg k q ≤ q := by
  by_cases a : 1 ≤ q
  · obtain ⟨j,h⟩ := large q
    obtain ⟨i,b,c⟩ := cross a h
    have e := lg_mono hk hq (Rat.le_of_lt c)
    rw [lg_big hk] at e
    have z := Rat.natCast_le_natCast.mpr (show i+1 ≤ 2^i from Nat.lt_two_pow_self)
    rw [big_cast] at b
    exact Rat.le_trans e (Rat.le_trans z b)
  have h := lg_mono hk hq (Rat.le_of_lt (Rat.not_le.mp a))
  rw [lg_one hk] at h
  exact Rat.le_trans h (Rat.le_of_lt hq)

theorem log_scaled (hk : 0 < k) (hq : 0 < q) (d : Nat) :
    lg k q ≤ (d:Rat) + tiny d * q := by
  have h := (lg_mul hk (tiny_pos d) hq).1
  rw [lg_tiny hk] at h
  have a := log_linear hk (Rat.mul_pos (tiny_pos d) hq)
  grind

theorem card_filter {X : Type} (ys : List X) (P : X → Prop) [DecidablePred P] :
    card (ys.filter (fun y ↦ decide (P y))) = Mass.count ys (fun y ↦ ind (P y)) := by
  induction ys with
  | nil => rw [Mass.count_nil]; rfl
  | cons y ys ih =>
    rw [Mass.count_cons]
    by_cases h : P y
    · simp only [h,decide_true,List.filter_cons,↓reduceIte,ind_on (show True from trivial)]
      unfold card at ih ⊢
      rw [List.length_cons,Rat.natCast_add,ih]
      grind
    simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,↓reduceIte,ind_off (by decide : ¬False),
      Rat.zero_add,ih]

variable (T : I → Test K) (rs : List I) (us)

noncomputable def distant (t : Nat) (ls : List (Bits K)) (xs : List K) (x y : Bits K) :=
  ind (y ∈ cell T rs xs ls x ∧ 2*t ≤ (diffs us x y).length)

theorem cell_split (nd : ls.Nodup) (nu : us.Nodup) (sub : xs.Sublist us)
    (h : xs.length ≤ 2*spacing p*t) (x : Bits K) :
    card (cell T rs xs ls x) ≤ big (radiusCost p t) +
      Mass.count ls (distant us T rs t ls xs x) := by
  let P := fun y ↦ (diffs us x y).length < 2*t
  let ys := cell T rs xs ls x
  let near := ys.filter (fun y ↦ decide (P y))
  have mem (y : Bits K) : y ∈ near ↔ y ∈ ys ∧ P y := by simp [near]
  have outside (y : Bits K) (hy : y ∈ near) : Outside xs y x :=
    ((cell_mem T rs xs y).mp ((mem y).mp hy).1).2.1
  have a : card near ≤ big (radiusCost p t) := by
    apply near_capacity x ((nd.filter _).filter _) _ _ h
    · intro y hy z hz i hi
      exact (outside y hy i hi).trans (outside z hz i hi).symm
    · intro y hy
      rw [←restrict_diffs nu sub (outside y hy)]
      exact Nat.le_of_lt ((mem y).mp hy).2
  have b :
      card ys = card near + Mass.count ys (fun y ↦ ind (2*t ≤ (diffs us x y).length)) := by
    rw [show card near = Mass.count ys (fun y ↦ ind (P y)) from card_filter ys P,
       ←Mass.add,←Rat.mul_one (card ys),←constant]
    apply count_agree
    intro y _
    by_cases g : P y
    · rw [ind_on g,ind_off (Nat.not_le.mpr g),Rat.add_zero]
    rw [ind_off g,ind_on (Nat.le_of_not_lt g),Rat.zero_add]
  have c :
      Mass.count ys (fun y ↦ ind (2*t ≤ (diffs us x y).length)) =
      Mass.count ls (distant us T rs t ls xs x) := by
    unfold ys cell
    rw [count_fiber]
    apply count_agree
    intro y hy
    unfold distant cell
    by_cases e : record T rs xs x = record T rs xs y
    · simp [mem_fiber,hy,e]
    have ne := Ne.symm e
    simp only [mem_fiber,ne,and_false,false_and,ind_off (by decide : ¬False),ite_eq_right e]
  rw [c] at b
  change card ys ≤ _
  grind

theorem log_separated (hk : 0 < k) (nd : ls.Nodup) (nu : us.Nodup) (sub : xs.Sublist us)
    (h : xs.length ≤ 2*spacing p*t) (hx : x ∈ ls) :
    value T rs xs k ls x ≤ (radiusCost p t : Rat)+1 +
      Mass.count ls (distant us T rs t ls xs x) := by
  have g := size_ge_one T rs xs hx
  have f := log_scaled hk (show 0 < card (cell T rs xs ls x) by grind) (radiusCost p t)
  have a := Rat.mul_le_mul_of_nonneg_left
    (cell_split us T rs nd nu sub h x) (tiny_nn (radiusCost p t))
  have b := tiny_anti (Nat.zero_le (radiusCost p t))
  rw [tiny0] at b
  have c := Rat.mul_le_mul_of_nonneg_right b
    ((Mass.count ls).nonneg (fun y ↦ (show 0 ≤ distant us T rs t ls xs x y from ind_pos _)))
  have := two_one (radiusCost p t)
  unfold value
  grind

noncomputable def separated (ls : List (Bits K)) (j t : Nat) :=
  layer us j (fun xs ↦ Mass.count ls (fun x ↦ Mass.count ls (distant us T rs t ls xs x)))

theorem layer_separated (hk : 0 < k) (nd : ls.Nodup) (nu : us.Nodup)
    (hj : j ≤ us.length) (h : j ≤ 2*spacing p*t) :
    H T rs us ls k j ≤ card ls*((radiusCost p t:Rat)+1) + separated us T rs ls j t := by
  unfold H separated
  rw [←(avg_layer us j).const (card ls*((radiusCost p t:Rat)+1)),← Mass.add]
  apply layer_le hj
  intro xs sub e
  rw [←constant,←Mass.add]
  exact count_le ls _ _ (fun _ hx ↦ log_separated us T rs hk nd nu sub (e ▸ h) hx)

theorem division_scale (a : spacing p ≤ j) :
    ∃ t, 0 < t ∧ spacing p*t ≤ j ∧ j ≤ 2*spacing p*t := by
  have pos : 0 < spacing p := Nat.mul_pos (p2 _) (Nat.succ_pos _)
  let t := j/spacing p
  have u : 1 ≤ t := (Nat.le_div_iff_mul_le pos).mpr (by simpa using a)
  have v : spacing p ≤ spacing p*t := by
    simpa using Nat.mul_le_mul_left (spacing p) u
  have w : spacing p*t + j%spacing p = j := Nat.div_add_mod _ _
  have b := Nat.mod_lt j pos
  refine ⟨t,u,by omega,?_⟩
  rw [Nat.mul_assoc]
  omega

theorem cost_margin (a : spacing (p+7)*t ≤ j) (b : 0 < t) :
    4*big p*((radiusCost (p+7) t:Rat)+2) ≤ j := by
  rw [big_cast]
  have e : 4*2^p*(radiusCost (p+7) t + 2) ≤ j := by
    apply Nat.le_trans _ a
    unfold spacing radiusCost
    rw [show p+7+1=p+8 by omega,Nat.pow_add]
    have z : 1 ≤ (p+8)*t := Nat.mul_pos (by omega) b
    have q := Nat.mul_le_mul_left (2^p)
      (show 4*(6*(p+8)*t+2) ≤ 256*((p+8)*t) by grind)
    grind
  have h := Rat.natCast_le_natCast.mpr e
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_add] at h
  exact h

theorem many_separated (hk : 0 < k) (nd : ls.Nodup) (nu : us.Nodup)
    (hj : j ≤ us.length) (a : spacing (p+7) ≤ j)
    (high : (j:Rat)*card ls ≤ 4*big p*H T rs us ls k j) :
    ∃ t, 0 < t ∧ spacing (p+7)*t ≤ j ∧ j ≤ 2*spacing (p+7)*t ∧
      card ls ≤ separated us T rs ls j t := by
  obtain ⟨t,b,u,v⟩ := division_scale a
  refine ⟨t,b,u,v,?_⟩
  have q := Rat.mul_le_mul_of_nonneg_right (cost_margin u b) (card_nn ls)
  have h := layer_separated us T rs hk nd nu hj v
  have r := Rat.mul_pos (show (0:Rat) < 4 by decide) (big_pos p)
  have c := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt r)
  apply Rat.le_of_mul_le_mul_left _ r
  grind

end Branching.Program.Information
