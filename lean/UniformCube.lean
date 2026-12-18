import MatchingPairs

/-!
# An actual uniform input list

The input law is realized by a list with no repetitions. We can therefore
apply cardinality and entropy estimates to a dense endpoint class, after
restricting to one value of row parity.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K I Q : Type} {j s p k d a : Nat}
variable {xs : List K} {ls : List (Bits K)} {x : Bits K}

noncomputable def cubeList : List K → List (Bits K)
  | [] => [fun _ ↦ false]
  | i::xs => cubeList xs ++ (cubeList xs).map (flip i)

theorem off_list (hx : x ∈ cubeList xs) (i : K) (hi : i ∉ xs) : x i = false := by
  induction xs generalizing x with
  | nil =>
    rw [cubeList,List.mem_singleton] at hx
    rw [hx]
  | cons b xs ih =>
    have ne : i ≠ b := fun e ↦ hi (e ▸ List.mem_cons_self)
    have h : i ∉ xs := fun e ↦ hi (List.mem_cons_of_mem b e)
    rw [cubeList,List.mem_append] at hx
    rcases hx with u|v
    · exact ih u h
    obtain ⟨y,hy,e⟩ := List.mem_map.mp v
    rw [←e,Cube.flip,ite_eq_right ne,ih hy h]

theorem flip_nodup (i : K) (h : ls.Nodup) : (ls.map (flip i)).Nodup := by
  induction ls with
  | nil => simp
  | cons x ls ih =>
    obtain ⟨b,c⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih c⟩
    intro z
    obtain ⟨y,hy,e⟩ := List.mem_map.mp z
    have u := congrArg (flip i) e
    rw [Cube.flip_flip,Cube.flip_flip] at u
    exact b (u ▸ hy)

theorem cube_nodup (h : xs.Nodup) : (cubeList xs).Nodup := by
  induction xs with
  | nil => simp [cubeList]
  | cons i xs ih =>
    obtain ⟨na,nb⟩ := List.nodup_cons.mp h
    rw [cubeList,List.nodup_append]
    refine ⟨ih nb,flip_nodup i (ih nb),?_⟩
    intro x hx y hy e
    obtain ⟨z,hz,ey⟩ := List.mem_map.mp hy
    have a := congrFun (e.trans ey.symm) i
    simp [Cube.flip,off_list hx i na,off_list hz i na] at a

theorem coin_double (f : Bool → Rat) : 2*coin f = f false + f true := by
  have h : Mass.size [false,true] = 2 := by decide +kernel
  rw [coin,Mass.uniform_eval,h,Mass.count_cons,Mass.count_cons,Mass.count_nil,
    Rat.add_zero,←Rat.mul_assoc,Rat.mul_inv_cancel _ (by decide),Rat.one_mul]

theorem cube_total (xs : List K) (f : Bits K → Rat) :
    Mass.count (cubeList xs) f = big xs.length * law xs f := by
  induction xs generalizing f with
  | nil =>
    rw [cubeList,Mass.count_cons,Mass.count_nil,Rat.add_zero,List.length_nil,big0,Rat.one_mul]
    exact (coin_avg.const _).symm
  | cons i xs ih =>
    rw [cubeList,count_join,count_map,ih,ih,List.length_cons,eq_exp (xs.length+1),Rat.pow_succ,←eq_exp,
      law_cons,Rat.mul_assoc,coin_double]
    simp [turn,Rat.mul_add]

theorem on_cube {ys : List (Bits K)} (sub : ys ⊆ cubeList xs)
    (x : Bits K) (hx : x ∈ ys) (y : Bits K) (hy : y ∈ ys) : Outside xs x y :=
  fun i hi ↦ (off_list (sub hx) i hi).trans (off_list (sub hy) i hi).symm

variable (P : Parts K)

theorem indicator_card (E : Bits K → Prop) :
    card ((cubeList P.all).filter (fun x ↦ decide (E x))) = big P.all.length * mass P E := by
  rw [card_filter,cube_total]
  rfl

theorem keep_parity (E : Bits K → Prop) :
    ∃ ys : List (Bits K), ys.Sublist (cubeList P.all) ∧
      (∀ y ∈ ys, E y) ∧ (∀ x ∈ ys, ∀ y ∈ ys, parityIn P.u x = parityIn P.u y) ∧
      big P.all.length * mass P E ≤ 2*card ys := by
  let w := (cubeList P.all).filter (fun x ↦ decide (E x))
  let f := parityIn P.u
  have b : ∃ c, card w ≤ 2*card (fiber w f c) := by
    have h := split_card w f
    rcases (Rat.le_total : card (fiber w f false) ≤ card (fiber w f true) ∨
        card (fiber w f true) ≤ card (fiber w f false)) with e|e
    · exact ⟨true,by grind⟩
    · exact ⟨false,by grind⟩
  obtain ⟨c,hc⟩ := b
  have a : (fiber w f c).Sublist w := List.filter_sublist
  refine ⟨fiber w f c,a.trans List.filter_sublist,?_,?_,?_⟩
  · intro y hy
    exact of_decide_eq_true (List.mem_filter.mp (a.subset hy)).2
  · intro x hx y hy
    exact (mem_fiber.mp hx).2.trans (mem_fiber.mp hy).2.symm
  rw [←indicator_card P E]
  exact hc

theorem monotone_count {X : Type} {ys zs : List X} (sub : ys.Sublist zs)
    (f : X → Rat) (pos : ∀ x, 0 ≤ f x) : Mass.count ys f ≤ Mass.count zs f := by
  induction sub with
  | slnil => exact Rat.le_refl
  | @cons a b i h ih =>
    rw [Mass.count_cons]
    have := pos i
    grind
  | @cons_cons a b i h ih =>
    rw [Mass.count_cons,Mass.count_cons]
    grind

variable (G : Graph K Q)

theorem endpoint_list {S : Nat} (qs : List Q) (all : ∀ q, q ∈ qs)
    (size : qs.length ≤ 2^S) (pos : 0 < p) (a : Nat)
    (E : Bits K → Prop) (short : ∀ x, E x → G.Short (p*a) x)
    (dense : tiny d ≤ mass P E) :
    ∃ (ts : List Q) (ys : List (Bits K)), ts.length = p ∧ ys.Sublist (cubeList P.all) ∧
      (∀ y ∈ ys, E y ∧ G.AtRecord a y G.source ts) ∧
      (∀ x ∈ ys, ∀ y ∈ ys, parityIn P.u x = parityIn P.u y) ∧
      big P.all.length ≤ big (d+S*p+1)*card ys := by
  obtain ⟨ts,l,e⟩ := G.large_record P qs all pos a E short
  let F := fun x ↦ E x ∧ G.AtRecord a x G.source ts
  obtain ⟨ys,b,m,pa,v⟩ := keep_parity P F
  refine ⟨ts,ys,l,b,m,pa,?_⟩
  have u : ((qs.length^p:Nat):Rat) ≤ big (S*p) := by
    rw [big_cast,Nat.pow_mul]
    exact Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_left size p)
  have ma : 0 ≤ mass P F := (law _).nonneg fun _ ↦ ind_pos _
  have r := Rat.mul_le_mul_of_nonneg_right u ma
  have y := Rat.le_trans dense (Rat.le_trans e r)
  have z := Rat.mul_le_mul_of_nonneg_left y (big_nn d)
  rw [two_one] at z
  have c := Rat.mul_le_mul_of_nonneg_left z (big_nn P.all.length)
  have q := Rat.mul_le_mul_of_nonneg_left v (big_nn (d+S*p))
  rw [←big_prod] at q
  rw [eq_exp (d+S*p+1),Rat.pow_succ,←eq_exp,←big_prod]
  grind

variable (T : I → Test K) (rs : List I)

theorem hits_to_match (L : Sizes P) (a : Nat) (χ : Nat → Bool) (ts : List Q)
    (sub : ls.Sublist (cubeList P.all))
    (compatible : ∀ x ∈ ls, ∀ y ∈ ls, Agree T rs y x → G.Same P a χ x y G.source ts) :
    hits P T rs ls L.s ≤ big P.all.length *
      G.matching P a χ ts (fun x ↦ x ∈ ls) L := by
  let test := fun (x : Bits K) (d e : P.Dir) ↦
    ind (x ∈ ls ∧ P.shifted d e x ∈ ls ∧ (∀ i ∈ d.val, i ∉ e.val) ∧
      G.Same P a χ x (P.shifted d e x) G.source ts)
  let f := fun x ↦ L.A (fun d ↦ L.A (test x d))
  have h : G.matching P a χ ts (fun x ↦ x ∈ ls) L = law P.all f := by
    apply (law P.all).congr
    intro x
    apply L.A.congr
    intro d
    apply L.A.congr
    intro e
    simp only [test,ind,Leaf.bit,decide_eq_true_eq]
  rw [h,←cube_total]
  apply Rat.le_trans _ (monotone_count sub f
    (fun x ↦ L.A.nonneg fun _ ↦ L.A.nonneg fun _ ↦ ind_pos _))
  apply count_le
  intro x hx
  unfold trials layer
  rw [dite_eq_left L.row_len]
  change (draw P.u L.s L.row_len fun u ↦
    draw P.u L.s L.row_len (oneMatch P T rs ls x u)) ≤
    draw P.u L.s L.row_len (fun u ↦ draw P.u L.s L.row_len
      (fun v ↦ test x (dir P u) (dir P v)))
  apply (draw _ _ _).mono
  intro u
  apply (draw _ _ _).mono
  intro v
  let b := dir P u
  let c := dir P v
  let y := P.shifted b c x
  change ind (y ∈ ls ∧ Agree T rs y x ∧ (∀ i ∈ b.val, i ∉ c.val)) ≤ test x b c
  by_cases good : y ∈ ls ∧ Agree T rs y x ∧ (∀ i ∈ b.val, i ∉ c.val)
  · have ok : test x b c = 1 :=
      ind_on ⟨hx,good.1,good.2.2,compatible x hx y good.1 good.2.1⟩
    rw [ind_on good,ok]
    exact Rat.le_refl
  rw [ind_off good]
  exact ind_pos _

theorem matching_lower (L : Sizes P) (a : Nat) (χ : Nat → Bool) (ts : List Q)
    (sub : ls.Sublist (cubeList P.all))
    (compatible : ∀ x ∈ ls, ∀ y ∈ ls, Agree T rs y x → G.Same P a χ x y G.source ts)
    (dense : big P.all.length ≤ big d * card ls)
    (many : card ls ≤ big (4*j)*hits P T rs ls L.s) :
    tiny (d+4*j) ≤ G.matching P a χ ts (fun x ↦ x ∈ ls) L := by
  have u := hits_to_match P G T rs L a χ ts sub compatible
  have v := Rat.le_trans many (Rat.mul_le_mul_of_nonneg_left u (big_nn _))
  have z := Rat.le_trans dense (Rat.mul_le_mul_of_nonneg_left v (big_nn _))
  apply ge_tiny
  apply Rat.le_of_mul_le_mul_left _ (big_pos P.all.length)
  rw [←big_prod]
  grind

end Branching.Program.Information
