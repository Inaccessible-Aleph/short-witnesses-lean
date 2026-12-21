import SemanticScale

/-!
# A finite exponential vertex lower bound for semantic read twice

The graph may contain arbitrary compatible paths and incompatible paths.
It is sufficient to specify its behavior on actual Boolean inputs, with
the other coordinates set to false.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Sample Color Branching.Program.Dyadic
open Witness Witness.Graph Logarithm
open scoped Classical

variable {K Q : Type} {p m n S d : Nat} {P : Parts K} (G : Graph K Q)

theorem whole_mass {E F : Bits K → Prop}
    (e : ∀ x : Bits K, (∀ i, i ∉ P.all → x i = false) → (E x ↔ F x)) :
    mass P E = mass P F := by
  have b := count_agree (cubeList P.all) (fun x ↦ ind (E x)) (fun x ↦ ind (F x))
    (fun x hx ↦ congrArg ind (propext (e x (off_list hx))))
  rw [cube_total,cube_total] at b
  have h : big P.all.length * mass P E = big P.all.length * mass P F := b
  have u := congrArg (fun z ↦ tiny P.all.length * z) h
  simp only [←Rat.mul_assoc,Rat.mul_comm (tiny _) (big _),two_one,Rat.one_mul] at u
  exact u

open Lean.Grind

variable [Field K] [IsCharP K 2]

omit [IsCharP K 2] in
def ExactOn (P : Parts K) (m : Nat) (value : Bool) : Prop :=
  ∀ x : Bits K, (∀ i, i ∉ P.all → x i = false) → (G.Accepts x ↔ P.output m x=value)

omit [IsCharP K 2] in
theorem no_error {value : Bool} (ex : ExactOn G P m value) : wrong P G m value = 0 := by
  have h : wrong P G m value = mass P (fun _ ↦ False) := by
    apply whole_mass
    intro x hx
    exact iff_false_intro fun a ↦ a.2 ((ex x hx).mp a.1)
  rw [h,mass,← (law P.all).zero]
  apply (law P.all).congr
  exact fun _ ↦ ind_off (by decide : ¬False)

end Branching.Program.Information
