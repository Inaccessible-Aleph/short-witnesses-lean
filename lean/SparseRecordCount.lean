import SparseTableBase

/-!
# Counting sparse public records by a generating function
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {X Y : Type} {v : Nat}

def total (f : X → Nat) : List X → Nat
  | [] => 0
  | x::xs => f x + total f xs

theorem table_count (xs : List X) (ys : List Y) (g : X × Y → Rat) :
    Mass.count (cross xs ys) g = Mass.count xs fun i ↦ Mass.count ys fun j ↦ g (i,j) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cross,count_join,count_map,ih,Mass.count_cons]

theorem table_series (xs : List X) (price : X → Nat) (x : Rat) (p : Nat) :
    (Mass.count (words xs p) fun w ↦ x ^ total price w) =
      (Mass.count xs fun i ↦ x ^ price i)^p := by
  induction p with
  | zero => simp only [words,Mass.count_cons,Mass.count_nil,total,Rat.pow_zero]; grind
  | succ p ih =>
    rw [words,count_map,table_count]
    simp only [total,Semiring.pow_add,Mass.scale,Mass.right,ih,Rat.pow_succ]
    grind

def mark (b : Bool) := if b then 1 else 0
def energy := total (total mark)

theorem palette (n p v : Nat) :
    (Mass.count (cards n p) fun w ↦ coinage v ^ energy w) =
      (growth v ^ n)^p := by
  unfold cards energy
  rw [table_series,table_series]
  have a : (Mass.count [false,true] fun b ↦ coinage v ^ mark b) = growth v := by
    simp only [Mass.count_cons,Mass.count_nil,mark,Bool.false_eq_true,↓reduceIte,
      Rat.pow_zero,Rat.pow_one]
    unfold growth
    grind
  rw [a]

def listBudget (n v h : Nat) :=
  (cards n (2^v)).filter (fun w ↦ decide (energy w ≤ h))

theorem sparse (n h : Nat) (hv : 2 ≤ v) :
    (listBudget n v h).length ≤ 2^(n+(v+4)*h) := by
  let price := fun w ↦ coinage v ^ energy w
  have g (ws : List Card) :
      Mass.size (ws.filter fun w ↦ decide (energy w ≤ h)) ≤
          big ((v+4)*h) * Mass.count ws price := by
    induction ws with
    | nil => simp only [List.filter_nil,Mass.size,Mass.count_nil,Rat.mul_zero]; grind
    | cons w ws ih =>
      have r : 0 ≤ big ((v+4)*h) * price w :=
        Rat.mul_nonneg (big_nn _) (Rat.pow_nonneg (tiny_nn _))
      rw [Mass.count_cons,Rat.mul_add]
      by_cases e : energy w ≤ h
      · have a := Rat.mul_le_mul_of_nonneg_left
          (tiny_anti (Nat.mul_le_mul_left (v+4) e)) (big_nn ((v+4)*h))
        rw [two_one,← power_tiny] at a
        change 1 ≤ big ((v+4)*h) * price w at a
        simp only [List.filter_cons,e,decide_true,↓reduceIte,Mass.size,Mass.count_cons]
        unfold Mass.size at ih
        grind
      · simp only [List.filter_cons,e,decide_false,Bool.false_eq_true,↓reduceIte]
        grind
  have t : Mass.size (listBudget n v h) ≤ big ((v+4)*h) * (growth v ^ n)^(2^v) := by
    rw [← palette]
    exact g _
  have b := pow_mon n (Rat.pow_nonneg (base_nn v)) (cheap hv)
  rw [pow_pow,Nat.mul_comm (2^v),← pow_pow] at b
  have z := Rat.le_trans t (Rat.mul_le_mul_of_nonneg_left b (big_nn _))
  change Mass.size (listBudget n v h) ≤ big ((v+4)*h) * big n at z
  rw [big_prod,Nat.add_comm,big_cast,size_cast] at z
  exact Rat.natCast_le_natCast.mp z

end Branching.Program.Quartic.SparseTable
