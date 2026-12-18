import RenameInputs

/-! The input indices are precisely Fin N.  A chart is any choice of N
distinct coordinates in the field, in index order. -/
namespace Branching.Program.Family

open TraceBias TraceBias.Cube Witness Information Rename
open scoped Classical

variable {K Q : Type} {N m S T d : Nat}

/-- The degree convention for N ≥ 2 is the ceiling of the binary logarithm. -/
def degree (N : Nat) := (N-1).log2+1

theorem needed (N : Nat) : N ≤ 2^degree N := by
  have b := Nat.lt_log2_self (n:=N-1)
  unfold degree
  omega

theorem minimal (hN : 2 ≤ N) : 2^(degree N-1) < N := by
  have b := Nat.log2_self_le (n:=N-1) (by omega)
  unfold degree
  rw [Nat.add_sub_cancel]
  omega

theorem room (hN : 5 ≤ N) : 2^degree N ≤ 16*(N/5) := by
  have a := minimal (N:=N) (by omega)
  have e : degree N = (degree N-1)+1 := by unfold degree; omega
  rw [e,Nat.pow_succ]
  omega

structure Chart (N : Nat) (K : Type) where
  point : Fin N → K
  inj : Function.Injective point

variable (C : Chart N K)

def Chart.list := (List.finRange N).map C.point

theorem Chart.length : C.list.length = N := by simp [Chart.list]

theorem map_nd {I : Type} {f : I → K} (inj : Function.Injective f) (s : List I)
    (nd : s.Nodup) : (s.map f).Nodup := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have h := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro a
    obtain ⟨j,hj,e⟩ := List.mem_map.mp a
    exact h.1 (inj e ▸ hj)

theorem Chart.distinct : C.list.Nodup := map_nd C.inj _ (List.nodup_finRange N)

theorem Chart.has (i : Fin N) : C.point i ∈ C.list :=
  List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

def Chart.rows := C.list.take (N-2*(N/5))
def Chart.rest := C.list.drop (N-2*(N/5))
def Chart.left := C.rest.take (N/5)
def Chart.right := C.rest.drop (N/5)

theorem Chart.split : C.rows ++ (C.left ++ C.right) = C.list := by
  unfold left right
  rw [List.take_append_drop]
  exact List.take_append_drop _ _

theorem Chart.ordered : (C.rows ++ (C.left ++ C.right)).Nodup := by
  rw [C.split]
  exact C.distinct

def Chart.parts : Parts K :=
  let a := List.nodup_append.mp C.ordered
  let b := List.nodup_append.mp a.2.1
  { all := C.list
    u := C.rows
    y := C.left
    z := C.right
    hu := a.1
    hy := b.1
    hz := b.2.1
    au := (List.take_sublist _ _).subset
    ay := fun _ hi ↦ C.split ▸ List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hi)))
    az := fun _ hi ↦ C.split ▸ List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hi)))
    yu := fun i h k ↦ a.2.2 i k i (List.mem_append.mpr (.inl h)) rfl
    zu := fun i h k ↦ a.2.2 i k i (List.mem_append.mpr (.inr h)) rfl
    yz := fun i h k ↦ b.2.2 i h i k rfl }

theorem Chart.row_count : C.parts.u.length = N-2*(N/5) := by
  change C.rows.length = _
  rw [rows,List.length_take,C.length]
  omega

theorem Chart.left_count : C.parts.y.length = N/5 := by
  change C.left.length = _
  rw [left,List.length_take,rest,List.length_drop,C.length]
  omega

theorem Chart.right_count : C.parts.z.length = N/5 := by
  change C.right.length = _
  rw [right,List.length_drop,rest,List.length_drop,C.length]
  omega

theorem Chart.total : C.parts.all.length = N := C.length

theorem Chart.initial : C.parts.u.Sublist C.parts.all := List.take_sublist _ _

open Lean.Grind

variable [Field K]

/-- The polynomial is evaluated after setting all coordinates outside the chart to zero. -/
noncomputable def Chart.bit (x : Bits (Fin N)) : Bool :=
  C.parts.output (degree N) (extend C.point x)

theorem Chart.on_cube (y : Bits K) (off : ∀ i, i ∉ C.parts.all → y i = false) :
    C.bit (y ∘ C.point) = C.parts.output (degree N) y := by
  unfold bit
  rw [extend_restrict y (List.finRange N) off]

theorem Chart.data (hN : 5 ≤ N) (hs : 1 ≤ S) (sn : S ≤ N/5)
    (per : ∀ x : K, x^(2^degree N) = x) : Quartic.Data C.parts (degree N) (N/5) S where
  sp := hs
  size := sn
  rows := by rw [C.row_count]; omega
  left := C.left_count
  right := C.right_count
  lo := Nat.le_trans (by omega) (needed N)
  hi := room hN
  period := per

end Branching.Program.Family
