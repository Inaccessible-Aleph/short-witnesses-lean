import PrefixFailure

/- Test Y = 0, then use the full exact evaluation as fallback. -/
noncomputable section
namespace Branching.Program.Paper.ZeroSlice
open Family Family.Formula Family.Canonical Example Witness TraceBias Real Filter
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N : ℕ}

def zeros (N : ℕ) : Word (Fin N) := (left N).map (fun i ↦ (i,false))

theorem length : (zeros N).length = N/5 := by
  rw [zeros,List.length_map,left,List.length_take,rest,List.length_drop,List.length_finRange]
  omega

theorem parity_false {I : Type} (s : List I) (f : I → Bool)
    (h : ∀ j ∈ s, f j = false) : parity s f = false := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [parity,h a (by simp),ih (fun j hj ↦ h j (by simp [hj])),Bool.false_xor]

theorem vanish (hn : 4096 ≤ N/5) {x : Bits (Fin N)}
    (hit : Fits x (zeros N)) : quartic N x = false := by
  rw [(quartic_degree hn).1,eval,Family.Formula.gates,Family.Formula.terms,parity_map,parity_cross]
  apply parity_false
  intro i hi
  have off : x i = false := hit (i,false) (by simp [zeros,hi])
  apply parity_false
  intro t _
  simp [gate,off]

theorem cover (E : Finset (Bits (Fin N))) (h : ∀ x, Fits x (zeros N) → x ∈ E) :
    2^N ≤ E.card * 2^(N/5) := by
  let clear (x : Bits (Fin N)) (i : Fin N) := if i ∈ left N then false else x i
  have ok (x : Bits (Fin N)) : clear x ∈ E := by
    apply h
    intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    simp [clear,hi]
  let enc (x : Bits (Fin N)) : ↥E × Bits (Fin (left N).length) :=
    (⟨clear x,ok x⟩,fun i ↦ x ((left N).get i))
  have inj : Function.Injective enc := by
    intro x y e
    funext i
    by_cases hi : i ∈ left N
    · obtain ⟨j,rfl⟩ := List.get_of_mem hi
      exact congrFun (congrArg Prod.snd e) j
    · have g : clear x = clear y := congrArg (fun t ↦ t.1.val) e
      simpa [clear,hi] using congrFun g i
  have card := Fintype.card_le_of_injective enc inj
  have size : (left N).length = N/5 := by simpa [zeros] using (length (N:=N))
  rw [Fintype.card_prod,Fintype.card_coe] at card
  simpa [Bits,size] using card

end Branching.Program.Paper.ZeroSlice
end
