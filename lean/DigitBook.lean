import FixedCode
import UniformRates

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding
open scoped Classical Topology

variable {q w d k : ℕ} [Fact q.Prime]

def digits (w : ℕ) (x : ZMod q) (i : Fin w) := x.val.testBit i.val

theorem fullBook (room : q ≤ 2^w) :
    ∃ b : Book (ZMod q) (Fin w) (ZMod q) w, b.enc = digits w := by
  refine ⟨⟨digits w,binary_injective room,Function.Embedding.refl _,fun _ ↦ univ,
    fun _ ↦ by simp,?_⟩,rfl⟩
  exact fun _ _ h ↦ binary_injective room (funext fun j ↦ h _ (mem_univ j))

theorem tailBook (nq : 2^d < q) (upper : q ≤ 2^d+2^k) (kd : k ≤ d) :
    ∃ b : Book (ZMod q) (Fin (d+1)) (Fin (q-2^d)) (k+1), b.enc = digits (d+1) := by
  let top : Fin (d+1) := ⟨d,by omega⟩
  let idx : Fin k → Fin (d+1) := fun j ↦ ⟨j.val,by omega⟩
  let S := insert top (univ.image idx)
  let g : Fin (q-2^d) → ZMod q := fun y ↦ ↑(2^d + y.val)
  have gv (y) : (g y).val = 2^d+y.val := ZMod.val_natCast_of_lt (by omega)
  have gi : Function.Injective g := by
    intro x y e
    have h := congrArg ZMod.val e
    rw [gv,gv] at h
    exact Fin.ext (by omega)
  have room : q ≤ 2^(d+1) := by
    have m := Nat.pow_le_pow_right (by decide : 0 < 2) kd
    rw [pow_succ]; omega
  refine ⟨⟨digits _,binary_injective room,⟨g,gi⟩,fun _ ↦ S,?_,?_⟩,rfl⟩
  · intro _
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (by simp)) _)
  · intro b x fit
    change ∀ j ∈ S, x.val.testBit j.val = (g b).val.testBit j.val at fit
    have r : b.val < 2^k := by omega
    have u := fit top (mem_insert_self _ _)
    change x.val.testBit d = (g b).val.testBit d at u
    rw [gv,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow
      (r.trans_le (Nat.pow_le_pow_right (by decide) kd)),Bool.not_false] at u
    have p : 2^d ≤ x.val := by
      by_contra! z
      rw [Nat.testBit_lt_two_pow z] at u
      contradiction
    let a := x.val-2^d
    have eq : x.val=2^d+a := by unfold a; omega
    have v : a < 2^k := by have := ZMod.val_lt x; omega
    have ab : a = b.val := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases l : j < k
      · let y : Fin k := ⟨j,l⟩
        have h := fit (idx y) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ y)))
        change x.val.testBit j = (g b).val.testBit j at h
        rwa [eq,gv,Nat.testBit_two_pow_add_gt (l.trans_le kd),
          Nat.testBit_two_pow_add_gt (l.trans_le kd)] at h
      · have h := Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_gt l)
        rw [Nat.testBit_lt_two_pow (v.trans_le h),Nat.testBit_lt_two_pow (r.trans_le h)]
    apply ZMod.val_injective
    change x.val = (g b).val
    rw [eq,ab,gv]

end Branching.Program.Paper.Encoded.HarmonicBound
end
