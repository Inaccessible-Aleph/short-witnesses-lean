import FiniteTower
import RareErrors

/- Independent referee application of the submitted finite error theorem.
   t is allowed to vary with N. No condition on N relative to the reserve
   is assumed. Probability is uniform on the entire Boolean cube. -/
namespace AnonymousAudit
open Branching.Program Branching.Program.Witness Branching.Program.Information
open Branching.Program.Family.Canonical Branching.Program.Review

theorem growing {N t S d h : Nat} {Q : Type} [Fintype Q] (hn : 5 ≤ N)
    (G : Graph (Fin N) Q) (b : Bool) (size : Fintype.card Q ≤ 2^S)
    (quota : ratio t ≤ h)
    (good : ((2:Rat)^d)⁻¹ ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ b) ≤
      ((2:Rat)^(N/h))⁻¹) :
    N < tower (1024*h*h) * (d+S+2) := by
  apply AnonymousAudit.finite N (1024*h*h) (d+S+2) (Nat.succ_pos _)
  intro large
  exact Branching.Program.Review.exponential_error hn G b size quota
    (rfl : slotCount h = slotCount h) large good err

#print axioms growing
end AnonymousAudit
