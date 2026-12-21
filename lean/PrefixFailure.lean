import DenseFiber
import PrefixCode
import PrefixCount
import PaperDegree

/-! Why a short positive subset does not suffice at subexponential error. -/
noncomputable section
namespace Branching.Program.Paper.Example
open TraceBias Family Family.Canonical Family.Formula Witness Filter Real
open scoped Classical Topology
attribute [local instance] Canonical.irr Canonical.charTwo

def small (N r : ℕ) (b : Bool) : Prop :=
  ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
    (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 32*N^4 ∧
    (∀ x, quartic N x = b → G.Accepts x) ∧
    (events (fun x ↦ G.Accepts x ∧ quartic N x ≠ b)).card ≤ 2^(N-r) ∧
    ∃ L : Finset (Bits (Fin N)), L.Nonempty ∧
      (∀ x ∈ L, quartic N x = b ∧ G.Short r x) ∧ deficit N L.card ≤ (r:ℝ)+4

theorem prefix_family : ∀ᶠ N : ℕ in atTop, ∀ r ≤ N, ∀ b, small N r b := by
  filter_upwards [dense_fibers,eventually_ge_atTop 20480] with N dense hn
  intro r hr b
  obtain ⟨v,L,sub,ne,eq,df⟩ := heavy hr (fiber N b) (dense b).2.2
  let l := gates (Canonical.table N)
  let i : Fin N := ⟨0,by omega⟩
  let w := word hr v
  let c := compile w i l
  let G := graph c b
  have ev : ∀ x, quartic N x = eval l x := (quartic_degree (N:=N) (by omega)).1
  have iff' (x) : G.Accepts x ↔ key hr x = v ∨ quartic N x = b := by
    rw [ev]
    exact (computes x b w i l).trans (or_congr (fits_word hr v x) Iff.rfl)
  refine ⟨Node c,inferInstance,G,rank,fun _ _ _ e ↦ dag e,?_,
    fun x h ↦ (iff' x).mpr (.inr h),?_,L,ne,?_,df⟩
  · have ll : l.length ≤ N^4 := gate_bound _
    have nn : N ≤ N^4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < N)
        (by decide : 1 ≤ 4)
    apply (program_size w i l).trans
    have wl : w.length = r := word_length _ _
    omega
  · apply cylinder hr v
    intro x hx
    have he : G.Accepts x ∧ quartic N x ≠ b := by simpa [events] using hx
    obtain ⟨h,e⟩ := he
    exact ((iff' x).mp h).resolve_right e
  · intro x hx
    refine ⟨in_fiber.mp (sub hx),?_⟩
    have a := quick x b w i l ((fits_word hr v x).mpr (eq x hx))
    rw [show w.length = r from word_length _ _] at a
    exact a

/-- This would refute the proposed weakening with K = 1 even if
every positive must be accepted, with arbitrary long paths allowed. -/
def violates (N : ℕ) (b : Bool) (ε c : ℝ) : Prop :=
  ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
    (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 32*N^4 ∧
    (∀ x, quartic N x = b → G.Accepts x) ∧
    ((events (fun x ↦ G.Accepts x ∧ quartic N x ≠ b)).card : ℝ) ≤ ε*2^N ∧
    ∃ L : Finset (Bits (Fin N)), L.Nonempty ∧
      (∀ x ∈ L, quartic N x = b ∧ G.Short N x) ∧
      logb 2 (Fintype.card Q) + deficit N L.card < c*N

end Branching.Program.Paper.Example
