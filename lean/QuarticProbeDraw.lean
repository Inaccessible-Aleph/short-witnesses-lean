import QuarticProbeCharge
import ProbeEvents

/-!
# SamplingBounds uniform probes of three unequal blocks
-/
namespace Branching.Program.Quartic.Probe
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open scoped Classical

variable {K Q X : Type} {P : Parts K} {r B : Nat}
abbrev Point (K : Type) := K × K × K

/-- The three blocks need not have the same lengths. -/
structure Pool (P : Parts K) : Prop where
  u : P.u ≠ []
  y : P.y ≠ []
  z : P.z ≠ []

variable (H : Pool P)

def trials (H : Pool P) :=
  (Mass.uniform P.u H.u).pair ((Mass.uniform P.y H.y).pair (Mass.uniform P.z H.z))

theorem avg_trials : IsAverage (trials H) :=
  (Mass.uniform_avg ..).pair ((Mass.uniform_avg ..).pair (Mass.uniform_avg ..))

noncomputable def gap (s : List K) (f : X → K) (i : X) := decide (f i ∉ s)

noncomputable def prob (ls s : List K) :=
  (ls.length : Rat)⁻¹ * ((Parts.free ls s).length : Rat)

theorem gap_rate (s ls : List K) (h : ls ≠ []) :
    rate (Mass.uniform ls h) (gap s id) = prob ls s := by
  rw [rate,Mass.uniform_eval,size_cast,prob,← Three.avoid_count]
  rfl

theorem prob_u (s : List K) :
    rate (trials H) (gap s Prod.fst) = prob P.u s := by
  rw [← gap_rate s P.u H.u]
  apply (Mass.uniform P.u H.u).congr
  intro x
  exact ((Mass.uniform_avg P.y H.y).pair (Mass.uniform_avg P.z H.z)).const (Leaf.bit (gap s id x))

theorem prob_y (s : List K) :
    rate (trials H) (gap s (fun i ↦ i.2.1)) = prob P.y s := by
  rw [← gap_rate s P.y H.y]
  refine Eq.trans ((Mass.uniform_avg P.u H.u).const
    ((Mass.uniform P.y H.y).pair (Mass.uniform P.z H.z) fun t ↦
      Leaf.bit (gap s id t.1))) ?_
  apply (Mass.uniform P.y H.y).congr
  intro y
  exact (Mass.uniform_avg P.z H.z).const (Leaf.bit (gap s id y))

theorem prob_z (s : List K) :
    rate (trials H) (gap s (fun i ↦ i.2.2)) = prob P.z s := by
  rw [← gap_rate s P.z H.z]
  exact ((Mass.uniform_avg P.u H.u).const
    ((Mass.uniform P.y H.y) fun _ ↦ rate (Mass.uniform P.z H.z) (gap s id))).trans
      ((Mass.uniform_avg P.y H.y).const _)

noncomputable def full (ls s : List K) (r : Nat) :=
  decide (threshold ls.length r ≤ (Parts.free ls s).length)

theorem one_arm (ls s : List K) (f : Point K → K)
    (eq : rate (trials H) (gap s f) = prob ls s)
    (hn : 2^(r+2) ≤ ls.length) (B : Nat) :
    (Three.draws (trials H) (length (r+3) B) fun l ↦
      loss (full ls s r) (accept B (gap s f) l) (full ls s (r+7))) ≤ tiny B := by
  apply one_loss (avg_trials H)
  · intro ok
    rw [eq]
    exact Rat.le_trans (Three.sample_ratio hn)
      (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (of_decide_eq_true ok))
        (by have p : 0 < (ls.length : Rat) := by
              have h := Rat.natCast_le_natCast.mpr (show 1 ≤ ls.length from
                Nat.lt_of_lt_of_le (p2 _) hn)
              grind
            exact Rat.le_of_lt (Rat.inv_pos.mpr p)))
  · intro e
    have u : (Parts.free ls s).length ≤ threshold ls.length (r+7) := by
      simp only [full, decide_eq_false_iff_not] at e
      omega
    rw [eq]
    apply Three.small_ratio _ (Nat.lt_of_lt_of_le (p2 _) hn)
    rw [show r+3+6 = r+7+2 by omega]
    exact Nat.le_trans (Nat.mul_le_mul_left _ u) (high_threshold ..)

end Branching.Program.Quartic.Probe
