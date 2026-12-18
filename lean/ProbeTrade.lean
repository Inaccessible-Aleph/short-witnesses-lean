import ProbePrice
import ProbeBoost

/-!
# The three-grid correlation inequality with additive space and precision
-/
open Lean.Grind
namespace Branching.Program.Three.Probe
open TraceBias TraceBias.Cube Branching.Program.Dyadic Color Family
open scoped Classical

variable {K Q F : Type} {k t B S T m N : Nat}

variable [Field F] [IsCharP F 2] (D : Deck F) (L : Layout K F)
  (all : List K) (A : Machine K Q)

theorem additive_correlation (ha : ∀ i, i ∈ all) (qs : List Q) (hq : ∀ q, q ∈ qs)
    (states : qs.length ≤ 2^S) (period : ∀ x : F, x^(2^m) = x)
    (odd : ∃ i, m = 2*i+1) (card : D.items.length = 2^m) (hb : 0 < B)
    (size : 2^(196*k+975)*(k+1)*(S+B) ≤ D.items.length*m) (time : T ≤ k * D.grid.length) :
    -(8*tiny B) ≤ law all (signed D L A m T) ∧ law all (signed D L A m T) ≤ 8*tiny B := by
  rw [← product_cost] at size
  have hp := Nat.lt_of_lt_of_le (show 0 < 4 by decide) (segment_lower k 4)
  have ht := Nat.lt_of_lt_of_le hp (lower_cost k S hb)
  have full := Nat.le_trans size (D.rows_fit card)
  have w : segments k 4 ≤ D.grid.length ∧ 2^(2*k+2) ≤ D.grid.length := by
    exact ⟨Nat.le_trans (lower_cost k S hb) (Nat.le_trans (Nat.le_mul_of_pos_left _ (p2 _)) full),
      Nat.le_trans (p2_le (by unfold bitsNeeded; omega))
        (Nat.le_trans (Nat.le_mul_of_pos_right _ ht) full)⟩
  have nn := Nat.lt_of_lt_of_le hp w.1
  obtain ⟨ns,np,nt,nc⟩ := schedule T _ hp
  have u := D.long_bias L period odd card all ha ht size
  have h := tail false D.grid.length ns.sum (T / segments k 4 + 1) k (2*k) 4 nn
    (by rw [nt,Nat.mul_comm]; exact time) (red_ge k) (fits w.1 time)
  unfold cutoff at u
  rw [show 2*(k+3)+3 = 2*k+3+6 by omega] at u
  have v := boost D L A ns w.2 nc h u qs hq states B
  unfold target at v
  rw [np,nt] at v
  have e := total_cost k S B
  unfold signed
  grind

end Branching.Program.Three.Probe

namespace Branching.Program.Three
open TraceBias Family Branching.Program.Dyadic
variable {N S T k B : Nat} {Q F : Type} {f : Boolean N}

def AdditiveTrade (f : Boolean N) : Prop :=
  ∀ {Q : Type} {k S B T : Nat}, 4 ≤ N.log2 → 0 < B →
    2^(196*k+975)*(k+1)*(S+B) ≤ side N*width N →
    ∀ (A : Machine (Fin N) Q) (qs : List Q), (∀ q, q ∈ qs) → qs.length ≤ 2^S →
    T ≤ k * (side N * side N) →
    -(8*tiny B) ≤ 2*successRate A f T-1 ∧ 2*successRate A f T-1 ≤ 8*tiny B

theorem AdditiveTrade.random {I : Type} (tr : AdditiveTrade f) (hn : 4 ≤ N.log2) (hb : 0 < B)
    (h : 2^(196*k+975)*(k+1)*(S+B) ≤ side N*width N)
    (A : I → Machine (Fin N) Q) (μ : Mass I) (av : IsAverage μ)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (time : T ≤ k*(side N * side N)) :
    -(8*tiny B) ≤ 2*(μ fun i ↦ successRate (A i) f T)-1 ∧
    2*(μ fun i ↦ successRate (A i) f T)-1 ≤ 8*tiny B := by
  have up := av.bound (f:=fun i ↦ 2*successRate (A i) f T-1)
    (fun i ↦ (tr hn hb h (A i) qs all size time).2)
  have lo := μ.mono (fun _ ↦ -(8*tiny B)) (fun i ↦ 2*successRate (A i) f T-1)
    (fun i ↦ (tr hn hb h (A i) qs all size time).1)
  rw [av.const] at lo
  rw [Mass.sub,Mass.scale,av.one] at up lo
  exact ⟨lo,up⟩

variable [Field F] [IsCharP F 2] (D : Deck F) (L : Layout (Fin N) F)

theorem additive_output (length : D.items.length = side N)
    (period : ∀ x : F, x^(2^width N) = x) : AdditiveTrade (D.out L (width N)) := by
  intro Q k S B T _ hb h A qs all size time
  have r := Probe.additive_correlation D L (List.finRange N) A List.mem_finRange qs all size
    period (odd_width N) length hb (by rw [length]; exact h)
      (by rw [D.grid_size,length]; exact time)
  rw [signed_eq] at r
  exact r

end Branching.Program.Three
