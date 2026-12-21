import CombinedBounds

namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Coding
open scoped Classical
variable {q n w T : ℕ} [Fact q.Prime] {V : Type}

/- Specialize without leaving the matrix properties as hypotheses. -/
example (h : 2 ≤ n) (p : n < q)
    (G : Graph (Fin n × Fin w) V) (c : Fin n × Fin w → ZMod q → Bool) :
    ((correct (sylvester q n) Prod.fst c G T).card:ℝ) ≤
      (q:ℝ)*monomials (n*w) T +
      factor n q * (errors (sylvester q n) Prod.fst c G T).card := by
  simpa only [ZMod.card,Fintype.card_prod,Fintype.card_fin] using
    all_codes (sylvester q n) Prod.fst c G T (by simp [sylvester]) (sylvester_mix (by omega))

example (h : 2 ≤ n) (p : n < q) (G : Graph (Fin n × Fin w) V) :
    ((correct (sylvester q n) Prod.fst binary G T).card:ℝ) ≤
      (q:ℝ)*2^T*(harmonicSum q)^(n-1) +
      factor n q * (errors (sylvester q n) Prod.fst binary G T).card := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact ordinary _ G T (by simp [sylvester]) (sylvester_mix (by omega))

example (h : 4 ≤ n) (p : n < q) (G : Graph (Fin n × Fin w) V) :
    ((correct (sylvester q n) Prod.fst binary G T).card:ℝ) ≤
      min ((q:ℝ)*monomials (n*w) T) ((q:ℝ)*2^T*(harmonicSum q)^(n-1)) +
      32*n^2/(Real.log n)^2 * (errors (sylvester q n) Prod.fst binary G T).card :=
  both_bounds _ G T h p.le (by simp [sylvester]) (sylvester_mix (by omega))

end Branching.Program.Paper.Encoded.HarmonicBound

#print axioms Branching.Program.Paper.Encoded.HarmonicBound.gain_pos
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.bits_le
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.pair_weight
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.decoded
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.mass_sum
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.pair_count
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.light_count
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.charged
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.split_count
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.all_codes
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.xor_bound
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.clear_bit
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.many_silent
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.side_mem
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.side_bound
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.harmonic_log
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.harm_residue
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.volume
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.slice_count
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.harmonic_count
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.ordinary
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.factor_rate
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.first_spec
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.first_le
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.binom_tail
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.gap
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.exp_cost
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.first_windows
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.first_tight
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.sound_on
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.leak_on
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.fullBook
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.tailBook
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.realize_digits
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.word_width
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.zero_finite
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.error_finite
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.zero_digits
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.leak_rate
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.error_rate
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.error_digits
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.digit_scale
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.select_prime
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.binary_partial
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.both_bounds
#print axioms Branching.Program.Paper.Encoded.HarmonicBound.error_matching
