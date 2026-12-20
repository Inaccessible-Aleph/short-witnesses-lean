import ShortFilter
import PaperWitnesses
import PaperGrowth

/-! Keep the exact cutoff, including nonintegral K*N. The graph conversion
only costs a logarithmic number of extra space bits for fixed K. -/
noncomputable section
namespace Branching.Program.Paper
open Real Filter TraceBias Witness Witness.Graph Information Family.Canonical AnonymousAudit
open scoped Classical Topology

private theorem clock_cost (K c : ℝ) (hk : 1 ≤ K) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, logb 2 (↑⌊K*n⌋₊+1) ≤ c*n := by
  have k : 0 < K := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (logarithmic_space 1 (logb 2 (K+1)) (by norm_num : (0:ℝ) < 1/2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/c^2 : ℝ)),
    eventually_ge_atTop 1] with n a b d
  have hn : (1:ℝ) ≤ n := by exact_mod_cast d
  have pn : 0 < (n:ℝ) := by linarith
  have bd : (⌊K*n⌋₊:ℝ) + 1 ≤ (K+1)*n := by
    linarith [Nat.floor_le (show 0 ≤ K*n by positivity)]
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) bd
  rw [logb_mul (by positivity) (by positivity)] at h
  rw [one_mul,← sqrt_eq_rpow] at a
  have e : (1:ℝ) ≤ n*c^2 := (div_le_iff₀ (by positivity)).mp b
  have z : √(n:ℝ) ≤ c*n := by
    refine (sqrt_le_iff).2 ⟨by positivity,?_⟩
    nlinarith [mul_le_mul_of_nonneg_right e pn.le]
  linarith

theorem short_only (K η : ℝ) (hk : 1 ≤ K) (pos : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : Type) [Fintype Q]
      (G : Graph (Fin N) Q) (b : Bool) (S : ℝ), 0 ≤ S →
      (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short ⌊K*N⌋₊ x ∧ quartic N x ≠ b)).card : ℝ) ≤
        (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Bits (Fin N)), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ ∃ w, G.Walk G.source w G.sink ∧ Fits x w ∧
        (w.length:ℝ) ≤ K*N) →
      c*N ≤ S + (N:ℝ) - logb 2 L.card := by
  obtain ⟨c,hc,n,hn⟩ := short_witnesses K η pos
  obtain ⟨m,hm⟩ := eventually_atTop.mp (clock_cost K (c/2) hk (by positivity))
  refine ⟨c/2,by positivity,n+m,?_⟩
  intro N large Q fq G b S hs size err L ne good
  let d := ⌊K*N⌋₊
  let a := logb 2 ((d:ℝ)+1)
  have na : 0 ≤ a := logb_nonneg (by norm_num) (by simp)
  have sz : (Fintype.card (Q × Fin (d+1)) : ℝ) ≤ (2:ℝ)^(S+a) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      rpow_add (by norm_num : (0:ℝ)<2),show (2:ℝ)^a = (d:ℝ)+1 from
        rpow_logb (by norm_num) (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right size (by positivity)
  have sound : ((events (fun x ↦ (trim G d).Accepts x ∧ quartic N x ≠ b)).card : ℝ) ≤
      (2:ℝ)^((1-η)*N) := by simpa only [filter_iff] using err
  have z := hn N (by omega) _ (trim G d) b (S+a) (by positivity) sz sound L ne
    (fun x hx ↦ by
      obtain ⟨v,w,walk,f,len⟩ := good x hx
      have ok : w.length ≤ d := Nat.le_floor len
      exact ⟨v,w,up G d walk ⟨d,Nat.lt_succ_self _⟩ ok,f,len⟩)
  have am : a ≤ c/2*N := hm N (by omega)
  linarith

end Branching.Program.Paper
