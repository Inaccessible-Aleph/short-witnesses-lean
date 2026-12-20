import WitnessTime
import DenseFiber

/-! An actual hard positive input at each sufficiently large length.
Polynomial size is measured in vertices, with arbitrary fixed exponent. -/
noncomputable section
namespace Branching.Program.Paper.Time
open TraceBias Witness Witness.Graph Family.Canonical Real Filter
open scoped Classical

variable {N : ℕ} {Q : Type} [Fintype Q]

omit [Fintype Q] in
theorem attain (G : Graph (Fin N) Q) {L : Finset (Bits (Fin N))} (ne : L.Nonempty)
    (a : ℝ) (all : ∀ t : ℕ, (∀ x ∈ L, G.Short t x) → a ≤ t) :
    ∃ x ∈ L, ∀ w, G.Walk G.source w G.sink → Fits x w → a ≤ w.length := by
  by_cases h : 0 < a
  · by_contra! fail
    have k := all (⌈a⌉₊-1) (fun x hx ↦ by
      obtain ⟨w,p,f,l⟩ := fail x hx
      have m := Nat.lt_ceil.mpr l
      exact ⟨w,p,f,by omega⟩)
    have m : ⌈a⌉₊ ≤ ⌈a⌉₊-1 := Nat.ceil_le.mpr k
    have := Nat.ceil_pos.mpr h
    omega
  · obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun _ _ _ ↦ (le_of_not_gt h).trans (Nat.cast_nonneg _)⟩

private theorem poly_at {T C : ℕ} (G : Graph (Fin N) Q) (b : Bool)
    (hn : 5 ≤ N) (size : Fintype.card Q ≤ N^C)
    (correct : ∀ x, G.Accepts x ↔ quartic N x = b)
    (ne : (fiber N b).Nonempty) (d : deficit N (fiber N b).card ≤ 4)
    (cost : (C:ℝ)*logb 2 N + 8 ≤ √(N:ℝ))
    (one : ∀ x ∈ fiber N b, G.Short T x) : (N:ℝ) ≤ (factor N T 1)^2 := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lg : 0 ≤ logb 2 (N:ℝ) :=
    logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
  have sz : (Fintype.card Q:ℝ) ≤ (2:ℝ)^((C:ℝ)*logb 2 N) := by
    rw [← logb_pow,rpow_logb (by norm_num) (by norm_num) (by positivity)]
    exact_mod_cast size
  have err : ((events (fun x ↦ G.Accepts x ∧ quartic N x ≠ b)).card:ℝ) ≤
      (2:ℝ)^((1-(1:ℝ))*N) := by simp [events,correct]
  have a := finite_real hn (by norm_num : (0:ℝ)<1) G b (by positivity) sz err
    (fiber N b) ne (fun x hx ↦ ⟨in_fiber.mp hx,one x hx⟩)
  have f : 2 ≤ factor N T 1 := big_factor
  have h := a.trans (mul_le_mul_of_nonneg_left
    (show (C:ℝ)*logb 2 N + deficit N (fiber N b).card + 4 ≤ √(N:ℝ) by linarith)
    (show 0 ≤ factor N T 1 by linarith))
  have le : √(N:ℝ) ≤ factor N T 1 := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr pos)
    rwa [Real.mul_self_sqrt pos.le]
  exact (sqrt_le_iff.mp le).2

theorem polynomial_vertices (C : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin N) Q) (b : Bool),
      Fintype.card Q ≤ N^C → (∀ x, G.Accepts x ↔ quartic N x = b) →
      ∃ x, quartic N x = b ∧ ∀ w, G.Walk G.source w G.sink → Fits x w →
        (N:ℝ) * rate N / 52428800 ≤ w.length := by
  obtain ⟨R,hR⟩ := threshold ⌈1/(1:ℝ)⌉₊
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 5, dense_fibers,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    tendsto_natCast_atTop_atTop.eventually
      (logarithmic_space C 8 (by norm_num : (0:ℝ)<1/2))] with n hn d big c
  intro Q fq G b sz exactOn
  obtain ⟨ne,bd,_⟩ := d b
  obtain ⟨hx,hy⟩ := hR _ big
  rw [← sqrt_eq_rpow] at c
  obtain ⟨x,hx',hard⟩ := attain G ne ((n:ℝ)*rate n/52428800)
    (fun t h ↦ invert_time hn hx hy (poly_at G b hn sz exactOn ne bd c h))
  exact ⟨x,in_fiber.mp hx',hard⟩

end Branching.Program.Paper.Time
