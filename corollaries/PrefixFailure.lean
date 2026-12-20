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

theorem subexponential (ε : ℕ → ℝ) (bounds : ∀ᶠ n in atTop, 0 < ε n ∧ ε n ≤ 1)
    (slow : Tendsto (fun n : ℕ ↦ logb 2 (1/ε n)/n) atTop (𝓝 0)) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ b : Bool, violates n b (ε n) (a n) := by
  have decay : Tendsto (fun n : ℕ ↦ √(n:ℝ)/n) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun t ht ↦ Eventually.of_forall
      (fun n ↦ ht.trans_le (by positivity)),?_⟩
    intro t ht
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/t^2 : ℝ))]
      with n hn large
    have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have f : (1:ℝ) < n*t^2 := (div_lt_iff₀ (by positivity)).mp large
    apply (div_lt_iff₀ pn).mpr
    apply (Real.sqrt_lt (by positivity) (by positivity)).2
    nlinarith [mul_lt_mul_of_pos_right f pn]
  refine ⟨fun n ↦ √(n:ℝ)/n + logb 2 (1/ε n)/n, by simpa using decay.add slow, ?_⟩
  filter_upwards [prefix_family,bounds,
    slow.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually
      (logarithmic_space 4 10 (by norm_num : (0:ℝ) < 1/2))]
    with n family bd e hn lg
  intro b
  let y := logb 2 (1/ε n)
  let r := ⌈y⌉₊
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have yn : 0 ≤ y := logb_nonneg (by norm_num) ((le_div_iff₀ bd.1).mpr (by linarith [bd.2]))
  have a : y < 1/2*(n:ℝ) := (div_lt_iff₀ pn).mp e
  have rr : (r:ℝ) < y+1 := Nat.ceil_lt_add_one yn
  have rn : r ≤ n := by
    exact_mod_cast (show (r:ℝ) ≤ n by linarith)
  obtain ⟨Q,fq,G,ρ,dag',sz,hpos,err,L,ne,good,d⟩ := family r rn b
  refine ⟨Q,fq,G,ρ,dag',sz,hpos,?_,L,ne,?_,?_⟩
  · have yp : 0 < 1/ε n := one_div_pos.mpr bd.1
    have p := (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) yp).mp
      (show logb 2 (1/ε n) ≤ (r:ℝ) from Nat.le_ceil _)
    rw [rpow_natCast,div_le_iff₀ bd.1] at p
    have m := mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ (2:ℝ)^(n-r))
    rw [mul_one,← mul_assoc,← pow_add,Nat.sub_add_cancel rn,mul_comm _ (ε n)] at m
    exact (show ((events (fun x ↦ G.Accepts x ∧ quartic n x ≠ b)).card:ℝ) ≤
      (2:ℝ)^(n-r) by exact_mod_cast err).trans m
  · intro x hx
    obtain ⟨f,w,p,fit,le⟩ := good x hx
    exact ⟨f,w,p,fit,le.trans rn⟩
  · have : Nonempty Q := ⟨G.source⟩
    have cap : (Fintype.card Q:ℝ) ≤ (2:ℝ)^5 * (n:ℝ)^4 := by
      rw [show (2:ℝ)^5 = 32 by norm_num]
      exact_mod_cast sz
    have g := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (show 0 < (Fintype.card Q:ℝ) by exact_mod_cast Fintype.card_pos) cap
    rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow,
      logb_self_eq_one (by norm_num : (1:ℝ)<2)] at g
    push_cast at g
    rw [← sqrt_eq_rpow] at lg
    change logb 2 (Fintype.card Q) + deficit n L.card <
      (√(n:ℝ)/n + y/n)*n
    rw [add_mul,div_mul_cancel₀ _ pn.ne',div_mul_cancel₀ _ pn.ne']
    linarith

end Branching.Program.Paper.Example
