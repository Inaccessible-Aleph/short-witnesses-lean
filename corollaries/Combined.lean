import HardInput
import ShortOnly

/- Independent report. A stronger statement for the DAG model in the paper. -/
noncomputable section
namespace SecondLook
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program.Paper Branching.Program.Paper.Time AnonymousAudit
open Real
open scoped Classical
variable {Q : Type} [Fintype Q] {N T : ℕ}

theorem length_bound (G : Graph (Fin N) Q) (ρ : Q → ℕ)
    (dag : ∀ u a v, G.edge u a v → ρ v < ρ u) {q t : Q} {w : Word (Fin N)}
    (p : G.Walk q w t) : w.length < Fintype.card Q := by
  let nodes := fun b ↦ (Finset.univ : Finset Q).filter (fun j ↦ ρ j ≤ ρ b)
  have drop {x y} (h : ρ y < ρ x) : (nodes y).card < (nodes x).card := by
    apply Finset.card_lt_card
    constructor
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        le_trans (Finset.mem_filter.mp hi).2 h.le⟩
    · intro sub
      have hx : x ∈ nodes x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩
      exact h.not_ge (Finset.mem_filter.mp (sub hx)).2
  suffices w.length < (nodes q).card from lt_of_lt_of_le this (Finset.card_le_univ _)
  induction p with
  | empty q =>
    exact Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩⟩
  | silent e _ ih => exact lt_trans ih (drop (dag _ _ _ e))
  | query e _ ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (drop (dag _ _ _ e))

/-- Only inputs admitting a short false acceptance count, even for varying T.
The rank is just a topological order, with no required numerical upper bound. -/
theorem combined (η : ℝ) (pos : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (ρ : Q → ℕ), (∀ u a v, G.edge u a v → ρ v < ρ u) →
      ∀ (b : Bool) (S : ℝ), 5 ≤ N → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Fin N → Bool), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R₀ ≤ scale N S L.card →
      (N:ℝ) * rate (scale N S L.card) / 52428800 ≤ T := by
  obtain ⟨r,hr⟩ := threshold ⌈1/η⌉₊
  refine ⟨r,?_⟩
  intro N T Q fq G ρ dag b S hn hs size err L ne one large
  let m := min T (Fintype.card Q - 1)
  have iff' (x) : G.Short m x ↔ G.Short T x := by
    constructor
    · rintro ⟨w,p,ok,l⟩
      exact ⟨w,p,ok,le_trans l (min_le_left _ _)⟩
    · rintro ⟨w,p,ok,l⟩
      have lt := length_bound G ρ dag p
      exact ⟨w,p,ok,le_min l (by omega)⟩
  have sz : (Fintype.card (Q × Fin (m+1)) : ℝ) ≤ (2:ℝ)^(S+S) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,rpow_add (by norm_num : (0:ℝ)<2)]
    have h : m+1 ≤ Fintype.card Q := by
      have z : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨G.source⟩
      unfold m
      omega
    exact mul_le_mul size ((Nat.cast_le.mpr h).trans size) (Nat.cast_nonneg _) (by positivity)
  have er : ((events (fun x ↦ (trim G m).Accepts x ∧ quartic N x ≠ b)).card:ℝ) ≤
      (2:ℝ)^((1-η)*N) := by simpa only [filter_iff,iff'] using err
  have accepted : ∀ x ∈ L, quartic N x = b ∧ (trim G m).Short T x := by
    intro x hx
    obtain ⟨w,p,f,l⟩ := (filter_short G m x).mpr ((iff' x).mpr (one x hx).2)
    exact ⟨(one x hx).1,w,p,f,l.trans (min_le_left _ _)⟩
  have cap := finite_real hn pos (trim G m) b (add_nonneg hs hs) sz er L ne accepted
  obtain ⟨hx,hy⟩ := hr _ large
  apply invert_time hn hx hy (η:=η)
  have d := deficit_nonneg L ne
  have f : 2 ≤ factor N T η := big_factor
  apply (div_le_iff₀ (by positivity : 0 < S + deficit N L.card + 2)).mpr
  apply cap.trans
  rw [pow_two (factor N T η),mul_assoc (factor N T η) (factor N T η)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  nlinarith

#print axioms length_bound
#print axioms combined
end SecondLook
