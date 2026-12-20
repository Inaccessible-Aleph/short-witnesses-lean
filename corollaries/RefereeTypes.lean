import ShortOnly
import HardInput
import PrefixFailure

/- Statements reconstructed without shortened event names or macros from the paper. -/
noncomputable section
namespace SecondLook
open Branching.Program Branching.Program.Paper Branching.Program.Family.Canonical
open Branching.Program.Witness Real Filter
open scoped Classical Topology

def cheap {N : ℕ} {Q : Type} (G : Graph (Fin N) Q) (x : Fin N → Bool) (m : ℝ) :=
  ∃ w : List (Fin N × Bool), G.Walk G.source w G.sink ∧
    (∀ p ∈ w, x p.1 = p.2) ∧ (w.length:ℝ) ≤ m

theorem cutoff {N : ℕ} {Q : Type} (G : Graph (Fin N) Q) (x : Fin N → Bool)
    (m : ℝ) (h : 0 ≤ m) : cheap G x m ↔ G.Short ⌊m⌋₊ x := by
  constructor
  · rintro ⟨w,p,f,l⟩
    exact ⟨w,p,f,Nat.le_floor l⟩
  · rintro ⟨w,p,f,l⟩
    exact ⟨w,p,f,(Nat.cast_le.mpr l).trans (Nat.floor_le h)⟩

theorem short_count (K η : ℝ) (hk : 1 ≤ K) (pos : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (Q : Type) [Fintype Q]
      (G : Graph (Fin n) Q) (b : Bool) (S : ℝ), 0 ≤ S →
      (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ cheap G x (K*n) ∧ quartic n x ≠ b)).card:ℝ) ≤
        (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Fin n → Bool), L.Nonempty →
      (∀ x ∈ L, quartic n x = b ∧ cheap G x (K*n)) →
      c*n ≤ S + (n:ℝ) - logb 2 L.card := by
  obtain ⟨c,h,n₀,applyc⟩ := short_only K η hk pos
  refine ⟨c,h,n₀,?_⟩
  intro n hn Q fq G b S hs size err L ne one
  have kn : 0 ≤ K*n := mul_nonneg (by linarith) (Nat.cast_nonneg n)
  simp only [fun x ↦ cutoff G x (K*n) kn] at err
  exact applyc n hn Q G b S hs size err L ne one

/-- Obtain a nonvacuous hard positive in any eligible subfamily. -/
theorem hard_member (η : ℝ) (pos : 0 < η) :
    ∃ R₀ : ℝ, ∀ {n : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), 5 ≤ n → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Accepts x ∧ quartic n x ≠ b)).card:ℝ) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Fin n → Bool), L.Nonempty →
      (∀ x ∈ L, quartic n x = b ∧ G.Accepts x) →
      R₀ ≤ (n:ℝ)/(S + (n-logb 2 L.card) + 2) →
      ∃ x ∈ L, quartic n x = b ∧ G.Accepts x ∧
        ∀ w, G.Walk G.source w G.sink → Fits x w →
         (n:ℝ) * √(logb 2 (logb 2 (logb 2 ((n:ℝ)/(S+(n-logb 2 L.card)+2))))) /
           52428800 ≤ w.length := by
  obtain ⟨r,hr⟩ := Time.superlinear η pos
  refine ⟨r,?_⟩
  intro n Q fq G b S hn hs sz er L ne one large
  obtain ⟨x,hx,hard⟩ := Time.attain G ne ((n:ℝ)*Time.rate (Time.scale n S L.card)/52428800)
    (fun _ h ↦ hr G b S hn hs sz er L ne (fun x hx ↦ ⟨(one x hx).1,h x hx⟩) large)
  exact ⟨x,hx,(one x hx).1,(one x hx).2,hard⟩

/-- Include a bound on short false positives in addition to the all-error bound. -/
theorem prefix_count (ε : ℕ → ℝ) (bounds : ∀ᶠ n in atTop, 0 < ε n ∧ ε n ≤ 1)
    (slow : Tendsto (fun n : ℕ ↦ logb 2 (1/ε n)/n) atTop (𝓝 0)) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∀ b : Bool,
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin n) Q) (ρ : Q → ℕ),
      (∀ u l v, G.edge u l v → ρ v < ρ u) ∧ Fintype.card Q ≤ 32*n^4 ∧
      (∀ x, quartic n x = b → G.Accepts x) ∧
      ((events (fun x ↦ G.Accepts x ∧ quartic n x ≠ b)).card:ℝ) ≤ ε n*2^n ∧
      (∀ t, ((events (fun x ↦ G.Short t x ∧ quartic n x ≠ b)).card:ℝ) ≤ ε n*2^n) ∧
      ∃ L : Finset (Fin n → Bool), L.Nonempty ∧
        (∀ x ∈ L, quartic n x = b ∧ cheap G x n) ∧
        logb 2 (Fintype.card Q) + ((n:ℝ)-logb 2 L.card) < a n*n := by
  obtain ⟨a,lim,ok⟩ := Example.subexponential ε bounds slow
  refine ⟨a,lim,?_⟩
  filter_upwards [ok] with n h
  intro b
  obtain ⟨Q,fq,G,ρ,dag,sz,good,err,L,ne,one,d⟩ := h b
  refine ⟨Q,fq,G,ρ,dag,sz,good,err,?_,L,ne,?_,d⟩
  · intro t
    apply le_trans _ err
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    have pair : G.Short t x ∧ quartic n x ≠ b := by simpa [events] using hx
    obtain ⟨⟨w,p,f,_⟩,neg⟩ := pair
    have pair' : G.Accepts x ∧ quartic n x ≠ b := ⟨⟨w,p,f⟩,neg⟩
    simpa [events] using pair'
  · intro x hx
    obtain ⟨v,w,p,f,l⟩ := one x hx
    exact ⟨v,w,p,f,Nat.cast_le.mpr l⟩

#print axioms short_count
#print axioms hard_member
#print axioms prefix_count
end SecondLook
