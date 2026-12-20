import Combined
import RareEarly
import Explicit
import RefereeTypes

/-!
# Time and the distribution of early witnesses

The original paper model uses DAGs. Here the time conclusion also applies to finite
walks with unrestricted cycles. The exceptional fraction is conditional on the target
fiber and the size exponent is real.
-/
noncomputable section
namespace Branching.Program.Paper.Time
open Branching.Program.Witness Branching.Program.Family.Canonical
open Real Filter AnonymousAudit SecondLook
open scoped Classical

variable {N T : ℕ} {Q : Type} [Fintype Q]

/-- Even on a cyclic graph the cutoff can be capped at the number of vertices minus one.
We count literal occurrences. Silent edges are free. -/
theorem cap (G : Graph (Fin N) Q) (x : Fin N → Bool) :
    G.Short (min T (Fintype.card Q - 1)) x ↔ G.Short T x := by
  constructor
  · rintro ⟨w,p,f,h⟩
    exact ⟨w,p,f,h.trans (min_le_left _ _)⟩
  intro short
  let can (k : ℕ) (q : Q) :=
    ∃ w, G.Walk q w G.sink ∧ Fits x w ∧ w.length ≤ k
  let reach (k : ℕ) := (Finset.univ : Finset Q).filter (can k)
  have mem (q : Q) (k : ℕ) : q ∈ reach k ↔ can k q := by simp [reach]
  have sub (k : ℕ) : reach k ⊆ reach (k+1) := by
    intro q h
    obtain ⟨w,p,f,l⟩ := (mem q k).mp h
    exact (mem _ _).mpr ⟨w,p,f,Nat.le_succ_of_le l⟩
  have stop : ∃ k < Fintype.card Q, reach k = reach (k+1) := by
    by_contra! strict
    have grow (k : ℕ) (hk : k ≤ Fintype.card Q) : k < (reach k).card := by
      induction k with
      | zero =>
        exact Finset.card_pos.mpr ⟨G.sink,(mem _ _).mpr
          ⟨[],.empty _,by simp [Fits],le_rfl⟩⟩
      | succ k ih =>
        have lt : (reach k).card < (reach (k+1)).card :=
          Finset.card_lt_card ⟨sub k, fun rev ↦
            strict k (Nat.lt_of_succ_le hk) (Finset.Subset.antisymm (sub k) rev)⟩
        exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih (by omega))) lt
    exact (grow _ le_rfl).not_ge (Finset.card_le_univ _)
  obtain ⟨k,hk,stable⟩ := stop
  have shrink {q r : Q} {w} (p : G.Walk q w r) (f : Fits x w)
      (sink : r = G.sink) : can k q := by
    induction p with
    | empty q => exact ⟨[],by rw [sink]; exact .empty _,by simp [Fits],Nat.zero_le _⟩
    | silent e _ ih =>
      obtain ⟨v,pv,fv,lv⟩ := ih f sink
      exact ⟨v,.silent e pv,fv,lv⟩
    | @query q t u w l e _ ih =>
      have ft : Fits x w := fun a ha ↦ f a (List.mem_cons_of_mem _ ha)
      obtain ⟨v,pv,fv,lv⟩ := ih ft sink
      apply (mem q k).mp
      rw [stable]
      refine (mem q _).mpr ⟨l :: v,.query e pv,?_,by simpa using Nat.succ_le_succ lv⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hv
      · exact f a (by simp)
      · exact fv a hv
  obtain ⟨w,p,f,l⟩ := short
  by_cases h : T ≤ Fintype.card Q - 1
  · rw [min_eq_left h]
    exact ⟨w,p,f,l⟩
  · obtain ⟨v,pv,fv,lv⟩ := shrink p f rfl
    exact ⟨v,pv,fv,by omega⟩

/-- Corollary 2 without a topological numbering or any global path restriction. -/
theorem short_time (η : ℝ) (pos : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), 5 ≤ N → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Fin N → Bool), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R₀ ≤ scale N S L.card →
      (N:ℝ) * rate (scale N S L.card) / 52428800 ≤ T := by
  obtain ⟨r,hr⟩ := threshold ⌈1/η⌉₊
  refine ⟨r,?_⟩
  intro N T Q fq G b S hn hs size err L ne one large
  let m := min T (Fintype.card Q - 1)
  have iff' (x) : G.Short m x ↔ G.Short T x := cap G x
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

private theorem divide_tail {D A : ℕ} {S : ℝ}
    (positive : 0 < D) (density : (2:ℝ)^N/16 ≤ D)
    (few : (A:ℝ) < (2:ℝ)^((N:ℝ) - √(N:ℝ) + S + 4))
    (small : 2*S+16 ≤ √(N:ℝ)) :
    (A:ℝ)/D < (2:ℝ)^(-√(N:ℝ)/2) := by
  apply (div_lt_iff₀ (by exact_mod_cast positive : (0:ℝ) < D)).mpr
  have h : (N:ℝ) - √(N:ℝ) + S + 4 ≤ -√(N:ℝ)/2 + ((N:ℝ) - 4) := by linarith
  apply (few.trans_le (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h)).trans_le
  rw [rpow_add (by norm_num : (0:ℝ) < 2),rpow_sub (by norm_num : (0:ℝ) < 2),rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  norm_num
  exact density

private theorem size_bound {C : ℝ} (n : 1 ≤ N)
    (v : 1 ≤ Fintype.card Q) (poly : (Fintype.card Q:ℝ) ≤ (N:ℝ)^C) :
    0 ≤ C * logb 2 N ∧ (Fintype.card Q:ℝ) ≤ (2:ℝ)^(C * logb 2 N) := by
  have u : (1:ℝ) ≤ N := by exact_mod_cast n
  have a : (1:ℝ) ≤ Fintype.card Q := by exact_mod_cast v
  have p : 0 < (N:ℝ)^C := by positivity
  rw [← logb_rpow_eq_mul_logb_of_pos (by linarith : 0 < (N:ℝ)),
    rpow_logb (by norm_num) (by norm_num) p]
  exact ⟨logb_nonneg (by norm_num) (a.trans poly),poly⟩

/-- The pointwise event on the original input cube. Time is strict here. -/
def early (G : Graph (Fin N) Q) (b : Bool) :=
  events (fun x ↦ quartic N x = b ∧ ∃ w, G.Walk G.source w G.sink ∧ Fits x w ∧
    (w.length : ℝ) < (N:ℝ) * rate N / 52428800)

/-- The conditional early fraction on the positive fiber, uniformly in the graph and sign.
The exponent C is real. The threshold depends only on C. -/
theorem almost_all (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (Fintype.card Q:ℝ) ≤ (n:ℝ)^C → (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ((early G b).card:ℝ) / (fiber n b).card < (2:ℝ)^(-√(n:ℝ)/2) := by
  obtain ⟨r,hr⟩ := rare_early 1 (by norm_num)
  filter_upwards [eventually_ge_atTop 5, dense_fibers,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r),
      tendsto_natCast_atTop_atTop.eventually
        (logarithmic_space (2*C) 16 (by norm_num : (0:ℝ) < 1/2))]
    with n hn den big lg
  intro Q fq G b poly exactOn
  obtain ⟨ne,_,dens⟩ := den b
  have card : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨G.source⟩
  obtain ⟨hs,sz⟩ := size_bound (by omega : 1 ≤ n) card poly
  have err : ((events (fun x ↦ G.Accepts x ∧ quartic n x ≠ b)).card:ℝ) ≤
      (2:ℝ)^((1-(1:ℝ))*n) := by simp [events,exactOn]
  have few := hr G b _ hn big hs sz err (early G b) (fun x h ↦ by
    simpa only [early,events,Finset.mem_filter,Finset.mem_univ,true_and] using h)
  rw [← sqrt_eq_rpow] at lg
  exact ⟨ne,divide_tail (Finset.card_pos.mpr ne) dens few (by linarith)⟩

#check SecondLook.combined
#check SecondLook.rare_early
#check Branching.Program.Paper.Example.subexponential_explicit
#check short_time
#print early
#check almost_all

#print axioms cap
#print axioms short_time
#print axioms almost_all
end Branching.Program.Paper.Time
