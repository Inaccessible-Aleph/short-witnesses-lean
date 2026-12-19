import PaperCurve

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

/-! Choose the omitted set before applying Jensen to the truncated class size. -/
theorem pickE {A : Type} {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (l : List A) (f : List A → ℝ) :
    ∃ b, b.Sublist l ∧ E p l f ≤ f b := by
  induction l generalizing f with
  | nil => exact ⟨[],.refl _,le_rfl⟩
  | cons i l ih =>
    rw [ec]
    obtain ⟨b,hb,e⟩ := ih f
    obtain ⟨c,hc,d⟩ := ih fun b ↦ f (i::b)
    rcases le_total (f b) (f (i::c)) with h|h
    · exact ⟨i::c,hc.cons_cons _,(add_le_add
        (mul_le_mul_of_nonneg_left (e.trans h) (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left d hp)).trans_eq (by ring)⟩
    exact ⟨b,hb.cons _,(add_le_add (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (d.trans h) hp)).trans_eq (by ring)⟩

namespace Model
variable {n p : ℕ} (M : Model n p) {s t δ w : ℝ}

def cutH (t : ℝ) (B : List (Fin p)) (D : List (Fin n)) :=
  if (D.length:ℝ) ≤ 2*M.size t then M.raw D B else 0

theorem truncate (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : t ≤ 1) (hd : 0 < δ)
    (m : 0 < M.size t) (large : 8 ≤ M.size t*w) (many : 16 ≤ δ^2*p*w)
    (endtime : 2*exp (-s) ≤ δ) (ent : w ≤ M.F s t) :
    ∃ B : List (Fin p), ((B.toFinset.card):ℝ) ≤ δ*p ∧
      w*M.size t/2 ≤ E t M.U.toList (M.cutH t B) := by
  have cap (D : List (Fin n)) (B : List (Fin p)) : M.raw D B ≤ D.length :=
    entropy_cap _ M.ne (M.tag B) D
  have v := (le_div_iff₀ m).mp ent
  unfold H clockH at v
  simp_rw [asThin] at v
  have l : (allL p).length = p := List.length_finRange
  have b := Disclosure.truncate M.U.toList (allL p) M.raw ht hu (exp_pos _).le
    (surv_le hs) (by rw [length_toList]; rfl : M.size t = M.U.toList.length*t)
    rfl m hd large (by rwa [l]) endtime cap v
  simp only [← asThin,l] at b
  rw [swap] at b
  obtain ⟨B,hB,c⟩ := pickE (exp_pos _).le (surv_le hs) (allL p)
    (fun B ↦ E t M.U.toList (fun D ↦
      if (D.length:ℝ) ≤ 2*M.size t ∧ (B.length:ℝ) ≤ δ*p then M.raw D B else 0))
    |>.imp fun B h ↦
    And.intro h.1 (b.trans h.2)
  have good : (B.length:ℝ) ≤ δ*p := by
    by_contra bad
    simp only [bad,and_false,ite_false,con] at c
    linarith
  refine ⟨B,?_,?_⟩
  · rwa [List.toFinset_card_of_nodup (hB.nodup (allND p))]
  simp only [good,and_true] at c
  exact c

def massAt (t : ℝ) (B : List (Fin p)) (D : List (Fin n)) (x : W n) : ℝ :=
  if (D.length:ℝ) ≤ 2*M.size t then (M.Y D B x).card else 1

theorem cutoff_jensen (ht : 0 ≤ t) (hu : t ≤ 1) (B : List (Fin p))
    (low : w*M.size t/2 ≤ E t M.U.toList (M.cutH t B)) :
    exp ((log 2*w/2)*M.size t) ≤
      E t M.U.toList (fun D ↦ av M.X (M.massAt t B D)) := by
  let a := (log 2*w/2)*M.size t
  have l := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have j (v : ℝ) (h : 0 < v) : exp a*(log v + (1-a)) ≤ v := by
    have b := mul_le_mul_of_nonneg_left (add_one_le_exp (log v - a)) (exp_pos a).le
    rw [← exp_add,show a+(log v-a) = log v by ring,exp_log h] at b
    linarith
  have bound (D : List (Fin n)) (_ : D.Sublist M.U.toList) :
      exp a*(log 2*M.cutH t B D + (1-a)) ≤ av M.X (M.massAt t B D) := by
    unfold cutH massAt
    by_cases h : (D.length:ℝ) ≤ 2*M.size t
    · simp only [h,ite_true,raw]
      have e (x) (hx : x ∈ M.X) :
          exp a*(log 2*bits (M.Y D B x) + (1-a)) ≤ ((M.Y D B x).card:ℝ) := by
        have y : (M.Y D B x).Nonempty := ⟨x,inside _ _ hx⟩
        rw [bits,logb,mul_div_cancel₀ _ l.ne']
        exact j _ (by exact_mod_cast y.card_pos)
      have z := av_le e
      rwa [av_mul,av_add,av_mul,av_const M.ne] at z
    simp only [h,ite_false,mul_zero,zero_add,av_const M.ne]
    simpa using j 1 one_pos
  have z := monoE ht hu _ bound
  rw [times,plus,times,con] at z
  apply le_trans _ z
  have v : a ≤ log 2*E t M.U.toList (M.cutH t B) := by
    unfold a
    linarith [mul_le_mul_of_nonneg_left low l.le]
  exact le_mul_of_one_le_right (exp_pos _).le (by linarith)
end Model
end Branching.Program.Paper.ClockProof
