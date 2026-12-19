import PaperInitial

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

/-! The derivative and the step inequality for the same conditional entropy. -/
theorem derivE {A : Type} (q : ℝ) (l : List A) {r : ℝ} (f : List A → ℝ → ℝ)
    (g : List A → ℝ) (der : ∀ b, HasDerivAt (f b) (g b) r) :
    HasDerivAt (fun z ↦ E q l fun b ↦ f b z) (E q l g) r := by
  induction l generalizing f g with
  | nil => exact der []
  | cons i l ih =>
    exact ((ih f g der).const_mul (1-q)).add
      ((ih (fun b ↦ f (i::b)) (fun b ↦ g (i::b)) (fun b ↦ der _)).const_mul q)

namespace Model
variable {n p : ℕ} (M : Model n p) {s t h r a : ℝ}

theorem derivative (u : 0 < M.U.card) (s z : ℝ) :
    HasDerivAt (fun w ↦ M.F s (exp w)) (M.G s (exp z)) z := by
  let l := M.U.toList
  have d (B : List (Fin p)) :
      HasDerivAt (fun w ↦ E (exp w) l (fun D ↦ M.raw D B) / M.size (exp w))
        ((E (exp z) l (fun D ↦ M.sumH D B) - E (exp z) l (fun D ↦ M.raw D B)) /
          M.size (exp z)) z := by
    have h := entropy_derivative M.X (M.tag B) l M.U.nodup_toList (by simpa [l] using u) z
    simp +instances only [l,length_toList] at h
    unfold sumH
    simp_rw [M.join_marg]
    convert! h using 1
    unfold E
    congr 4
    funext D
    congr 2
    all_goals exact Subsingleton.elim _ _
  have v := derivE (exp (-s)) (allL p)
    (fun B w ↦ E (exp w) l (fun D ↦ M.raw D B) / M.size (exp w)) _ d
  unfold F G H L clockSum clockH
  simp only [ratio,minus] at v
  simp_rw [swap (exp (-s)) _ (allL p) l] at v
  exact v

theorem entropy_nn (D : List (Fin n)) (B : List (Fin p)) : 0 ≤ M.raw D B := by
  apply av_nonneg
  intro x hx
  have a : (M.Y D B x).Nonempty := ⟨x,inside _ _ hx⟩
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast a.card_pos)

theorem excessH (D : List (Fin n)) (B : List (Fin p)) : M.raw D B ≤ M.sumH D B := by
  apply av_le
  intro x hx
  exact excess ⟨x,inside _ _ hx⟩ (M.live_sub D B hx)

theorem bounds (hs : 0 ≤ s) (ht : 0 < t) (tu : t ≤ 1) (u : 0 < M.U.card) :
    0 ≤ M.F s t ∧ M.F s t ≤ 1 ∧ 0 ≤ M.G s t := by
  have a : 0 < M.size t := by unfold size; positivity
  have b : 0 ≤ M.H s t := by
    apply (con t M.U.toList 0).symm.le.trans
    apply monoE ht.le tu
    intro D _
    exact (con _ (allL p) 0).symm.le.trans
      (monoE (exp_pos _).le (surv_le hs) _ fun B _ ↦ M.entropy_nn D B)
  have c : M.H s t ≤ M.size t := by
    have h (D : List (Fin n)) (_ : D.Sublist M.U.toList) : M.clockH D s ≤ D.length := by
      refine le_trans ?_ (con (exp (-s)) (allL p) (D.length:ℝ)).le
      exact monoE (exp_pos _).le (surv_le hs) _ fun B _ ↦ entropy_cap _ M.ne (M.tag B) D
    have g := monoE ht.le tu _ h
    rw [lengthE,length_toList] at g
    exact g
  have e : M.H s t ≤ M.L s t :=
    monoE ht.le tu _ fun D _ ↦ monoE (exp_pos _).le (surv_le hs) _ fun B _ ↦ M.excessH D B
  exact ⟨div_nonneg b a.le,(div_le_one a).mpr c,div_nonneg (sub_nonneg.mpr e) a.le⟩

theorem step (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a)
    (hu : a < 1) (ht : 0 < t) (tu : t ≤ 1) (u : 0 < M.U.card) :
    (1-2*(h*r))*M.F s t - 3/log 2*exp (-(s*r)/2) -
      (2*(h*r)+a/(1-a))*M.G s t - 2*((16/log 2)*(1-a)) ≤ M.F (s+h) t := by
  have z := monoE ht.le tu M.U.toList fun D hd ↦
    M.clock_step D (hd.nodup M.U.nodup_toList) hs hr hh ha hu
  simp only [minus,plus,times,lengthE,length_toList] at z
  change M.H s t - M.H (s+h) t ≤ a/(1-a)*(M.L s t - M.H s t) +
    2*(h*r)*M.L s t + (3/log 2*exp (-(s*r)/2) + 2*((16/log 2)*(1-a)))*M.size t at z
  have hz : 0 < M.size t := by unfold size; positivity
  unfold F G
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [sub_mul,sub_mul,sub_mul,mul_assoc,mul_assoc (2*(h*r)+a/(1-a)),div_mul_cancel₀ _ hz.ne',
      div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne']
  linarith

end Model
end Branching.Program.Paper.ClockProof
