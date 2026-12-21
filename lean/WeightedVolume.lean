import DigitMoments
import SmallProducts

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

variable {n q w : ℕ} [Fact q.Prime] {V : Type}

theorem digit_volume {b : ℕ → ℕ} (fit : FitsBits q b)
    (s : Finset (Fin n × Fin w)) (x : Fin n → ZMod q) (i : Fin n) :
    2 ^ b (x i).val ≤ 2^(tests s i).card * (side Prod.fst binary s x i).card := by
  let t := (tests s i).image fun j ↦ j.2.val
  refine (fit _ (ZMod.val_lt (x i)) t).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) card_image_le) ?_)
  have val (j) (hj : j ∈ cylinder q (x i).val t) : j < q :=
    mem_range.mp (mem_filter.mp hj).1
  apply card_le_card_of_injOn (fun j : ℕ ↦ (j:ZMod q))
  · intro j hj
    apply side_mem
    intro k hk e
    unfold binary
    rw [ZMod.val_natCast_of_lt (val j hj)]
    exact (mem_filter.mp hj).2 k.2.val (mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,e⟩,rfl⟩)
  · intro j hj k hk h
    have m := congrArg ZMod.val h
    dsimp only at m
    rwa [ZMod.val_natCast_of_lt (val j hj),ZMod.val_natCast_of_lt (val k hk)] at m

theorem budget {b : ℕ → ℕ} (fit : FitsBits q b)
    (A : Fin n → Fin n → ZMod q) (G : Graph (Fin n × Fin w) V)
    (T B : ℕ) {v : ℝ} (cap : (B:ℝ) ≤ (2:ℝ)^v)
    (x : Fin n → ZMod q) (hx : x ∈ small A Prod.fst binary G T B) :
    (↑(∑ i, b (x i).val) : ℝ) ≤ T+v := by
  obtain ⟨s,l,p⟩ := (mem_filter.mp hx).2
  have c : (∑ i, (tests s i).card) ≤ T :=
    (sum_card_fiberwise_eq_card_filter s univ Prod.fst).le.trans ((card_filter_le ..).trans l)
  have h := prod_le_prod (s:=univ) (fun i _ ↦ digit_volume fit s x i)
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum] at h
  have r := h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) c) p)
  by_contra! hbad
  apply (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hbad).not_ge
  rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_natCast,rpow_natCast]
  apply le_trans _ (mul_le_mul_of_nonneg_left cap (by positivity))
  exact_mod_cast r

theorem moment_count (L : Finset (Fin n → ZMod q)) {b : ℕ → ℕ} {s v : ℝ}
    {T c : ℕ} (hs : 0 ≤ s) (cap : moment w q b s ≤ (2:ℝ)^(w+c))
    (cost : ∀ x ∈ L, (↑(∑ i, b (x i).val) : ℝ) ≤ T+v) :
    (L.card:ℝ) ≤ (2:ℝ)^(((n*w:ℕ):ℝ) - s*(((n*w:ℕ):ℝ)-T) + (s*v+c*n)) := by
  let f := fun z : ZMod q ↦ (2:ℝ)^(s*((w:ℝ)-b z.val))
  have e : ∑ z, f z = moment w q b s := by
    unfold moment
    apply sum_bij (fun z _ ↦ z.val)
    · exact fun z _ ↦ mem_range.mpr (ZMod.val_lt z)
    · exact fun _ _ _ _ h ↦ ZMod.val_injective q h
    · exact fun j hj ↦ ⟨↑j,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hj)⟩
    · intros; rfl
  let M := ((n*w:ℕ):ℝ)
  have p : (0:ℝ) < 2 := by norm_num
  have point (x) (h : x ∈ L) :
      (2:ℝ)^(s*(M-T-v)) ≤ ∏ i, f (x i) := by
    unfold f
    rw [← rpow_sum_of_pos p,← mul_sum,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Nat.cast_sum]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hs
    unfold M
    rw [Nat.cast_mul]
    linarith [cost x h]
  have g := (sum_le_sum point).trans (sum_le_sum_of_subset_of_nonneg (subset_univ L)
    (fun x _ _ ↦ prod_nonneg fun i _ ↦ (rpow_pos_of_pos p _).le))
  rw [sum_const,nsmul_eq_mul,← Fintype.prod_sum (fun (_ : Fin n) z ↦ f z),e,
    prod_const,card_univ,Fintype.card_fin] at g
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos p (s*(M-T-v)))
  apply (g.trans (pow_le_pow_left₀ (by rw [← e]; exact sum_nonneg fun _ _ ↦
    (rpow_pos_of_pos p _).le) cap n)).trans
  rw [← pow_mul,← rpow_natCast,← rpow_add p]
  apply le_of_eq
  congr 1
  unfold M
  push_cast
  ring

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
