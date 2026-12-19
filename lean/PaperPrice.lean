import PaperTags

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

/-! Entropy decrease on any conditional cell, before averaging the next clocks. -/
variable {n p : ℕ} {a : ℝ}
def bits (X : Cell (Fin n)) := logb 2 X.card

def expectLog (X : Cell (Fin n)) (q : Product (Fin n)) (k : Fin n) :=
  av X fun x ↦ -logb 2 (q.prob k (x k))

theorem total_info (X : Cell (Fin n)) (ne : X.Nonempty) (q : Product (Fin n))
    (S : Finset (Fin n)) :
    ∑ x ∈ X, info (1/X.card) (atom q S x) =
      (∑ k ∈ S, expectLog X q k) - bits X := by
  have hz : (X.card:ℝ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
  have e (x : W n) : info (1/X.card) (atom q S x) =
      ((∑ k ∈ S, -logb 2 (q.prob k (x k))) - bits X) / X.card := by
    rw [info,atom,logb_prod _ _ (fun k _ ↦ (q.pos k _).ne'),
      logb_div one_ne_zero hz,logb_one,sum_neg_distrib,bits]
    ring
  simp_rw [e]
  rw [← sum_div]
  change av X (fun x ↦ (∑ k ∈ S, -logb 2 (q.prob k (x k))) - bits X) = _
  rw [av_sub,av_sum,av_const ne]
  rfl

theorem splitPrice (X : Cell (Fin n)) (ne : X.Nonempty) (q : Product (Fin n))
    (ha : 0 < a) (hu : a < 1) (S : Finset (Fin n)) (z : W n → ℕ) (c : ℕ → Cert (Fin n))
    (ord : OrderedOn S (fun j ↦ X.filter fun x ↦ z x = j) c) :
    bits X - av X (fun x ↦ bits (X.filter fun y ↦ z y = z x)) ≤
    a/(1-a) * ((∑ k ∈ S, expectLog X q k) - bits X) +
      av X (fun x ↦ ∑ k ∈ S, literal a q k (c (z x) k)) := by
  let I := X.image z
  let Y := fun j ↦ X.filter fun x ↦ z x = j
  let P := fun j ↦ ∑ _ ∈ Y j, (1/(X.card:ℝ))
  have hz : (0:ℝ) < X.card := by exact_mod_cast ne.card_pos
  have occ (j) (hj : j ∈ I) : (Y j).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have parts (g : W n → ℝ) : ∑ j ∈ I, ∑ x ∈ Y j, g x = ∑ x ∈ X, g x :=
    sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem z hx) _
  have one : ∑ j ∈ I, P j = 1 := by
    unfold P
    rw [parts,sum_const,nsmul_eq_mul,mul_one_div,div_self hz.ne']
  have avg (f : ℕ → ℝ) : ∑ j ∈ I, P j * f j = av X (fun x ↦ f (z x)) := by
    rw [av,← parts]
    rw [sum_div]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [show ∑ x ∈ Y j, f (z x) = ∑ _ ∈ Y j, f j from
      sum_congr rfl (fun x hx ↦ congrArg f (mem_filter.mp hx).2)]
    unfold P
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    ring
  have value (j) (hj : j ∈ I) : logb 2 (P j) = bits (Y j) - bits X := by
    have d : ((Y j).card:ℝ) ≠ 0 := by exact_mod_cast (occ j hj).card_pos.ne'
    rw [show P j = (Y j).card/(X.card:ℝ) by
      unfold P; rw [sum_const,nsmul_eq_mul,mul_one_div],logb_div d hz.ne']
    rfl
  have h := certificate_cost q ha hu S I Y c ord (fun _ ↦ 1/(X.card:ℝ)) occ
    (fun _ _ _ _ ↦ by positivity) one
  change -(∑ j ∈ I, P j * logb 2 (P j)) ≤ _ at h
  rw [parts,total_info X ne,avg (fun j ↦ ∑ k ∈ S, literal a q k (c j k)),
    show (∑ j ∈ I, P j * logb 2 (P j)) =
        ∑ j ∈ I, P j * (bits (Y j) - bits X) from
      sum_congr rfl (fun j hj ↦ by rw [value j hj]),
    avg (fun j ↦ bits (Y j) - bits X),av_sub,av_const ne,neg_sub] at h
  exact h

def fair (n : ℕ) : Product (Fin n) :=
  ⟨fun _ _ ↦ 1/2,by intros; norm_num,by intros; norm_num⟩

theorem fair_log (X : Cell (Fin n)) (ne : X.Nonempty) (k : Fin n) :
    expectLog X (fair n) k = 1 := by
  unfold expectLog fair
  change av X (fun _ ↦ -logb 2 (1/2)) = 1
  rw [av_const ne,logb_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),logb_one]
  have l := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [zero_sub,neg_neg,logb,div_self l.ne']

end Branching.Program.Paper.ClockProof
