import PaperExterior

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

/-! All clocks are attached to the original certificates. -/

theorem surv_le {s : ℝ} (hs : 0 ≤ s) : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith)

def allL (p : ℕ) := List.finRange p
theorem allND (p : ℕ) : (allL p).Nodup := List.nodup_finRange p

namespace Model
variable {n p : ℕ} (M : Model n p) {s h r a : ℝ}

def degree (x : W n) (k : Fin n) : ℝ := (M.marks x k).card

def load (x : W n) : ℕ :=
  ∑ i, (univ.filter fun v ↦ (M.c i (M.f i x) v).isSome).card

theorem load_le (x : W n) : ∑ k ∈ M.U, M.degree x k ≤ M.load x := by
  have z : ∑ k, (M.marks x k).card = M.load x := by
    unfold load marks
    simp only [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  rw [← z,Nat.cast_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦ by unfold degree; positivity

theorem miss_prob (s : ℝ) (x : W n) (k : Fin n) :
    E (exp (-s)) (allL p) (fun B ↦ if M.Hit B x k then 0 else 1) =
      exp (-(s*M.degree x k)) := by
  have eq (B : List (Fin p)) : (if M.Hit B x k then (0:ℝ) else 1) =
      if ∀ i ∈ M.marks x k, i ∈ B then 1 else 0 := by
    split_ifs <;> first | rfl | unfold Hit at *; contradiction
  simp_rw [eq]
  have h := inclusion (exp (-s)) _ (allND p) (M.marks x k) (by simp [allL])
  refine Eq.trans ?_ (h.trans ?_)
  · exact eqE _ _ fun B _ ↦ by split_ifs <;> rfl
  rw [← exp_nat_mul]
  congr 1
  unfold degree
  ring

theorem light_prob (_hs : 0 ≤ s) (x : W n) (k : Fin n) :
    E (exp (-s)) (allL p) (fun B ↦ if M.Hit B x k then 1 else 0) ≤ s*M.degree x k := by
  have h := M.miss_prob s x k
  have eq (B : List (Fin p)) : (if M.Hit B x k then (1:ℝ) else 0) =
      1 - (if M.Hit B x k then 0 else 1) := by split <;> norm_num
  simp_rw [eq]
  rw [minus,con,h]
  linarith [add_one_le_exp (-(s*M.degree x k))]

/-- Heavy yet missed at the start of a step. -/
def due (r : ℝ) (B : List (Fin p)) (x : W n) (k : Fin n) : ℝ :=
  if r < M.degree x k ∧ ¬ M.Hit B x k then 1 else 0

theorem due_bound (hs : 0 ≤ s) (r : ℝ) (x : W n) (k : Fin n) :
    E (exp (-s)) (allL p) (fun B ↦ M.due r B x k) ≤ exp (-(s*r)) := by
  by_cases h : r < M.degree x k
  · simp only [due,h,true_and,ite_not]
    rw [M.miss_prob,exp_le_exp]
    exact neg_le_neg (mul_le_mul_of_nonneg_left h.le hs)
  simp only [due,h,false_and,ite_false,con]
  exact (exp_pos _).le

theorem due_nonneg (r : ℝ) (B : List (Fin p)) (x : W n) (k : Fin n) :
    0 ≤ M.due r B x k := by unfold due; split <;> norm_num

def claim (X : Cell (Fin n)) (k : Fin n) (b : Bool) (h : ℝ) :=
  av X fun x ↦ if x k = b then
    E (exp (-h)) (allL p) (fun I ↦ if M.Hit I x k then 1 else 0) else 0

def unpaid (X : Cell (Fin n)) (k : Fin n) (b : Bool) (r : ℝ) (B : List (Fin p)) :=
  av X fun x ↦ if x k = b then M.due r B x k else 0

theorem price_symbol (ha : 1/2 ≤ a) (hu : a < 1) (hh : 0 ≤ h) (hr : 0 ≤ r)
    {X : Cell (Fin n)} (ne : X.Nonempty) (B : List (Fin p)) (k : Fin n)
    (miss : ∀ x ∈ X, ¬ M.Hit B x k) (b : Bool) :
    M.claim X k b h * cost a (freq X k b) ≤
    h*r*Hbit X k + (1/log 2)*(exp (-(s*r)/2) +
      exp (s*r/2)*M.unpaid X k b r B) + (16/log 2)*(1-a) := by
  let V := fun x ↦ E (exp (-h)) (allL p) (fun I ↦ if M.Hit I x k then 1 else 0)
  have lo (x : W n) : 0 ≤ V x := by
    rw [← con (exp (-h)) (allL p) 0]
    exact monoE (exp_pos _).le (surv_le hh) _ fun _ _ ↦ by split <;> norm_num
  have hi (x : W n) : V x ≤ 1 := by
    rw [← con (exp (-h)) (allL p) 1]
    exact monoE (exp_pos _).le (surv_le hh) _ fun _ _ ↦ by split <;> norm_num
  have e : freq X k b = av X (fun x ↦ if x k = b then 1 else 0) :=
    (av_filter X (fun x ↦ x k = b)).symm
  have pc : 0 ≤ M.claim X k b h :=
    av_nonneg _ _ fun x _ ↦ by split; exact lo x; exact le_rfl
  have pq : M.claim X k b h ≤ freq X k b := by
    rw [e]
    exact av_le fun x _ ↦ by split; exact hi x; exact le_rfl
  have uc : 0 ≤ M.unpaid X k b r B :=
    av_nonneg _ _ fun x _ ↦ by split; exact M.due_nonneg _ _ _ _; exact le_rfl
  have uq : M.unpaid X k b r B ≤ freq X k b := by
    rw [e]
    apply av_le
    intro x _
    simp only [due]
    split_ifs <;> norm_num
  have hit : M.claim X k b h ≤ h*r*freq X k b + M.unpaid X k b r B := by
    rw [e,unpaid,← av_mul,← av_add]
    apply av_le
    intro x hx
    by_cases z : x k = b
    · by_cases d : r < M.degree x k
      · simp only [z,ite_true,due,d,miss x hx,not_false_eq_true,and_self,mul_one]
        exact (hi x).trans (le_add_of_nonneg_left (mul_nonneg hh hr))
      · simp only [z,ite_true,due,d,false_and,ite_false,mul_one,add_zero]
        exact (M.light_prob hh x k).trans (mul_le_mul_of_nonneg_left (le_of_not_gt d) hh)
    simp [z]
  have bnd := Disclosure.symbol pc pq (freq1 ne k b) uc uq (mul_nonneg hh hr) hit
    (uniform_cost ha hu (freq0 X k b) (freq1 ne k b))
  rw [hbit_eq ne k b]
  have sq := mul_nonneg (exp_pos (s*r/2)).le
    (sq_nonneg (√(M.unpaid X k b r B) - exp (-(s*r)/2)))
  have id : exp (s*r/2)*exp (-(s*r)/2) = 1 := by rw [← exp_add]; ring_nf; simp
  have z : 2*√(M.unpaid X k b r B) ≤ exp (-(s*r)/2) + exp (s*r/2)*M.unpaid X k b r B := by
    rw [sub_sq,sq_sqrt uc] at sq
    linarith [congrArg (fun t ↦ t * √(M.unpaid X k b r B)) id,
      congrArg (fun t ↦ t * exp (-(s*r)/2)) id]
  change M.claim X k b h * cost a (freq X k b) ≤ h*r*binary (freq X k b) + _ + _ at bnd
  have l := Real.log_pos (show (1:ℝ)<2 by norm_num)
  apply bnd.trans
  have m := mul_le_mul_of_nonneg_left z (show 0 ≤ 1/log 2 by positivity)
  rw [show 2/log 2 = 2*(1/log 2) by ring]
  linarith

end Model
end Branching.Program.Paper.ClockProof
