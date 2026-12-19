import PaperHolder

/-! Integrate one coordinate at a time. Unread factors come out unchanged. -/
noncomputable section
namespace Branching.Program.Paper.Read
open Finset Real
open scoped Classical
variable {A I K : Type} [Fintype A] (p : K → Law A)

def E : List K → (K → A) → ((K → A) → ℝ) → ℝ
  | [], x, f => f x
  | k::l, x, f => E l x fun y ↦ (p k).avg fun a ↦ f (Function.update y k a)

theorem mono (l : List K) (x : K → A) {f g : (K → A) → ℝ} (h : ∀ y, f y ≤ g y) :
    E p l x f ≤ E p l x g := by
  induction l generalizing f g with
  | nil => exact h x
  | cons k l ih =>
    apply ih
    exact fun _ ↦ sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h _) ((p k).nn a)

theorem constant (l : List K) (x : K → A) (c : ℝ) :
    E p l x (fun _ ↦ c) = c := by
  induction l with
  | nil => rfl
  | cons k l ih => simpa only [E,Law.const] using ih

def Reads (s : Finset I) (l : List K) (d : K → Finset I) (f : I → (K → A) → ℝ) :=
  ∀ k ∈ l, ∀ i ∈ s, i ∉ d k → ∀ y a, f i (Function.update y k a) = f i y

theorem integrate (s : Finset I) (l : List K) (x : K → A) (d : K → Finset I)
    {r : ℝ} (hr : 0 < r) (cap : ∀ k ∈ l, ((d k).card:ℝ)*r ≤ 1)
    (f : I → (K → A) → ℝ) (hf : ∀ i ∈ s, ∀ y, 0 ≤ f i y)
    (read : Reads s l d f) :
    E p l x (fun y ↦ ∏ i ∈ s, (f i y)^r) ≤ ∏ i ∈ s, (E p l x (f i))^r := by
  induction l generalizing f with
  | nil => exact le_rfl
  | cons k l ih =>
    let g : I → (K → A) → ℝ := fun i y ↦
      (p k).avg (fun a ↦ f i (Function.update y k a))
    have gr : Reads s l d g := by
      intro j hj i hi off y a
      unfold g
      congr 1
      funext b
      by_cases e : j = k
      · subst j; rw [Function.update_idem]
      rw [Function.update_comm e,read j (by simp [hj]) i hi off]
    refine le_trans (b:=E p l x (fun y ↦ ∏ i ∈ s, (g i y)^r)) ?_
      (ih (fun j hj ↦ cap j (by simp [hj])) g
        (fun i hi _ ↦ (p k).nn_avg (fun _ ↦ hf i hi _)) gr)
    rw [E]
    apply mono
    intro y
    let S := s ∩ d k
    have sub : S ⊆ s := inter_subset_left
    have lim : (S.card:ℝ)*r ≤ 1 := le_trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) hr.le)
      (cap k (by simp))
    have b := single (p k) S (fun i a ↦ f i (Function.update y k a))
      (fun i hi _ ↦ hf i (sub hi) _) hr lim
    have same (i : I) (hi : i ∈ s \ S) (a : A) : f i (Function.update y k a) = g i y := by
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      have e := read k (by simp) i u (fun z ↦ v (mem_inter.mpr ⟨u,z⟩)) y
      simp only [g,e,Law.const]
    have separate (a : A) :
        ∏ i ∈ s, (f i (Function.update y k a))^r =
          (∏ i ∈ s \ S, (g i y)^r) * ∏ i ∈ S, (f i (Function.update y k a))^r := by
      rw [← prod_sdiff sub (f:=fun i ↦ (f i (Function.update y k a))^r)]
      congr 1
      exact prod_congr rfl fun i hi ↦ by rw [same i hi]
    simp_rw [separate]
    rw [← prod_sdiff sub (f:=fun i ↦ (g i y)^r)]
    have scale (C : ℝ) (u : A → ℝ) :
        (p k).avg (fun a ↦ C*u a) = C*(p k).avg u := by
      simp only [Law.avg,mul_sum,mul_left_comm C]
    rw [scale]
    exact mul_le_mul_of_nonneg_left b (prod_nonneg fun i hi ↦ rpow_nonneg
      ((p k).nn_avg fun _ ↦ hf i (mem_sdiff.mp hi).1 _) _)

/-- General read-M inequality. Each coordinate may affect up to M of the factors.
The expectation permits different, possibly degenerate, finite laws at each site. -/
theorem holder {M : ℕ} (hm : 0 < M) (s : Finset I) (l : List K) (x : K → A)
    (d : K → Finset I) (cap : ∀ k ∈ l, (d k).card ≤ M)
    (g : I → (K → A) → ℝ) (hg : ∀ i ∈ s, ∀ y, 0 ≤ g i y)
    (read : Reads s l d g) :
    E p l x (fun y ↦ ∏ i ∈ s, g i y) ≤
      ∏ i ∈ s, (E p l x (fun y ↦ g i y ^ M)) ^ (1/(M:ℝ)) := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have lim (k) (hk : k ∈ l) : ((d k).card:ℝ)*(1/M) ≤ 1 := by
    rw [← mul_div_assoc,mul_one, div_le_one hp]
    exact_mod_cast cap k hk
  refine le_trans (le_of_eq ?_) (integrate p s l x d (by positivity) lim
    (fun i y ↦ g i y ^ M) (fun i hi y ↦ pow_nonneg (hg i hi y) _)
    (fun k hk i hi off y a ↦ by simp only [read k hk i hi off]))
  congr 1
  funext y
  apply prod_congr rfl
  intro i hi
  rw [← rpow_natCast_mul (hg i hi y),mul_one_div,div_self hp.ne',rpow_one]

end Branching.Program.Paper.Read
