import PaperCoin

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

variable {A B : Type}
def av (X : Finset A) (f : A → ℝ) := (∑ x ∈ X, f x) / X.card

theorem av_eq {X : Finset A} {f g : A → ℝ} (h : ∀ x ∈ X, f x = g x) :
    av X f = av X g := by rw [av,av,sum_congr rfl h]

theorem av_le {X : Finset A} {f g : A → ℝ} (h : ∀ x ∈ X, f x ≤ g x) :
    av X f ≤ av X g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem av_const {X : Finset A} (h : X.Nonempty) (c : ℝ) : av X (fun _ ↦ c) = c := by
  have d : (X.card:ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  rw [av,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ d]

theorem av_add (X : Finset A) (f g : A → ℝ) :
    av X (fun x ↦ f x + g x) = av X f + av X g := by
  rw [av,av,av,sum_add_distrib,add_div]

theorem av_sub (X : Finset A) (f g : A → ℝ) :
    av X (fun x ↦ f x - g x) = av X f - av X g := by
  rw [av,av,av,sum_sub_distrib,sub_div]

theorem av_mul (X : Finset A) (c : ℝ) (f : A → ℝ) :
    av X (fun x ↦ c*f x) = c*av X f := by rw [av,av,← mul_sum,mul_div_assoc]

theorem av_scale (X : Finset A) (c : ℝ) (f : A → ℝ) :
    av X (fun x ↦ f x*c) = av X f*c := by simp_rw [mul_comm _ c,av_mul]

theorem av_sum (X : Finset A) (s : Finset B) (f : A → B → ℝ) :
    av X (fun x ↦ ∑ i ∈ s, f x i) = ∑ i ∈ s, av X (fun x ↦ f x i) := by
  simp only [av]
  rw [sum_comm,sum_div]

theorem eav (p : ℝ) (l : List B) (X : Finset A) (f : List B → A → ℝ) :
    E p l (fun b ↦ av X (f b)) = av X (fun x ↦ E p l (fun b ↦ f b x)) := by
  simp only [av,ratio,liftSum]

theorem av_filter (X : Finset A) (P : A → Prop) [DecidablePred P] :
    av X (fun x ↦ if P x then 1 else 0) = ((X.filter P).card:ℝ)/X.card := by
  rw [av,← sum_filter]
  simp

theorem av_nonneg (X : Finset A) (f : A → ℝ) (h : ∀ x ∈ X, 0 ≤ f x) : 0 ≤ av X f :=
  div_nonneg (sum_nonneg h) (by positivity)

theorem av_bound {X : Finset A} {f : A → ℝ} {c : ℝ}
    (ne : X.Nonempty) (h : ∀ x ∈ X, f x ≤ c) : av X f ≤ c :=
  (av_le (g:=fun _ ↦ c) h).trans_eq (av_const ne c)

variable {K : Type} {X : Finset (Word K)} {z : Word K → A} {D : List K}
  {x y : Word K}

theorem cell_iff : y ∈ cell X z D x ↔ y ∈ X ∧ z y = z x ∧ ∀ i ∉ D, y i = x i :=
  mem_filter

theorem inside (z : Word K → A) (D : List K) (hx : x ∈ X) : x ∈ cell X z D x := by
  simp [cell,hx]

theorem same (h : y ∈ cell X z D x) : cell X z D y = cell X z D x := by
  obtain ⟨_,a,b⟩ := mem_filter.mp h
  ext w
  simp only [cell,mem_filter,a]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun u k hk ↦ (u k hk).trans (b k hk),fun u k hk ↦ (u k hk).trans (b k hk).symm⟩

theorem tower (X : Finset (Word K)) (z : Word K → A) (D : List K)
    (f : Finset (Word K) → Word K → ℝ) :
    av X (fun x ↦ av (cell X z D x) (f (cell X z D x))) =
      av X (fun x ↦ f (cell X z D x) x) := by
  let Y := cell X z D
  have e (x : Word K) : av (Y x) (f (Y x)) =
      ∑ y ∈ X, if y ∈ Y x then f (Y x) y / (Y x).card else 0 := by
    rw [av,sum_div,← sum_filter]
    have u : (X.filter fun y ↦ y ∈ Y x) = Y x := by
      ext y
      exact mem_filter.trans ⟨And.right,fun h ↦ ⟨(mem_filter.mp h).1,h⟩⟩
    rw [u]
  change av X (fun x ↦ av (Y x) (f (Y x))) = _
  simp_rw [e]
  rw [av,av,sum_comm]
  congr 1
  refine sum_congr rfl fun y hy ↦ ?_
  calc
    _ = ∑ x ∈ X, if x ∈ Y y then f (Y y) y / (Y y).card else 0 := by
      refine sum_congr rfl fun x hx ↦ ?_
      have sym : y ∈ Y x ↔ x ∈ Y y := by
        constructor
        · intro a
          rw [show Y y = Y x from same a]
          exact inside _ _ hx
        · intro a
          rw [show Y x = Y y from same a]
          exact inside _ _ hy
      by_cases h : y ∈ Y x
      · rw [ite_eq_left h,ite_eq_left (sym.mp h),show Y x = Y y from (same h).symm]
      · rw [ite_eq_right h,ite_eq_right (mt sym.mpr h)]
    _ = _ := by
      rw [← sum_filter,show X.filter (fun x ↦ x ∈ Y y) = Y y by
        ext x; exact mem_filter.trans ⟨And.right,fun h ↦ ⟨(mem_filter.mp h).1,h⟩⟩,
        sum_const,nsmul_eq_mul,mul_div_cancel₀]
      have a : (Y y).Nonempty := ⟨y,inside _ _ hy⟩
      exact_mod_cast a.card_pos.ne'

theorem cell_bound (Y : Cell K) (D : Finset K)
    (inj : ∀ x ∈ Y, ∀ y ∈ Y, (∀ k ∈ D, x k = y k) → x = y) :
    Y.card ≤ 2^D.card := by
  let f := fun (x : Word K) (v : D) ↦ x v
  have h : Set.InjOn f Y := by
    intro x hx y hy e
    exact inj x hx y hy fun k hk ↦ congrFun e ⟨k,hk⟩
  rw [← card_image_of_injOn h]
  simpa [Fintype.card_fun] using card_le_univ (Y.image f)

theorem fixes (X : Cell K) (z : Word K → A) (D : List K) (x : Word K) :
    ∀ y ∈ cell X z D x, ∀ w ∈ cell X z D x,
    (∀ k ∈ D.toFinset, y k = w k) → y = w := by
  intro y hy w hw eq
  funext k
  by_cases a : k ∈ D
  · exact eq k (List.mem_toFinset.mpr a)
  exact ((mem_filter.mp hy).2.2 k a).trans ((mem_filter.mp hw).2.2 k a).symm

theorem entropy_cap (X : Cell K) (ne : X.Nonempty) (z : Word K → A) (D : List K) :
    information X z D ≤ D.length := by
  apply av_bound (f:=fun x ↦ logb 2 (cell X z D x).card) ne
  intro x hx
  have h := cell_bound _ _ (fixes X z D x)
  have a : (cell X z D x).Nonempty := ⟨x,inside _ _ hx⟩
  have b : (cell X z D x).card ≤ 2^D.length :=
    h.trans (Nat.pow_le_pow_right (by decide) (List.toFinset_card_le D))
  rw [logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by exact_mod_cast a.card_pos),rpow_natCast]
  exact_mod_cast b

end Branching.Program.Paper.ClockProof
