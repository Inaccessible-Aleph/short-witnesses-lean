import PaperClock
import PaperEntropy

/-!
# Entropy of the actual disclosure classes

For uniform input, the conditional information of one retained bit is the
binary logarithm of the ratio of two class sizes. The disclosed data can
contain arbitrary labels and their indices. Outside bits are always visible.
-/
noncomputable section
namespace Branching.Program.Paper.History
open Finset Real Clock
open scoped Classical
variable {K A : Type}
abbrev Word (K : Type) := K → Bool

def cell (Ω : Finset (Word K)) (z : Word K → A) (s : List K) (x : Word K) :=
  Ω.filter fun y ↦ z y = z x ∧ ∀ i, i ∉ s → y i = x i

def information (Ω : Finset (Word K)) (z : Word K → A) (s : List K) :=
  (∑ x ∈ Ω, logb 2 (cell Ω z s x).card) / Ω.card

def marginal (Ω : Finset (Word K)) (z : Word K → A) (s : List K) (i : K) :=
  (∑ x ∈ Ω, -logb 2 (((cell Ω z s x).filter fun y ↦ y i = x i).card /
    ((cell Ω z s x).card : ℝ))) / Ω.card

variable (Ω : Finset (Word K)) (z : Word K → A)

theorem reveal (s : List K) (i : K) (hi : i ∉ s) (x : Word K) :
    cell Ω z s x = (cell Ω z (i::s) x).filter fun y ↦ y i = x i := by
  ext y
  simp only [cell,mem_filter,List.mem_cons,not_or]
  constructor
  · rintro ⟨hy,e,h⟩
    exact ⟨⟨hy,e,fun j hj ↦ h j hj.2⟩,h i hi⟩
  · rintro ⟨⟨hy,e,h⟩,eq⟩
    refine ⟨hy,e,fun j hj ↦ ?_⟩
    by_cases he : j = i
    · subst j; exact eq
    · exact h j ⟨he,hj⟩

private theorem occupied {x : Word K} (hx : x ∈ Ω) (s : List K) :
    0 < ((cell Ω z s x).card : ℝ) := by
  have ne : (cell Ω z s x).Nonempty := ⟨x,by simp [cell,hx]⟩
  exact_mod_cast ne.card_pos

theorem chain (s : List K) (i : K) (hi : i ∉ s) :
    information Ω z (i::s) - information Ω z s = marginal Ω z (i::s) i := by
  rw [information,information,marginal,← sub_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x hx ↦ ?_
  rw [← reveal Ω z s i hi x,logb_div (occupied Ω z hx s).ne' (occupied Ω z hx _).ne']
  ring

private theorem all_drops (s r : List K) (nd : (r++s).Nodup) :
    drops (fun t ↦ information Ω z (r++t)) s =
      ∑ i ∈ s.toFinset, marginal Ω z (r++s) i := by
  induction s generalizing r with
  | nil => simp [drops]
  | cons i s ih =>
    have h := List.nodup_append.mp nd
    have hs := List.nodup_cons.mp h.2.1
    have nr : i ∉ r := fun e ↦ h.2.2 i e i (by simp) rfl
    have a : information Ω z (r++i::s) = information Ω z (i::(r++s)) := by
      simp only [information,cell,List.mem_append,List.mem_cons]
      simp_rw [or_left_comm (a:=_ ∈ r) (b:=_ = i)]
    have b : marginal Ω z (r++i::s) i = marginal Ω z (i::(r++s)) i := by
      simp only [marginal,cell,List.mem_append,List.mem_cons]
      simp_rw [or_left_comm (a:=_ ∈ r) (b:=_ = i)]
    have q := ih (r++[i]) (by simpa using nd)
    simp only [List.append_assoc,List.singleton_append] at q
    rw [drops,q,List.toFinset_cons,sum_insert (by simpa using hs.1),a,b,
        chain Ω z (r++s) i (by simp [nr,hs.1])]

/-- The mask derivative is the sum of the conditional marginal entropies
minus the joint conditional entropy, with the same normalization. -/
theorem entropy_derivative (s : List K) (nd : s.Nodup) (pos : 0 < s.length) (r : ℝ) :
    HasDerivAt (fun t ↦ mean (information Ω z) (exp t) s / (s.length*exp t))
      ((mean (fun t ↦ ∑ i ∈ t.toFinset, marginal Ω z t i) (exp r) s -
        mean (information Ω z) (exp r) s) / (s.length*exp r)) r := by
  have e (t : List K) (ht : t.Nodup) : drops (information Ω z) t =
      ∑ i ∈ t.toFinset, marginal Ω z t i := by
    simpa using all_drops Ω z t [] (by simpa using ht)
  have congr_mean (a b : List K → ℝ) (t : List K) (h : t.Nodup)
      (eq : ∀ u : List K, u.Sublist t → a u = b u) : mean a (exp r) t = mean b (exp r) t := by
    induction t generalizing a b with
    | nil => exact eq [] (List.Sublist.refl _)
    | cons i t ih =>
      have ht := (List.nodup_cons.mp h).2
      rw [mean,mean,ih a b ht (fun u hu ↦ eq u (hu.cons _)),
        ih (fun u ↦ a (i::u)) (fun u ↦ b (i::u)) ht (fun u hu ↦ eq _ (hu.cons_cons _))]
  rw [← congr_mean (drops (information Ω z))
    (fun t ↦ ∑ i ∈ t.toFinset, marginal Ω z t i) s nd (fun u hu ↦ e u (nd.sublist hu))]
  exact log_retention _ _ (by exact_mod_cast pos) _

end Branching.Program.Paper.History
