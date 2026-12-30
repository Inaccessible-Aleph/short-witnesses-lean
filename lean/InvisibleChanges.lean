import ShortSchedule
import HammingSeparation
import CertificateGroups

/-!
# The finite many-changes theorem for arbitrary ordered labels

The inputs in the conclusion are sampled on the full original domain.
In particular neither the mask nor the new input is chosen in advance.
-/
noncomputable section
namespace Branching.Program.Information.Invisible
open TraceBias Certificate Sample Color Branching.Program.Dyadic Witness.Graph
open scoped Classical

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Labels (n p : ℕ) := Fin p → Word n → ℕ
abbrev Certificates (n p : ℕ) := Fin p → ℕ → Fin n → Option Bool

variable {n p q b K D d l : ℕ}

/-- The original class conditions. Class numbers need not be consecutive. -/
structure Ordered (Ω : Finset (Word n)) (f : Labels n p) (c : Certificates n p) : Prop where
  correct : ∀ i, ∀ x ∈ Ω, ∀ v e, c i (f i x) v = some e → x v = e
  later : ∀ i, ∀ x ∈ Ω, ∀ y ∈ Ω, f i x < f i y →
    ∃ v e, c i (f i x) v = some e ∧ y v ≠ e

/-- Count each literal once, including coordinates outside U. -/
def literals (c : Fin n → Option Bool) : ℕ :=
  (Finset.univ.filter fun v ↦ (c v).isSome).card

def totalLength (f : Labels n p) (c : Certificates n p) (x : Word n) :=
  ∑ i, literals (c i (f i x))

def unchanged (Ω : Finset (Word n)) (f : Labels n p) (B : Finset (Fin p)) (x y : Word n) :=
  y ∈ Ω ∧ ∀ i ∉ B, f i y = f i x

/-- The canonical order is only used to represent each subset once. -/
def coords (U : Finset (Fin n)) := (List.finRange n).filter fun v ↦ decide (v ∈ U)

theorem coords_length (U : Finset (Fin n)) : (coords U).length = U.card := by
  have a : (coords U).toFinset = U := by ext; simp [coords]
  rw [← List.toFinset_card_of_nodup (show (coords U).Nodup from (List.nodup_finRange n).filter _),a]

/-- Uniform x in Ω, then an independent uniform s-subset of U.
The layer used here has the formula in uniform_formula below at every
admissible distance. -/
def probability (Ω : Finset (Word n)) (U : Finset (Fin n)) (f : Labels n p)
    (B : Finset (Fin p)) (s : ℕ) : Rat :=
  successes (coords U) Ω.toList (unchanged Ω f B) s / card Ω.toList

theorem uniform_formula (Ω : Finset (Word n)) (U : Finset (Fin n)) (f : Labels n p)
    (B : Finset (Fin p)) {s : ℕ} (h : s ≤ U.card) :
    probability Ω U f B s =
    (Mass.count Ω.toList fun x ↦ (ways U.card s)⁻¹ *
      Mass.count (choices (coords U) s) (fun C ↦ ind (unchanged Ω f B x (changeBits x C)))) /
        (Ω.card : Rat) := by
  have a : s ≤ (coords U).length := by rwa [coords_length]
  unfold probability successes card
  simp only [layer_eval a,coords_length,Finset.length_toList]

private def asTest (Ω : Finset (Word n)) (f : Labels n p) (c : Certificates n p)
    (i : Fin p) : Test (Fin n) :=
  ⟨f i,Ω.sup (f i)+1,fun x ↦ c i (f i x)⟩

private theorem valid {Ω : Finset (Word n)} {f : Labels n p} {c : Certificates n p}
    (ord : Ordered Ω f c) (i : Fin p) : (asTest Ω f c i).Valid Ω.toList := by
  refine ⟨fun x hx ↦ Nat.lt_succ_of_le (Finset.le_sup (f:=f i) (Finset.mem_toList.mp hx)),
    fun x hx ↦ ord.correct i x (Finset.mem_toList.mp hx),?_,?_⟩
  · intro x _ y _ e
    exact congrArg (c i) e
  intro x hx y hy sat
  apply le_of_not_gt
  intro e
  obtain ⟨v,z,paid,bad⟩ := ord.later i y (Finset.mem_toList.mp hy) x (Finset.mem_toList.mp hx) e
  exact bad (sat v z paid)

private theorem touch_bound (T : Test (Fin n)) (x : Word n) {us : List (Fin n)}
    (nd : us.Nodup) :
    Mass.count us (T.touch x) ≤ (literals (T.stamp x) : Rat) := by
  let E := fun i ↦ (T.stamp x i).isSome = true
  have z : Mass.count us (T.touch x) = Mass.count us (fun i ↦ ind (E i)) := by
    apply count_agree
    intro i _
    cases h : T.stamp x i with
    | none => rw [ind_off (by simp [E,h] : ¬ E i)]; simp [Test.touch,h]
    | some e => rw [ind_on (by simp [E,h] : E i)]; simp [Test.touch,h]
  rw [z,←card_filter]
  apply Rat.natCast_le_natCast.mpr
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true
    (List.mem_filter.mp (List.mem_toFinset.mp hi)).2⟩

private theorem sum_as_count {I : Type} [DecidableEq I] (l : List I) (h : l.Nodup) (f : I → ℕ) :
    Mass.count l (fun i ↦ (f i : Rat)) = ((∑ i ∈ l.toFinset, f i : ℕ) : Rat) := by
  induction l with
  | nil => simp [Mass.count_nil]
  | cons i l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h
    rw [Mass.count_cons,ih nd,List.toFinset_cons,Finset.sum_insert (by simpa using no),
      Rat.natCast_add]

private theorem group_cost {us : List (Fin n)} (nd : us.Nodup)
    (T : Fin p → Test (Fin n)) (r : Finset (Fin p)) (x : Word n) :
    Mass.count us (totalTouch T r.toList x) ≤
      ((∑ i ∈ r, literals ((T i).stamp x) : ℕ) : Rat) := by
  unfold totalTouch
  rw [Mass.commute_count]
  have a := count_le r.toList (fun i ↦ Mass.count us ((T i).touch x))
    (fun i ↦ (literals ((T i).stamp x) : Rat)) (fun i _ ↦ touch_bound (T i) x nd)
  rw [sum_as_count _ r.nodup_toList (fun i ↦ literals ((T i).stamp x)),Finset.toList_toFinset] at a
  exact a

private theorem normalize {a j s z : ℕ} {M V W : Rat}
    (pos : 0 < M) (loss : M ≤ big a*V) (mass : V ≤ big (2*j)*W)
    (cap : a+2*j ≤ z*s) : tiny (z*s) ≤ W/M := by
  have step := Rat.le_trans loss (Rat.mul_le_mul_of_nonneg_left mass (big_nn a))
  rw [←Rat.mul_assoc,big_prod] at step
  have h := Rat.mul_le_mul_of_nonneg_left step (tiny_nn (a+2*j))
  rw [←Rat.mul_assoc,Rat.mul_comm (tiny _) (big _),two_one,Rat.one_mul] at h
  refine Rat.le_trans (tiny_anti cap) (Rat.le_of_mul_le_mul_right ?_ pos)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt pos)]

/-- Quantitative extraction. The number q of blocks is fixed independently
of n and p. The only length bound supplied by the caller is the total. -/
theorem finite (Ω : Finset (Word n)) (U : Finset (Fin n)) (f : Labels n p)
    (c : Certificates n p) (ne : Ω.Nonempty) (ord : Ordered Ω f c)
    (budget : ∀ x ∈ Ω, totalLength f c x ≤ K * U.card)
    (plan : Schedule q b) (bp : 0 < b) (large : q ≤ p)
    (room : 2*D*(8192*K+1)*b ≤ q) (dense : 2^n ≤ 2^d * Ω.card)
    (lo : 16*(d+q)+16 ≤ l) (sep : spacing (q+7) ≤ l)
    (hi : 2^(height q)*l ≤ U.card) :
    ∃ (B : Finset (Fin p)) (s : ℕ), D*B.card ≤ p ∧ 0 < s ∧
      l ≤ spacing (q+7)*s ∧ s ≤ 2^(height q)*l ∧ s ≤ U.card ∧
      tiny ((3*spacing (q+7))*s) ≤ probability Ω U f B s := by
  let T := asTest Ω f c
  obtain ⟨L,block,sub,paid,cap,omitted⟩ :=
    trim Ω ne (fun x i ↦ literals ((T i).stamp x)) (K:=K) (u:=U.card)
      budget plan.positive large bp room
  let us := coords U
  let all := List.finRange n
  have su : us.Sublist all := List.filter_sublist
  have nu := su.nodup (List.nodup_finRange n)
  have len : us.length = U.card := coords_length U
  have nd := sub.nodup Ω.nodup_toList
  have validL (i : Fin p) : (T i).Valid L := Test.Valid.restrict (T i) (valid ord i) sub.subset
  choose J v eq touch using fun a ↦ joint T (block a).toList (ls:=L) (fun i _ ↦ validL i)
  let ps := List.finRange q
  let m := U.card/(8192*b)
  have budgetJ : Budget J ps L us m := by
    intro a _ x hx
    exact Rat.le_trans (count_le _ _ _ (fun i _ ↦ touch a x i))
      (Rat.le_trans (group_cost nu T (block a) x) (Rat.natCast_le_natCast.mpr (cap a x hx)))
  have price : 8192*(b*m) ≤ us.length := by
    rw [len,←Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have size : big all.length ≤ big (d+q)*card L := by
    rw [big_cast,big_cast,show all.length=n from List.length_finRange]
    unfold card
    rw [←Rat.natCast_mul]
    apply Rat.natCast_le_natCast.mpr
    rw [Nat.pow_add,Nat.mul_assoc]
    exact Nat.le_trans dense (Nat.mul_le_mul_left _ paid)
  have fix (x : Bits (Fin n)) (_ : x ∈ L) (y : Bits (Fin n)) (_ : y ∈ L) :
      Outside all x y := fun i h ↦ False.elim (h (by simp [all]))
  obtain ⟨w,hw,long⟩ := short_interval q (show 0 < l by omega)
  obtain ⟨red,blue,j,nb,cover,low,high,h⟩ := short_layer plan J ps nd
    (List.nodup_finRange n) su fix size (fun a _ ↦ v a) budgetJ price lo
    (by omega : l+w ≤ us.length) (List.length_finRange) long
  obtain ⟨s,sp,sm,ratio,mass⟩ := distance J red (short_resolution q).fine nd nu
    (by omega : j ≤ us.length) (by omega : spacing (q+7) ≤ j) h
  obtain ⟨B,cardB,good⟩ := omitted blue.toFinset
    ((List.toFinset_card_le blue).trans nb.le)
  refine ⟨B,s,cardB,sp,by omega,by omega,by omega,?_⟩
  have pass : ∀ x ∈ L, ∀ y, preserved J red L x y → unchanged Ω f B x y := by
    intro x hx y hy
    refine ⟨Finset.mem_toList.mp (sub.subset hy.1),fun i hi ↦ ?_⟩
    obtain ⟨a,unseen,mem⟩ := good i hi
    have ar := (cover a (by simp [ps])).resolve_right
      (fun e ↦ unseen (List.mem_toFinset.mpr e))
    exact (eq a y hy.1 x hx).mp (hy.2 a ar) i (Finset.mem_toList.mpr mem)
  have mn : 0 < card Ω.toList := card_pos (by simpa using ne.ne_empty)
  have r : card Ω.toList ≤ big q * card L := by
    rw [big_cast]
    unfold card
    rw [←Rat.natCast_mul,Finset.length_toList]
    exact Rat.natCast_le_natCast.mpr paid
  have e := Rat.mul_le_mul_of_nonneg_left (promote (us:=us) sub pass s) (big_nn (2*j))
  exact normalize mn r (Rat.le_trans mass e)
    (by rw [Nat.mul_assoc]; omega : q+2*j ≤ 3*spacing (q+7)*s)

end Branching.Program.Information.Invisible
