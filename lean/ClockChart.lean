import ContinuousClock
import CycleDeletion
import EarlyAcceptance
import PrefixErrorRates
noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical

variable {K : Type} {n p : ℕ}

/-- The chart is enumerated once, including coordinates outside the change block. -/
structure Slice (K : Type) (p : ℕ) where
  all : List K
  us : List K
  ls : List (Bits K)
  T : ℕ → Test K
  nd : all.Nodup
  sub : us.Sublist all
  nx : ls.Nodup
  ne : ls ≠ []
  fixed : ∀ x ∈ ls, ∀ y ∈ ls, Outside all x y
  valid : ∀ i ∈ indices p, (T i).Valid ls

namespace Slice
variable (D : Slice K p)

def key (i : Fin p) : ℕ := i.val + 1

theorem in_index (j p : ℕ) : j ∈ indices p ↔ 1 ≤ j ∧ j ≤ p := by
  induction p with
  | zero => simp [indices]; omega
  | succ p ih => rw [indices,List.mem_cons,ih]; omega

theorem ki (i : Fin p) : key i ∈ indices p := (in_index _ _).mpr ⟨by simp [key],i.isLt⟩

def pos := D.all.get

theorem inj : Function.Injective D.pos := List.nodup_iff_injective_get.mp D.nd

def word (x : Bits K) : W D.all.length := x ∘ D.pos

theorem winj : Set.InjOn D.word ↑D.ls.toFinset := by
  intro x hx y hy e
  funext k
  by_cases h : k ∈ D.all
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact congrFun e i
  exact D.fixed x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) k h

def rows := Finset.univ.filter fun i ↦ D.pos i ∈ D.us
def words := D.ls.toFinset.image D.word

theorem wc : D.words.card = D.ls.length := by
  rw [words,Finset.card_image_of_injOn D.winj,List.toFinset_card_of_nodup D.nx]

theorem rc : D.rows.card = D.us.length := by
  have eq : D.rows.image D.pos = D.us.toFinset := by
    ext k
    simp only [rows,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨i,h,rfl⟩; exact h
    intro h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (D.sub.subset h)
    exact ⟨i,h,rfl⟩
  rw [← Finset.card_image_of_injective _ D.inj,eq,
    List.toFinset_card_of_nodup (D.sub.nodup D.nd)]

def readBack := Function.invFunOn D.word (↑D.ls.toFinset : Set (Bits K))

theorem back {x} (hx : x ∈ D.ls) : D.readBack (D.word x) = x :=
  D.winj.leftInvOn_invFunOn (List.mem_toFinset.mpr hx)

def label (i : Fin p) (x : W D.all.length) := (D.T (key i)).pick (D.readBack x)

def stamp (i : Fin p) (l : ℕ) (v : Fin D.all.length) : Option Bool :=
  if h : ∃ x ∈ D.ls, (D.T (key i)).pick x = l then
    (D.T (key i)).stamp h.choose (D.pos v)
  else none

theorem stamped {x} (hx : x ∈ D.ls) (i : Fin p) (v : Fin D.all.length) :
    D.stamp i (D.label i (D.word x)) v = (D.T (key i)).stamp x (D.pos v) := by
  have h : ∃ y ∈ D.ls, (D.T (key i)).pick y = (D.T (key i)).pick x := ⟨x,hx,rfl⟩
  rw [label,D.back hx,stamp,dite_eq_left h]
  exact congrFun ((D.valid _ (ki i)).same _ h.choose_spec.1 _ hx h.choose_spec.2) _

def model : Model D.all.length p where
  X := D.words
  U := D.rows
  f := D.label
  c := D.stamp
  ne := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil D.ls D.ne
    exact ⟨D.word x,Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hx)⟩
  right := by
    intro i x hx v e h
    obtain ⟨x,ux,rfl⟩ := Finset.mem_image.mp hx
    have mem := List.mem_toFinset.mp ux
    rw [D.stamped mem] at h
    exact (D.valid _ (ki i)).correct _ mem _ _ h
  later := by
    intro i x hx y hy lt
    obtain ⟨x,ux,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,uy,rfl⟩ := Finset.mem_image.mp hy
    have mx := List.mem_toFinset.mp ux
    have my := List.mem_toFinset.mp uy
    simp only [label,D.back mx,D.back my] at lt
    by_contra! no
    refine lt.not_ge ((D.valid _ (ki i)).order _ my _ mx ?_)
    intro k e h
    by_cases hk : k ∈ D.all
    · obtain ⟨v,rfl⟩ := List.mem_iff_get.mp hk
      exact no v e (by rw [D.stamped mx]; exact h)
    rw [D.fixed y my x mx k hk]
    exact (D.valid _ (ki i)).correct _ mx _ _ h

theorem embedSum {X Y : Type} (s : Finset X) (l : List Y) (f : Y → Rat) (F : X → Y)
    (inj : Set.InjOn F ↑s) (sub : ∀ x ∈ s, F x ∈ l) (nn : ∀ y, 0 ≤ f y) :
    ∑ x ∈ s, f (F x) ≤ Mass.count l f := by
  rw [← Finset.sum_image inj]
  have incl : s.image F ⊆ l.toFinset := by
    intro y h
    obtain ⟨x,u,rfl⟩ := Finset.mem_image.mp h
    exact List.mem_toFinset.mpr (sub x u)
  refine (Finset.sum_le_sum_of_subset_of_nonneg incl (fun i _ _ ↦ nn i)).trans ?_
  clear incl sub
  induction l with
  | nil => simp [Mass.count_nil]
  | cons a l ih =>
    rw [Mass.count_cons,List.toFinset_cons]
    by_cases h : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (nn _))
    rw [Finset.sum_insert h]
    exact add_le_add le_rfl ih

theorem total {a : ℕ}
    (h : Budget D.T (indices p) D.ls D.all a) (x) (hx : x ∈ D.ls) :
    D.model.load (D.word x) ≤ p*a := by
  have unit (i : Fin p) :
      (Finset.univ.filter fun v ↦ (D.stamp i (D.label i (D.word x)) v).isSome).card ≤ a := by
    let I := Finset.univ.filter fun v ↦ (D.stamp i (D.label i (D.word x)) v).isSome
    let f := (D.T (key i)).touch x
    have nn (z : K) : 0 ≤ f z := by
      unfold f Test.touch
      split <;> norm_num
    have one (v) (hv : v ∈ I) : f (D.pos v) = 1 := by
      have t := (Finset.mem_filter.mp hv).2
      rw [D.stamped hx] at t
      unfold f Test.touch
      split
      · rename_i he; simp [he] at t
      · rfl
    have b := (embedSum I D.all f D.pos D.inj.injOn
      (fun i _ ↦ D.all.get_mem i) nn).trans (h _ (ki i) x hx)
    rw [Finset.sum_congr rfl one,Finset.sum_const,nsmul_eq_mul,mul_one] at b
    exact_mod_cast b
  unfold Model.load
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ unit i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at z
  exact z

def reds (B : List (Fin p)) :=
  (Finset.univ \ B.toFinset).toList.map key

def blues (B : List (Fin p)) := B.toFinset.toList.map key

theorem palette (B : List (Fin p)) :
    ∀ i ∈ indices p, i ∈ reds B ∨ i ∈ blues B := by
  intro i h
  obtain ⟨l,r⟩ := (in_index _ _).mp h
  let v : Fin p := ⟨i-1,by omega⟩
  have e : key v = i := by unfold key v; simp; omega
  by_cases hv : v ∈ B.toFinset
  · exact Or.inr (List.mem_map.mpr ⟨v,Finset.mem_toList.mpr hv,e⟩)
  exact Or.inl (List.mem_map.mpr ⟨v,by simp [hv],e⟩)

theorem split (B : List (Fin p)) (x y : Bits K) (hx : x ∈ D.ls) (hy : y ∈ D.ls)
    (h : ∀ i ∉ B.toFinset, D.label i (D.word y) = D.label i (D.word x)) :
    Agree D.T (reds B) y x := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  simpa only [label,D.back hx,D.back hy] using h i
    (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2

def pull (C : Finset (Fin D.all.length)) :=
  D.us.filter fun k ↦ decide (k ∈ C.image D.pos)

theorem pull_eq {j : ℕ} {C : Finset (Fin D.all.length)}
    (hc : C ∈ D.rows.powersetCard j) : (D.pull C).toFinset = C.image D.pos := by
  ext k
  simp only [pull,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  rintro h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hc).1 hi)).2

theorem chosen {j : ℕ} {C : Finset (Fin D.all.length)}
    (hc : C ∈ D.rows.powersetCard j) : D.pull C ∈ choices D.us j := by
  have sub : (D.pull C).Sublist D.us := List.filter_sublist
  refine mem_choices.mpr ⟨sub,?_⟩
  rw [← List.toFinset_card_of_nodup (sub.nodup (D.sub.nodup D.nd)),D.pull_eq hc,
    Finset.card_image_of_injective _ D.inj,(Finset.mem_powersetCard.mp hc).2]

theorem pulls (j : ℕ) : Set.InjOn D.pull ↑(D.rows.powersetCard j) := by
  intro C hc C' hc' e
  have h := congrArg List.toFinset e
  rw [D.pull_eq hc,D.pull_eq hc'] at h
  ext i
  simpa [Finset.mem_image,D.inj.eq_iff] using Finset.ext_iff.mp h (D.pos i)

theorem flip_diff {x y} (hx : x ∈ D.ls) (hy : y ∈ D.ls) {j : ℕ}
    {C : Finset (Fin D.all.length)} (hc : C ∈ D.rows.powersetCard j)
    (eq : D.word y = Model.flip (D.word x) C) :
    Outside (D.pull C) y x ∧ (diffs D.us x y).length = j := by
  have changes (k) : k ∈ D.pull C ↔ x k ≠ y k := by
    rw [← List.mem_toFinset,D.pull_eq hc]
    by_cases h : k ∈ D.all
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
      change D.pos i ∈ C.image D.pos ↔ D.word x i ≠ D.word y i
      rw [eq]
      by_cases m : i ∈ C <;> simp [Finset.mem_image,D.inj.eq_iff,Model.flip,m]
    rw [D.fixed x hx y hy k h]
    simp only [ne_eq,not_true_eq_false,iff_false]
    intro hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    exact h (D.all.get_mem i)
  refine ⟨fun i hi ↦ (not_ne_iff.mp (mt (changes i).mpr hi)).symm,?_⟩
  have e : diffs D.us x y = D.pull C := by
    unfold diffs
    simp_rw [← changes]
    unfold pull
    apply List.filter_congr
    intro k hk
    simp [hk]
  rw [e]
  exact (mem_choices.mp (D.chosen hc)).2

def tally (B : List (Fin p)) (j : ℕ) (x : Bits K) (z : List K) :=
  Mass.count D.ls (distant D.us D.T (reds B) (j/2) D.ls z x)

theorem point {j : ℕ} (B : List (Fin p)) {x} (hx : x ∈ D.ls)
    {C : Finset (Fin D.all.length)} (hc : C ∈ D.rows.powersetCard j)
    (h : D.model.good B (D.word x) C) : 1 ≤ D.tally B j x (D.pull C) := by
  rcases h with ⟨mem,ag⟩
  change Model.flip (D.word x) C ∈ D.words at mem
  obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp mem
  have u := List.mem_toFinset.mp hy
  rw [← eq] at ag
  obtain ⟨off,d⟩ := D.flip_diff hx u hc eq
  have z := sum_ge_point D.ls u (distant D.us D.T (reds B) (j/2) D.ls (D.pull C) x)
    (fun _ ↦ ind_pos _)
  unfold distant at z
  rw [ind_on ⟨(cell_mem _ _ _ _).mpr ⟨u,off,D.split B x y hx u ag⟩,by omega⟩] at z
  exact z

theorem binom (u j : ℕ) : (u.choose j : Rat) = ways u j := by
  induction u generalizing j with
  | zero => cases j <;> simp [ways]
  | succ u ih =>
    cases j <;> simp [ways,Nat.choose,ih,add_comm]

theorem bulk {B : List (Fin p)} {j : ℕ} (hj : j ≤ D.us.length)
    (v : tiny (p*j) ≤ ClockEntropy.chance D.words D.rows D.label B.toFinset j) :
    tiny (p*j)*card D.ls ≤ separated D.us D.T (reds B) D.ls j (j/2) := by
  have cp : 0 < (D.words.card:Rat) := by
    rw [D.wc]
    exact_mod_cast List.length_pos_of_ne_nil D.ne
  unfold ClockEntropy.chance at v
  have b := (le_div_iff₀ cp).mp v
  rw [D.wc,D.rc,binom,words,Finset.sum_image D.winj] at b
  let f := fun x ↦ (ways D.us.length j)⁻¹ * Mass.count (choices D.us j) (D.tally B j x)
  have w : 0 ≤ (ways D.us.length j)⁻¹ := by rw [← binom]; positivity
  have nn : ∀ x z, 0 ≤ D.tally B j x z :=
    fun _ _ ↦ (Mass.count _).nonneg (fun _ ↦ ind_pos _)
  have h := embedSum D.ls.toFinset D.ls f id (Function.injective_id.injOn)
    (fun _ h ↦ List.mem_toFinset.mp h) (fun x ↦
      mul_nonneg w ((Mass.count _).nonneg (nn x)))
  have e : Mass.count D.ls f = separated D.us D.T (reds B) D.ls j (j/2) := by
    unfold f
    rw [(Mass.count _).scale, Mass.commute_count, separated,layer_eval hj]
    rfl
  rw [← e]
  refine b.trans (le_trans ?_ h)
  apply Finset.sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ w
  refine le_trans ?_ (embedSum _ _ _ _ (D.pulls j) (fun _ h ↦ D.chosen h) (nn x))
  apply Finset.sum_le_sum
  intro C hc
  split
  · exact D.point B (List.mem_toFinset.mp hx) hc (by assumption)
  · exact nn _ _

end Slice
end Branching.Program.Strong
end
