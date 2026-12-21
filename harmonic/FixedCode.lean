import TightCodes
import BinaryCells

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding
open scoped Classical Topology

/- The fixed-code versions retain the actual code in their conclusions.
The second construction charges only for the r fixed coordinates. -/
variable {I K L B : Type} [Fintype I] [Fintype K] [Fintype L] [Field K]
  {d r : ℕ} (A : I → I → K)

def onCode (A : I → I → K) (enc : K → L → Bool) (T H E : ℕ) : Prop :=
  ∃ (V : Type) (G : Graph (I × L) V),
    Function.Injective enc ∧ Finite V ∧ DAG G ∧
    H ≤ (correct A Prod.fst (coded enc) G T).card ∧
    (errors A Prod.fst (coded enc) G T).card ≤ E

theorem sound_on [Fintype B] (b : Book K L B d) (i j : I) (ne : i ≠ j)
    (z : A j j = 0) (a : A i j + A j i ≠ 0) :
    onCode A b.enc (Fintype.card I*d + 2*Fintype.card L)
      (Fintype.card B ^ (Fintype.card I-2)) 0 := by
  let R := ((univ : Finset I).erase i).erase j
  have sz : R.card = Fintype.card I - 2 := by simp [R,card_erase_of_mem,ne.symm]; omega
  let p (x : I → K) := quad A x = 0 ∧ ∀ r : ↥R, ∃ u, x r.val = b.val u
  have cert (x) (px : p x) : ∃ s : I → Finset L,
      (∑ r, (s r).card) ≤ Fintype.card I*d + 2*Fintype.card L ∧
      ∀ y, (∀ r j, j ∈ s r → b.enc (y r) j = b.enc (x r) j) → p y := by
    choose u hu using px.2
    let s (r) := if h : r ∈ R then b.readSet (u ⟨r,h⟩) else univ
    refine ⟨s,?_,?_⟩
    · have total (r) : (s r).card ≤ d + (if r = i then Fintype.card L else 0) +
          (if r = j then Fintype.card L else 0) := by
        by_cases e : r ∈ R
        · rw [show s r = _ from dite_eq_left e]
          exact (b.cost _).trans (by omega)
        · simp only [s,dite_eq_right e,card_univ]
          by_cases l : r = i
          · rw [ite_eq_left l]; omega
          · have rj : r = j := by simpa [R,l] using e
            rw [ite_eq_left rj]; omega
      apply (sum_le_sum (s:=univ) (fun r _ ↦ total r)).trans
      simp [sum_add_distrib,two_mul,add_assoc]
    · intro y fit
      have e : y = x := by
        funext r
        by_cases h : r ∈ R
        · let v : ↥R := ⟨r,h⟩
          have eq : x r = b.val (u v) := hu v
          rw [eq]
          apply b.isolate
          intro k hk
          rw [← eq]
          exact fit _ _ (by simpa only [s,dite_eq_left h] using hk)
        · exact b.inj (funext fun k ↦ fit r k (by simp [s,h]))
      exact e.symm ▸ px
  obtain ⟨V,G,fin,dag,ok⟩ := realize p b.enc cert
  refine ⟨V,G,b.inj,fin,dag,?_,?_⟩
  · choose g good keep using fun u : ↥R → B ↦ finish_two A z a R
      (by simp [R]) (by simp [R]) (fun r ↦ b.val (u r))
    let F (u : ↥R → B) : ↥(correct A Prod.fst (coded b.enc) G (Fintype.card I*d+2*Fintype.card L)) :=
      ⟨g u,right.mpr ⟨good u,(ok _).mpr ⟨good u,fun r ↦ ⟨_,keep u r⟩⟩⟩⟩
    have inj : Function.Injective F := by
      intro u v e
      funext r
      apply b.val.injective
      rw [← keep u r,← keep v r]
      exact congrArg (fun z ↦ z.val r.val) e
    simpa [Fintype.card_fun,sz] using Fintype.card_le_of_injective F inj
  · apply le_of_eq
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem (fun x h ↦ (wrong.mp h).1 ((ok x).mp (wrong.mp h).2).1)

theorem leak_on (b : Book K L B d) (u : B) (i j : I) (ne : i ≠ j)
    (z : A j j = 0) (a : A i j + A j i ≠ 0) (hr : r ≤ Fintype.card I-2) :
    onCode A b.enc (r*d)
      (Fintype.card K ^ (Fintype.card I-r-2)) (Fintype.card K ^ (Fintype.card I-r)) := by
  let R := ((univ : Finset I).erase i).erase j
  have sz : R.card = Fintype.card I - 2 := by simp [R,card_erase_of_mem,ne.symm]; omega
  obtain ⟨U,sub,szU⟩ := exists_subset_card_eq (hr.trans_eq sz.symm)
  let p (x : I → K) := ∀ j ∈ U, x j = b.val u
  have cert (x) (px : p x) : ∃ s : I → Finset L,
      (∑ j, (s j).card) ≤ r*d ∧
      ∀ y, (∀ j k, k ∈ s j → b.enc (y j) k = b.enc (x j) k) → p y := by
    refine ⟨fun j ↦ if j ∈ U then b.readSet u else ∅,?_,?_⟩
    · simp only [apply_ite Finset.card,card_empty,← sum_filter]
      rw [show univ.filter (fun j ↦ j ∈ U) = U by ext; simp,sum_const,szU,smul_eq_mul]
      exact Nat.mul_le_mul_left _ (b.cost u)
    · intro y fit j hj
      apply b.isolate
      intro k hk
      rw [← px j hj]
      exact fit j k (by simpa [hj] using hk)
  obtain ⟨V,G,fin,dag,ok⟩ := realize p b.enc cert
  refine ⟨V,G,b.inj,fin,dag,?_,?_⟩
  · let X := R \ U
    have size : X.card = Fintype.card I-r-2 := by
      unfold X
      rw [card_sdiff_of_subset sub,sz,szU]
      omega
    let assign (x : ↥X → K) (j : ↥R) := if h : j.val ∈ U then b.val u
      else x ⟨j.val,mem_sdiff.mpr ⟨j.property,h⟩⟩
    choose g good keep using fun x : ↥X → K ↦ finish_two A z a R
      (by simp [R]) (by simp [R]) (assign x)
    have sat (x) : p (g x) := by
      intro j hj
      exact (keep x ⟨j,sub hj⟩).trans (by simp [assign,hj])
    let F (x : ↥X → K) : ↥(correct A Prod.fst (coded b.enc) G (r*d)) :=
      ⟨g x,right.mpr ⟨good x,(ok _).mpr (sat x)⟩⟩
    have key (x) (r : ↥X) : (F x).val r.val = x r := by
      have v := mem_sdiff.mp r.property
      exact (keep x ⟨r.val,v.1⟩).trans (by simp [assign,v.2])
    have inj : Function.Injective F := by
      intro x y e
      funext r
      rw [← key x r,← key y r,e]
    simpa [Fintype.card_fun,size] using Fintype.card_le_of_injective F inj
  · let E := errors A Prod.fst (coded b.enc) G (r*d)
    let F (x : ↥E) (r : ↥(Uᶜ : Finset I)) := x.val r.val
    have inj : Function.Injective F := by
      intro x y e
      apply Subtype.ext
      funext j
      by_cases h : j ∈ U
      · exact (((ok _).mp (wrong.mp x.property).2) j h).trans
          (((ok _).mp (wrong.mp y.property).2) j h).symm
      · exact congrFun e ⟨j,mem_compl.mpr h⟩
    simpa [Fintype.card_fun,card_compl,szU] using Fintype.card_le_of_injective F inj


end Branching.Program.Paper.Encoded.HarmonicBound
end
