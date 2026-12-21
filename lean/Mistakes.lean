import Realize

/-! The independent short-error obstruction uses a single partial assignment. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

variable {I K L B : Type} [Fintype I] [Fintype K] [Fintype L] [Field K]
  {d r : ℕ} (A : I → I → K)

theorem leak (b : Book K L B d) (u : B) (i j : I) (ne : i ≠ j)
    (z : A j j = 0) (a : A i j + A j i ≠ 0) (hr : r ≤ Fintype.card I-2) :
    attainable A L (Fintype.card I*d)
      (Fintype.card K ^ (Fintype.card I-r-2)) (Fintype.card K ^ (Fintype.card I-r)) := by
  let R := ((univ : Finset I).erase i).erase j
  have sz : R.card = Fintype.card I - 2 := by simp [R,card_erase_of_mem,ne.symm]; omega
  obtain ⟨U,sub,szU⟩ := exists_subset_card_eq (hr.trans_eq sz.symm)
  let p (x : I → K) := ∀ j ∈ U, x j = b.val u
  have cert (x) (px : p x) : ∃ s : I → Finset L,
      (∑ j, (s j).card) ≤ Fintype.card I*d ∧
      ∀ y, (∀ j k, k ∈ s j → b.enc (y j) k = b.enc (x j) k) → p y := by
    refine ⟨fun j ↦ if j ∈ U then b.readSet u else ∅,?_,?_⟩
    · rw [← card_univ,← smul_eq_mul]
      apply sum_le_card_nsmul
      intro j _
      dsimp only
      split
      · exact b.cost u
      · simp
    · intro y fit j hj
      apply b.isolate
      intro k hk
      rw [← px j hj]
      exact fit j k (by simpa [hj] using hk)
  obtain ⟨V,G,fin,dag,ok⟩ := realize p b.enc cert
  refine ⟨b.enc,V,G,b.inj,fin,dag,?_,?_⟩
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
    let F (x : ↥X → K) : ↥(correct A Prod.fst (coded b.enc) G (Fintype.card I*d)) :=
      ⟨g x,right.mpr ⟨good x,(ok _).mpr (sat x)⟩⟩
    have key (x) (r : ↥X) : (F x).val r.val = x r := by
      have v := mem_sdiff.mp r.property
      exact (keep x ⟨r.val,v.1⟩).trans (by simp [assign,v.2])
    have inj : Function.Injective F := by
      intro x y e
      funext r
      rw [← key x r,← key y r,e]
    simpa [Fintype.card_fun,size] using Fintype.card_le_of_injective F inj
  · let E := errors A Prod.fst (coded b.enc) G (Fintype.card I*d)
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

end Branching.Program.Paper.Encoded.Coding
end
