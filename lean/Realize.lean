import Book
import WordDAG
import CellAPI

/-! Realization on the legal symbol cube, with a finite ranked graph. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

variable {I K L B : Type} [Fintype I] [Fintype K] [Fintype L]
  {d T : ℕ}

def coded (enc : K → L → Bool) (j : I × L) (x : K) := enc x j.2

theorem realize (p : (I → K) → Prop) (enc : K → L → Bool)
    (cert : ∀ x, p x → ∃ s : I → Finset L, (∑ i, (s i).card) ≤ T ∧
      ∀ y, (∀ i j, j ∈ s i → enc (y i) j = enc (x i) j) → p y) :
    ∃ (V : Type) (G : Graph (I × L) V), Finite V ∧ DAG G ∧
      ∀ x, G.Short T (bits Prod.fst (coded enc) x) ↔ p x := by
  choose s small ok using fun x : {x // p x} ↦ cert _ x.property
  let S (x : {x // p x}) := univ.biUnion fun i ↦ ({i} : Finset I) ×ˢ s x i
  let v (x : {x // p x}) := bits Prod.fst (coded enc) x.val
  have k (x) : (S x).card ≤ T := by
    apply card_biUnion_le.trans
    simpa [card_product] using small x
  refine ⟨_,machine S v,inferInstance,acyclic S v,fun x ↦ ?_⟩
  rw [accepts S v k]
  constructor
  · rintro ⟨a,h⟩
    exact ok a x (fun i j hj ↦ h (i,j)
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,hj⟩⟩))
  · intro h
    exact ⟨⟨x,h⟩,fun _ _ ↦ rfl⟩

variable [Field K] (A : I → I → K)

def attainable (A : I → I → K) (L : Type) (T H E : ℕ) : Prop :=
  ∃ (enc : K → L → Bool) (V : Type) (G : Graph (I × L) V),
    Function.Injective enc ∧ Finite V ∧ DAG G ∧
    H ≤ (correct A Prod.fst (coded enc) G T).card ∧
    (errors A Prod.fst (coded enc) G T).card ≤ E

omit [Fintype K] in
theorem finish_two {i j : I} (z : A j j = 0) (a : A i j + A j i ≠ 0)
    (U : Finset I) (hi : i ∉ U) (hj : j ∉ U) (x : ↥U → K) :
    ∃ y, quad A y = 0 ∧ ∀ r : ↥U, y r.val = x r := by
  let f (r) := if h : r ∈ U then x ⟨r,h⟩ else 0
  obtain ⟨y,h,m⟩ := Encoded.extend A f i j z a
  refine ⟨y,h,fun r ↦ ?_⟩
  rw [m _ (fun e ↦ hi (e ▸ r.property)) (fun e ↦ hj (e ▸ r.property))]
  simp [f,r.property]

theorem sound [Fintype B] (b : Book K L B d) (i j : I) (ne : i ≠ j)
    (z : A j j = 0) (a : A i j + A j i ≠ 0) :
    attainable A L (Fintype.card I*d + 2*Fintype.card L)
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
  refine ⟨b.enc,V,G,b.inj,fin,dag,?_,?_⟩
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

end Branching.Program.Paper.Encoded.Coding
end
