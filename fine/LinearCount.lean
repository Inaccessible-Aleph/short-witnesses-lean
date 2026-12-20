import LinearRow

noncomputable section
namespace Branching.Program.Paper.LinearSlice
open Family Family.Formula Family.Canonical TraceBias Witness UnitRow Real
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N : ℕ}

theorem double (hn : 4096 ≤ N/5) (E : Finset (Bits (Fin N)))
    (fast : ∀ i ∈ left N, ∀ x, target i true x → x ∈ E) :
    2*(fiber N true).card ≤ E.card * 2^(N/5) := by
  let X := ↥(fiber N true)
  have ok (x : X) : quartic N x = true := in_fiber.mp x.property
  choose idx mem hot using (fun x : X ↦ detectable hn (ok x))
  let unit (x : X) (i : Fin N) := if i ∈ left N then decide (i = idx x) else x.val i
  have yes (x : X) : unit x ∈ E := by
    have t : unitAt (left N) (idx x) (unit x) := fun k hk ↦ by simp [unit,hk]
    apply fast _ (mem x)
    refine ⟨t,?_⟩
    rw [on_unit hn (mem x) t,independent (unit x) x.val (fun k hk ↦ by simp [unit,hk])]
    exact hot x
  let Y := (left N).toFinset
  let tag (x : X) (b : Bool) (i : ↥Y) := if i.val = idx x then b else x.val i.val
  let enc (p : Bool × X) : ↥E × Bits (↥Y) := (⟨unit p.2,yes p.2⟩,tag p.2 p.1)
  have inj : Function.Injective enc := by
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    have t : unit x = unit y := congrArg (fun z ↦ z.1.val) h
    have a : tag x b = tag y c := congrArg Prod.snd h
    have same : idx x = idx y := by simpa [unit,mem x] using congrFun t (idx x)
    have t₁ : b = c := by
      have d := congrFun a ⟨idx x,List.mem_toFinset.mpr (mem x)⟩
      simpa [tag,same] using d
    have t₂ : x.val = y.val := by
      apply unique hn _ (mem x) (hot x) (ok x) (ok y)
      intro k hk
      by_cases u : k ∈ left N
      · have d := congrFun a ⟨k,List.mem_toFinset.mpr u⟩
        simpa [tag,← same,hk] using d
      simpa [unit,u] using congrFun t k
    exact Prod.ext t₁ (Subtype.ext t₂)
  have c := Fintype.card_le_of_injective enc inj
  have nd := (List.nodup_append.mp (List.nodup_append.mp (ANF.blocks N)).2.1).1
  have len : Y.card = N/5 := by
    rw [List.toFinset_card_of_nodup nd,left,List.length_take,rest,List.length_drop,List.length_finRange]
    omega
  simpa [X,Bits,Fintype.card_fun,len] using c

theorem one (hn : 4096 ≤ N/5) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ (N/5)*(8192*N^6) + 2 ∧
      (∀ x, G.Accepts x ↔ quartic N x = true) ∧ (fiber N true).Nonempty ∧
      2*(fiber N true).card ≤ (Time.quick G true N).card * 2^(N/5) := by
  let : _root_.Finite (Fast.R N) :=
    Finite.of_injective (Canonical.ordered N).equivFun (Canonical.ordered N).equivFun.injective
  let := Fintype.ofFinite (Fast.R N)
  let s := (left N).toFinset
  have sz : s.card = N/5 := by
    have nd := (List.nodup_append.mp (List.nodup_append.mp (ANF.blocks N)).2.1).1
    rw [List.toFinset_card_of_nodup nd,left,List.length_take,rest,List.length_drop,List.length_finRange]
    omega
  obtain ⟨_,_,both⟩ := Fast.finite_unit hn
  obtain ⟨_,_,_,_,_,_,_,_,non,_⟩ := both true
  let Q := fun i : ↥s ↦ Fast.Node (Fast.program i.val true)
  let G : ∀ i, Graph (Fin N) (Q i) := fun i ↦ Fast.graph (Fast.program i.val true) true
  obtain ⟨r,dag⟩ := ChoiceDAG.acyclic G (fun _ ↦ Fast.rank) (fun _ _ _ _ e ↦ Fast.dag e)
  let H := ChoiceDAG.union G
  have iden (x : Bits (Fin N)) : H.Accepts x ↔ quartic N x = true := by
    unfold H
    rw [ChoiceDAG.correct]
    constructor
    · rintro ⟨i,h⟩
      exact (Fast.exact_iff hn (List.mem_toFinset.mp i.property) true x).mp h
    · intro e
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      exact ⟨⟨i,hi⟩,(Fast.exact_iff hn (List.mem_toFinset.mp hi) true x).mpr e⟩
  refine ⟨ChoiceDAG.State Q,inferInstance,H,r,dag,?_,iden,non,?_⟩
  · have le := ChoiceDAG.capacity (Q:=Q) (s:=8192*N^6) (fun i ↦ Fast.size (by omega) i.val true)
    rw [Fintype.card_coe,sz] at le
    exact le
  · apply double hn
    intro i hi x hx
    have sh : H.Short N x := ChoiceDAG.short G ⟨i,List.mem_toFinset.mpr hi⟩ (Fast.short hn hi true x hx)
    simpa only [Time.quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using
      And.intro hx.2 sh


end Branching.Program.Paper.LinearSlice
end
