import ShortTradeoff

/-!
# Counting edges when only a short witness is required

Takes the graph itself and a list of its edges. The list can repeat
edges. The bound counts the number of input tests on the shortest
compatible word, not the number of edges on all graph walks.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K Q : Type} {p b m n S t d : Nat} {P : Parts K} {G : Graph K Q}
variable {ts : List Q} {endpt : G.sink ∈ G.source::ts}

theorem shrink_short (cover : Targets G ts) (a : Nat) (x : Bits K) :
    (shrink G ts endpt).Short a x ↔ G.Short a x := by
  constructor
  · rintro ⟨v,w,h,z⟩
    exact ⟨v,project_walk w,h,z⟩
  rintro ⟨v,w,h,z⟩
  exact ⟨v,lift_walk cover w List.mem_cons_self endpt,h,z⟩

theorem short_some (P : Parts K) (large : tiny d ≤ mass P (G.Short t)) :
    ∃ x, G.Accepts x := by
  apply Classical.byContradiction
  intro e
  have h : mass P (G.Short t) = 0 := by
    unfold mass
    rw [←(law P.all).zero]
    apply (law P.all).congr
    intro x
    exact ind_off (fun ⟨v,w,f,_⟩ ↦ e ⟨x,v,w,f⟩)
  rw [h] at large
  have := tiny_pos d
  grind

open Lean.Grind

variable [Field K] [IsCharP K 2]

/-- Bound the mass of inputs admitting short witnesses in a small graph.
All errors are measured on the original cube. -/
theorem short_target_tradeoff
    (data : Quartic.Data P m n 1) (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (len : P.all.length ≤ 5*n+4) (ok : G.Legal P) (cover : Targets G ts)
    (size : ts.length+1 ≤ 2^S)
    (plan : Schedule p b) (ht : ratio t ≤ plan.A) (huge : reserve p*reserve p ≤ n)
    (large : tiny d ≤ mass P (G.Short (t*P.all.length))) (value : Bool)
    (err : wrong P G m value ≤ tiny (7*(2^height p*(n/reserve p))+2)) :
    n/reserve p < 16*(d+S*p+1)+16 := by
  obtain ⟨x,v,w,_⟩ := short_some P large
  have e := target_of_walk cover w List.mem_cons_self
  let H := shrink G ts e
  have z : mass P (H.Short (t*P.all.length)) = mass P (G.Short (t*P.all.length)) :=
    whole_mass (fun y _ ↦ shrink_short cover _ y)
  have u : wrong P H m value = wrong P G m value :=
    whole_mass (fun y _ ↦ and_congr (shrink_accepts cover y) Iff.rfl)
  apply short_tradeoff H data nd sub len (shrink_legal ok)
    (G.source::ts).attach (List.mem_attach _) _ plan ht huge _ value _
  · rw [List.length_attach,List.length_cons]
    exact size
  · rw [z]
    exact large
  rw [u]
  exact err

variable (G)

/-- A concrete constant depending on the integer time multiplier only. -/
def shortConstant (t : Nat) :=
  5*(reserve (slotCount (ratio t))*reserve (slotCount (ratio t)))

theorem shortConstant_pos (t : Nat) : 0 < shortConstant t :=
  Nat.mul_pos (by decide) (Nat.mul_pos (reserve_pos _) (reserve_pos _))

theorem short_edge_tradeoff
    (data : Quartic.Data P m n 1) (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (len : P.all.length ≤ 5*n+4) (ok : G.Legal P)
    (es : List (Edge K Q)) (listed : ∀ q e v, G.edge q e v → (q,e,v) ∈ es)
    (size : es.length+1 ≤ 2^S) (hp : p = slotCount (ratio t))
    (huge : reserve p*reserve p ≤ n)
    (large : tiny d ≤ mass P (G.Short (t*P.all.length))) (value : Bool)
    (err : wrong P G m value ≤ tiny (7*(2^height p*(n/reserve p))+2)) :
    n/reserve p < 16*(d+S*p+1)+16 := by
  have c : Targets G (es.map (fun z ↦ z.2.2)) :=
    fun q e v h ↦ List.mem_map.mpr ⟨(q,e,v),listed q e v h,rfl⟩
  have ratio_pos : 1 ≤ ratio t := by unfold ratio; omega
  subst p
  exact short_target_tradeoff data nd sub len ok c (by rw [List.length_map]; exact size)
    (initialSchedule ratio_pos) (Nat.le_refl _) huge large value err

theorem short_edges
    (data : Quartic.Data P m n 1) (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (len : P.all.length ≤ 5*n+4) (ok : G.Legal P) {value : Bool}
    (ex : ExactOn G P m value) (br : Brief G P t)
    (es : List (Edge K Q)) (listed : ∀ q e v, G.edge q e v → (q,e,v) ∈ es) :
    2^(P.all.length/shortConstant t) ≤ es.length+1 := by
  unfold shortConstant
  apply short_exponent (Nat.succ_pos _) len
  intro huge
  have e : mass P (G.Short (t*P.all.length)) = mass P (fun x ↦ P.output m x = value) := by
    apply whole_mass
    intro x hx
    rw [←ex x hx]
    exact ⟨fun ⟨w,h,f,_⟩ ↦ ⟨w,h,f⟩,br x hx⟩
  have large := atom_lower data (reserve_size huge) value
  rw [←e] at large
  exact short_edge_tradeoff G data nd sub len ok es listed (Nat.le_of_lt Nat.lt_log2_self)
    rfl huge large value (by rw [no_error G ex]; exact tiny_nn _)

end Branching.Program.Information
