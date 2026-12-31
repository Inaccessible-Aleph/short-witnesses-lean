import SupportExtraction

noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical

open Lean.Grind (IsCharP)
variable {H m D p E n t a S d k : ℕ}
variable {K Q : Type} [Field K] [IsCharP K 2] {P : Parts K}

set_option maxHeartbeats 1200000 in
theorem finite_graph_ramp (c : QuarticScales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (G : Graph K Q) (data : Quartic.Data P k n 1)
    (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (nn : 5 ≤ P.all.length) (len : P.all.length ≤ 9*n) (ok : G.Legal P)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (good : tiny d ≤ mass P (G.Short (t*P.all.length))) (value : Bool)
    (err : wrong P G k value ≤ tiny (P.all.length/H)) :
    P.all.length < E^32*(S+d+2) := by
  apply Nat.lt_of_not_ge
  intro large
  obtain ⟨hh,hp,_,_⟩ := c.enough
  have pn := (c.margin large).1
  have rows := data.rows
  have nu := sub.length_le
  obtain ⟨a,tm,cap,blue⟩ := c.pack ht pn len
  have short (x : Bits K) (hx : G.Short (t*P.all.length) x) : G.Short (p*a) x := by
    obtain ⟨word,path,sat,l⟩ := hx
    exact ⟨word,path,sat,l.trans tm⟩
  obtain ⟨ts,ls,tslen,part,atTs,pa,density⟩ :=
    endpoint_list P G qs all size (by omega : 0 < p) a _ short good
  let T := atStep P G a G.source ts
  have f (x : Bits K) (hx : x ∈ ls) := (atTs x hx).2
  have ne : ls ≠ [] := by
    intro e
    rw [e,card,List.length_nil,Nat.cast_zero,mul_zero] at density
    exact (big_pos _).not_ge density
  have v : ∀ i ∈ indices p, (T i).Valid ls := by
    rw [← tslen]
    exact step_valid P G ok f
  let A : Slice K p := ⟨P.all,P.u,ls,T,nd,sub,part.nodup (cube_nodup nd),ne,
    on_cube part.subset,v⟩
  have bu : Budget T (indices p) ls P.all a := by
    rw [← tslen]
    exact all_budget P G ok nd f
  obtain ⟨B,j,hB,l,u,de,many⟩ := c.extract A large (by change P.all.length ≤ 9*P.u.length; omega)
    density bu (cap.trans (Nat.mul_le_mul_left _ (by change n ≤ P.u.length; omega)))
  change P.all.length ≤ j^2 at l
  change j*E^2 ≤ 2*P.all.length at u
  obtain ⟨hj,low,half,cols,room,loss⟩ := c.budgets (by omega) len u l nn
  have hD := c.scales
  obtain ⟨s,_,sz,rel,num⟩ := select_size P T (Slice.reds B) A.nx pa (by omega) (by omega) hj many
  let χ := shade (Slice.blues B)
  have cr : credit χ true ts.length ≤ B.toFinset.card :=
    (blue_cap _ _).trans (by simp [Slice.blues])
  have bound := blue _ ((Nat.mul_le_mul_right H cr).trans hB)
  have pj := Nat.le_mul_of_pos_left j (by omega : 0 < D)
  have ratio : D*j ≤ 2*spacing (Nat.log 2 D+7)*s := by
    calc
      _ ≤ D*(4*s) := Nat.mul_le_mul_left _ rel
      _ = 2*(2*D)*s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ c.costs.2.1)
  have rank : 64*2^k ≤ 1024*(D*j)*(1024*(D*j)) := by
    have r := data.hi
    rw [show 1024*(D*j)*(1024*(D*j)) = 1048576*(D*j)^2 by ring]
    omega
  have y := data.left
  have z := data.right
  have lk := data.lo
  apply impossible_match P G ok data.period value ts χ (fun x ↦ x ∈ ls) f
    (by omega : 2 ≤ D*j) sz ratio (room.trans (by omega)) rank (by omega)
    (by omega) (by omega) (by omega) (by omega) (err.trans (tiny_anti loss))
  intro L eq
  have cover : ∀ i ∈ indices ts.length, i ∈ Slice.reds B ∨ i ∈ Slice.blues B := by
    rw [tslen]
    exact Slice.palette B
  have y₁ : card ls ≤ big (4*(D*j))*hits P T (Slice.reds B) ls L.s := by rw [eq]; exact num
  exact le_trans (tiny_anti (by omega)) (matching_lower P G T (Slice.reds B) L a χ ts part
    (fun _ _ _ _ h ↦ same_by_color P G cover h) de y₁)
end Branching.Program.Strong
end

noncomputable section
namespace Branching.Program.Strong
open TraceBias TraceBias.Cube Witness Witness.Graph Information Family Family.Canonical
open Branching.Program.Dyadic MainTheorems
open scoped Classical
open Lean.Grind (IsCharP)

variable {N H m D p E S d t : ℕ} {Q : Type} [Fintype Q]
private theorem chart_tradeoff_ramp {L : Type} [Field L] [IsCharP L 2]
    (C : Chart N L) (hn : 5 ≤ N) (per : ∀ x : L, x^(2^degree N) = x)
    (G : Graph (Fin N) Q) (value : Bool) (size : Fintype.card Q ≤ 2^S)
    (c : QuarticScales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (good : tiny d ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ C.bit x ≠ value) ≤
      tiny (N/H)) :
    N < E^32*(S+d+2) := by
  have back (x : Bits (Fin N)) : Rename.extend C.point x ∘ C.point = x :=
    funext (Rename.extend_on (fun h ↦ C.inj h) x)
  have ub : (N < E^32*(S+d+2)) ↔ (C.parts.all.length < E^32*(S+d+2)) := by rw [C.total]
  apply ub.mpr
  refine finite_graph_ramp c ht (Rename.graph C.point G) (C.data hn (Nat.le_refl 1) (by omega) per)
    C.distinct C.initial (by rw [C.total]; exact hn) (by rw [C.total]; omega) (Rename.graph_legal G C.parts C.has)
    Finset.univ.toList (by simp) (by simpa using size) ?_ value ?_
  · unfold mass
    rw [C.total, show C.parts.all = (List.finRange N).map C.point from rfl, Rename.law_map (f:=C.point) (fun h ↦ C.inj h) (List.finRange N)]
    simp only [Rename.graph_short, back]
    exact good
  · unfold wrong mass
    rw [C.total,show C.parts.all = (List.finRange N).map C.point from rfl, Rename.law_map (f:=C.point) (fun h ↦ C.inj h) (List.finRange N)]
    simp only [Rename.graph_accepts, back]
    exact err

attribute [local instance] Canonical.irr Canonical.charTwo

theorem finite_cube_ramp (hn : 5 ≤ N) (G : Graph (Fin N) Q) (value : Bool)
    (size : Fintype.card Q ≤ 2^S) (c : QuarticScales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (good : ((2:Rat)^d)⁻¹ ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ value) ≤
      ((2:Rat)^(N/H))⁻¹) :
    N < E^32*(S+d+2) := by
  rw [formula hn] at err
  let : Finite (K N) :=
    Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
  let := Fintype.ofFinite (K N)
  have per (x : K N) : x^(2^degree N) = x := by
    rw [←order_field N, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  exact chart_tradeoff_ramp (table N) hn per G value size c ht good err

end Branching.Program.Strong
end
