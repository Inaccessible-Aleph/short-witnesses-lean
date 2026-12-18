import SemanticGraph

/-!
# A common color choice giving a substantial matching probability

All combinatorial parameters are explicit. The proof uses actual graph
walks with arbitrary silent edges, and counts distinct input strings.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Sample Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K Q : Type} {a b p d S l w n k : Nat} {r : Rat}
variable (P : Parts K) (G : Graph K Q)

theorem substantial_match
    (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (ok : G.Legal P) (sem : SemanticTwo G)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (E : Bits K → Prop) (accepted : ∀ x, E x → G.Accepts x) (large : tiny d ≤ mass P E)
    (time : 2*P.all.length ≤ (b+p)*a) (hb : 132 ≤ b)
    (D : Resolution n k r) (fine : 16*big p*slack n k r ≤ 1)
    (long : 16*big p*((n:Rat)+1) ≤ harmonic l w)
    (low : 2*(d+S*(b+p)+1)+4 ≤ l) (room : spacing (p+7) ≤ l)
    (hi : 2*(l+w) ≤ P.u.length) :
    ∃ (ts : List Q) (χ : Nat → Bool) (Ω : Bits K → Prop) (j s : Nat),
      ts.length=b+p ∧ credit χ true ts.length ≤ b ∧
      (∀ x, Ω x → G.AtRecord a x G.source ts) ∧
      l < j ∧ j ≤ l+w ∧ 0 < s ∧ 2*s ≤ j ∧ j ≤ 2*spacing (p+7)*s ∧
      ∀ L : Sizes P, L.s=s → tiny (5*j) ≤ G.matching P a χ ts Ω L := by
  have short (x : Bits K) (hx : E x) : G.Short ((b+p)*a) x :=
    short_walk P G ok sem time (accepted x hx)
  obtain ⟨ts,ls,len,part,atTs,pa,density⟩ :=
    endpoint_list P G qs all size (by omega : 0 < b+p) a E short large
  let T := atStep P G a G.source ts
  have f (x : Bits K) (hx : x ∈ ls) := (atTs x hx).2
  have u : ls.Nodup := part.nodup (cube_nodup nd)
  have plen : (indices ts.length).length=b+p := (length_indices _).trans len
  obtain ⟨red,blue,j,nb,cover,lo,up,many⟩ :=
    high_layer T (indices ts.length) D u nd sub (on_cube part.subset) density
      (step_valid P G ok f) (test_reads P G ok sem f) low (by omega) hb plen long fine
  obtain ⟨s,hs,sz,ratio,num⟩ := high_to_hits P T red D.fine u pa (by omega) (by omega) many
  refine ⟨ts,shade blue,fun x ↦ x ∈ ls,j,s,len,?_,f,lo,up,hs,sz,ratio,?_⟩
  · exact Nat.le_trans (blue_cap _ _) (Nat.le_of_eq nb)
  intro L eq
  have e : card ls ≤ big (4*j)*hits P T red ls L.s := eq.symm ▸ num
  apply Rat.le_trans _ (matching_lower P G T red L a (shade blue) ts part
    (fun _ _ _ _ h ↦ same_by_color P G cover h) density e)
  exact tiny_anti (by omega)

end Branching.Program.Information
