import ClockBudgets
noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Paper Paper.ClockProof
open scoped Classical

open Lean.Grind (IsCharP)
variable {H m D p E n t a S d k : ℕ}
variable {K Q : Type} [Field K] [IsCharP K 2] {P : Parts K}

set_option maxHeartbeats 1200000 in
theorem finite_graph (c : Scales H m D p E) (ht : 2^20*(t+1) ≤ H)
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
  obtain ⟨s,_,sz,rel,num⟩ := select_size P T (Slice.reds B) A.nx pa (by omega) (by omega) hj many
  let χ := shade (Slice.blues B)
  have cr : credit χ true ts.length ≤ B.toFinset.card :=
    (blue_cap _ _).trans (by simp [Slice.blues])
  have bound := blue _ ((Nat.mul_le_mul_right H cr).trans hB)
  have pj := Nat.le_mul_of_pos_left j (by omega : 0 < p)
  have ratio : p*j ≤ 2*spacing (D+7)*s := by
    calc
      _ ≤ p*(4*s) := Nat.mul_le_mul_left _ rel
      _ = 2*(2*p)*s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ c.costs.2.1)
  have rank : 64*2^k ≤ 1024*(p*j)*(1024*(p*j)) := by
    have r := data.hi
    rw [show 1024*(p*j)*(1024*(p*j)) = 1048576*(p*j)^2 by ring]
    omega
  have y := data.left
  have z := data.right
  have lk := data.lo
  apply impossible_match P G ok data.period value ts χ (fun x ↦ x ∈ ls) f
    (by omega : 2 ≤ p*j) sz ratio (room.trans (by omega)) rank (by omega)
    (by omega) (by omega) (by omega) (by omega) (err.trans (tiny_anti loss))
  intro L eq
  have cover : ∀ i ∈ indices ts.length, i ∈ Slice.reds B ∨ i ∈ Slice.blues B := by
    rw [tslen]
    exact Slice.palette B
  have y₁ : card ls ≤ big (4*(p*j))*hits P T (Slice.reds B) ls L.s := by rw [eq]; exact num
  exact le_trans (tiny_anti (by omega)) (matching_lower P G T (Slice.reds B) L a χ ts part
    (fun _ _ _ _ h ↦ same_by_color P G cover h) de y₁)
end Branching.Program.Strong
end
