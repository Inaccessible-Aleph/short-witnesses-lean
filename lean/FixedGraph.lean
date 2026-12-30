import FixedClass
import FixedPairs

/-! The fixed-mask proof of the interval lemma on the original graphs. -/
noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program
open scoped Classical
open Lean.Grind (IsCharP)
variable {h p m n t a S d : ℕ}
variable {K Q : Type} [Field K] [IsCharP K 2] {P : Parts K} (G : Graph K Q)

set_option maxHeartbeats 1500000 in
theorem interval_graph
    (data : Quartic.Data P m n 1) (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (len : P.all.length ≤ 5*n+4) (ok : G.Legal P)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (ht : ratio t ≤ h) (slots : p = slotCount h) (huge : reserve p*reserve p ≤ n)
    (large : tiny d ≤ mass P (G.Short (t*P.all.length))) (value : Bool)
    (err : wrong P G m value ≤ tiny (7*(2^height p*(n/reserve p))+2)) :
    n/reserve p < 16*(d+S*p+1)+16 := by
  have hh : 2^18 ≤ h := by unfold ratio at ht; omega
  have hp : 1 ≤ h := by omega
  have ab : p = h*blueCount h := slots.trans (slot_eq h)
  have positive : 0 < p := by rw [slots]; exact (initialSchedule hp).positive
  have fit : ∃ a, t*P.all.length ≤ p*a ∧ 8192*(blueCount h*a) ≤ n := by
    subst p
    exact fit_slots (initialSchedule hp) ht huge len
  obtain ⟨a,tm,cap⟩ := fit
  apply Nat.lt_of_not_ge
  intro contrary
  have u := data.rows
  have width := (reserve_space p).trans (reserve_L huge)
  have low := (reserve_pos p).trans_le (reserve_L huge)
  have y := data.left
  have z := data.right
  have cols := col_budget p n
  have row := row_budget p n
  have space : p*a ≤ 4*h*P.u.length := by
    rw [ab,mul_assoc,mul_assoc 4 h]
    apply le_trans (Nat.mul_le_mul_left h (show blueCount h*a ≤ P.u.length by omega))
    omega
  have short (x : Bits K) (hx : G.Short (t*P.all.length) x) : G.Short (p*a) x := by
    obtain ⟨word,path,sat,l⟩ := hx
    exact ⟨word,path,sat,l.trans tm⟩
  obtain ⟨ts,ls,tslen,part,atTs,pa,density⟩ :=
    endpoint_list P G qs all size positive a _ short large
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
  obtain ⟨B,j,hB,l,up,high⟩ := interval_class A hh slots ab low rfl
    (show 2^height p*(n/reserve p) ≤ P.u.length by omega) bu space density contrary
  have jr : spacing (p+7) ≤ j := by omega
  have hj : 2*j ≤ P.u.length := by omega
  obtain ⟨k,b,lo,hi,massive⟩ := A.fixed_pairs B (by change j ≤ P.u.length; omega) jr high
  obtain ⟨s,_,sz,rel,num⟩ := one_size P T (Slice.reds B) A.nx pa hj b lo hi massive
  let χ := shade (Slice.blues B)
  have cr : credit χ true ts.length ≤ B.toFinset.card :=
    (blue_cap _ _).trans (by simp [Slice.blues])
  have bound := Nat.le_trans (Nat.mul_le_mul_left 8192
    (Nat.mul_le_mul_right a (cr.trans hB))) cap
  have rank := (rank_budget huge data.hi).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left 1024 l.le) (Nat.mul_le_mul_left 1024 l.le))
  have room := (Nat.mul_le_mul_left (2^demand p) up).trans row
  have lk := data.lo
  apply impossible_match P G ok data.period value ts χ (fun x ↦ x ∈ ls) f
    (by omega : 2 ≤ j) sz rel (room.trans (by omega)) rank (by omega)
    (by omega) (by omega) (by omega) (by omega) (err.trans (tiny_anti (by omega)))
  intro L eq
  have cover : ∀ i ∈ indices ts.length, i ∈ Slice.reds B ∨ i ∈ Slice.blues B := by
    rw [tslen]
    exact Slice.palette B
  have y₁ : card ls ≤ big (4*j)*hits P T (Slice.reds B) ls L.s := by rw [eq]; exact num
  exact le_trans (tiny_anti (by omega)) (matching_lower P G T (Slice.reds B) L a χ ts part
    (fun _ _ _ _ h ↦ same_by_color P G cover h) density y₁)

end Branching.Program.Strong
end
