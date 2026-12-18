import ShortSchedule

/-!
# Short paths alone give a matching pair

All lists are reselected after the endpoints are fixed. Their total
support on any one input is bounded by the actual slot lengths, with no
assumption about the occurrence count of any individual bit.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K Q : Type} {a b p d S l w m : Nat}
variable {ts : List Q} {ls : List (Bits K)} {q : Q} {us : List K}

theorem book_budget (book : List (Word K)) (x : Bits K) (nd : us.Nodup)
    (h : (first x book).length ≤ a) :
    Mass.count us ((fromBook book).touch x) ≤ (a:Rat) := by
  let L := support (first x book)
  let E := fun i ↦ i ∈ L
  have z : Mass.count us ((fromBook book).touch x) =
      Mass.count us (fun i ↦ ind (E i)) := by
    apply count_agree
    intro i _
    by_cases u : i ∈ L
    · rw [ind_on (show E i from u)]
      simp [Test.touch,fromBook,show i ∈ support (first x book) from u]
    rw [ind_off (show ¬E i from u)]
    simp [Test.touch,fromBook,show i ∉ support (first x book) from u]
  rw [z,←card_filter]
  have sub : us.filter (fun i ↦ decide (E i)) ⊆ L :=
    fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  have d₀ : (us.filter (fun i ↦ decide (E i))).Nodup := nd.filter _
  have r := d₀.length_le_of_subset sub
  unfold L support at r
  rw [List.length_map] at r
  exact Rat.natCast_le_natCast.mpr (Nat.le_trans r h)

variable (P : Parts K) (G : Graph K Q)

theorem step_budget (ok : G.Legal P) (nu : P.u.Nodup)
    (recOK : ∀ x ∈ ls, G.AtRecord a x q ts) :
    Budget (atStep P G a q ts) (indices ts.length) ls P.u a := by
  induction ts generalizing q with
  | nil => simp [Budget,indices]
  | cons t ts ih =>
    intro j hj x hx
    rw [List.length_cons,indices] at hj
    simp only [AtRecord] at recOK
    rcases List.mem_cons.mp hj with e|e
    · rw [atStep,ite_eq_left e]
      apply book_budget _ _ nu
      obtain ⟨v,hv,f⟩ := (recOK x hx).1
      have m := first_fits x (G.book P a q t) ⟨v,(G.book_iff P ok).mpr hv,f⟩
      exact ((G.book_iff P ok).mp m.1).2
    rw [tailStep P G e]
    exact ih (fun x hx ↦ (recOK x hx).2) _ e x hx

theorem short_match
    (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (ok : G.Legal P) (plan : Schedule p b)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (E : Bits K → Prop) (short : ∀ x, E x → G.Short (p*a) x) (large : tiny d ≤ mass P E)
    (cap : 8192*(b*a) ≤ P.u.length)
    (long : 16*big p*((shortDegree p:Rat)+1) ≤ harmonic l w)
    (low : 16*(d+S*p+1)+16 ≤ l) (room : spacing (p+7) ≤ l)
    (hi : 2*(l+w) ≤ P.u.length) :
    ∃ (ts : List Q) (χ : Nat → Bool) (Ω : Bits K → Prop) (j s : Nat),
      ts.length=p ∧ credit χ true ts.length ≤ b ∧
      (∀ x, Ω x → G.AtRecord a x G.source ts) ∧
      l < j ∧ j ≤ l+w ∧ 0 < s ∧ 2*s ≤ j ∧ j ≤ 2*spacing (p+7)*s ∧
      ∀ L : Sizes P, L.s=s → tiny (5*j) ≤ G.matching P a χ ts Ω L := by
  obtain ⟨ts,ls,len,part,atTs,pa,density⟩ :=
    endpoint_list P G qs all size plan.positive a E short large
  let T := atStep P G a G.source ts
  have f (x : Bits K) (hx : x ∈ ls) := (atTs x hx).2
  have u : ls.Nodup := part.nodup (cube_nodup nd)
  have plen : (indices ts.length).length=p := (length_indices _).trans len
  obtain ⟨red,blue,j,nb,cover,lo,up,many⟩ :=
    short_layer plan T (indices ts.length) u nd sub (on_cube part.subset) density
      (step_valid P G ok f) (step_budget P G ok (sub.nodup nd) f) cap low (by omega) plen long
  obtain ⟨s,hs,sz,ratio,num⟩ := high_to_hits P T red (short_resolution p).fine u pa (by omega) (by omega) many
  refine ⟨ts,shade blue,fun x ↦ x ∈ ls,j,s,len,?_,f,lo,up,hs,sz,ratio,?_⟩
  · exact Nat.le_trans (blue_cap _ _) (Nat.le_of_eq nb)
  intro L eq
  have e : card ls ≤ big (4*j)*hits P T red ls L.s := eq.symm ▸ num
  apply Rat.le_trans _ (matching_lower P G T red L a (shade blue) ts part
    (fun _ _ _ _ h ↦ same_by_color P G cover h) density e)
  exact tiny_anti (by omega)

open Lean.Grind

variable [Field K] [IsCharP K 2]

theorem short_window
    (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (ok : G.Legal P) (plan : Schedule p b)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (E : Bits K → Prop) (short : ∀ x, E x → G.Short (p*a) x) (large : tiny d ≤ mass P E)
    (cap₀ : 8192*(b*a) ≤ P.u.length)
    (long : 16*big p*((shortDegree p:Rat)+1) ≤ harmonic l w)
    (room : spacing (p+7) ≤ l) (half : 2*(l+w) ≤ P.u.length)
    (period : ∀ x : K, x^(2^m) = x)
    (rows : 2^demand p*(l+w) ≤ P.u.length)
    (lo : 64*2^m ≤ (1024*l)*(1024*l)) (hi : 1024*(l+w) ≤ 2^m)
    (hy : 4096*(l+w) ≤ P.y.length) (hz : 4096*(l+w) ≤ P.z.length)
    (by₀ : 8192*(b*a) ≤ P.y.length) (bz₀ : 8192*(b*a) ≤ P.z.length)
    (value : Bool) (err : wrong P G m value ≤ tiny (7*(l+w)+2)) :
    l < 16*(d+S*p+1)+16 := by
  apply Nat.lt_of_not_ge
  intro e
  obtain ⟨ts,χ,Ω,j,s,_,blue,fixed,hj,ej,_,sz,link,mint⟩ :=
    short_match P G nd sub ok plan qs all size E short large cap₀ long e room half
  have row := Nat.le_trans (Nat.mul_le_mul_left (2^demand p) ej) rows
  have le : 1024*l ≤ 1024*j := by omega
  have cap := Nat.mul_le_mul_left 8192 (Nat.mul_le_mul_right a blue)
  exact impossible_match P G ok period value ts χ Ω fixed (by omega) sz link row
    (Nat.le_trans lo (Nat.mul_le_mul le le)) (by omega) (by omega) (by omega)
    (Nat.le_trans cap by₀) (Nat.le_trans cap bz₀) (Rat.le_trans err (tiny_anti (by omega))) mint

end Branching.Program.Information
