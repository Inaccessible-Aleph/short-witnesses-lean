import TailPhases

/-!
# Explicit segment counts for arbitrary short witnesses

There are p equal slots, b of which can be blue. The same b is used to
sample the initial labels with replacement. The number of phases is fixed
in advance and no test index is required to be rare.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {p b A l w : Nat}

def blockIndex (A : Nat) := 1024*A*A
def batchSize (A : Nat) := 2^(4*blockIndex A)
def slotCount (A : Nat) := blockIndex A*batchSize A
def blueCount (A : Nat) := 1024*A*batchSize A
def firstLevel (A : Nat) := 8*blockIndex A
def batchCount (A : Nat) := 1024*A*(A-1)
def shortDegree (p : Nat) := 4*(p+10)

theorem short_degree_le (p : Nat) : shortDegree p ≤ degreeSize p := by
  have e := twice_index (show 2 ≤ p+8 by omega)
  unfold shortDegree degreeSize
  rw [show p+10=p+8+1+1 by omega,Nat.pow_succ,Nat.pow_succ]
  omega

theorem short_resolution (p : Nat) :
    Resolution (shortDegree p) (precision p) (smoothRad p) := by
  have u := (scale_resolution p).small
  have l := Rat.natCast_le_natCast.mpr (short_degree_le p)
  have t := Rat.mul_le_mul_of_nonneg_right l
    (show 0 ≤ smoothRad p from tiny_nn _)
  refine ⟨by unfold shortDegree; omega,p2 _,tiny_pos _,by grind, tiny_anti ?_⟩
  unfold shortDegree
  omega

theorem short_precise (p : Nat) : 128*prec (precision p) ≤ 1 := by
  rw [precision_cost]
  have h := tiny_anti (show 7 ≤ 2*(p+10) by omega)
  have : 128*tiny 7=1 := two_one 7
  unfold smoothRad
  grind

theorem short_fine (p : Nat) :
    16*big p*slack (shortDegree p) (precision p) (smoothRad p) ≤ 1 := by
  have l := Rat.natCast_le_natCast.mpr (short_degree_le p)
  have t := Rat.mul_le_mul_of_nonneg_right l
    (Rat.mul_nonneg (big_nn p) (show 0 ≤ smoothRad p from tiny_nn _))
  have c := scale_cost p
  rw [slack,precision_cost] at c ⊢
  grind

theorem short_interval (p : Nat) (h : 0 < l) :
    ∃ w, l+w=2^(height p)*l ∧ 16*big p*((shortDegree p:Rat)+1) ≤ harmonic l w := by
  obtain ⟨w,e,h₀⟩ := choose_interval p h
  have c := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (short_degree_le p))
    (big_nn p)
  exact ⟨w,e,by grind⟩

theorem cap_level {L : Nat} (hl : 8 ≤ L) (hp : p = L*2^(4*L)) :
    ceiling (shortDegree p) ≤ big (8*L) := by
  have t : p ≤ 2^(5*L) := by
    rw [hp,show 5*L=L+4*L by omega,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
  have m := Rat.natCast_le_natCast.mpr t
  rw [←big_cast] at m
  have e := big_mono (show 8+5*L ≤ 8*L by omega)
  rw [←big_prod, show big 8=256 by decide +kernel] at e
  have := big_one (5*L)
  unfold ceiling shortDegree
  rw [Rat.natCast_mul,Rat.natCast_add]
  grind

theorem last_level {L M : Nat} (hl : 8 ≤ L) (hm : M ≤ L) :
    8*L*4^M ≤ 2^(4*L) := by
  have l : 8*L ≤ 2^(2*L) := by
    have c := twice_index (show 2 ≤ L by omega)
    have u := p2_le (show L+1+1 ≤ 2*L by omega)
    rw [Nat.pow_succ,Nat.pow_succ] at u
    omega
  rw [show 4*L=2*L+2*L by omega,Nat.pow_add,
    show 4=(2:Nat)^2 by decide,Nat.pow_mul]
  rw [Nat.pow_mul] at l
  exact Nat.mul_le_mul l (Nat.pow_le_pow_right (by decide) hm)

structure Schedule (p b : Nat) where
  A : Nat
  h : Nat
  v : Nat
  M : Nat
  pos : 0 < h
  room : 1024*A*h ≤ b
  hp : 8*h ≤ p
  vv : 1 ≤ v
  hv : (h:Rat) ≤ big v
  c : ceiling (shortDegree p) ≤ big v
  small : v*4^M ≤ h
  length : p=b+M*h
  len : p=A*b

theorem block_lower (h : 1 ≤ A) : 8 ≤ blockIndex A := by
  have e := Nat.le_mul_of_pos_right (1024*A) h
  unfold blockIndex
  omega

theorem slot_eq (A : Nat) : slotCount A=A*blueCount A := by
  unfold slotCount blockIndex blueCount
  grind

theorem slot_opt (h : 1 ≤ A) :
    slotCount A=blueCount A+batchCount A*batchSize A := by
  have t : A = 1+(A-1) := by omega
  have z := congrArg (fun j ↦ 1024*A*j*batchSize A) t
  unfold slotCount blueCount blockIndex batchCount
  grind

def initialSchedule (h : 1 ≤ A) : Schedule (slotCount A) (blueCount A) where
  A := A
  h := batchSize A
  v := firstLevel A
  M := batchCount A
  pos := p2 _
  room := Nat.le_refl _
  hp := Nat.mul_le_mul_right _ (block_lower h)
  vv := by unfold firstLevel; have := block_lower h; omega
  hv := by
    unfold batchSize firstLevel
    rw [←big_cast]
    exact big_mono (by omega)
  c := cap_level (block_lower h) rfl
  small := last_level (block_lower h) (Nat.mul_le_mul_left _ (Nat.sub_le A 1))
  length := slot_opt h
  len := slot_eq A

theorem Schedule.positive (P : Schedule p b) : 0 < p := by
  have := P.pos
  have := P.hp
  omega

theorem Schedule.blue_le (P : Schedule p b) : b ≤ p := by
  have := P.length
  omega

variable {K I : Type} {us all : List K} {d m : Nat} {ls : List (Bits K)}

theorem short_layer (P : Schedule p b) (T : I → Test K) (ps : List I)
    (nd : ls.Nodup) (na : all.Nodup) (sub : us.Sublist all)
    (fix : ∀ x ∈ ls, ∀ y ∈ ls, Outside all x y)
    (dense : big all.length ≤ big d * card ls)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (budget : Budget T ps ls us m)
    (cap : 8192*(b*m) ≤ us.length) (ha : 16*d+16 ≤ l) (hi : l+w ≤ us.length)
    (length : ps.length=p)
    (long : 16*big p*((shortDegree p:Rat)+1) ≤ harmonic l w) :
    ∃ (red blue : List I) (j : Nat),
      blue.length=b ∧ (∀ i ∈ ps, i ∈ red ∨ i ∈ blue) ∧ l < j ∧ j ≤ l+w ∧
        (j:Rat)*card ls ≤ 4*big p*H T red us ls (precision p) j :=
  no_read_layer T ps (short_resolution p) nd na sub fix dense valid budget cap ha hi
    P.pos P.room P.hp P.vv P.hv P.c long (short_fine p) (short_precise p)
    P.small (length.trans P.length) (length.trans P.len)
    (List.length_pos_iff.mp (length.symm ▸ P.positive))

end Branching.Program.Information
