import SemanticHit

/-!
# Comparing the graph bounds on a single dyadic scale

For a chosen layer j we take rank parameter 1024j and test 2048j
columns from each side. Paying for all blue queries still leaves
a hit probability of at least 2^(-j) in each column block.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K Q : Type} {s j n p m b a c : Nat}

def columnBase : Rat := 4095/4096

theorem column_base : 0 ≤ columnBase ∧ columnBase ≤ 1 ∧
    (2048:Rat)*(1-columnBase) = 1-tiny 1 := by decide +kernel

theorem column_power (j : Nat) : tiny j ≤ columnBase^(2048*j) := by
  obtain ⟨r,h,e⟩ := column_base
  have v := (tangent 2048 r h).2
  have u : tiny 1 ≤ columnBase^2048 := by
    rw [show ((2048:Nat):Rat)=2048 by rfl,e] at v
    grind
  have z := pow_mon j (tiny_nn 1) u
  rw [power_tiny,Nat.one_mul,pow_pow] at z
  exact z

theorem blue_probability (cap : 8192*c ≤ n) (room : 4096*j ≤ n) :
    tiny j ≤ chance n (2048*j) (n-c) := by
  have step (i : Nat) (hi : i < 2048*j) :
      columnBase*((n-i:Nat):Rat) ≤ ((n-c-i:Nat):Rat) := by
    have a := Rat.natCast_le_natCast.mpr (show 4095*(n-i) ≤ 4096*(n-c-i) by omega)
    simp only [Rat.natCast_mul] at a
    have e : 4096*columnBase=4095 := by decide +kernel
    apply Rat.le_of_mul_le_mul_left _ (show (0:Rat)<4096 by decide)
    rw [←Rat.mul_assoc,e]
    exact a
  have h := Dyadic.compare n (n-c) (2048*j) _ column_base.1 step (by omega)
  apply Rat.le_trans (column_power j)
  apply Rat.le_of_mul_le_mul_right _ (ways_pos (by omega : 2048*j ≤ n))
  rw [Rat.mul_comm (chance _ _ _),scale_chance _ _ _ (by omega)]
  exact h

theorem half_tiny (k : Nat) : 2 * tiny (k+1) = tiny k := by
  rw [show (2:Rat)=big 1 by decide +kernel,←tiny_prod]
  have := two_one 1
  grind

theorem lower_mass {x y z ε : Rat}
    (h : tiny (5*j) ≤ x) (hy : tiny j ≤ y) (hz : tiny j ≤ z)
    (err : ε ≤ tiny (7*j+2)) :
    tiny (7*j+1) ≤ x*(y*z)-2*ε := by
  have yn := Rat.le_trans (tiny_nn _) hy
  have zn := Rat.le_trans (tiny_nn _) hz
  have yz := product_mono (tiny_nn _) zn hy hz
  have g := product_mono (tiny_nn _) (Rat.mul_nonneg yn zn) h yz
  rw [tiny_prod,tiny_prod,show 5*j+(j+j)=7*j by omega] at g
  have u := half_tiny (7*j)
  have v := half_tiny (7*j+1)
  grind

def demand (p : Nat) := 64*spacing (p+7)

theorem row_degeneracy (sz : 2*s ≤ j)
    (link : j ≤ 2*spacing (p+7)*s) (room : 2^demand p*j ≤ n) :
    (ways n s)⁻¹ ≤ tiny (32*j) := by
  have g : 2^demand p*s ≤ n := Nat.le_trans (Nat.mul_le_mul_left _ (by omega : s ≤ j)) room
  have e : s ≤ n := Nat.le_trans (Nat.le_mul_of_pos_left _ (p2 _)) g
  have h : 32*j ≤ demand p*s := by
    have b := Nat.mul_le_mul_left 32 link
    unfold demand
    grind
  exact Rat.le_trans (rare_up g e) (tiny_anti h)

theorem separated_prices (hj : 2 ≤ j) {cost : Rat} (le : cost ≤ tiny (32*j)) :
    ¬ sq (sq (tiny (7*j+1))) ≤ 3*cost + ((2:Rat)^((1024*j+31)/32))⁻¹ := by
  have e : (1024*j+31)/32 = 32*j := by omega
  rw [four_tiny,e,←eq_exp]
  let u := 4*(7*j+1)
  have h : u+1+3 ≤ 32*j := by unfold u; omega
  have a := tiny_anti h
  have t := few_terms (k:=u+1) (Rat.le_trans le a) (tiny_nn (u+1+3))
    (tiny_nn (u+1+3)) a
  have z := tiny_pos u
  have y := half_tiny u
  change ¬ tiny u ≤ 3*cost + tiny (32*j)
  grind

open Lean.Grind

variable [Field K] [IsCharP K 2]
variable (P : Parts K) (G : Graph K Q)

noncomputable def wrong (m : Nat) (value : Bool) :=
  mass P (fun x ↦ G.Accepts x ∧ P.output m x ≠ value)

theorem impossible_match (ok : G.Legal P) (period : ∀ x : K, x^(2^m) = x)
    (value : Bool) (ts : List Q) (χ : Nat → Bool) (Ω : Bits K → Prop)
    (fixed : ∀ x, Ω x → G.AtRecord a x G.source ts)
    (hj : 2 ≤ j) (sz : 2*s ≤ j) (link : j ≤ 2*spacing (p+7)*s)
    (rows : 2^demand p*j ≤ P.u.length)
    (lo : 64*2^m ≤ (1024*j)*(1024*j)) (hi : 1024*j ≤ 2^m)
    (hy : 4096*j ≤ P.y.length) (hz : 4096*j ≤ P.z.length)
    (by₀ : 8192*(credit χ true ts.length*a) ≤ P.y.length)
    (bz₀ : 8192*(credit χ true ts.length*a) ≤ P.z.length)
    (err : wrong P G m value ≤ tiny (7*j+2))
    (mint : ∀ L : Sizes P, L.s=s → tiny (5*j) ≤ G.matching P a χ ts Ω L) : False := by
  let c := credit χ true ts.length*a
  have u : j ≤ P.u.length := Nat.le_trans (Nat.le_mul_of_pos_left _ (p2 _)) rows
  let L : Sizes P :=
    ⟨s,2048*j,s,P.y.length-c,P.z.length-c,Nat.le_refl _,
      by unfold c; omega,by unfold c; omega,by omega,Nat.sub_le _ _,Nat.sub_le _ _⟩
  have prices : L.rareCost = 3*(ways P.u.length s)⁻¹ := rfl
  have pay : tiny (7*j+1) ≤ G.matching P a χ ts Ω L * Split.chanceB L -
      2 * mass P (fun x ↦ G.Accepts x ∧ P.output m x ≠ value) :=
    lower_mass (mint L rfl) (blue_probability by₀ hy) (blue_probability bz₀ hz) err
  have h := G.graph_bound P ok period lo hi value χ Ω fixed L
    (by change 1024*j+8*s ≤ 2048*j; omega)
    (by change P.y.length-c+c ≤ P.y.length; unfold c; omega)
    (by change P.z.length-c+c ≤ P.z.length; unfold c; omega) (tiny_nn _) pay
  rw [prices] at h
  exact separated_prices hj (row_degeneracy sz link rows) h

omit [IsCharP K 2] in
theorem sound_zero (m : Nat) (value : Bool) (sound : ∀ x, G.Accepts x → P.output m x=value) :
    wrong P G m value = 0 := by
  unfold wrong mass
  rw [←(law P.all).zero]
  apply (law P.all).congr
  intro x
  exact ind_off (fun z ↦ z.2 (sound x z.1))

variable {l w k d S : Nat} {r : Rat}

/-- The lower bound on space or input deficit, with every scale visible.
Only the one-sided error on the whole cube is used. -/
theorem semantic_window
    (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (ok : G.Legal P) (sem : SemanticTwo G)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (E : Bits K → Prop) (accepted : ∀ x, E x → G.Accepts x) (large : tiny d ≤ mass P E)
    (time : 2*P.all.length ≤ (b+p)*a) (hb : 132 ≤ b)
    (D : Resolution n k r) (fine : 16*big p*slack n k r ≤ 1)
    (long : 16*big p*((n:Rat)+1) ≤ harmonic l w)
    (room : spacing (p+7) ≤ l) (half : 2*(l+w) ≤ P.u.length)
    (period : ∀ x : K, x^(2^m) = x)
    (rows : 2^demand p*(l+w) ≤ P.u.length)
    (lo : 64*2^m ≤ (1024*l)*(1024*l)) (hi : 1024*(l+w) ≤ 2^m)
    (hy : 4096*(l+w) ≤ P.y.length) (hz : 4096*(l+w) ≤ P.z.length)
    (by₀ : 8192*(b*a) ≤ P.y.length) (bz₀ : 8192*(b*a) ≤ P.z.length)
    (value : Bool) (err : wrong P G m value ≤ tiny (7*(l+w)+2)) :
    l < 2*(d+S*(b+p)+1)+4 := by
  apply Nat.lt_of_not_ge
  intro e
  obtain ⟨ts,χ,Ω,j,s,_,blue,fixed,hj,ej,_,sz,link,mint⟩ :=
    substantial_match P G nd sub ok sem qs all size E accepted large time hb
      D fine long e room half
  have row := Nat.le_trans (Nat.mul_le_mul_left (2^demand p) ej) rows
  have le : 1024*l ≤ 1024*j := by omega
  have cap := Nat.mul_le_mul_left 8192 (Nat.mul_le_mul_right a blue)
  exact impossible_match P G ok period value ts χ Ω fixed (by omega) sz link row
    (Nat.le_trans lo (Nat.mul_le_mul le le)) (by omega) (by omega) (by omega)
    (Nat.le_trans cap by₀) (Nat.le_trans cap bz₀) (Rat.le_trans err (tiny_anti (by omega))) mint

end Branching.Program.Information
