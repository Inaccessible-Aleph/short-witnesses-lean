import SupportExtraction
import PropagationScale
import EntropyPropagation

/-! Terminal entropy, a single set of blue segments, and a positive distance. -/
noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical

set_option exponentiation.threshold 600

open Real
variable {H m D p E N u d S : ℕ}

namespace PropagationScales
variable (c : PropagationScales H m D p E)
include c

set_option maxHeartbeats 1700000 in
/-- Find a terminal time and an interior density retaining enough entropy. -/
theorem terminal (M : Model N p) (pos : 0 < N) (all : 0 < M.U.card)
    (budget : M.Budget H) (tail : M.edge ≤ -2*log E)
    (tiny : exp M.edge ≤ 1/8) :
    ∃ x ∈ Set.Ioo (2*M.edge) M.edge, ∃ s : ℝ, 0 ≤ s ∧ 2*exp (-s) ≤ 1/(H:ℝ) ∧
      exp (-(16*(m:ℝ)^2)) ≤ M.F s (exp x) := by
  have hh : (2:ℝ)^40 ≤ H := by
    have := c.hh
    exact_mod_cast (show 2^40 ≤ H by omega)
  have hm : (H:ℝ) ≤ m := by exact_mod_cast c.scales.1
  have ph : 0 < (H:ℝ) := by linarith
  have width : 2^48*(D:ℝ) ≤ -M.edge := by
    rw [← c.logE] at tail
    linarith only [tail,mul_le_mul_of_nonneg_left half_two (show 0 ≤ (D:ℝ) by positivity)]
  rw [c.hd,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at width
  have z : 0 < (m:ℝ)^2 := by have j : 0 < (m:ℝ) := ph.trans_le hm; exact pow_pos j _
  have neg : M.edge < 0 := by nlinarith
  let T := log (2*(H:ℝ))
  have l : 1/2 ≤ T := half_two.trans (log_le_log (by norm_num) (by linarith))
  have big : 1 ≤ 16*(H:ℝ)*T := by nlinarith
  have q : 2^224 * (H*T) ≤ (m:ℝ) := by
    rw [c.hm,distance]
    push_cast
    unfold T
    linarith only [mul_le_mul_of_nonneg_right (Nat.le_ceil (log (2*(H:ℝ)))) ph.le,
      mul_nonneg ph.le (Nat.cast_nonneg (α:=ℝ) ⌈log (2*(H:ℝ))⌉₊)]
  have tp : 0 < T := by linarith
  have j := pow_le_pow_left₀ (by positivity) q 2
  have room : 7*M.edge/4 + 2^274*(H*T)^2 ≤ 5*M.edge/4 := by
    linarith only [j,width,_root_.sq_nonneg ((H:ℝ)*T)]
  have ini : 8*M.delta ≤ M.size (exp (7*M.edge/4)) := by
    have b := (M.window_bounds pos all neg (x:=7*M.edge/4) ⟨by linarith,by linarith⟩).1
    have a : 0 ≤ M.size (exp (7*M.edge/4)) := by unfold Model.size; positivity
    linarith only [b,mul_le_mul_of_nonneg_left tiny a,sqrt_nonneg (N:ℝ)]
  obtain ⟨x,hx,s,hs,f⟩ := Protection.Schedule.propagate M all ph big (by linarith : 5*M.edge/4 ≤ 0)
    room budget ini
  refine ⟨x,⟨by linarith [hx.1],by linarith [hx.2]⟩,s,by linarith,?_,?_⟩
  · rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) ph,one_mul]
    exact (log_le_iff_le_exp (by positivity)).mp hs
  · exact (exp_le_exp.mpr (by linarith only [j,_root_.sq_nonneg ((H:ℝ)*T)])).trans f

set_option maxHeartbeats 1700000 in
/-- Select the blue set and distance together with the required size bounds. -/
theorem separation (M : Model N p) (pos : 0 < N) (all : 0 < M.U.card)
    (budget : M.Budget H) (tail : M.edge ≤ -2*log E)
    (root : p ≤ √(N:ℝ)) (sml : exp M.edge * E^2 ≤ (1:ℝ)) :
    ∃ (B : List (Fin p)) (j : ℕ), (B.toFinset.card:ℝ) ≤ 1/(H:ℝ)*p ∧
      j ≤ M.U.card ∧ (j:ℝ) ≤ 2*N*exp M.edge ∧
      M.delta + √N ≤ j ∧ exp (-((D:ℝ)/2)*j) ≤ M.probability B j := by
  let w := exp (-(16*(m:ℝ)^2))
  have wp : 0 < w := exp_pos _
  have hl : 0 < log 2 := by linarith [half_two]
  have rp : 0 < Model.rate w := by unfold Model.rate; positivity
  obtain ⟨a,c₁,e,_⟩ := c.enough
  obtain ⟨hm,md,dp,_,_⟩ := c.scales
  have h : (1024:ℝ) ≤ H := by exact_mod_cast a
  have hp : (H:ℝ) ≤ p := by exact_mod_cast c₁
  have pe : (p:ℝ) ≤ E := by exact_mod_cast e
  have hd : (1024:ℝ) ≤ D := by exact_mod_cast (show 1024 ≤ D by omega)
  have d : (D:ℝ) ≤ p := by exact_mod_cast dp
  have dh : 0 < (D:ℝ) := by linarith
  have pp : 0 < (p:ℝ) := by linarith
  have hh : 0 < (H:ℝ) := by linarith
  have ep : 0 < (E:ℝ) := by linarith
  have small : exp M.edge ≤ 1/8 := by
    have y : (8:ℝ) ≤ (E:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left y (exp_pos M.edge).le]
  have neg : M.edge < 0 := exp_lt_one_iff.mp (by linarith)
  have mass : 16*(H:ℝ)^2 ≤ p*w := c.weight
  have pw : 16384 ≤ p*w := by nlinarith [_root_.sq_nonneg ((H:ℝ)-1024)]
  have pr : 256 ≤ Model.rate w*p := by
    unfold Model.rate
    linarith [mul_le_mul_of_nonneg_right half_two (mul_pos pp wp).le]
  obtain ⟨x,hx,s,hs,last,ent⟩ := c.terminal M pos all budget tail small
  have ht := exp_pos x
  have tu := exp_le_one_iff.mpr (hx.2.trans neg).le
  have m₀ : 0 < M.size (exp x) := by unfold Model.size; positivity
  obtain ⟨b,z⟩ := M.window_bounds pos all neg hx
  have dn : 0 ≤ M.delta := ClockEntropy.nonnegative _ M.ne
  have rt : (p:ℝ) ≤ M.size (exp x) := by
    linarith [mul_le_mul_of_nonneg_left small m₀.le]
  have pen : exp (-((D:ℝ)/2)) ≤ Model.rate w/4 := by
    have low : 16 ≤ exp ((D:ℝ)/2-16*(m:ℝ)^2) := by
      have l : (D:ℝ) = 128*(m:ℝ)^2 := by exact_mod_cast c.hd
      linarith [add_one_le_exp ((D:ℝ)/2-16*(m:ℝ)^2)]
    have f := mul_le_mul_of_nonneg_left low (exp_pos (-((D:ℝ)/2))).le
    rw [← exp_add,show -((D:ℝ)/2) + ((D:ℝ)/2-16*(m:ℝ)^2) = -(16*(m:ℝ)^2) by ring] at f
    change _ ≤ w at f
    unfold Model.rate
    linarith [mul_le_mul_of_nonneg_right half_two wp.le]
  have many : 16 ≤ (1/(H:ℝ))^2*p*w := by field_simp; linarith
  obtain ⟨B,j,hB,ju,lo,up,good⟩ := M.logExtraction (by positivity) pen hs ht.le tu
    (by positivity) m₀ wp
    ((show 8 ≤ (p:ℝ)*w by linarith).trans (mul_le_mul_of_nonneg_right rt wp.le))
    ((show 4 ≤ Model.rate w*p by linarith).trans (mul_le_mul_of_nonneg_left rt rp.le))
    many last ent
  refine ⟨B,j,hB,ju,by linarith,b.trans ((mul_le_mul_of_nonneg_left ?_ m₀.le).trans
    (by rw [mul_comm]; exact lo)),good⟩
  have er : 256 ≤ Model.rate w*E := pr.trans (mul_le_mul_of_nonneg_left pe rp.le)
  apply le_of_mul_le_mul_right _ (show 0 < (E:ℝ)^2 by positivity)
  apply sml.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right er ep.le,d,pe,ep]

set_option maxHeartbeats 1200000 in
/-- Pass from the endpoint class to a pair of sparse changes. -/
theorem extract {K : Type} (A : Slice K p)
    (large : E^32*(S+d+2) ≤ A.all.length) (rows : A.all.length ≤ 9*A.us.length)
    (density : big A.all.length ≤ big (d+S*p+1)*card A.ls)
    {a : ℕ} (budget : Budget A.T (indices p) A.ls A.all a)
    (cap : p*a ≤ H*A.us.length) :
    ∃ (B : List (Fin p)) (j : ℕ), B.toFinset.card*H ≤ p ∧
      A.all.length ≤ j^2 ∧ j*E^2 ≤ 2*A.all.length ∧
      big A.all.length ≤ big (D*j)*card A.ls ∧
      tiny (D*j)*card A.ls ≤ separated A.us A.T (Slice.reds B) A.ls j (j/2) := by
  have n := (c.margin large).2.1
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  have ph : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have ep : (0:ℝ) < E := by exact_mod_cast (show 0 < E by omega)
  have u : A.model.U.card = A.us.length := A.rc
  have dn : 0 ≤ A.model.delta := ClockEntropy.nonnegative _ A.model.ne
  obtain ⟨root,z⟩ := c.sliver large rows dn ((density_iff A).mp density)
  have e : A.model.edge ≤ -2*log E := by rw [Model.edge,u]; exact z
  have small : exp A.model.edge*(E:ℝ)^2 ≤ 1 := by
    rw [← exp_log (pow_pos ep 2),← exp_add,exp_le_one_iff,log_pow]
    norm_num
    linarith
  have total : A.model.Budget H := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [u]
    exact_mod_cast (A.total budget _ (List.mem_toFinset.mp hy)).trans cap
  obtain ⟨B,j,blue,ju,up,gap,good⟩ := c.separation A.model n (by omega) total e root small
  have cost : (D:ℝ)/2 ≤ D*log 2 := by
    linarith [mul_le_mul_of_nonneg_left half_two (Nat.cast_nonneg (α:=ℝ) D)]
  have hD := c.scales
  refine ⟨B,j,?_,?_,?_,?_,?_⟩
  · rw [one_div,inv_mul_eq_div] at blue
    exact_mod_cast (le_div_iff₀ ph).mp blue
  · have le : √(A.all.length:ℝ) ≤ j := by linarith
    exact_mod_cast (sqrt_le_iff.mp le).2
  · have y := mul_le_mul_of_nonneg_right up (_root_.sq_nonneg (E:ℝ))
    rw [mul_assoc] at y
    have x := mul_le_mul_of_nonneg_left small
      (show 0 ≤ 2*(A.all.length:ℝ) by positivity)
    rw [mul_one] at x
    exact_mod_cast y.trans x
  · apply (density_iff A).mpr
    apply le_trans _ (Nat.cast_le.mpr (Nat.le_mul_of_pos_left j (by omega : 0 < D)))
    linarith [sqrt_nonneg (A.all.length:ℝ)]
  · apply A.bulkAt (u ▸ ju)
    apply convert_exp cost
    exact (real_chance A.model B j).symm ▸ good

end PropagationScales
end Branching.Program.Strong
end

noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical

open Lean.Grind (IsCharP)
variable {H m D p E n t a S d k : ℕ}
variable {K Q : Type} [Field K] [IsCharP K 2] {P : Parts K}

set_option maxHeartbeats 1200000 in
/-- Finite size bound for a graph computing the prescribed quartic data. -/
theorem finite_graph_protected (c : PropagationScales H m D p E) (ht : 2^20*(t+1) ≤ H)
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
  obtain ⟨hj,low,half,cols,space,loss⟩ := c.budgets (by omega) len u l nn
  have hD := c.scales
  obtain ⟨s,_,sz,rel,num⟩ := select_size P T (Slice.reds B) A.nx pa (by omega) (by omega) hj many
  let χ := shade (Slice.blues B)
  have cr : credit χ true ts.length ≤ B.toFinset.card :=
    (blue_cap _ _).trans (by simp [Slice.blues])
  have bound := blue _ ((Nat.mul_le_mul_right H cr).trans hB)
  have pj := Nat.le_mul_of_pos_left j (by omega : 0 < D)
  obtain ⟨r,ratio,room⟩ := linearRoom (by omega : 1024 ≤ D) rel space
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
private theorem chart_tradeoff_protected {L : Type} [Field L] [IsCharP L 2]
    (C : Chart N L) (hn : 5 ≤ N) (per : ∀ x : L, x^(2^degree N) = x)
    (G : Graph (Fin N) Q) (value : Bool) (size : Fintype.card Q ≤ 2^S)
    (c : PropagationScales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (good : tiny d ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ C.bit x ≠ value) ≤
      tiny (N/H)) :
    N < E^32*(S+d+2) := by
  have back (x : Bits (Fin N)) : Rename.extend C.point x ∘ C.point = x :=
    funext (Rename.extend_on (fun h ↦ C.inj h) x)
  have ub : (N < E^32*(S+d+2)) ↔ (C.parts.all.length < E^32*(S+d+2)) := by rw [C.total]
  apply ub.mpr
  refine finite_graph_protected c ht (Rename.graph C.point G)
    (C.data hn (Nat.le_refl 1) (by omega) per)
    C.distinct C.initial (by rw [C.total]; exact hn) (by rw [C.total]; omega)
    (Rename.graph_legal G C.parts C.has)
    Finset.univ.toList (by simp) (by simpa using size) ?_ value ?_
  · unfold mass
    rw [C.total, show C.parts.all = (List.finRange N).map C.point from rfl,
      Rename.law_map (f:=C.point) (fun h ↦ C.inj h) (List.finRange N)]
    simp only [Rename.graph_short, back]
    exact good
  · unfold wrong mass
    rw [C.total,show C.parts.all = (List.finRange N).map C.point from rfl,
      Rename.law_map (f:=C.point) (fun h ↦ C.inj h) (List.finRange N)]
    simp only [Rename.graph_accepts, back]
    exact err

attribute [local instance] Canonical.irr Canonical.charTwo

set_option maxHeartbeats 1700000 in
/-- Apply the finite graph bound to the canonical quartic on the Boolean cube. -/
theorem finite_cube_protected (hn : 5 ≤ N) (G : Graph (Fin N) Q) (value : Bool)
    (size : Fintype.card Q ≤ 2^S) (c : PropagationScales H m D p E) (ht : 2^20*(t+1) ≤ H)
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
  exact chart_tradeoff_protected (table N) hn per G value size c ht good err

end Branching.Program.Strong
end
