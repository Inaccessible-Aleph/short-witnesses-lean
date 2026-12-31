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

set_option maxHeartbeats 1800000 in
/-- Choose a density interval at a prescribed scale for the expected mask size. -/
theorem scaled_terminal (M : Model N p) (all : 0 < M.U.card)
    (budget : M.Budget H) {B : ℕ} (bp : 0 < B)
    (top : (B : ℝ) ≤ M.U.card * (E : ℝ)^2)
    (init : 8 * M.delta * (E : ℝ)^4 ≤ B) :
    ∃ t s : ℝ, 0 < t ∧ t ≤ 1 ∧ (B : ℝ) ≤ M.size t * E^4 ∧
      M.size t * E^2 ≤ B ∧ 0 ≤ s ∧ 2*exp (-s) ≤ 1/(H:ℝ) ∧
      exp (-(16*(m:ℝ)^2)) ≤ M.F s t := by
  have hh : (2:ℝ)^40 ≤ H := by
    have := c.hh
    exact_mod_cast (show 2^40 ≤ H by omega)
  have hm : (H:ℝ) ≤ m := by exact_mod_cast c.scales.1
  have ph : 0 < (H:ℝ) := by linarith

  obtain ⟨_,hp,pe,_⟩ := c.enough
  have ep : (0:ℝ) < E := by linarith [show (H:ℝ) ≤ E by exact_mod_cast hp.trans pe]
  have up : (0:ℝ) < M.U.card := by exact_mod_cast all
  have b : (0:ℝ) < B := by exact_mod_cast bp
  let a := log ((B:ℝ)/(M.U.card * (E:ℝ)^4))
  let z := log ((B:ℝ)/(M.U.card * (E:ℝ)^2))
  have neg : z ≤ 0 := log_nonpos (by positivity) ((div_le_one (by positivity)).mpr top)
  have width : 2^48*(D:ℝ) ≤ z - a := by
    unfold z a
    rw [log_div b.ne' (by positivity),log_div b.ne' (by positivity),
      log_mul up.ne' (by positivity),log_mul up.ne' (by positivity),log_pow,log_pow,← c.logE]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left half_two (show 0 ≤ (D:ℝ) by positivity)]
  rw [c.hd,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at width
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
  have room : a + 2^274*(H*T)^2 ≤ z := by
    linarith only [j,width,_root_.sq_nonneg ((H:ℝ)*T)]
  have ini : 8*M.delta ≤ M.size (exp a) := by
    rw [Model.size,show exp a = _ from exp_log (by positivity :
      (0:ℝ) < (B:ℝ)/(M.U.card * (E:ℝ)^4)),← mul_div_assoc]
    rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left init up.le using 1; ring
  obtain ⟨x,hx,s,hs,f⟩ := Protection.Schedule.propagate M all ph big neg room budget ini
  refine ⟨exp x,s,exp_pos _,exp_le_one_iff.mpr (hx.2.trans neg),?_,?_,by linarith,?_,?_⟩
  · have v : (B:ℝ)/(M.U.card * (E:ℝ)^4) ≤ exp x :=
      (log_le_iff_le_exp (by positivity)).mp hx.1
    rw [div_le_iff₀ (by positivity)] at v
    unfold Model.size
    convert v using 1; ring
  · have v : exp x ≤ (B:ℝ)/(M.U.card * (E:ℝ)^2) :=
      (le_log_iff_exp_le (by positivity)).mp hx.2
    rw [le_div_iff₀ (by positivity)] at v
    unfold Model.size
    convert v using 1; ring
  · rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) ph,one_mul]
    exact (log_le_iff_le_exp (by positivity)).mp hs
  · exact (exp_le_exp.mpr (by linarith only [j,_root_.sq_nonneg ((H:ℝ)*T)])).trans f

set_option maxHeartbeats 2000000 in
/-- The error exponent determines the scale of the selected Hamming layer. -/
theorem scaled_distance (M : Model N p) (all : 0 < M.U.card)
    (budget : M.Budget H) {B : ℕ} (bp : 0 < B)
    (top : (B : ℝ) ≤ M.U.card * (E : ℝ)^2)
    (init : 8 * M.delta * (E : ℝ)^4 ≤ B) (slots : p * E^4 ≤ B) :
    ∃ (C : List (Fin p)) (j : ℕ), (C.toFinset.card:ℝ) ≤ 1/(H:ℝ)*p ∧
      j ≤ M.U.card ∧ j*E^2 ≤ 2*B ∧ B ≤ j*E^6 ∧
      exp (-((D:ℝ)/2)*j) ≤ M.probability C j := by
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
  have mass : 16*(H:ℝ)^2 ≤ p*w := c.weight
  have pw : 16384 ≤ p*w := by nlinarith [_root_.sq_nonneg ((H:ℝ)-1024)]
  have pr : 256 ≤ Model.rate w*p := by
    unfold Model.rate
    linarith [mul_le_mul_of_nonneg_right half_two (mul_pos pp wp).le]

  obtain ⟨t,s,ht,tu,v,z,hs,last,ent⟩ := c.scaled_terminal M all budget bp top init
  have rt : (p:ℝ) ≤ M.size t := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (E:ℝ)^4)
    exact le_trans (by exact_mod_cast slots) v
  have m₀ : 0 < M.size t := pp.trans_le rt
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
  obtain ⟨C,j,hB,ju,lo,up,good⟩ := M.logExtraction (by positivity) pen hs ht.le tu
    (by positivity) m₀ wp
    ((show 8 ≤ (p:ℝ)*w by linarith).trans (mul_le_mul_of_nonneg_right rt wp.le))
    ((show 4 ≤ Model.rate w*p by linarith).trans (mul_le_mul_of_nonneg_left rt rp.le))
    many last ent

  refine ⟨C,j,hB,ju,?_,?_,good⟩
  · have m := mul_le_mul_of_nonneg_right up (_root_.sq_nonneg (E:ℝ))
    rw [mul_assoc] at m
    exact_mod_cast m.trans (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2))
  · have er : 256 ≤ Model.rate w*E := pr.trans (mul_le_mul_of_nonneg_left pe rp.le)
    have u : (1:ℝ) ≤ Model.rate w / (4 * ((D:ℝ)/2)) * E^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right er ep.le,d,pe,ep]
    have b : (B:ℝ) ≤ j * (E:ℝ)^6 := by
      calc
        _ ≤ M.size t * E^4 := v
        _ ≤ M.size t * E^4 * (Model.rate w / (4 * ((D:ℝ)/2)) * E^2) :=
          le_mul_of_one_le_right (by positivity) u
        _ = (Model.rate w / (4 * ((D:ℝ)/2)) * M.size t) * E^6 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right lo (by positivity)
    exact_mod_cast b
end PropagationScales
end Branching.Program.Strong
end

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

variable {F : ℕ}
set_option maxHeartbeats 1800000 in
/-- Extract a layer on the error scale without a lower bound on the ambient rank. -/
theorem scaled_extract {K : Type} (A : Slice K p)
    (large : E^32*(S+d+2) ≤ F) (small : F ≤ A.all.length)
    (rows : A.all.length ≤ 9*A.us.length)
    (density : big A.all.length ≤ big (d+S*p+1)*card A.ls)
    {a : ℕ} (budget : Budget A.T (indices p) A.ls A.all a)
    (cap : p*a ≤ H*A.us.length) :
    ∃ (B : List (Fin p)) (j : ℕ), B.toFinset.card*H ≤ p ∧
      F ≤ j*E^6 ∧ j*E^2 ≤ 2*F ∧
      big A.all.length ≤ big (D*j)*card A.ls ∧
      tiny (D*j)*card A.ls ≤ separated A.us A.T (Slice.reds B) A.ls j (j/2) := by
  obtain ⟨_,pos,_,gap⟩ := c.margin large
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  have ep : 0 < E := by omega
  have u : A.model.U.card = A.us.length := A.rc
  have all : 0 < A.model.U.card := by omega
  have low : (d+S*p+1)*E^6 ≤ F :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ep (by decide : 6 ≤ 12))).trans gap
  have room : 8*(d+S*p+1)*E^4 ≤ F := by
    apply le_trans _ low
    rw [show 8*(d+S*p+1)*E^4 = (d+S*p+1)*(8*E^4) by ring]
    apply Nat.mul_le_mul_left
    rw [show E^6 = E^2 * E^4 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have slots : p*E^4 ≤ F := by
    calc
      _ ≤ E*E^4 := Nat.mul_le_mul_right _ pe
      _ = E^5 := by ring
      _ ≤ E^6 := Nat.pow_le_pow_right ep (by decide)
      _ ≤ _ := (Nat.le_mul_of_pos_left _ (by omega : 0 < d+S*p+1)).trans low
  have init : 8*A.model.delta*(E:ℝ)^4 ≤ F := by
    have l := (density_iff A).mp density
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 8)) (by positivity :
        (0:ℝ) ≤ E^4)).trans (by exact_mod_cast room)
  have top : (F:ℝ) ≤ A.model.U.card*(E:ℝ)^2 := by
    have t : F ≤ A.model.U.card*E^2 := by
      rw [u,mul_comm]
      exact (small.trans rows).trans (Nat.mul_le_mul_right _ (by nlinarith))
    exact_mod_cast t
  have total : A.model.Budget H := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [u]
    exact_mod_cast (A.total budget _ (List.mem_toFinset.mp hy)).trans cap
  obtain ⟨B,j,blue,ju,up,base,good⟩ := c.scaled_distance A.model all total pos top init slots
  have ph : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have cost : (D:ℝ)/2 ≤ D*log 2 := by
    linarith [mul_le_mul_of_nonneg_left half_two (Nat.cast_nonneg (α:=ℝ) D)]
  have hD := c.scales
  refine ⟨B,j,?_,base,up,?_,?_⟩
  · rw [one_div,inv_mul_eq_div] at blue
    exact_mod_cast (le_div_iff₀ ph).mp blue
  · have le := Nat.le_of_mul_le_mul_right (low.trans base) (pow_pos ep 6)
    have den := (density_iff A).mp density
    apply (density_iff A).mpr
    exact den.trans (Nat.cast_le.mpr (le.trans (Nat.le_mul_of_pos_left j (by omega))))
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
theorem scaled_graph {F : ℕ} (c : PropagationScales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (G : Graph K Q) (data : Quartic.Data P k n 1)
    (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (nn : 5 ≤ P.all.length) (len : P.all.length ≤ 9*n) (ok : G.Legal P)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (good : tiny d ≤ mass P (G.Short (t*P.all.length))) (value : Bool)
    (small : F ≤ P.all.length) (floor : P.all.length * (E^6)^2 ≤ F^2)
    (err : wrong P G k value ≤ tiny F) :
    F < E^32*(S+d+2) := by
  apply Nat.lt_of_not_ge
  intro large
  obtain ⟨hh,hp,_,_⟩ := c.enough
  have pn := (c.margin large).1
  have rows := data.rows
  have nu := sub.length_le
  obtain ⟨a,tm,cap,blue⟩ := c.pack ht (pn.trans small) len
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
  obtain ⟨B,j,hB,l,u,de,many⟩ := c.scaled_extract A large small
    (by change P.all.length ≤ 9*P.u.length; omega)
    density bu (cap.trans (Nat.mul_le_mul_left _ (by change n ≤ P.u.length; omega)))
  have lower : P.all.length ≤ j^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos (by
      have := c.enough
      omega : 0 < E) 6) 2)
    rw [← mul_pow]
    exact floor.trans (Nat.pow_le_pow_left l 2)
  obtain ⟨hj,low,half,cols,space,_⟩ :=
    c.budgets (by omega) len (u.trans (Nat.mul_le_mul_left _ small)) lower nn
  have loss : 7*(D*j)+2 ≤ F := by
    have de := c.costs.1
    have ep : E ≤ E^2 := Nat.le_self_pow (by decide) E
    have hD := c.scales
    have high := (Nat.mul_le_mul_left j (de.trans ep)).trans u
    rw [show j*(18*D) = 18*(D*j) by ring] at high
    have z : 2 ≤ D*j := hj.trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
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
private theorem scaled_chart {F : ℕ} {L : Type} [Field L] [IsCharP L 2]
    (C : Chart N L) (hn : 5 ≤ N) (per : ∀ x : L, x^(2^degree N) = x)
    (G : Graph (Fin N) Q) (value : Bool) (size : Fintype.card Q ≤ 2^S)
    (c : PropagationScales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (good : tiny d ≤ probability (G.Short (t*N)))
    (small : F ≤ N) (floor : N * (E^6)^2 ≤ F^2)
    (err : probability (fun x ↦ G.Accepts x ∧ C.bit x ≠ value) ≤
      tiny F) :
    F < E^32*(S+d+2) := by
  have back (x : Bits (Fin N)) : Rename.extend C.point x ∘ C.point = x :=
    funext (Rename.extend_on (fun h ↦ C.inj h) x)
  refine scaled_graph c ht (Rename.graph C.point G)
    (C.data hn (Nat.le_refl 1) (by omega) per)
    C.distinct C.initial (by rw [C.total]; exact hn) (by rw [C.total]; omega)
    (Rename.graph_legal G C.parts C.has)
    Finset.univ.toList (by simp) (by simpa using size) ?_ value
    (by rwa [C.total]) (by rwa [C.total]) ?_
  · unfold mass
    rw [C.total, show C.parts.all = (List.finRange N).map C.point from rfl,
      Rename.law_map (f:=C.point) (fun h ↦ C.inj h) (List.finRange N)]
    simp only [Rename.graph_short, back]
    exact good
  · unfold wrong mass
    rw [show C.parts.all = (List.finRange N).map C.point from rfl,
      Rename.law_map (f:=C.point) (fun h ↦ C.inj h) (List.finRange N)]
    simp only [Rename.graph_accepts, back]
    exact err

attribute [local instance] Canonical.irr Canonical.charTwo

set_option maxHeartbeats 1700000 in
/-- Apply the finite graph bound to the canonical quartic on the Boolean cube. -/
theorem scaled_cube {F : ℕ} (hn : 5 ≤ N) (G : Graph (Fin N) Q) (value : Bool)
    (size : Fintype.card Q ≤ 2^S) (c : PropagationScales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (good : ((2:Rat)^d)⁻¹ ≤ probability (G.Short (t*N)))
    (small : F ≤ N) (floor : N * (E^6)^2 ≤ F^2)
    (err : probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ value) ≤
      ((2:Rat)^F)⁻¹) :
    F < E^32*(S+d+2) := by
  rw [formula hn] at err
  let : Finite (K N) :=
    Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
  let := Fintype.ofFinite (K N)
  have per (x : K N) : x^(2^degree N) = x := by
    rw [←order_field N, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  exact scaled_chart (table N) hn per G value size c ht good small floor err

end Branching.Program.Strong
end

noncomputable section
namespace Branching.Program.Witness
open Branching.TraceBias Branching.TraceBias.Cube Sample Branching.Program.Dyadic
open scoped Classical
open Lean.Grind (IsCharP)
variable {K : Type} [Field K] [IsCharP K 2] (P : Parts K) {m s j : ℕ}

/-- A regular four-input sum, averaged on the full Boolean cube. -/
def signed_rectangle (c : Bool) (r : P.Four) (m : ℕ) (G : Bits K → Bool) :=
  law P.all fun x ↦ Record.four P.shifted (kernel P m c G) r x ()

/-- A violation involves fixed rows and fixed changes but still averages
    over the original column law. The gate may depend on the column set. -/
def ColumnExcess (m j : ℕ) : Prop :=
  ∃ (s : ℕ) (c : Bool) (r : P.Four) (y : List K) (G : List K → Bits K → Bool)
    (hz : 2048*j ≤ P.z.length),
    2*s ≤ j ∧ P.Good r ∧ sized P s r ∧ y.Sublist P.y ∧ y.length = 2048*j ∧
    (∀ z, Blind (y++z) (G z)) ∧
    tiny (32*j) < draw P.z (2048*j) hz (fun z ↦ signed_rectangle P c r m (G z))

omit [IsCharP K 2] in
/-- Remove the red gates before changing the order of the averages. -/
theorem signed_fourth (c : Bool) (m : ℕ) (G : Bits K → Bool)
    (R : Bits K → P.Dir → Bool) (hs : s ≤ P.u.length) :
    sq (sq (signed P m c (rows P s hs) R G)) ≤
      Record.directions (rows P s hs) (rows P s hs) (fun r ↦ signed_rectangle P c r m G) := by
  let A := rows P s hs
  let T := kernel P m c G
  let u (x : Bits K) (a : P.Dir) := Leaf.bit (R x a)
  refine Rat.le_trans ((law_avg P.all).fourth (fun x ↦
    A.mixed A (u x) (u x) (Record.corner P.shifted T x ()))) ?_
  refine Rat.le_trans ((law P.all).mono _ _ (fun x ↦
    bounded_box A (rows_avg P hs) (R x) (Record.corner P.shifted T x ()))) ?_
  unfold signed_rectangle
  rw [← (law_avg _).swap]
  exact le_of_eq ((law P.all).congr (fun _ ↦ Mass.box_expand _ _ _))

omit [IsCharP K 2] in
/-- At fixed free rows the column sample can be averaged inside the
    expectation over directions, even when the gates vary with the sample. -/
theorem column_average (no : ¬ ColumnExcess P m j) (hs : s ≤ P.u.length) (sj : 2*s ≤ j)
    (hz : 2048*j ≤ P.z.length) {y : List K} (hy : y.Sublist P.y) (ly : y.length = 2048*j)
    (G : List K → Bits K → Bool) (blind : ∀ z, Blind (y++z) (G z))
    (c : Bool) (R : Bits K → P.Dir → Bool) :
    draw P.z (2048*j) hz (fun z ↦ sq (sq (signed P m c (rows P s hs) R (G z)))) ≤
      3*(ways P.u.length s)⁻¹ + tiny (32*j) := by
  let A := rows P s hs
  let D := Record.directions A A
  let Z := draw P.z (2048*j) hz
  have za : IsAverage Z := draw_avg _ _
  have v := rows_avg P hs
  have d : IsAverage D := (v.pair v).pair (v.pair v)
  have b (r : P.Four) :
      Z (fun z ↦ signed_rectangle P c r m (G z)) ≤ Leaf.bit (bad P s r) + tiny (32*j) := by
    cases h : bad P s r
    · have k := safe P r h
      rw [show Leaf.bit false = 0 from rfl,zero_add]
      exact le_of_not_gt fun t ↦ no ⟨s,c,r,y,G,hz,sj,k.1,k.2,hy,ly,blind,t⟩
    apply za.bound
    intro z
    apply (law_avg _).bound
    intro x
    rw [four_eq]
    have l : P.product m r x ≤ 1 := P.prod_cap r x
    have a := tiny_nn (32*j)
    cases gates P (G z) r x <;> simp [Leaf.bit] <;> linarith
  apply le_trans (Z.mono _ _ (fun z ↦ signed_fourth P c m (G z) R hs))
  rw [za.swap]
  refine (D.mono _ _ b).trans ?_
  rw [D.add,d.const]
  exact add_le_add (rare P hs) le_rfl

omit [IsCharP K 2] in
/-- The condition on a four-input mean contains no input distribution
    conditioned on acceptance. -/
theorem Split.column_cap (D : Split K) (no : ¬ ColumnExcess P m j) (L : Sizes P)
    (r : L.r = 2048*j) (s : 2*L.s ≤ j) (c : Bool) :
    sq (sq (L.V (D.test P L m c))) ≤ L.rareCost + tiny (32*j) := by
  refine le_trans (L.av.fourth _) ?_
  rw [Sizes.V,Mass.pair_eval]
  refine Split.draw_bound _ _ _ _ ?_
  intro y hy ly
  have hz : 2048*j ≤ P.z.length := r ▸ L.z_len
  have e := column_average P no L.row_len s hz hy (ly.trans r) (fun z ↦ D.G (y,z))
    (fun z ↦ D.blind (y,z)) c (D.R P)
  unfold Split.test Sizes.A Sizes.rareCost
  convert e using 1
  simp only [r]

end Branching.Program.Witness
end

noncomputable section
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K Q : Type} {s j n p m b a c : Nat}
open Lean.Grind (IsCharP)

variable [Field K] [IsCharP K 2]
variable (P : Parts K) (G : Graph K Q)

set_option maxHeartbeats 1600000 in
omit [IsCharP K 2] in
/-- Keep the original column distribution all the way to the last four-input average. -/
theorem column_excess (ok : G.Legal P)
    (value : Bool) (ts : List Q) (χ : Nat → Bool) (Ω : Bits K → Prop)
    (fixed : ∀ x, Ω x → G.AtRecord a x G.source ts)
    (hj : 2 ≤ j) (sz : 2*s ≤ j) (link : j ≤ 2*spacing (p+7)*s)
    (rows : 2^demand p*j ≤ P.u.length)
    (hy : 4096*j ≤ P.y.length) (hz : 4096*j ≤ P.z.length)
    (by₀ : 8192*(credit χ true ts.length*a) ≤ P.y.length)
    (bz₀ : 8192*(credit χ true ts.length*a) ≤ P.z.length)
    (err : wrong P G m value ≤ tiny (7*j+2))
    (mint : ∀ L : Sizes P, L.s=s → tiny (5*j) ≤ G.matching P a χ ts Ω L) : ColumnExcess P m j := by
  let c := credit χ true ts.length*a
  have u : j ≤ P.u.length := Nat.le_trans (Nat.le_mul_of_pos_left _ (p2 _)) rows
  let L : Sizes P :=
    ⟨s,2048*j,s,P.y.length-c,P.z.length-c,Nat.le_refl _,
      by unfold c; omega,by unfold c; omega,by omega,Nat.sub_le _ _,Nat.sub_le _ _⟩
  have prices : L.rareCost = 3*(ways P.u.length s)⁻¹ := rfl
  have pay : tiny (7*j+1) ≤ G.matching P a χ ts Ω L * Split.chanceB L -
      2 * mass P (fun x ↦ G.Accepts x ∧ P.output m x ≠ value) :=
    lower_mass (mint L rfl) (blue_probability by₀ hy) (blue_probability bz₀ hz) err
  by_contra no
  let D := G.split P ok a χ ts Ω fixed
  have b : 0 ≤ Split.chanceB L :=
    Rat.mul_nonneg (Sizes.chance_nonneg L.y_len) (Sizes.chance_nonneg L.z_len)
  have d := Rat.mul_le_mul_of_nonneg_right (G.compare P ok χ Ω fixed L) b
  have er : mass P (fun x ↦ G.Accepts x ∧ P.output m x ≠ value) = D.error P m value := by
    apply (law P.all).congr
    intro x
    simp only [ind, Split.fp, Leaf.bit, decide_eq_true_eq]
    rfl
  rw [er] at pay
  change _ ≤ D.freq P L * _ at d
  have e : D.Enough P L := G.enough P ok χ Ω fixed L
    (by change P.y.length-c+c ≤ P.y.length; unfold c; omega)
    (by change P.z.length-c+c ≤ P.z.length; unfold c; omega)
  have v : tiny (7*j+1) ≤ L.V (D.test P L m value) :=
    le_trans (pay.trans (sub_le_sub d le_rfl)) (D.lower P L e m value)
  have h := (sq_mono (sq_nonneg _) (sq_mono (tiny_nn _) v)).trans
    (D.column_cap P no L rfl sz value)
  rw [prices] at h
  apply separated_prices hj (row_degeneracy sz link rows)
  rw [show (1024*j+31)/32 = 32*j by omega,← eq_exp]
  exact h

end Branching.Program.Information
end

noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical

open Lean.Grind (IsCharP)
variable {H m D p E n t a S d k : ℕ}
variable {K Q : Type} [Field K] [IsCharP K 2] {P : Parts K}

namespace PropagationScales
variable {N F B j : ℕ} (c : PropagationScales H m D p E)
include c

/-- The smaller budget can be chosen before the layer is selected. -/
theorem truncate (large : 2*E^40*(S+d+2) ≤ B) :
    E^32*(S+d+2) ≤ B/E^8 ∧ B/E^8 ≤ B := by
  have ep : 0 < E := by have := c.enough; omega
  refine ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr ?_,Nat.div_le_self _ _⟩
  rw [show E^32*(S+d+2)*E^8 = E^40*(S+d+2) by ring]
  linarith

/-- Every extracted rectangle on the truncated scale fits the small-pole estimate. -/
theorem few_poles (small : N ≤ 9*2^k) (low : B^2 < N*(E^6)^2)
    (upper : j*E^2 ≤ 2*(B/E^8)) : (2^18*(D*j))^2 ≤ 2^k := by
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  have ep : 0 < E := by omega
  have de := c.costs.1
  have g : j*E^10 ≤ 2*B := by
    rw [show j*E^10=j*E^2*E^8 by ring]
    refine (Nat.mul_le_mul_right _ upper).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have scale : 3*(2^18*D*2) ≤ E^4 := by
    have t := Nat.pow_le_pow_left (show 1024 ≤ E by omega) 3
    rw [pow_succ E 3]
    have z := Nat.mul_le_mul_right E t
    omega
  have v : 3*(2^18*(D*j))*E^6 ≤ B := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < E^4 by positivity)
    calc
      _ = 3*2^18*D*(j*E^10) := by ring
      _ ≤ 3*2^18*D*(2*B) := Nat.mul_le_mul_left _ g
      _ = B*(3*(2^18*D*2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ scale
  have r := (Nat.pow_le_pow_left v 2).trans (low.le.trans
    (Nat.mul_le_mul_right ((E^6)^2) small))
  rw [mul_pow] at r
  have u := Nat.le_of_mul_le_mul_right r (by positivity)
  rw [mul_pow] at u
  exact Nat.le_of_mul_le_mul_left u (by decide : 0 < 9)

end PropagationScales
set_option maxHeartbeats 2200000 in
omit [IsCharP K 2] in
/-- Without a rank threshold, a counterexample forces a large average over columns. -/
theorem short_columns {F : ℕ} (c : PropagationScales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (G : Graph K Q) (data : Quartic.Data P k n 1)
    (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (nn : 5 ≤ P.all.length) (len : P.all.length ≤ 9*n) (ok : G.Legal P)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (good : tiny d ≤ mass P (G.Short (t*P.all.length))) (value : Bool)
    (small : F ≤ P.all.length)
    (err : wrong P G k value ≤ tiny F) :
    E^32*(S+d+2) ≤ F →
    ∃ j, j*E^2 ≤ 2*F ∧ 2 ≤ D*j ∧ ColumnExcess P k (D*j) := by
  intro large
  obtain ⟨hh,hp,_,_⟩ := c.enough
  have pn := (c.margin large).1
  have rows := data.rows
  have nu := sub.length_le
  obtain ⟨a,tm,cap,blue⟩ := c.pack ht (pn.trans small) len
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
  obtain ⟨B,j,hB,l,u,de,many⟩ := c.scaled_extract A large small
    (by change P.all.length ≤ 9*P.u.length; omega)
    density bu (cap.trans (Nat.mul_le_mul_left _ (by change n ≤ P.u.length; omega)))

  have ep : 0 < E := by have := c.enough; omega
  have hj : 2 ≤ j := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < E^6 by positivity)
    refine le_trans ?_ (large.trans l)
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right ep (by decide : 6 ≤ 32))).trans
      (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
  have bnd : E*(D*j) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ ep
    calc
      _ = D*(j*E^2) := by ring
      _ ≤ D*(18*n) := Nat.mul_le_mul_left _ (by omega)
      _ = 18*D*n := by ring
      _ ≤ E*n := Nat.mul_le_mul_right _ c.costs.1
  have col := (Nat.mul_le_mul_right (D*j) (by omega : 4096 ≤ E)).trans bnd
  have space := (Nat.mul_le_mul_right (D*j) c.costs.2).trans bnd
  have loss : 7*(D*j)+2 ≤ F := by
    have de := c.costs.1
    have ep : E ≤ E^2 := Nat.le_self_pow (by decide) E
    have hD := c.scales
    have high := (Nat.mul_le_mul_left j (de.trans ep)).trans u
    rw [show j*(18*D) = 18*(D*j) by ring] at high
    have z : 2 ≤ D*j := hj.trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hD := c.scales
  have pj := Nat.le_mul_of_pos_left j (by omega : 0 < D)
  obtain ⟨s,_,sz,rel,num⟩ := select_size P T (Slice.reds B) A.nx pa (by omega) (by omega) hj many
  let χ := shade (Slice.blues B)
  have cr : credit χ true ts.length ≤ B.toFinset.card :=
    (blue_cap _ _).trans (by simp [Slice.blues])
  have bound := blue _ ((Nat.mul_le_mul_right H cr).trans hB)
  obtain ⟨r,ratio,room⟩ := linearRoom (by omega : 1024 ≤ D) rel space
  have y := data.left
  have z := data.right
  refine ⟨j,u,by omega,?_⟩
  apply column_excess P G ok value ts χ (fun x ↦ x ∈ ls) f
    (by omega : 2 ≤ D*j) sz ratio (room.trans (by omega))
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
private theorem sampled_chart {F : ℕ} {L : Type} [Field L] [IsCharP L 2]
    (C : Chart N L) (hn : 5 ≤ N) (per : ∀ x : L, x^(2^degree N) = x)
    (G : Graph (Fin N) Q) (value : Bool) (size : Fintype.card Q ≤ 2^S)
    (c : PropagationScales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (good : tiny d ≤ probability (G.Short (t*N)))
    (small : F ≤ N)
    (err : probability (fun x ↦ G.Accepts x ∧ C.bit x ≠ value) ≤
      tiny F) :
    E^32*(S+d+2) ≤ F →
    ∃ j, j*E^2 ≤ 2*F ∧ 2 ≤ D*j ∧ ColumnExcess C.parts (degree N) (D*j) := by
  have back (x : Bits (Fin N)) : Rename.extend C.point x ∘ C.point = x :=
    funext (Rename.extend_on (fun h ↦ C.inj h) x)
  refine short_columns c ht (Rename.graph C.point G)
    (C.data hn (Nat.le_refl 1) (by omega) per)
    C.distinct C.initial (by rw [C.total]; exact hn) (by rw [C.total]; omega)
    (Rename.graph_legal G C.parts C.has)
    Finset.univ.toList (by simp) (by simpa using size) ?_ value
    (by rwa [C.total]) ?_
  · unfold mass
    rw [C.total, show C.parts.all = (List.finRange N).map C.point from rfl,
      Rename.law_map (f:=C.point) (fun h ↦ C.inj h) (List.finRange N)]
    simp only [Rename.graph_short, back]
    exact good
  · unfold wrong mass
    rw [show C.parts.all = (List.finRange N).map C.point from rfl,
      Rename.law_map (f:=C.point) (fun h ↦ C.inj h) (List.finRange N)]
    simp only [Rename.graph_accepts, back]
    exact err

attribute [local instance] Canonical.irr Canonical.charTwo

/-- A regular rectangle above the cancellation threshold on the canonical field. -/
def excess (N : ℕ) : Prop :=
  ∃ J, 2 ≤ J ∧ (2^18*J)^2 ≤ 2^degree N ∧
    ColumnExcess (table N).parts (degree N) J

set_option maxHeartbeats 1700000 in
/-- A full-budget counterexample in the graph model forces a column excess. -/
theorem budget_alternative {F : ℕ} (hn : 5 ≤ N) (G : Graph (Fin N) Q) (value : Bool)
    (size : Fintype.card Q ≤ 2^S) (c : PropagationScales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (good : ((2:Rat)^d)⁻¹ ≤ probability (G.Short (t*N)))
    (small : F ≤ N)
    (err : probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ value) ≤ ((2:Rat)^F)⁻¹) :
    F < 2*E^40*(S+d+2) ∨ excess N := by
  by_cases high : N * (E^6)^2 ≤ F^2
  · have a := scaled_cube hn G value size c ht good small high err
    have ep : 0 < E := by have := c.enough; omega
    exact Or.inl (a.trans_le (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right ep (by decide : 32 ≤ 40)).trans (by omega))))
  by_cases large : 2*E^40*(S+d+2) ≤ F
  case neg => exact Or.inl (lt_of_not_ge large)
  obtain ⟨lo,hi⟩ := c.truncate large
  rw [formula hn] at err
  let : Finite (K N) :=
    Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
  let := Fintype.ofFinite (K N)
  have per (x : K N) : x^(2^degree N) = x := by
    rw [←order_field N, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  obtain ⟨j,upper,two,bad⟩ := sampled_chart (table N) hn per G value size c ht good
    (hi.trans small) (err.trans (tiny_anti hi)) lo
  have nq := ((table N).data hn (Nat.le_refl 1) (by omega) per).lo
  exact Or.inr ⟨D*j,two,c.few_poles (by omega : N ≤ 9*2^degree N)
    (lt_of_not_ge high) upper,bad⟩

end Branching.Program.Strong
end
