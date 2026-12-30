import VariableClockGrid
import ClockBudgets
noncomputable section
namespace Branching.Program.Strong
open Branching.Program ClockEntropy Real
variable {H m D p E N : ℕ}

def variable_plan (hh : 2^360 ≤ H) (hm : m = distance H) : Mesh H (1/(H:ℝ)) :=
  ⟨m^3,m,by exact_mod_cast (show 0 < H by omega),
    fun _ hi ↦ speed_cap (by have := distance_ge hh; omega) hi,instant_finish hh hm⟩

structure VariableScales (H m D p E : ℕ) : Prop where
  hh : 2^360 ≤ H
  hm : m = distance H
  hd : D = 64*m^2
  hp : p = 2^D
  he : E = 2^(p^4)

namespace VariableScales
variable (c : VariableScales H m D p E)
include c

theorem scales : H ≤ m ∧ 3*m+1 ≤ D ∧ D ≤ p ∧ p ≤ E ∧ 8*(8*m^2) ≤ D := by
  have hh := c.hh
  have z : H ≤ m := by rw [c.hm]; exact distance_ge hh
  have g : m ≤ m^2 := Nat.le_self_pow (by decide) m
  have a := c.hd
  have d : D ≤ p := by rw [c.hp]; exact Nat.lt_two_pow_self.le
  have e : p ≤ E := by
    rw [c.he]
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) p).trans Nat.lt_two_pow_self.le
  exact ⟨z,by omega,d,e,by omega⟩

theorem enough : 1024 ≤ H ∧ H ≤ p ∧ p ≤ E ∧ m^3+1 ≤ p := by
  have h := c.hh
  obtain ⟨a,b,d,e,_⟩ := c.scales
  refine ⟨by omega,by omega,e,?_⟩
  have w : m^3 ≤ (2^m)^3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
  rw [← pow_mul] at w
  rw [c.hp]
  exact Nat.succ_le_of_lt (lt_of_le_of_lt w (Nat.pow_lt_pow_right (by decide) (by omega)))

theorem logp : (D:ℝ)*log 2 = log p := by rw [c.hp,Nat.cast_pow,Nat.cast_ofNat,log_pow]
theorem logE : (p:ℝ)^4*log 2 = log E := by
  rw [c.he,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow]

theorem weight : 16*(H:ℝ)^2 ≤ p*(variable_plan c.hh c.hm).w := by
  let r := exp (8*(m:ℝ)^2)
  have hh : (1024:ℝ) ≤ H := by exact_mod_cast c.enough.1
  have hm : (H:ℝ) ≤ m := by exact_mod_cast c.scales.1
  have h : (H:ℝ) ≤ r := by unfold r; nlinarith [add_one_le_exp (8*(m:ℝ)^2)]
  have z : (8:ℝ)*(8*(m:ℝ)^2) ≤ D := by exact_mod_cast c.scales.2.2.2.2
  have pp : 0 < (p:ℝ) := by
    have e := c.enough
    exact_mod_cast (show 0 < p by omega)
  have y : r^4 ≤ p := by
    apply (log_le_log_iff (by unfold r; positivity) pp).mp
    rw [log_pow,← c.logp]
    unfold r
    rw [log_exp]
    norm_num
    linarith [mul_le_mul_of_nonneg_left half_two (Nat.cast_nonneg (α:=ℝ) D)]
  change 16*(H:ℝ)^2 ≤ p*exp (-(8*(m:ℝ)^2))
  rw [exp_neg,← div_eq_mul_inv]
  apply (le_div_iff₀ (exp_pos _)).mpr
  calc
    _ ≤ r*r^2*r := by change 16*(H:ℝ)^2*r ≤ _; gcongr; linarith
    _ = r^4 := by ring
    _ ≤ _ := y

theorem prepared {b : ℝ} (root : p ≤ √(N:ℝ)) (tail : (p:ℝ)^4 ≤ -b)
    (sml : exp b * E^2 ≤ (1:ℝ)) :
    GridConditions (variable_plan c.hh c.hm) N p b ∧
    4/Model.rate (variable_plan c.hh c.hm).w ≤ p*log 2 ∧
    exp b ≤ Model.lower (variable_plan c.hh c.hm).w := by
  let P := variable_plan c.hh c.hm
  obtain ⟨a,c₁,e,f⟩ := c.enough
  have h : (1024:ℝ) ≤ H := by exact_mod_cast a
  have hp : (H:ℝ) ≤ p := by exact_mod_cast c₁
  have pe : (p:ℝ) ≤ E := by exact_mod_cast e
  have pos : 0 < (p:ℝ) := by linarith
  have hh : 0 < (H:ℝ) := by linarith
  have neg : b < 0 := by linarith [show 0 < (p:ℝ)^4 by positivity]
  have w : 16*(H:ℝ)^2 ≤ p*P.w := c.weight
  have pw : 16384 ≤ p*P.w := by nlinarith [_root_.sq_nonneg ((H:ℝ)-1024)]
  have pr : 256 ≤ Model.rate P.w*p := by
    unfold Model.rate
    linarith [mul_le_mul_of_nonneg_right half_two (mul_pos pos P.wp).le]
  have q : P.q b ≤ 1/p := by
    rw [ClockEntropy.Mesh.q,sqrt_le_iff]
    refine ⟨by positivity,(div_le_iff₀ (by linarith : 0 < -b)).mpr ?_⟩
    have qg : P.grid.card = m^3+1 := by simp [ClockEntropy.Mesh.grid,P,variable_plan]
    have le : (m:ℝ)^3+1 ≤ p := by exact_mod_cast f
    rw [qg,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    calc
      _ ≤ (p:ℝ)^2 := by nlinarith
      _ = (1/(p:ℝ))^2*p^4 := by field_simp
      _ ≤ _ := by gcongr
  have rp := P.rp
  have v : 0 < log 2 := by linarith [half_two]
  refine ⟨⟨neg,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · have y : (8:ℝ) ≤ (E:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left y (exp_pos b).le]
  · exact q.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  · have z : 32/log 2 ≤ 64 := (div_le_iff₀ v).mpr (by linarith [half_two])
    apply le_trans (mul_le_mul_of_nonneg_left q (show 0 ≤ 2+32/log 2 by positivity))
    change _ ≤ P.w/128
    rw [← div_eq_mul_one_div]
    apply (div_le_iff₀ pos).mpr
    linarith
  · change 16 ≤ (1/(H:ℝ))^2*p*P.w
    field_simp
    linarith
  · exact le_trans (by linarith : 8 ≤ p*P.w) (mul_le_mul_of_nonneg_right root P.wp.le)
  · exact le_trans (by linarith : 4 ≤ Model.rate P.w*p) (mul_le_mul_of_nonneg_left root rp.le)
  · apply (div_le_iff₀ rp).mpr
    linarith [mul_le_mul_of_nonneg_right half_two (mul_pos rp pos).le]
  · have er : 256 ≤ Model.rate P.w*E := pr.trans (mul_le_mul_of_nonneg_left pe rp.le)
    have ep : 0 < (E:ℝ) := by linarith
    have lo : 1 ≤ Model.lower P.w*E^2 := by
      unfold Model.lower
      field_simp
      nlinarith only [er,_root_.sq_nonneg (Model.rate P.w*E-256)]
    exact le_of_mul_le_mul_right (sml.trans lo) (by positivity : 0 < (E:ℝ)^2)

end VariableScales
end Branching.Program.Strong
end

noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical

open Real
variable {H m D p E N u d S : ℕ}

namespace VariableScales
variable (c : VariableScales H m D p E)
include c

theorem margin (large : E^32*(S+d+2) ≤ N) :
    p ≤ N ∧ 0 < N ∧ E^12 ≤ √(N:ℝ) ∧ (d+S*p+1)*E^12 ≤ N := by
  obtain ⟨h,hp,pe,_⟩ := c.enough
  have ep : 0 < E := by omega
  have small : E^32 ≤ N := (Nat.le_mul_of_pos_right _ (by omega : 0 < S+d+2)).trans large
  have x := (Nat.le_self_pow (by decide : 32 ≠ 0) E).trans small
  refine ⟨by omega,by omega,?_,?_⟩
  · apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right ep (show 12*2 ≤ 32 by decide)).trans small
  have a : d+S*p+1 ≤ E*(S+d+2) := by
    have y := Nat.mul_le_mul_left S pe
    have l := Nat.le_mul_of_pos_left d ep
    nlinarith only [y,l,ep]
  calc
    _ ≤ E*(S+d+2)*E^12 := Nat.mul_le_mul_right _ a
    _ = E^13*(S+d+2) := by ring
    _ ≤ E^32*(S+d+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ep (by decide))
    _ ≤ N := large

theorem sliver {Δ : ℝ} (large : E^32*(S+d+2) ≤ N)
    (rows : N ≤ 9*u) (dn : 0 ≤ Δ) (bound : Δ ≤ (d+S*p+1:ℕ)) :
    p ≤ √(N:ℝ) ∧ log ((Δ+√N)/u)/4 ≤ -2*log E := by
  obtain ⟨_,n,root,defi⟩ := c.margin large
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  have pos : 0 < u := by omega
  have ep : 0 < E := by omega
  have pp : (p:ℝ) ≤ E := Nat.cast_le.mpr pe
  have eq : (1:ℝ) ≤ E := by exact_mod_cast ep
  have nn : (0:ℝ) < N := by exact_mod_cast n
  have eu : (0:ℝ) < u := by exact_mod_cast pos
  have ep' : (0:ℝ) < E := by linarith
  refine ⟨pp.trans ((le_self_pow₀ eq (by decide : 12 ≠ 0)).trans root),?_⟩
  have v : Δ*E^12 ≤ (N:ℝ) :=
    (mul_le_mul_of_nonneg_right bound (by positivity)).trans (by exact_mod_cast defi)
  have a := mul_le_mul_of_nonneg_left root (sqrt_nonneg (N:ℝ))
  rw [mul_self_sqrt nn.le] at a
  have b : (18:ℝ) ≤ (E:ℝ)^4 :=
    le_trans (by exact_mod_cast (show 18 ≤ E by omega)) (le_self_pow₀ eq (by decide))
  have r : (N:ℝ) ≤ 9*u := by exact_mod_cast rows
  have z : (Δ+√N)/u ≤ 1/(E:ℝ)^8 := by
    rw [div_le_div_iff₀ eu (by positivity),one_mul]
    apply le_of_mul_le_mul_right _ (show 0 < (E:ℝ)^4 by positivity)
    rw [mul_assoc,← pow_add]
    norm_num
    linarith only [v,a,r,mul_le_mul_of_nonneg_left b eu.le]
  have y := log_le_log (by positivity) z
  rw [log_div one_ne_zero (by positivity),log_one,log_pow] at y
  norm_num at y
  linarith

set_option maxHeartbeats 800000 in
theorem extract {K : Type} (A : Slice K p)
    (large : E^32*(S+d+2) ≤ A.all.length) (rows : A.all.length ≤ 9*A.us.length)
    (density : big A.all.length ≤ big (d+S*p+1)*card A.ls)
    {a : ℕ} (budget : Budget A.T (indices p) A.ls A.all a)
    (cap : p*a ≤ H*A.us.length) :
    ∃ (B : List (Fin p)) (j : ℕ), B.toFinset.card*H ≤ p ∧
      A.all.length ≤ j^2 ∧ j*E^2 ≤ 2*A.all.length ∧
      big A.all.length ≤ big (p*j)*card A.ls ∧
      tiny (p*j)*card A.ls ≤ separated A.us A.T (Slice.reds B) A.ls j (j/2) := by
  have n := (c.margin large).2.1
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  have ph : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have ep : (0:ℝ) < E := by exact_mod_cast (show 0 < E by omega)
  have u : A.model.U.card = A.us.length := A.rc
  have dn : 0 ≤ A.model.delta := ClockEntropy.nonnegative _ A.model.ne
  obtain ⟨root,z⟩ := c.sliver large rows dn ((density_iff A).mp density)
  have e : A.model.edge ≤ -2*log E := by rw [Model.edge,u]; exact z
  have tail : (p:ℝ)^4 ≤ -A.model.edge := by
    rw [← c.logE] at e
    linarith [mul_le_mul_of_nonneg_left half_two (by positivity : 0 ≤ (p:ℝ)^4)]
  have small : exp A.model.edge*(E:ℝ)^2 ≤ 1 := by
    rw [← exp_log (pow_pos ep 2),← exp_add,exp_le_one_iff,log_pow]
    norm_num
    linarith
  obtain ⟨ready,cost,low⟩ := c.prepared root tail small
  have total : A.model.Budget H := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [u]
    exact_mod_cast (A.total budget _ (List.mem_toFinset.mp hy)).trans cap
  obtain ⟨B,j,blue,_,ju,up,lo,good⟩ := A.model.obtain_layer_size _ (by positivity) n
    (by omega) total ready
  have gap : A.model.delta+√A.all.length ≤ (j:ℝ) := by
    apply le_of_mul_le_mul_right _ (exp_pos A.model.edge)
    exact (mul_le_mul_of_nonneg_left low (add_nonneg dn (sqrt_nonneg _))).trans lo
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
    apply le_trans _ (Nat.cast_le.mpr (Nat.le_mul_of_pos_left j (by omega : 0 < p)))
    linarith [sqrt_nonneg (A.all.length:ℝ)]
  · apply A.bulk (u ▸ ju)
    apply convert_exp cost
    exact (real_chance A.model B j).symm ▸ good

end VariableScales
end Branching.Program.Strong
end

noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical

open Logarithm
variable {H m D p E N n t j a S d : ℕ}

namespace VariableScales
variable (c : VariableScales H m D p E)
include c

theorem costs : 18*p ≤ E ∧ 2*p ≤ spacing (D+7) ∧ 2^demand D ≤ E := by
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  obtain ⟨_,_,dp,_,_⟩ := c.scales
  have h : 1024 ≤ p := by omega
  have h2 : 1024^2 ≤ p^2 := Nat.pow_le_pow_left h _
  have pp : 0 < p := by omega
  have l : 18*p ≤ E := by
    calc
      _ ≤ p*p := Nat.mul_le_mul_right _ (by omega)
      _ ≤ p^4 := by rw [← pow_two]; exact Nat.pow_le_pow_right pp (by decide)
      _ ≤ E := by rw [c.he]; exact Nat.lt_two_pow_self.le
  have r : spacing (D+7) = p*256*(D+8) := by
    rw [spacing,show D+7+1=D+8 by omega,pow_add,← c.hp]
    norm_num
  refine ⟨l,?_,?_⟩
  · rw [r]
    exact le_trans (by omega : 2*p ≤ p*256) (Nat.le_mul_of_pos_right _ (by omega))
  have b : demand D ≤ p^4 := by
    rw [demand,r]
    calc
      _ ≤ 64*(p*256*(2*p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 32768*p^2 := by ring
      _ ≤ p^2*p^2 := Nat.mul_le_mul_right _ (by omega)
      _ = p^4 := by ring
  rw [c.he]
  exact Nat.pow_le_pow_right (by decide) b

theorem budgets (size : n ≤ N) (len : N ≤ 9*n) (small : j*E^2 ≤ 2*N)
    (low : N ≤ j^2) (nn : 5 ≤ N) :
    2 ≤ j ∧ N ≤ (p*j)^2 ∧ 2*j ≤ n ∧ 4096*(p*j) ≤ n ∧
    2^demand D*(p*j) ≤ n ∧ 7*(p*j)+2 ≤ N/H := by
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  obtain ⟨l,_,d⟩ := c.costs
  have jp : 2 ≤ j := by
    by_contra! h
    have y := Nat.pow_le_pow_left (show j ≤ 1 by omega) 2
    omega
  have pj := Nat.le_mul_of_pos_left j (by omega : 0 < p)
  have b : E*(p*j) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < E)
    calc
      _ = p*(j*E^2) := by ring
      _ ≤ p*(18*n) := Nat.mul_le_mul_left _ (by omega)
      _ = 18*p*n := by ring
      _ ≤ E*n := Nat.mul_le_mul_right _ l
  have col := (Nat.mul_le_mul_right (p*j) (by omega : 4096 ≤ E)).trans b
  refine ⟨jp,low.trans (Nat.pow_le_pow_left pj _),by omega,col,
    (Nat.mul_le_mul_right _ d).trans b, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  calc
    _ ≤ 9*(p*j)*H := Nat.mul_le_mul_right _ (by omega)
    _ = 9*H*(p*j) := by ring
    _ ≤ E*(p*j) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ N := b.trans size

theorem pack (ht : 2^20*(t+1) ≤ H) (pn : p ≤ N) (len : N ≤ 9*n) :
    ∃ a : ℕ, t*N ≤ p*a ∧ p*a ≤ H*n ∧
      ∀ b : ℕ, b*H ≤ p → 8192*(b*a) ≤ n := by
  obtain ⟨hh,hp,_,_⟩ := c.enough
  have h : 0 < p := by omega
  let a := t*N/p+1
  have u : t*N ≤ p*a ∧ p*a ≤ (t+1)*N := by
    unfold a
    rw [mul_add,mul_one,add_mul,one_mul]
    have d := Nat.div_add_mod (t*N) p
    have r := Nat.mod_lt (t*N) h
    omega
  have v : 8192*(p*a) ≤ H*n := by
    calc
      _ ≤ 8192*((t+1)*(9*n)) := Nat.mul_le_mul_left _ (u.2.trans (Nat.mul_le_mul_left _ len))
      _ = (73728*(t+1))*n := by ring
      _ ≤ H*n := Nat.mul_le_mul_right _ (by omega)
  refine ⟨a,u.1,by omega,?_⟩
  intro b hb
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < H)
  rw [show H*(8192*(b*a))=8192*((b*H)*a) by ring]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)).trans v

end VariableScales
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
theorem finite_graph_fine (c : VariableScales H m D p E) (ht : 2^20*(t+1) ≤ H)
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

noncomputable section
namespace Branching.Program.Strong
open TraceBias TraceBias.Cube Witness Witness.Graph Information Family Family.Canonical
open Branching.Program.Dyadic MainTheorems
open scoped Classical
open Lean.Grind (IsCharP)

variable {N H m D p E S d t : ℕ} {Q : Type} [Fintype Q]
private theorem chart_tradeoff_fine {L : Type} [Field L] [IsCharP L 2]
    (C : Chart N L) (hn : 5 ≤ N) (per : ∀ x : L, x^(2^degree N) = x)
    (G : Graph (Fin N) Q) (value : Bool) (size : Fintype.card Q ≤ 2^S)
    (c : VariableScales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (good : tiny d ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ C.bit x ≠ value) ≤
      tiny (N/H)) :
    N < E^32*(S+d+2) := by
  have back (x : Bits (Fin N)) : Rename.extend C.point x ∘ C.point = x :=
    funext (Rename.extend_on (fun h ↦ C.inj h) x)
  have ub : (N < E^32*(S+d+2)) ↔ (C.parts.all.length < E^32*(S+d+2)) := by rw [C.total]
  apply ub.mpr
  refine finite_graph_fine c ht (Rename.graph C.point G) (C.data hn (Nat.le_refl 1) (by omega) per)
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

theorem finite_cube_fine (hn : 5 ≤ N) (G : Graph (Fin N) Q) (value : Bool)
    (size : Fintype.card Q ≤ 2^S) (c : VariableScales H m D p E) (ht : 2^20*(t+1) ≤ H)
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
  exact chart_tradeoff_fine (table N) hn per G value size c ht good err

end Branching.Program.Strong
end
