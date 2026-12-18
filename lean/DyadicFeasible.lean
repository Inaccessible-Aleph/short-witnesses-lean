import DyadicTail

/-!
# Simultaneous parameters for all distributions of read counts

n is the length of either column block and the row block has at least 3 n
coordinates. The rank parameter is chosen before seeing the input. The
sample sizes are 5 t and 8 t, where t = floor(n / 2^(8 l)).
-/

namespace Branching.Program.Dyadic

open Sample Color Finite
open scoped Classical

variable {n t l k D M T u v : Nat}

def unitSize (n l : Nat) := n / 2^(8*l)
def width (n l : Nat) := 64 * 2^(3*l) * unitSize n l

theorem unit_upper (n l : Nat) : 2^(8*l) * unitSize n l ≤ n := Nat.mul_div_le _ _

theorem unit_lower (h : 2^(10*l) ≤ n) : 2^(2*l) ≤ unitSize n l := by
  apply (Nat.le_div_iff_mul_le (p2 _)).mpr
  rw [← Nat.pow_add, show 2*l+8*l = 10*l by omega]
  exact h

theorem unit_close (h : 2^(10*l) ≤ n) : n ≤ 2 * 2^(8*l) * unitSize n l := by
  have a := Nat.lt_mul_div_succ n (p2 (8*l))
  have b := Nat.lt_of_lt_of_le (p2 _) (unit_lower h)
  have c := Nat.mul_le_mul_left (2^(8*l)) (show unitSize n l + 1 ≤ 2 * unitSize n l by omega)
  have d : n ≤ 2^(8*l) * (unitSize n l + 1) := Nat.le_of_lt a
  have g := Nat.le_trans d c
  grind

theorem field_width (hl : 32 ≤ l) (hn : 2^(10*l) ≤ n) {q : Nat}
    (hq : n ≤ q) (ht : q ≤ 16*n) :
    64*q ≤ width n l * width n l ∧ width n l ≤ q := by
  have low := unit_lower hn
  have high := unit_upper n l
  have small : 64 * 2^(3*l) ≤ 2^(8*l) := by
    have e := p2_le (show 6 + 3*l ≤ 8*l by omega)
    rw [Nat.pow_add] at e
    exact e
  have toq := Nat.le_trans (Nat.mul_le_mul_right (unitSize n l) small)
    (Nat.le_trans high hq)
  refine ⟨?_,toq⟩
  have h := Nat.mul_le_mul_left (2 * (2^(3*l) * 2^(3*l))) low
  have e : 2 * (2^(3*l)*2^(3*l)) * 2^(2*l) = 2*2^(8*l) := by
    rw [Nat.mul_assoc 2,← Nat.pow_add,← Nat.pow_add]
    congr 2
    omega
  rw [e] at h
  have u := Nat.le_trans (unit_close hn) (Nat.mul_le_mul_right (unitSize n l) h)
  unfold width
  grind

theorem shift_small_n (r : Nat) (hn : n ≤ r)
    (hu : u+k ≤ 2*l+18) (hk : 64 ≤ k) :
    16 * unitSize n l ≤ threshold r u := by
  apply (Nat.le_div_iff_mul_le (p2 _)).mpr
  have b := p2_le (show 4 + (u+2) ≤ 8*l by omega)
  rw [Nat.pow_add] at b
  have v : 16 * 2^(u+2) ≤ 2^(8*l) := b
  have z := Nat.le_trans (Nat.mul_le_mul_right (unitSize n l) v)
    (Nat.le_trans (unit_upper n l) hn)
  grind

theorem rare_size (hl : 32 ≤ l) (n : Nat) :
    2^(8*l-3) * (5 * unitSize n l) ≤ n := by
  have z := Nat.le_trans (Nat.mul_le_mul_right (unitSize n l)
    (p2_le (show (8*l-3)+3 ≤ 8*l by omega))) (unit_upper n l)
  rw [Nat.pow_add 2 (8*l-3) 3] at z
  grind

theorem tight_size (hl : 32 ≤ l) (n : Nat) :
    2^(5*l-7) * (width n l + 8*(5*unitSize n l)) ≤ n := by
  have g : 0 < 2^(3*l) := p2 _
  have a : width n l + 8*(5*unitSize n l) ≤ (2^7*2^(3*l))*unitSize n l := by
    unfold width
    have h := Nat.le_mul_of_pos_left (unitSize n l) g
    grind
  refine Nat.le_trans (Nat.mul_le_mul_left _ a) ?_
  rw [← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,show 5*l-7+(7+3*l) = 8*l by omega]
  exact unit_upper n l

theorem exp_dom (h : 32 ≤ l) : 40*l ≤ 2 * 2^(3*l) := by
  have a := Nat.lt_two_pow_self (n:=l)
  have b := p2_le (show 5+l ≤ 3*l by omega)
  rw [Nat.pow_add] at b
  omega

end Branching.Program.Dyadic

namespace Branching.Program.Dyadic

open Sample Color Finite
open scoped Classical

variable {n t l k D M T u v : Nat} {K : Type}

/-- The slack of 64 covers the integer ceilings for both rates, the errors
from sampling without replacement, and the factor six in the local bound. -/
theorem margin (a b c : Nat) (hl : 32 ≤ l) (hk : 64 ≤ k) (ht : 0 < t)
    (q : 5*a + 8*b + 8*c + 5*k ≤ 10*l + 90) :
    let j := 4*((a+4)*(5*t) + ((b+4)*(8*t)+(c+4)*(8*t))) + 4*(128*t) + 3
    j ≤ (8*l-3)*(5*t) ∧ j ≤ (5*l-7)*(8*t) ∧
      j ≤ (64 * 2^(3*l) * t + 31)/32 := by
  have m : 5*a + 8*b + 8*c + 230 ≤ 10*l := by omega
  have z := Nat.mul_le_mul_right t m
  have h := Nat.mul_le_mul_right t (exp_dom hl)
  have a' : 8*l-3+3 = 8*l := by omega
  have b' : 5*l-7+7 = 5*l := by omega
  have qa := congrArg (fun q ↦ q*(5*t)) a'
  have qb := congrArg (fun q ↦ q*(8*t)) b'
  dsimp only
  constructor
  · grind
  constructor
  · grind
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    grind

theorem pay (hu : u+k ≤ 2*l+18) (H : Window n l k D M) (r : Nat) (hr : n ≤ r) :
    2*r ≤ 2^(u+4) * threshold r u := by
  have b := low_threshold (Nat.le_trans (H.high_enough hu) hr)
  rw [show u+4 = 1+(u+3) by omega,Nat.pow_add 2 1, Nat.pow_one,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ b

/-- The arithmetic hypotheses of the global estimate hold for every
admissible read-count triple and a single rank parameter. -/
theorem feasible (P : Parts K) (hy : P.y.length = n) (hz : P.z.length = n)
    (hr : 3*n ≤ P.u.length) (H : Window n l k D M)
    (time : 2*T + 3*k*n ≤ 6*l*n) :
    Feasible P T M (width n l) (tiny (128*unitSize n l)) (tiny D) := by
  rintro ⟨a,b,c⟩ h
  change a+b+c ≤ T at h
  have d := aggregate (a:=a) (b:=b) (z:=c) (l:=l) (k:=k) H.pos (by omega)
  have au : redExp n a + k ≤ 2*l+18 := by omega
  have bu : blueExp n b + k ≤ 2*l+18 := by omega
  have cu : blueExp n c + k ≤ 2*l+18 := by omega
  have u := shift_small_n P.u.length (show n ≤ P.u.length by omega) au H.slack
  have v := shift_small_n n (Nat.le_refl _) bu H.slack
  have z := shift_small_n n (Nat.le_refl _) cu H.slack
  let L : Sizes P := {
    s := 5 * unitSize n l
    r := 8 * unitSize n l
    u := threshold P.u.length (redExp n a)
    y := threshold n (blueExp n b)
    z := threshold n (blueExp n c)
    su := by omega
    ry := by omega
    rz := by omega
    hu := thresh_n _ _
    hy := hy.symm ▸ thresh_n _ _
    hz := hz.symm ▸ thresh_n _ _ }
  have x := tight_size H.large n
  have cov : Bounds L (width n l) (128*unitSize n l) := {
    U := redExp n a + 4
    Y := blueExp n b + 4
    Z := blueExp n c + 4
    A := 8*l-3
    B := 5*l-7
    us := by unfold L; dsimp only; omega
    ys := by unfold L; dsimp only; omega
    zs := by unfold L; dsimp only; omega
    ur := pay au H _ (by omega)
    yr := by rw [hy]; exact pay bu H _ (Nat.le_refl _)
    zr := by rw [hz]; exact pay cu H _ (Nat.le_refl _)
    ra := Nat.le_trans (rare_size H.large _) (by omega)
    ty := by rw [hy]; exact x
    tz := by
      rw [hz]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) x
    cover := margin _ _ _ H.large H.slack (Nat.lt_of_lt_of_le (p2 _) (unit_lower H.base)) d }
  refine ⟨⟨L,Classical.choice (H.red hr au),?_,?_,loss_bound cov⟩⟩
  · rw [hy]
    exact Classical.choice (H.blue bu)
  · rw [hz]
    exact Classical.choice (H.blue cu)

end Branching.Program.Dyadic

namespace Branching.Program.Dyadic

open Sample Color Finite
open scoped Classical

variable {n t l k D M T S q : Nat} {K : Type}

theorem p_state (h : 2^(10*l)*S ≤ n) : S*2^(2*l) ≤ unitSize n l := by
  apply (Nat.le_div_iff_mul_le (p2 _)).mpr
  rw [Nat.mul_assoc,← Nat.pow_add,show 2*l+8*l = 10*l by omega,Nat.mul_comm]
  exact h

theorem time_log (hn : 2^(10*l) ≤ n) (ht : T ≤ 3*l*n) :
    T+1 ≤ 2^(10*unitSize n l) := by
  let t := unitSize n l
  have pn := Nat.lt_of_lt_of_le (p2 _) hn
  have lx : l < 2^l := Nat.lt_two_pow_self
  have ly : 2*l < t := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (unit_lower hn)
  have z : T+1 ≤ (3*l+1)*n := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have a : 3*l+1 ≤ 2^(2+l) := by rw [Nat.pow_add]; omega
  have b : n ≤ 2^(1+8*l+t) := by
    have u := unit_close hn
    rw [Nat.pow_add 2 (1+8*l) t,Nat.pow_add 2 1, Nat.pow_one]
    exact Nat.le_trans u (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))
  have g := Nat.le_trans z (Nat.mul_le_mul a b)
  rw [← Nat.pow_add] at g
  exact Nat.le_trans g (p2_le (show 2+l+(1+8*l+t) ≤ 10*t by omega))

theorem states_price (hn : 2^(10*l) ≤ n) (ht : T ≤ 3*l*n)
    (h : 2^(10*l)*S ≤ n) (hq : q ≤ 2^S) :
    volume q (2^(2*l)) T ≤ big (61 * unitSize n l) := by
  have z := Nat.pow_le_pow_left hq (2^(2*l))
  rw [← Nat.pow_mul] at z
  have x := Nat.le_trans z (p2_le (p_state h))
  have y := Nat.pow_le_pow_left (time_log hn ht) 6
  rw [← Nat.pow_mul] at y
  have e := Nat.mul_le_mul x y
  rw [← Nat.pow_add] at e
  rw [volume,big_cast]
  exact Rat.natCast_le_natCast.mpr (Nat.le_trans e (p2_le (by omega)))

theorem shift_record (H : Window n l k D M) (ht : T ≤ 3*l*n)
    (h : 2^(10*l)*S ≤ n) (hq : q ≤ 2^S) :
    volume q (2^(2*l)) T * tiny (128 * unitSize n l) + 3*tiny D ≤ 4*tiny D := by
  have a := states_price H.base ht h hq
  have hh := Nat.le_trans H.targets (unit_lower H.base)
  have z := shift_small (show 61*unitSize n l + D ≤ 128*unitSize n l by omega)
  have e := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a (tiny_nn _)) z
  grind

theorem schedule (T p : Nat) (hp : 0 < p) :
    ∃ ns : List Nat, ns.length = p ∧ ns.sum = T ∧ ∀ a ∈ ns, a ≤ T/p+1 := by
  let r := T%p
  have hr : r < p := Nat.mod_lt _ hp
  refine ⟨List.replicate r (T/p+1) ++ List.replicate (p-r) (T/p),?_,?_,?_⟩
  · simp only [List.length_append,List.length_replicate]
    omega
  · have total (m n : Nat) : (List.replicate m n).sum = m*n := by
      induction m with
      | zero => simp
      | succ m ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
    rw [List.sum_append,total,total]
    have d := Nat.mod_add_div T p
    have m := congrArg (fun z ↦ z*(T/p)) (show r+(p-r) = p by omega)
    change r + p*(T/p) = T at d
    grind
  · intro a ha
    simp only [List.mem_append,List.mem_replicate] at ha
    omega

theorem make_window (hl : 32 ≤ l) (hk : 64 ≤ k) (hr : k ≤ 2*l)
    (ht : T ≤ 3*l*n) (hn : 2^(10*l) ≤ n)
    (hd : 2^26 * l * D ≤ 2^k) :
    Window n l k D (T/2^(2*l)+1) := by
  refine ⟨hl,hk,hr,hn,hd,?_⟩
  have z := Nat.le_trans (p2_le (show 2*l ≤ 10*l by omega)) hn
  have x := Nat.div_mul_le_self T (2^(2*l))
  have g : n ≤ l*n := Nat.le_mul_of_pos_left _ (by omega)
  grind

end Branching.Program.Dyadic

namespace Branching.Program.Dyadic

open Sample Color Finite
open scoped Classical
open Lean.Grind

variable {K Q : Type} [Field K] [IsCharP K 2]
variable {n t m l k D T S : Nat}

/-- Three-block quartic time-space tradeoff. The state list may contain
extra states. Only the space, time, length and field conditions remain.
For example, take l=floor(log2(n/S)/10), and choose a slack k at least
64 with 2^k ≥ 2^26 l D. Then T ≤ (3l - 3k/2)n gives bias at most 4/2^D.
The index n is the length of one column block, not total input length. -/
theorem correlation (A : Machine K Q) (qs : List Q) (hq : ∀ q, q ∈ qs)
    (states : qs.length ≤ 2^S) (P : Parts K)
    (hy : P.y.length = n) (hz : P.z.length = n) (hu : 3*n ≤ P.u.length)
    (period : ∀ x : K, x^(2^m) = x) (qlo : n ≤ 2^m) (qhi : 2^m ≤ 16*n)
    (space : 2^(10*l)*S ≤ n) (hs : 1 ≤ S)
    (hk : 64 ≤ k) (room : k ≤ 2*l) (target : 2^26*l*D ≤ 2^k)
    (time : 2*T + 3*k*n ≤ 6*l*n) :
    -(4*tiny D) ≤ bias A P m T ∧ bias A P m T ≤ 4*tiny D := by
  have large : 32 ≤ l := by omega
  have base := Nat.le_trans (Nat.le_mul_of_pos_right (2^(10*l)) hs) space
  have tm : T ≤ 3*l*n := by grind
  have H := make_window large hk room tm base target
  obtain ⟨ns,np,nt,nc⟩ := schedule T _ (p2 (2*l))
  have num := feasible P hy hz hu H time
  have wd := field_width large base qlo qhi
  have v := time_space (w:=width n l) (b:=tiny D) A qs hq ns nc (tiny_nn (128 * unitSize n l))
    (by rw [nt]; exact num) period wd.1 wd.2
  rw [np,nt] at v
  have u := shift_record H tm space states
  have ext (a b c : Rat) (e : a ≤ b) (f : -a ≤ c ∧ c ≤ a) :
      -b ≤ c ∧ c ≤ b := by grind
  exact ext _ _ _ u v

open TraceBias TraceBias.Cube

omit [Field K] [IsCharP K 2] in
theorem law_support (xs : List K) (f : Bits K → Rat) {b : Rat}
    (h : ∀ x, (∀ i, i ∉ xs → x i = false) → f x = b) : law xs f = b := by
  induction xs generalizing f with
  | nil =>
    change TraceBias.Cube.coin (fun _ ↦ f (fun _ ↦ false)) = b
    rw [TraceBias.Cube.coin_avg.const]
    exact h _ (fun _ _ ↦ rfl)
  | cons i xs ih =>
    rw [law_cons, ← TraceBias.Cube.coin_avg.const b]
    apply Mass.congr
    intro e
    apply ih
    intro x hx
    apply h
    intro j hj
    have ne : j ≠ i := fun k ↦ hj (by simp [k])
    have v := hx j (fun t ↦ hj (List.mem_cons_of_mem _ t))
    cases e <;> simp [turn,Cube.flip,ne,v]

noncomputable def success (A : Machine K Q) (P : Parts K) (m T : Nat) : Rat :=
  law P.all fun x ↦ if answer A T x = P.output m x then 1 else 0

omit [IsCharP K 2] in
theorem bias_success (A : Machine K Q) (P : Parts K) (m T : Nat) :
    bias A P m T = 2*success A P m T - 1 := by
  have a (x : Bits K) : Polar.sign (answer A T x ^^ P.output m x) =
      2*(if answer A T x = P.output m x then 1 else 0 : Rat)-1 := by
    cases (answer A T x) <;> cases (P.output m x) <;>
      simp [Polar.sign] <;> grind
  simp only [bias,a,Mass.sub,Mass.scale,(law_avg P.all).one,success]

/-- In particular no machine within this budget can compute the target
on every input. The error has no nonzero bits outside the input. -/
theorem impossible (A : Machine K Q) (qs : List Q) (hq : ∀ q, q ∈ qs)
    (states : qs.length ≤ 2^S) (P : Parts K)
    (hy : P.y.length = n) (hz : P.z.length = n) (hu : 3*n ≤ P.u.length)
    (period : ∀ x : K, x^(2^m) = x) (qlo : n ≤ 2^m) (qhi : 2^m ≤ 16*n)
    (space : 2^(10*l)*S ≤ n) (hs : 1 ≤ S)
    (hk : 64 ≤ k) (room : k ≤ 2*l) (target : 2^26*l*3 ≤ 2^k)
    (time : 2*T + 3*k*n ≤ 6*l*n) :
    ∃ x, (∀ i, i ∉ P.all → x i = false) ∧ answer A T x ≠ P.output m x := by
  have g := (correlation A qs hq states P hy hz hu period qlo qhi
    space hs hk room target time).2
  apply Classical.byContradiction
  intro bad
  have agree (x : Bits K) (support : ∀ i, i ∉ P.all → x i = false) : answer A T x = P.output m x := by
    apply Classical.byContradiction
    intro ne
    exact bad ⟨x,support,ne⟩
  have z : bias A P m T = 1 := by
    unfold bias
    apply law_support
    intro x hx
    simp [agree x hx,Polar.sign]
  rw [z] at g
  exact (show ¬(1:Rat) ≤ 4*tiny 3 by decide +kernel) g

end Branching.Program.Dyadic
