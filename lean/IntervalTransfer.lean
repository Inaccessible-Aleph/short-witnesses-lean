import PrimeEnds
import LinearRemainder

/- Conditional prime transfer. No number-theoretic hypotheses are declared as axioms.
   Numerical exponents can be specialized without adding a prime theorem to Lean. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology
set_option maxHeartbeats 1600000

def LeftInterval (θ : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x-x^θ ≤ p ∧ (p:ℝ) ≤ x
variable {θ : ℝ}

theorem choose_scale (half : 1/2 ≤ θ) {δ ε : ℝ} (l : θ < δ) (h : δ < 1) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ k : ℕ, k ≤ d ∧ 1 ≤ k ∧
      10 ≤ ε*((d:ℝ)+1) ∧ (k:ℝ)+3 ≤ δ*((d:ℝ)+1) ∧ δ*((d:ℝ)+1) ≤ (k:ℝ)+4 ∧
      ((d:ℝ)+1)*(θ) ≤ ((k-1:ℕ):ℝ) := by
  obtain ⟨m,large⟩ := eventually_atTop.mp ((eventual_cost (c:=10) ep).and
    (eventual_cost (c:=6) (sub_pos.mpr l)))
  filter_upwards [eventually_ge_atTop m] with d hd
  obtain ⟨u,v⟩ := large d hd
  let t := ⌊δ*((d:ℝ)+1)⌋₊
  have a : (t:ℝ) ≤ δ*((d:ℝ)+1) := Nat.floor_le (mul_nonneg (by linarith) (by positivity))
  have b : δ*((d:ℝ)+1) < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have td : t ≤ d := by
    have z : (t:ℝ) < (d:ℝ)+1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) d]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast z)
  have big : 4 ≤ t := by
    have z : (4:ℝ) ≤ t := by linarith [mul_nonneg (by linarith : 0 ≤ θ) (Nat.cast_nonneg (α:=ℝ) d)]
    exact_mod_cast z
  refine ⟨t-3,by omega,by omega,by linarith,?_⟩
  rw [Nat.cast_sub (by omega : 3 ≤ t),Nat.cast_sub (by omega : 1 ≤ t-3),
    Nat.cast_sub (by omega : 3 ≤ t)]
  push_cast
  constructor
  · linarith
  constructor <;> linarith

theorem choose_prime (half : 1/2 ≤ θ) (interval : LeftInterval θ) :
    ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, k ≤ d → 1 ≤ k →
      ((d:ℝ)+1)*(θ) ≤ ((k-1:ℕ):ℝ) →
      ∃ q : ℕ, q.Prime ∧ 2^d < q ∧ q ≤ 2^d+2^k ∧ 2^(k-1) ≤ q-2^d := by
  obtain ⟨x₀,spec⟩ := eventually_atTop.mp interval
  obtain ⟨m,b⟩ := exists_nat_gt x₀
  filter_upwards [eventually_ge_atTop m] with d hd
  intro k kd kp scale
  let X := 2^d + 2^k
  have dX : m < X := hd.trans_lt ((Nat.lt_two_pow_self (n:=d)).trans_le (Nat.le_add_right _ _))
  obtain ⟨q,prime,l,h⟩ := spec (X:ℝ) (b.le.trans (Nat.cast_le.mpr dX.le))
  have u : q ≤ X := by exact_mod_cast h
  have top : X ≤ 2^(d+1) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) kd
    unfold X; rw [pow_succ]; omega
  have r : (X:ℝ)^θ ≤ (2:ℝ)^(k-1) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg X) (show (X:ℝ) ≤ (2:ℝ)^(d+1) by
      exact_mod_cast top) (by linarith : (0:ℝ) ≤ θ)).trans ?_
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact scale)
  have e : X ≤ q+2^(k-1) := by
    have e' : (X:ℝ) ≤ (q:ℝ)+2^(k-1) := by linarith
    exact_mod_cast e'
  have pow : (2:ℕ)^k = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel kp]
  have pos : 0 < 2^(k-1) := by positivity
  unfold X at e
  exact ⟨q,prime,by omega,u,by omega⟩


theorem least (half : 1/2 ≤ θ) (interval : LeftInterval θ) (δ η ε : ℝ)
    (dl : θ < δ) (du : δ < 1) (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := first n
      ∃ _prime : Fact q.Prime, 3 ≤ n ∧ n < q ∧ q < 2*n ∧
        (∀ p : ℕ, n ≤ p → p.Prime → q ≤ p) ∧
        BinaryAchieved q n δ η (1-δ+ε) True ∧
        BinaryAchieved q n δ η (min (1-δ) η+ε) (1-δ ≤ η) := by
  have err : ∀ᶠ d : ℕ in atTop, η < 1-δ → ∀ q : ℕ, ∀ [Fact q.Prime],
      2^d < q → q ≤ 2*2^d → BinaryAchieved q (2^d) δ η (η+ε) False := by
    by_cases h : η < 1-δ
    · filter_upwards [error_digits δ η ε hp (by linarith) (by linarith) ep] with d a
      exact fun _ ↦ a
    · exact Eventually.of_forall (fun _ e ↦ (h e).elim)
  filter_upwards [choose_scale half dl du ep,choose_prime half interval,err,eventually_ge_atTop 3] with d s p e hd
  obtain ⟨k,kd,kp,size,fee,_,scale⟩ := s
  obtain ⟨q',prime,lo,hi,_⟩ := p k kd kp scale
  let n := 2^d
  let q := first n
  obtain ⟨le,pr⟩ := first_spec n
  let : Fact q.Prime := ⟨pr⟩
  have dn : d < n := Nat.lt_two_pow_self
  have bot : n < q := by
    refine lt_of_le_of_ne le ?_
    intro he
    have v := (pr.pow_eq_iff.mp (show 2^d = first n from he)).2
    omega
  have high : q ≤ n+2^k := (first_le lo.le prime).trans hi
  have top : q < 2*n := by
    have a : 2^k ≤ n := Nat.pow_le_pow_right (by decide) kd
    by_contra! bad
    have z : 2^(d+1)=first n := by
      rw [pow_succ]
      change n*2 = q
      omega
    have v := (pr.pow_eq_iff.mp z).2
    omega
  have ex := Referee40.from_upper (η:=η) (d:=d) rfl (by omega) bot high kd du size fee
  refine ⟨inferInstanceAs (Fact q.Prime),by omega,bot,top,fun _ h h' ↦ first_le h h',ex,?_⟩
  by_cases l : 1-δ ≤ η
  · rw [min_eq_left l,eq_true l]; exact ex
  · rw [min_eq_right (lt_of_not_ge l).le,eq_false l]
    exact e (lt_of_not_ge l) q bot top.le

theorem greatest (less : θ < 1) (interval : LeftInterval θ) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := lastPrime n
      q.Prime ∧ 3 ≤ n ∧ n < q ∧ q < 2*n ∧
      (∀ p : ℕ, p < 2*n → p.Prime → p ≤ q) ∧
      (2:ℝ)^(d+1) ≤ (q:ℝ) + 2^(θ*(d+1:ℝ)) := by
  obtain ⟨x₀,spec⟩ := eventually_atTop.mp interval
  obtain ⟨m,b⟩ := exists_nat_gt x₀
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 3, eventual_cost (c:=2) (sub_pos.mpr less)] with d hd big gapfee
  let n := 2^d
  let q := lastPrime n
  have dn : d < n := Nat.lt_two_pow_self
  have mx : m ≤ 2^(d+1) := by
    have := Nat.lt_two_pow_self (n:=d+1)
    omega
  have X : 2^(d+1) = 2*n := by rw [pow_succ]; exact Nat.mul_comm _ _
  obtain ⟨p,pr,lo,hi⟩ := spec ((2:ℝ)^(d+1)) (b.le.trans (by exact_mod_cast mx))
  have e : ((2:ℝ)^(d+1))^θ = (2:ℝ)^(θ*(d+1:ℝ)) := by
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    rw [mul_comm ((d:ℝ)+1)]
  have gap : ((2:ℝ)^(d+1))^θ < n := by
    rw [e]
    unfold n
    push_cast
    rw [← rpow_natCast]
    apply rpow_lt_rpow_of_exponent_lt (by norm_num)
    linarith
  have top : p < 2*n := by
    have u : p ≤ 2^(d+1) := by exact_mod_cast hi
    rw [← X]
    refine lt_of_le_of_ne u fun he ↦ ?_
    have v := (pr.pow_eq_iff.mp he.symm).2
    omega
  have low : n < p := by
    have h : (2:ℝ)^(d+1) = 2*n := by exact_mod_cast X
    exact_mod_cast (show (n:ℝ) < p by linarith)
  have existsP : p ≤ 2*n-1 := by omega
  have prime : q.Prime := Nat.findGreatest_spec existsP pr
  have best (r) (h : r < 2*n) (hr : r.Prime) : r ≤ q :=
    Nat.le_findGreatest (by omega) hr
  have qp := best _ top pr
  have bound : q ≤ 2*n-1 := Nat.findGreatest_le _
  have topq : q < 2*n := by omega
  refine ⟨prime,by omega,low.trans_le qp,topq,best,?_⟩
  change (2:ℝ)^(d+1) ≤ (q:ℝ) + _
  rw [← e]
  linarith [show (p:ℝ) ≤ q by exact_mod_cast qp]

variable {n q w : ℕ} [Fact q.Prime]
theorem at_edge (half : 1/2 ≤ θ) (less : θ < 1) (δ η : ℝ) (big : 2 ≤ n) (hq : 2 < q) (width : w = Nat.clog 2 q)
    (near : (2:ℝ)^w ≤ (q:ℝ) + 2^(θ*w)) :
    Ceiling q n w δ η (min ((1/θ)*(1-δ)) η) (3*w+7*n+2) := by
  obtain ⟨b,fit,_,higher⟩ := profile w q (by rw [width]; exact Nat.le_pow_clog (by decide) _)
  have hp : 0 < θ := by linarith
  have l : 1 ≤ 1/θ := (le_div_iff₀ hp).mpr (by linarith)
  have u : 1/θ ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have h := higher (1/θ) _ l u near
  rw [show (1/θ)*(θ*w)=w by field_simp,rpow_natCast] at h
  have cap : moment w q b (1/θ) ≤ (2:ℝ)^(w+4) := by
    rw [pow_add]
    linarith [show (0:ℝ) ≤ 2^w by positivity]
  intro V G T low err
  have r := normalized (δ:=δ) (η:=η) big hq width l
    (by decide : (1:ℕ)≤4) fit cap V G T low err
  refine ⟨r.1,r.2.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  push_cast
  linarith [mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ (w:ℝ)+n)]

/-- Least admissible prime, the two lower bounds and the converse with the same digits. -/
theorem least_pair (half : 1/2 ≤ θ) (interval : LeftInterval θ) (δ η ε : ℝ)
    (dl : θ < δ) (du : δ < 1) (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := first n
      ∃ _prime : Fact q.Prime, 3 ≤ n ∧ n < q ∧ q < 2*n ∧
        (∀ p : ℕ, n ≤ p → p.Prime → q ≤ p) ∧ Nat.clog 2 q = d+1 ∧
        BinaryAchieved q n δ η (1-δ+ε) True ∧
        BinaryAchieved q n δ η (min (1-δ) η+ε) (1-δ ≤ η) ∧
        Ceiling q n (d+1) δ η (min (1-δ) η) (2*(d+1:ℝ)+3*n+2) := by
  filter_upwards [least half interval δ η ε dl du hp ep] with d h
  obtain ⟨pr,big,lo,hi,least,z,b⟩ := h
  have e := word_width rfl lo hi.le
  refine ⟨pr,big,lo,hi,least,e,z,b,?_⟩
  simpa only [Nat.cast_add,Nat.cast_one] using
    ordinary_rate δ η (by omega : 2 ≤ 2^d) (by omega) e.symm

/-- No assumption about the existence of a prime at a prescribed distance
to the left of 2n is needed beyond the same left interval theorem. -/
theorem right_rate (half : 1/2 ≤ θ) (less : θ < 1) (interval : LeftInterval θ) (δ η : ℝ) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := lastPrime n
      ∃ _prime : Fact q.Prime, 3 ≤ n ∧ n < q ∧ q < 2*n ∧
        (∀ p : ℕ, p < 2*n → p.Prime → p ≤ q) ∧ Nat.clog 2 q = d+1 ∧
        Ceiling q n (d+1) δ η (min ((1/θ)*(1-δ)) η) (3*(d+1:ℝ)+7*n+2) := by
  filter_upwards [greatest less interval] with d h
  obtain ⟨pr,big,lo,hi,last,near⟩ := h
  let : Fact (lastPrime (2^d)).Prime := ⟨pr⟩
  have e := word_width rfl lo hi.le
  refine ⟨⟨pr⟩,big,lo,hi,last,e,?_⟩
  have g := at_edge half less δ η (by omega : 2 ≤ 2^d) (by omega) e.symm
    (by simpa only [Nat.cast_add,Nat.cast_one] using near)
  simpa only [Nat.cast_add,Nat.cast_one] using g

theorem separate (half : 1/2 ≤ θ) (interval : LeftInterval θ) (δ η : ℝ)
    (dl : θ < δ) (du : δ < 1) (sep : 1-δ < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ d : ℕ in atTop,
      let n := 2^d; let p := first n; let q := lastPrime n
      ∃ (_p : Fact p.Prime) (_q : Fact q.Prime),
        n < p ∧ p < 2*n ∧ n < q ∧ q < 2*n ∧
        Nat.clog 2 p = d+1 ∧ Nat.clog 2 q = d+1 ∧
        BinaryAchieved p n δ η (1-δ+a) True ∧
        Ceiling q n (d+1) δ η (1-δ+2*a) 0 := by
  let γ := min ((1/θ)*(1-δ)) η
  have hp : 0 < θ := by linarith
  have l : 1 < 1/θ := (lt_div_iff₀ hp).mpr (by linarith)
  have gap : 1-δ < γ := lt_min (by simpa using mul_lt_mul_of_pos_right l (sub_pos.mpr du)) sep
  let a := (γ-(1-δ))/3
  have ap : 0 < a := by unfold a; linarith
  refine ⟨a,ap,?_⟩
  filter_upwards [least_pair half interval δ η a dl du (by linarith) ap,
    right_rate half (dl.trans du) interval δ η,eventual_cost (c:=11) ap] with d p q fee
  obtain ⟨pr,big,bot,top,_,pw,z,_,_⟩ := p
  obtain ⟨qr,_,lo,hi,_,qw,h⟩ := q
  refine ⟨pr,qr,bot,top,lo,hi,pw,qw,z,?_⟩
  intro V G T low err
  obtain ⟨pos,up⟩ := h V G T low err
  refine ⟨pos,up.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  let n := 2^d
  have dn : (d:ℝ)+1 ≤ n := by exact_mod_cast (Nat.lt_two_pow_self (n:=d))
  have hn : (3:ℝ) ≤ n := by exact_mod_cast big
  have hfee : 11*n ≤ a*(((n*(d+1):ℕ)):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right fee (show (0:ℝ) ≤ n by linarith),
      mul_nonneg ap.le (Nat.cast_nonneg (α:=ℝ) n)]
  change -γ * (↑(n*(d+1):ℕ) : ℝ) + _ ≤ _
  have eq : 1-δ+2*a = γ-a := by unfold a; ring
  rw [eq]
  linarith


/-- A weaker interval input also follows when the asserted exponent is below 1/2. -/
theorem widen {u : ℝ} (interval : LeftInterval θ) (h : θ ≤ u) : LeftInterval u := by
  filter_upwards [interval,eventually_ge_atTop (1:ℝ)] with x hx one
  obtain ⟨p,pr,lo,hi⟩ := hx
  exact ⟨p,pr,(sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le one h) x).trans lo,hi⟩

/-- The boundary value 0.52 if an improvement by any positive c is supplied. -/
theorem at_boundary {c η : ℝ} (pos : 0 < c) (input : LeftInterval (13/25-c))
    (sep : 1-13/25 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ d : ℕ in atTop,
      let n := 2^d; let p := first n; let q := lastPrime n
      ∃ (_p : Fact p.Prime) (_q : Fact q.Prime),
        n < p ∧ p < 2*n ∧ n < q ∧ q < 2*n ∧
        Nat.clog 2 p = d+1 ∧ Nat.clog 2 q = d+1 ∧
        BinaryAchieved p n (13/25) η (1-(13/25)+a) True ∧
        Ceiling q n (d+1) (13/25) η (1-(13/25)+2*a) 0 := by
  let t := max (1/2:ℝ) (13/25-c)
  have l : t < 13/25 := max_lt (by norm_num) (by linarith)
  exact separate (le_max_left _ _) (widen input (le_max_right _ _)) _ _ l (by norm_num) sep

end Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer
end
