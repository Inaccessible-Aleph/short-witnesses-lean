import ThreePoolMoments

/-!
# A common deadline with an arbitrary error exponent

We use the entropy estimate at a fixed clock time. The argument gives a
finite inequality for an arbitrary graph, then inverts it and counts early
positive inputs for one graph or an entire family.
-/

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns
open scoped Classical
variable {X Q I : Type} [Fintype X] [Fintype I] {G : Graph X Q}
    {A : Finset (Bits X)} {p T t r : ℕ} {w : Fin 3 → I ↪ X}
    {v : Bits X → ℕ → Word X} {target : Bits X → Prop}

/-- Normalize by the whole cube, charging each erroneous input once. -/
theorem signedMean [Nonempty I] (mass : G.signedMass A T p t r v w target) :
    ∃ c : ℕ → Fin 3, A.card / (2:ℝ)^Fintype.card X / 4 *
        ((r:ℝ)/(Fintype.card I:ℝ)^(2*t))^3 -
      (univ.filter (fun x ↦ G.Short T x ∧ ¬ target x)).card / (2:ℝ)^Fintype.card X ≤
      spliceMean A v c p w t (fun x ↦ if target x then 1 else -1) := by
  obtain ⟨c,h⟩ := mass
  refine ⟨c,?_⟩
  have card : Fintype.card (Bits X) = 2^Fintype.card X := by
    simp [Bits]
  unfold spliceMean
  rw [card,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (by positivity))
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  field_simp

/-- Forget the particular encoding of the coloring. -/
theorem Partition.mass {N : ℕ} {s : Finset (Bits (Fin N))} {G : Graph (Fin N) Q}
    (P : Partition G s T p) {target : Bits (Fin N) → Prop} {w : Fin 3 → I ↪ Fin N}
    (ok : P.Splice target w t r) : G.signedMass P.domain T p t r P.word w target := by
  obtain ⟨z,hz⟩ := ok
  refine ⟨shade z,?_⟩
  convert! hz using 1
  congr!
  apply sum_congr _ (fun _ _ ↦ rfl)
  exact congrArg (fun i ↦ @univ _ i) (Subsingleton.elim _ _)

end Branching.Program.Witness.Graph

namespace Branching.ThreeReturns
open Real
variable {s t : ℕ} {u y n a b c z : ℝ}

/-- Upper bound from the eighth moment after rescaling by y. -/
theorem moment_small (ht : 0 < t) (hu : exp 352 ≤ u) (big : 16 ≤ u)
    (gap : 16 * (t:ℝ) * u^100 ≤ s) :
    3 * momentBound s t < (1/(u^t)^20)^8 := by
  have up : 0 < u := by linarith
  have sp : 0 < (s:ℝ) := lt_of_lt_of_le (by positivity) gap
  have one : 1 ≤ u := by linarith
  have yp : 16 ≤ u^t := big.trans (le_self_pow₀ one ht.ne')
  have h : exp (352*t) ≤ u^t := by
    rw [mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hu _
  have m : 16 * s * (t:ℝ) / (s:ℝ)^2 ≤ 1/u^100 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert (mul_le_mul_of_nonneg_left gap sp.le) using 1 <;> ring
  have b := pow_le_pow_left₀ (by positivity) m (2*t)
  rw [div_pow,div_pow,one_pow,← pow_mul,show 2*(2*t) = 4*t by omega,
    ← pow_mul,show 100*(2*t) = t*200 by omega,pow_mul u] at b
  rw [momentBound,show 2 * exp (352*t:ℝ) * _ / (s:ℝ)^(4*t) =
      2 * exp (352*t:ℝ) * ((16*(s:ℝ)*t)^(2*t)/(s:ℝ)^(4*t)) by rw [mul_div_assoc]]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) b (by positivity)
      (by positivity)) (by norm_num : (0:ℝ) ≤ 3)) ?_
  have z : 6 < (u^t)^39 := lt_of_lt_of_le (by linarith : 6 < u^t)
    (le_self_pow₀ (by linarith) (by decide))
  rw [div_pow,one_pow,← pow_mul]
  have pos : 0 < u^t := by positivity
  field_simp
  rw [pow_mul u t 200,show 200 = 39 + 161 by rfl,pow_add]
  exact mul_lt_mul_of_pos_right (by norm_num; exact z) (by positivity)

/-- The three positive returns dominate errors at the same cutoff. -/
theorem signed_large (big : 16 ≤ y) (volume : 1/y ≤ a) (paths : 1/y^6 ≤ b)
    (bad : c ≤ 1/y^20) :
    1/y^20 ≤ a/4*b^3-c := by
  have yp : 0 < y := by linarith
  have low : 2/y^20 ≤ 1/y/4*(1/y^6)^3 := by
    field_simp
    nlinarith
  have h := mul_le_mul (div_le_div_of_nonneg_right volume (by norm_num : (0:ℝ) ≤ 4))
    (pow_le_pow_left₀ (by positivity) paths 3) (by positivity) (by
      have := (show 0 < 1/y by positivity).trans_le volume
      positivity)
  rw [show (2:ℝ) = 1+1 by norm_num,add_div] at low
  linarith

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns Family.Canonical Witness Witness.Graph
open scoped Classical
variable {N p t r B T : ℕ} {Q : Type} {u : ℝ}

/-- A large set of centers has appreciable probability in the entire cube. -/
theorem center_volume (A : Finset (Bits (Fin N))) (ne : A.Nonempty)
    (cap : deficit N A.card ≤ t) (big : 2 ≤ u) :
    1/u^t ≤ A.card / (2:ℝ)^N := by
  have v : 0 < (A.card:ℝ) := by exact_mod_cast ne.card_pos
  have h : (N:ℝ) - t ≤ logb 2 A.card := by unfold deficit at cap; linarith
  have x := (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) v).mp h
  rw [rpow_sub (by norm_num : (0:ℝ)<2),rpow_natCast,rpow_natCast] at x
  exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) big t)).trans
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      rw [one_mul];exact (div_le_iff₀ (by positivity)).mp x))

/-- Convert an absolute error exponent into a bound on the normalized event. -/
theorem error_volume (P : Bits (Fin N) → Prop) (up : 0 < u)
    (err : ((events P).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-B))
    (far : (u^t)^20 ≤ (2:ℝ)^B) :
    (univ.filter P).card / (2:ℝ)^N ≤ 1/(u^t)^20 := by
  rw [rpow_sub (by norm_num : (0:ℝ)<2),rpow_natCast,rpow_natCast] at err
  have eq : univ.filter P = events P := by ext x; simp [events]
  rw [eq]
  refine (div_le_div_of_nonneg_right err (by positivity)).trans ?_
  rw [div_right_comm,div_self (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) far

/-- A common splice with this many returns would contradict the eighth moment.
The bound is uniform over labels, not only the labels used in the entropy proof. -/
theorem signed_obstruction (G : Graph (Fin N) Q) (b : Bool)
    (A : Finset (Bits (Fin N))) (ne : A.Nonempty) (v : Bits (Fin N) → ℕ → Word (Fin N))
    (hn : 5 ≤ N) (ht : 0 < t) (tn : t ≤ N/5) (ub : exp 352 ≤ u) (big : 16 ≤ u)
    (gap : 16 * (t:ℝ) * u^100 ≤ ((N/5:ℕ):ℝ))
    (cap : deficit N A.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-B))
    (far : (u^t)^20 ≤ (2:ℝ)^B)
    (paths : (((N/5:ℕ):ℝ)/u^3)^(2*t) ≤ r) :
    ¬ G.signedMass A T p t r v (threePools N) (fun x ↦ quartic N x = b) := by
  intro ok
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  have np : (0:ℝ) < ((N/5:ℕ):ℝ) := by exact_mod_cast (ht.trans_le tn)
  have up : 0 < u := by linarith
  have h : 1/(u^t)^6 ≤ (r:ℝ)/((N/5:ℕ):ℝ)^(2*t) := by
    rw [div_pow,← pow_mul,show 3*(2*t) = t*6 by omega,pow_mul u] at paths
    rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,one_mul]
    exact paths
  have mass := center_volume A ne cap (show 2 ≤ u by linarith)
  have low := signed_large (big.trans (le_self_pow₀ (by linarith) ht.ne')) mass h
    (error_volume _ up err far)
  obtain ⟨c,hc⟩ := signedMean ok
  have high := splice_bound hn ht tn b A v c p
  simp only [Fintype.card_fin] at hc
  have l : 1/(u^t)^20 ≤ spliceMean A v c p (threePools N) t
      (fun x ↦ if quartic N x = b then 1 else -1) := by
    refine low.trans ?_
    convert! hc using 1 <;> congr!
  exact (moment_small ht ub big gap).not_ge
    ((pow_le_pow_left₀ (by positivity) l 8).trans high)

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Real Finset Witness.Graph.Partition
open scoped Classical
set_option exponentiation.threshold 400
variable {N B n p t T : ℕ} {u H x : ℝ}

/-- One half is a lower bound for the natural logarithm of two. -/
theorem half_log_two : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

/-- Parameters at the finite comparison scale. -/
structure ReturnScale (n p t T : ℕ) (H u : ℝ) : Prop where
  height : 1 ≤ H
  low : H ≤ u
  large : exp 352 ≤ u
  clock : exp (2^274 * (H * log 3)^2) ≤ u
  slots : u^16 ≤ p
  slots' : (p:ℝ) ≤ 2*u^16
  word : 0 < t
  room : 16 * (t:ℝ) * u^100 ≤ n
  time : (T:ℝ) ≤ H * n

namespace ReturnScale
variable (z : ReturnScale n p t T H u)
include z

/-- The auxiliary scale exceeds the numerical threshold for the moment bound. -/
theorem wide : 352 ≤ u := by linarith [z.large,add_one_le_exp 352]

/-- The sample size leaves a power of the auxiliary scale in reserve. -/
theorem steps : (t:ℝ)*u^100 ≤ n := by
  have : 0 < u := by linarith [z.wide]
  linarith only [z.room,show 0 ≤ (t:ℝ)*u^100 by positivity]

/-- The half-length fits inside one coordinate pool. -/
theorem fit : t ≤ n := by
  have h : (t:ℝ) ≤ n :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [z.wide] : 1 ≤ u))).trans
      z.steps
  exact_mod_cast h

/-- There are at most as many slots as pool coordinates. -/
theorem length_bound : (p:ℝ) ≤ n := by
  have a : 1 ≤ (t:ℝ) := by exact_mod_cast z.word
  have high := pow_le_pow_right₀ (by linarith [z.wide] : 1 ≤ u) (by decide : 16 ≤ 100)
  have pos : 0 < u := by linarith [z.wide]
  exact z.slots'.trans ((mul_le_mul (by linarith : 2 ≤ 16*(t:ℝ)) high
    (by positivity) (by positivity)).trans (by rw [mul_assoc]; linarith [z.room]))

/-- The normalized slot capacity is small compared with the scale per slot. -/
theorem slot_cost : 3 * (((T+p-1)/p:ℕ):ℝ) / n ≤ 6*u/p := by
  have up : 0 < u := by linarith [z.wide]
  have pp : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) z.slots
  have np : 0 < (n:ℝ) := pp.trans_le z.length_bound
  have div : (((T+p-1)/p:ℕ):ℝ)*p ≤ T+p := by
    exact_mod_cast (Nat.div_mul_le_self (T+p-1) p).trans (Nat.sub_le _ _)
  rw [div_le_div_iff₀ np pp]
  have lim := z.time.trans (mul_le_mul_of_nonneg_right z.low (Nat.cast_nonneg _))
  linarith only [z.length_bound,lim,div,le_mul_of_one_le_left np.le
      (show 1 ≤ u by linarith [z.wide])]

/-- Averaging after repair costs at most t/u² bits. -/
theorem cheap : repairBill n T p t ≤ (t:ℝ)/u^2 := by
  have up : 0 < u := by linarith [z.wide]
  have pp : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) z.slots
  have b : sqrt (8*(p:ℝ)) ≤ 4*u^8 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith only [z.slots']
  unfold repairBill
  refine (mul_le_mul (mul_le_mul_of_nonneg_left z.slot_cost (by positivity : 0 ≤ (t:ℝ))) b
    (by positivity) (by positivity)).trans ?_
  have e : 24 ≤ u^5 := by
    have l := le_self_pow₀ (by linarith [z.wide] : 1 ≤ u) (by decide : 5 ≠ (0:ℕ))
    linarith [z.wide]
  have h : 24*u^11 ≤ p := by
    refine le_trans (mul_le_mul_of_nonneg_right e (by positivity)) ?_
    rw [← pow_add]
    exact z.slots
  rw [mul_assoc,div_eq_mul_one_div (t:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  field_simp
  linarith

end ReturnScale
end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime.ReturnScale
open Real Finset ClockEntropy Witness Witness.Graph Witness.Graph.Partition
open scoped Classical
set_option exponentiation.threshold 400
variable {N n p t T : ℕ} {u H : ℝ} (z : ReturnScale n p t T H u)
include z

/-- The auxiliary scale absorbs the exponential loss in the entropy estimate. -/
theorem exponent (k : ℕ) (hk : k ≤ 274) :
    (t:ℝ)/(2*u) ≤ (t:ℝ)/2 * exp (-(2^k * (H*log 3)^2)) := by
  have up : 0 < u := by linarith [z.wide]
  rw [exp_neg,div_mul_eq_div_div,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  refine (exp_le_exp.mpr ?_).trans z.clock
  gcongr
  norm_num

/-- The endpoint deficit fits within the initial entropy allowance. -/
theorem initial_gap {d : ℝ} (loss : d + 2*p + 6 ≤ (t:ℝ)/u^2) :
    8 * (d + 3) ≤ (t:ℝ)/2 * exp (-(2^274*(H*log 3)^2)) := by
  have up : 0 < u := by linarith [z.wide]
  refine le_trans ?_ (z.exponent 274 le_rfl)
  have e : 8 * ((t:ℝ)/u^2) ≤ (t:ℝ)/(2*u) := by
    field_simp
    nlinarith only [z.wide,Nat.cast_nonneg (α:=ℝ) t]
  linarith only [e,loss,Nat.cast_nonneg (α:=ℝ) p]

/-- The entropy remaining after disclosure pays the deficit and the repair cost. -/
theorem disclosure_gap {d : ℝ} (loss : d + 2*p + 6 ≤ (t:ℝ)/u^2) :
    d + 3 + 2*p + 1/u^2*t/log 2 + repairBill n T p t + 2 <
      (t:ℝ)/2 * exp (-(2^155*(H*log 3)^2)) := by
  have up : 0 < u := by linarith [z.wide]
  refine lt_of_lt_of_le ?_ (z.exponent 155 (by decide))
  have e : 4 * ((t:ℝ)/u^2) ≤ (t:ℝ)/(2*u) := by
    field_simp
    nlinarith only [z.wide,Nat.cast_nonneg (α:=ℝ) t]
  have h : 1/u^2*t/log 2 ≤ 2*((t:ℝ)/u^2) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) half_log_two).trans_eq ?_
    ring
  linarith only [loss,e,h,z.cheap]

/-- The rounded return threshold and the sample size satisfy the walk inequalities. -/
theorem threshold :
    4*(t:ℝ) ≤ (n:ℝ)*(1/u^2) ∧
    ((⌈(n:ℝ)/u^3⌉₊:ℝ))^(2*t) ≤ ((n:ℝ)*(1/u^2)/4)^(2*t) := by
  have up : 1 ≤ u := by linarith [z.wide]
  have ph : 0 < u := by linarith
  have high := pow_le_pow_right₀ up (by decide : 3 ≤ 100)
  have small : (t:ℝ)*u^3 ≤ n := (mul_le_mul_of_nonneg_left high (by positivity)).trans z.steps
  have high' := z.room
  have cap : 4 * (t:ℝ)*u^2 ≤ n := le_trans
    (mul_le_mul (by linarith : 4 * (t:ℝ) ≤ 16*t)
      (pow_le_pow_right₀ up (by decide : 2 ≤ 100)) (by positivity) (by positivity)) high'
  refine ⟨by rw [← div_eq_mul_one_div];exact (le_div_iff₀ (by positivity)).mpr cap,?_⟩
  have lb : 1 ≤ (n:ℝ)/u^3 := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ t by exact_mod_cast z.word) (by positivity)) small
  apply pow_le_pow_left₀ (by positivity)
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  refine le_trans (show (n:ℝ)/u^3+1 ≤ 2*((n:ℝ)/u^3) by linarith) ?_
  field_simp
  nlinarith only [z.wide,Nat.cast_nonneg (α:=ℝ) n]

/-- Finite splice from the original class, including both integer roundings. -/
theorem splicing {Q : Type} {G : Graph (Fin N) Q} {s : Finset (W N)}
    (P : Partition G s T p) (target : W N → Prop)
    (pos : ∀ y ∈ P.domain, target y) (w : Fin 3 → Fin n ↪ Fin N)
    (sep : ∀ i j, i ≠ j → ∀ a b, w i a ≠ w j b)
    (loss : deficit N P.domain.card + 2*p + 6 ≤ (t:ℝ)/u^2) :
    G.signedMass P.domain T p t (⌈(n:ℝ)/u^3⌉₊^(2*t)) P.word w target := by
  have ht := z.word
  have nt := z.fit
  have np := ht.trans_le nt
  have up : 1 ≤ u := by linarith [z.wide]
  have up' : 0 < u := by linarith
  have h : (0:ℝ) < H := by linarith [z.height]
  have le : (t:ℝ)/2/n ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show (t:ℝ) ≤ n by exact_mod_cast nt]
  have scale : 1 ≤ 16 * H * log 3 := by
    have e := half_log_two.trans (log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 3))
    nlinarith only [e,z.height]
  apply Partition.mass P
  apply P.square_return target pos w sep (a:=1/u^2) (by positivity)
    ((div_le_one (by positivity)).mpr (one_le_pow₀ up)) ht
    (by simpa using nt) (by positivity) le _ _ _ h _
    scale (z.initial_gap loss) _
  · rw [Fintype.card_fin,mul_div_cancel₀ _ (by positivity)]
  · rw [Fintype.card_fin]
    exact z.threshold.1
  · rw [Fintype.card_fin,Nat.cast_pow]
    exact z.threshold.2
  · rw [Fintype.card_fin]
    exact z.time
  rw [Fintype.card_fin]
  exact z.disclosure_gap loss

end Branching.Program.SuperlinearTime.ReturnScale
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Real Finset TraceBias ThreeReturns Witness Witness.Graph ClockEntropy Family.Canonical
open scoped Classical
set_option exponentiation.threshold 400
variable {N n B T t p : ℕ} {S H u R : ℝ} {Q : Type}

/-- The lower and upper rounding errors fit in the same choice of word length. -/
theorem sample_size (base : 352 ≤ u) (pos : 1 ≤ R) (budget : u^256 * R ≤ B) :
    let t := ⌈(B:ℝ)/u^128⌉₊
    0 < t ∧ u^128 * R ≤ t ∧ (t:ℝ)*u^128 ≤ 2*B := by
  intro k
  have up : 1 ≤ u := by linarith
  have u₀ : 0 < u := by linarith
  have b : u^128 * R ≤ (B:ℝ)/u^128 := by
    rw [le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
    exact budget
  have a : 1 ≤ (B:ℝ)/u^128 := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ up) pos).trans b
  have high : (k:ℝ) ≤ 2*((B:ℝ)/u^128) := by
    have e : (k:ℝ) < (B:ℝ)/u^128 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have low : (B:ℝ)/u^128 ≤ k := Nat.le_ceil _
  have h : 1 ≤ (k:ℝ) := a.trans low
  refine ⟨by exact_mod_cast h,b.trans low,(le_div_iff₀ (by positivity)).mp ?_⟩
  rw [mul_div_assoc]
  exact high

/-- The word length is small for the entire range B ≤ N, including B much
smaller than N. The concentration tail is paid by B itself. -/
theorem sample_space (base : 352 ≤ u) (small : B ≤ N) (hn : 5 ≤ N)
    (upper : (t:ℝ)*u^128 ≤ 2*B) :
    16 * (t:ℝ) * u^100 ≤ ((N/5:ℕ):ℝ) ∧ (u^t)^20 ≤ (2:ℝ)^B := by
  have up : 1 ≤ u := by linarith
  have u₀ : 0 < u := by linarith
  have h : (B:ℝ) ≤ 9*((N/5:ℕ):ℝ) := by exact_mod_cast (show B ≤ 9*(N/5) by omega)
  have hi (i : ℕ) (e : i ≤ 127) : 288 * (t:ℝ)*u^i ≤ 2*B := by
    calc
      _ = t * (288*u^i) := by ring
      _ ≤ t * (u*u^i) := by gcongr; linarith
      _ ≤ (t:ℝ)*u^128 := by rw [← pow_succ']; gcongr; omega
      _ ≤ _ := upper
  refine ⟨by linarith only [hi 100 (by decide),h],?_⟩
  have cost : 20 * (t:ℝ) * log u ≤ (B:ℝ) * log 2 := by
    have e := hi 1 (by decide)
    rw [pow_one] at e
    have p := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos u₀) (Nat.cast_nonneg (α:=ℝ) t)
    have q := mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (α:=ℝ) B)
    linarith only [e,p,q,Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) B]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  linarith

/-- Endpoint subdivision, in bits, without rounding the space bound. -/
theorem endpoint_loss [Fintype Q] {G : Graph (Fin N) Q}
    {s : Finset (W N)} (ne : s.Nonempty) (P : Partition G s T p)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (many : s.card ≤ Fintype.card Q ^ p * P.domain.card) :
    deficit N P.domain.card ≤ deficit N s.card + p*S := by
  have size : (s.card:ℝ) ≤ ((2:ℝ)^S)^p * (P.domain.card:ℝ) := by
    refine (show (s.card:ℝ) ≤ (Fintype.card Q:ℝ)^p * P.domain.card by exact_mod_cast many).trans ?_
    gcongr
  have a := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast ne.card_pos) size
  rw [logb_mul (by positivity) (by exact_mod_cast P.nonempty.card_pos.ne'),
    logb_pow,logb_rpow (by norm_num) (by norm_num)] at a
  unfold deficit
  linarith

/-- Reserve enough space for all repair flags and for the prescribed-size conversion. -/
theorem class_cost {d d' : ℝ} (hs : 0 ≤ S) (hd : 0 ≤ d) (base : 352 ≤ u)
    (pp : (p:ℝ) ≤ 2*u^16) (loss : d' ≤ d+p*S)
    (reserve : u^128 * (S+d+2) ≤ t) : d' + 2*p + 6 ≤ (t:ℝ)/u^2 := by
  have up : 1 ≤ u := by linarith
  have u₀ : 0 < u := by linarith
  have high : 1 ≤ u^16 := one_le_pow₀ up
  have c : d'+2*p + 6 ≤ 8*u^16*(S+d+2) := by
    nlinarith only [pp,loss,hs,hd,high,mul_le_mul_of_nonneg_right pp hs,
      le_mul_of_one_le_left hs high,le_mul_of_one_le_left hd high]
  have b : 8*u^16*u^2 ≤ u^128 := by
    calc
      _ = 8*u^18 := by ring
      _ ≤ u*u^18 := by gcongr; linarith
      _ ≤ u^128 := by rw [← pow_succ']; gcongr; norm_num
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans reserve

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Real Finset TraceBias ThreeReturns Witness Witness.Graph ClockEntropy Family.Canonical
open scoped Classical
set_option exponentiation.threshold 400
variable {N B T : ℕ} {H S : ℝ} {Q : Type} [Fintype Q]

/-- The exponential scale dominates the load and the two entropy thresholds. -/
theorem scale_height (hi : 1 ≤ H) :
    let u := exp (2^280*H^2)
    352 ≤ u ∧ H ≤ u ∧ exp 352 ≤ u ∧ exp (2^274*(H*log 3)^2) ≤ u := by
  intro u
  have h : H ≤ H^2 := le_self_pow₀ hi (by decide)
  have cost : 352 ≤ 2^280*H^2 := by linarith
  have above : 2^280*H^2 + 1 ≤ u := add_one_le_exp _
  refine ⟨by linarith,by linarith,exp_le_exp.mpr cost,exp_le_exp.mpr ?_⟩
  rw [mul_pow,← mul_assoc,mul_right_comm]
  have l := log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)
  have a : (log 3)^2 ≤ 4 := by nlinarith [log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The finite logarithmic budget cannot exceed a constant times the square
of the average number of visits per pool site. Both tests use the same T. -/
theorem three_return_budget (G : Graph (Fin N) Q) (b : Bool)
    (hn : 5 ≤ N) (cap : B ≤ N) (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-B))
    (L : Finset (Bits (Fin N))) (ne : L.Nonempty)
    (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (hi : 1 ≤ H) (time : (T:ℝ) ≤ H*((N/5:ℕ):ℝ)) :
    budgetRatio N B S L.card < exp (2^288*H^2) := by
  by_contra! large
  let u := exp (2^280*H^2)
  obtain ⟨base,low,e,clock⟩ := scale_height hi
  have up : 1 ≤ u := by unfold u; linarith
  have u₀ : 0 < u := by positivity
  have hs := nonnegativeSpace G space
  have hd := deficit_nonneg L ne
  have budget : u^256 * (S+deficit N L.card+2) ≤ B := by
    apply (le_div_iff₀ (by linarith : 0 < S+deficit N L.card+2)).mp
    unfold u
    rw [← exp_nat_mul,show (↑(256:ℕ):ℝ)*(2^280*H^2) = 2^288*H^2 by push_cast; ring]
    exact large
  let t := ⌈(B:ℝ)/u^128⌉₊
  let p := ⌈u^16⌉₊
  have pp : (p:ℝ) ≤ 2*u^16 := by
    have v : (p:ℝ) < u^16+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_pow₀ up (n:=16)]
  obtain ⟨ht,reserve,upper⟩ := sample_size base (by linarith) budget
  obtain ⟨room,far⟩ := sample_space base cap hn upper
  have z : ReturnScale (N/5) p t T H u :=
    ⟨hi,low,e,clock,Nat.le_ceil _,pp,ht,room,time⟩
  have pn : 0 < p := by unfold p; positivity
  obtain ⟨P,size⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) pn
  have loss : deficit N P.domain.card + 2*p + 6 ≤ (t:ℝ)/u^2 :=
    class_cost hs hd base pp (endpoint_loss ne P space size) reserve
  have signed := z.splicing P (fun x ↦ quartic N x = b) (fun x hx ↦ (ok x (P.sub hx)).1)
    (threePools N) (table N).pools.apart loss
  have small : deficit N P.domain.card ≤ t := by
    have h := div_le_self (Nat.cast_nonneg (α:=ℝ) t) (one_le_pow₀ up (n:=2))
    linarith
  refine signed_obstruction G b _ P.nonempty P.word hn z.word z.fit e
    (by linarith) room small err far ?_ signed
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Real Finset TraceBias ThreeReturns Witness Witness.Graph Family.Canonical
open scoped Classical
set_option exponentiation.threshold 400

/-- Three-return time lower bound. The uniform threshold does not depend on
the real space parameter, the error exponent, or the covered positives. -/
theorem three_return_bound :
    ∃ R₀ : ℝ, ∀ {N B T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), B ≤ N → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-B) →
      ∀ L : Finset (Fin N → Bool), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R₀ ≤ budgetRatio N B S L.card →
      (N:ℝ) * √(log (budgetRatio N B S L.card)) / 2^149 ≤ T := by
  refine ⟨max 5 (exp (2^298)),?_⟩
  intro N B T Q fq G b S cap space err L ne ok large
  obtain ⟨lo,hi⟩ := max_le_iff.mp large
  let R := budgetRatio N B S L.card
  have rp : 0 < R := lt_of_lt_of_le (by norm_num : (0:ℝ)<5) lo
  have hs := nonnegativeSpace G space
  have d := deficit_nonneg L ne
  have z := (le_div_iff₀ (by linarith : 0 < S + deficit N L.card + 2)).mp lo
  have hn : 5 ≤ N := by
    have : (5:ℝ) ≤ N := by linarith [(Nat.cast_le.mpr cap : (B:ℝ) ≤ N)]
    exact_mod_cast this
  have np : 0 < N := by omega
  let x := (T:ℝ)/N+1
  have xp : 1 ≤ x := le_add_of_nonneg_left (by positivity)
  have h : (T:ℝ) ≤ 9*x*((N/5:ℕ):ℝ) := by
    have e : x*N = T+N := by unfold x; field_simp
    have s : (N:ℝ) ≤ 9*((N/5:ℕ):ℝ) := by exact_mod_cast (show N ≤ 9*(N/5) by omega)
    linarith only [mul_le_mul_of_nonneg_left s (show 0 ≤ x by linarith),e,Nat.cast_nonneg (α:=ℝ) N]
  have budget := three_return_budget G b hn cap space err L ne ok (by linarith : 1 ≤ 9*x) h
  have upper : log R < 2^288*(9*x)^2 := (log_lt_iff_lt_exp rp).mpr budget
  have lower : 2^298 ≤ log R := (le_log_iff_exp_le rp).mpr hi
  rw [show (2:ℝ)^149 = 2*(2^148) by norm_num]
  apply square_root_rate (t:=1) np (by positivity) (by linarith only [lower]) (by norm_num)
  apply exp_le_exp.mpr
  change -(((2:ℝ)^148)^2 * x^2 * 1) ≤ -(log R*1)
  nlinarith only [upper,_root_.sq_nonneg x]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Real Finset TraceBias ThreeReturns Witness Witness.Graph Family.Canonical
open scoped Classical
set_option exponentiation.threshold 400

/-- Loss of one unit in the error exponent. Only the size threshold changes. -/
theorem rounded_exponent {x W a : ℝ} (wp : 1 ≤ W) (ap : 0 < a)
    (large : max 1 (2/a) ≤ √(x/W)) :
    √(x/W) ≤ (⌊a*x⌋₊:ℝ)/W := by
  obtain ⟨one,two⟩ := max_le_iff.mp large
  have pos : 0 < W := by linarith
  have nn : 0 ≤ x/W := by
    by_contra! h
    rw [sqrt_eq_zero_of_nonpos h.le] at one
    norm_num at one
  have b : 2 ≤ √(x/W)*a := (div_le_iff₀ ap).mp two
  have e : √(x/W)^2 * W = x := by rw [sq_sqrt nn,div_mul_cancel₀ _ pos.ne']
  have cap : 2*(√(x/W)*W) ≤ a*x := by
    conv_rhs => rw [← e]
    have h := mul_le_mul_of_nonneg_right b (show 0 ≤ √(x/W) * W by positivity)
    linarith
  rw [le_div_iff₀ pos]
  linarith [Nat.lt_floor_add_one (a*x),one_le_mul_of_one_le_of_one_le one wp]

/-- A fixed positive linear error exponent allows the ratio with numerator N,
including the boundary η = 1 and the zero-error regime η > 1. -/
theorem three_return_linear (η : ℝ) (pos : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Fin N → Bool), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R₀ ≤ budgetRatio N N S L.card →
      (N:ℝ) * √(log (budgetRatio N N S L.card)) / 2^150 ≤ T := by
  obtain ⟨r,hr⟩ := three_return_bound
  let a := min 1 η
  have ap : 0 < a := lt_min zero_lt_one pos
  let m := max 1 (2/a)
  have mp : 1 ≤ m := le_max_left _ _
  refine ⟨(max m r)^2,?_⟩
  intro N T Q fq G b S space err L ne ok high
  have hs := nonnegativeSpace G space
  have hd := deficit_nonneg L ne
  let R := budgetRatio N N S L.card
  have rp : 0 ≤ R := by unfold R budgetRatio; positivity
  have wide := (le_sqrt (show 0 ≤ max m r by exact le_trans (by linarith) (le_max_left _ _))
    rp).mpr high
  obtain ⟨root,threshold⟩ := max_le_iff.mp wide
  let B := ⌊a*N⌋₊
  have low : √R ≤ budgetRatio N B S L.card :=
    rounded_exponent (by linarith) ap root
  have e : (B:ℝ) ≤ a*N := Nat.floor_le (by positivity)
  have h : B ≤ N := by
    have q : (B:ℝ) ≤ N := e.trans (mul_le_of_le_one_left (by positivity) (min_le_left _ _))
    exact_mod_cast q
  have er := err.trans (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show (1-η)*N ≤ (N:ℝ)-B by
      linarith [mul_le_mul_of_nonneg_right (show a ≤ η from min_le_right _ _)
        (Nat.cast_nonneg (α:=ℝ) N)]))
  have bound := hr G b S h space er L ne ok (threshold.trans low)
  have cmp := log_le_log (show 0 < √R by linarith) low
  rw [log_sqrt rp] at cmp
  have ls : √(log R) ≤ 2*√(log (budgetRatio N B S L.card)) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have nn := log_nonneg ((mp.trans root).trans low)
    rw [mul_pow,sq_sqrt nn]
    linarith
  linarith only [bound,mul_le_mul_of_nonneg_left ls (Nat.cast_nonneg (α:=ℝ) N)]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Real Finset TraceBias Witness Witness.Graph Family.Canonical Time Filter CutoffEstimates
open scoped Classical
set_option exponentiation.threshold 400
variable {N T : ℕ} {Q : Type} [Fintype Q]

/-- Test cutoff used for the early positive set. -/
def squareCutoff (a : ℝ → ℝ) (n : ℕ) := (n:ℝ)*√(a n)/2^150

/-- Taking the early set itself as the covered set gives both normalizations. -/
theorem early_fractions {B : ℕ} (G : Graph (Fin N) Q) (b : Bool) (S x : ℝ)
    (ne : (fiber N b).Nonempty) (den : (2:ℝ)^N/16 ≤ (fiber N b).card)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (barrier : (quick G b T).Nonempty → exp x ≤ budgetRatio N B S (quick G b T).card → False) :
    ((quick G b T).card:ℝ) / (2:ℝ)^N < (2:ℝ)^(S+2-(B:ℝ)/exp x) ∧
    ((quick G b T).card:ℝ) / (fiber N b).card < (2:ℝ)^(S+6-(B:ℝ)/exp x) := by
  have v : ((quick G b T).card:ℝ) < (2:ℝ)^((N:ℝ) - (B:ℝ)/exp x + S + 2) := by
    rcases (quick G b T).eq_empty_or_nonempty with h|np
    · rw [h,card_empty,Nat.cast_zero]
      positivity
    rw [← logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by exact_mod_cast np.card_pos)]
    by_contra! bad
    apply barrier np
    have hs := nonnegativeSpace G space
    have d := deficit_nonneg _ np
    have h : S + deficit N (quick G b T).card + 2 ≤ (B:ℝ)/exp x := by unfold deficit; linarith
    rw [budgetRatio,le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ (exp_pos _)).mp h
  constructor
  · rw [div_lt_iff₀ (by positivity),← rpow_natCast,← rpow_add (by norm_num : (0:ℝ)<2)]
    exact v.trans_eq (by congr 1; ring)
  rw [div_lt_iff₀ (by exact_mod_cast ne.card_pos)]
  apply v.trans_le
  rw [show (N:ℝ)-(B:ℝ)/exp x+S+2 = (S+6-(B:ℝ)/exp x)+((N:ℝ)-4) by ring,
    rpow_add (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [rpow_sub (by norm_num : (0:ℝ)<2),rpow_natCast]
  norm_num
  exact den

/-- A time below the square-root cutoff violates the claimed lower estimate. -/
theorem below_square (a : ℝ → ℝ) {R : ℝ} (low : (T:ℝ) < squareCutoff a N)
    (big : exp (a N) ≤ R) : ¬(N:ℝ)*√(log R)/2^150 ≤ T := by
  have test := (le_log_iff_exp_le ((exp_pos _).trans_le big)).mpr big
  exact not_le.mpr (low.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt test) (by positivity)) (by positivity)))

/-- The joint and conditional early-positive bounds, including arbitrary
late errors, at every divergent real scale. -/
theorem square_fractions {a : ℝ → ℝ} (grow : Tendsto a atTop atTop) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < squareCutoff a n → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (2:ℝ)^n < (2:ℝ)^(S+2-(n:ℝ)/exp (a n)) ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(S+6-(n:ℝ)/exp (a n)) := by
  obtain ⟨r,bound⟩ := three_return_linear η hη
  filter_upwards [dense_fibers,
    (tendsto_exp_atTop.comp (grow.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop r)] with n den big
  intro T Q fq G b S low sz err
  obtain ⟨ne,_,d⟩ := den b
  refine ⟨ne,early_fractions G b S _ ne d sz (fun pos high ↦ below_square a low high ?_)⟩
  exact bound G b S sz err _ pos (fun x hx ↦ by
    simpa only [quick,events,mem_filter,mem_univ,true_and] using hx) (le_trans big high)

/-- Uniformity in the full cutoff error exponent. -/
theorem square_fraction_budget {a : ℝ → ℝ} (grow : Tendsto a atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ {B T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < squareCutoff a n → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((n:ℝ)-B) →
      B ≤ n → (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(S+6-(B:ℝ)/exp (a n)) := by
  obtain ⟨r,bound⟩ := three_return_bound
  filter_upwards [dense_fibers,
    (tendsto_exp_atTop.comp (grow.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop r)] with n den big
  intro B T Q fq G b S low sz err fit
  obtain ⟨ne,_,d⟩ := den b
  refine ⟨ne,(early_fractions (B:=B) G b S _ ne d sz (fun pos high ↦ below_square a low high ?_)).2⟩
  have h := bound G b S fit sz err _ pos (fun x hx ↦ by
    simpa only [quick,events,mem_filter,mem_univ,true_and] using hx) (le_trans big high)
  exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by norm_num : (2:ℝ)^149 ≤ 2^150)) h

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Real Finset TraceBias Witness Witness.Graph Family.Canonical Time Filter CutoffEstimates
open scoped Classical
set_option exponentiation.threshold 400

/-- Union bound on a target fiber for graphs with different state types and cutoffs. -/
theorem square_family {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : ℕ} {I : Type} [Fintype I] [Nonempty I]
      {V : I → Type} [∀ i, Fintype (V i)] (G : ∀ i, Graph (Fin n) (V i))
      (b : Bool) (S : ℝ) (T : I → ℕ),
      (∀ i, (T i:ℝ) < squareCutoff rateFn n) → (∀ i, (Fintype.card (V i) : ℝ) ≤ (2:ℝ)^S) →
      (∀ i, ((events (fun x ↦ (G i).Short (T i) x ∧ quartic n x ≠ b)).card : ℝ) ≤
        (2:ℝ)^((n:ℝ)-B)) →
      B ≤ n →
      (fiber n b).Nonempty ∧
      ((Finset.univ.biUnion (fun i ↦ quick (G i) b (T i))).card:ℝ) / (fiber n b).card <
        Fintype.card I * (2:ℝ)^(S + 6 - (B:ℝ)/exp (rateFn n)) := by
  filter_upwards [square_fraction_budget grow] with n est
  intro B I fi ni V fv G b S T low sz err fit
  have t i := est (G i) b S (low i) (sz i) (err i) fit
  let i : I := Classical.choice ni
  have ne := (t i).1
  have p : (0:ℝ) < (fiber n b).card := by exact_mod_cast Finset.card_pos.mpr ne
  refine ⟨ne,(div_lt_iff₀ p).mpr ?_⟩
  have u := @Finset.card_biUnion_le _ _ _ Finset.univ (fun i ↦ quick (G i) b (T i))
  refine lt_of_le_of_lt (Nat.cast_le.mpr u) ?_
  rw [Nat.cast_sum, mul_assoc]
  let v := (2:ℝ)^(S + 6 - (B:ℝ)/exp (rateFn n)) * (fiber n b).card
  have h : (∑ i : I, ((quick (G i) b (T i)).card:ℝ)) < ∑ _i : I, v :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ ↦ (div_lt_iff₀ p).mp (t j).2)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,v] using h

/-- If the family bound is at most one, a positive input misses every deadline. -/
theorem square_common {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : ℕ} {I : Type} [Fintype I] [Nonempty I]
      {V : I → Type} [∀ i, Fintype (V i)] (G : ∀ i, Graph (Fin n) (V i))
      (b : Bool) (S : ℝ) (T : I → ℕ),
      (∀ i, (T i:ℝ) < squareCutoff rateFn n) → (∀ i, (Fintype.card (V i) : ℝ) ≤ (2:ℝ)^S) →
      (∀ i, ((events (fun x ↦ (G i).Short (T i) x ∧ quartic n x ≠ b)).card : ℝ) ≤
        (2:ℝ)^((n:ℝ)-B)) →
      B ≤ n →
      logb 2 (Fintype.card I) + S + 6 ≤ (B:ℝ)/exp (rateFn n) →
      ∃ x, quartic n x = b ∧ ∀ i, ¬(G i).Short (T i) x := by
  filter_upwards [square_family grow] with n estimate
  intro B I fi ni V fv G b S T low sz err fit few
  obtain ⟨ne,lt⟩ := estimate G b S T low sz err fit
  have p : (0:ℝ) < (fiber n b).card := by exact_mod_cast Finset.card_pos.mpr ne
  have bound : (Fintype.card I:ℝ) * (2:ℝ)^(S + 6 - (B:ℝ)/exp (rateFn n)) ≤ 1 := by
    have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    calc
      _ = (2:ℝ)^(logb 2 (Fintype.card I) + (S + 6 - (B:ℝ)/exp (rateFn n))) := by
        rw [rpow_add (by norm_num : (0:ℝ)<2),
          rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) hp]
      _ ≤ (2:ℝ)^(0:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := rpow_zero _
  have count := (div_lt_iff₀ p).mp (lt.trans_le bound)
  rw [one_mul] at count
  by_contra! bad
  apply (not_le.mpr count)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  have e := in_fiber.mp hx
  obtain ⟨i,hit⟩ := bad x e
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by
    simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro e hit⟩

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Real Finset TraceBias Witness Witness.Graph Family.Canonical Time Filter CutoffEstimates
open Protected
open scoped Classical
set_option exponentiation.threshold 400

/-- The polynomial exception scale is exact at a logarithmic choice of a. -/
theorem square_power_count (η : ℝ) (pos : 0 < η) {γ : ℝ} (g : γ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < squareCutoff (exponent γ) n → 0 ≤ S →
          (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Bits (Fin n)), (∀ x ∈ L, quartic n x = b ∧ G.Short T x) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - (n:ℝ)^γ + S + 2) := by
  have grow : Tendsto (exponent γ) atTop atTop := tendsto_log_atTop.const_mul_atTop (sub_pos.mpr g)
  filter_upwards [square_fractions grow η pos,eventually_ge_atTop 1] with n bound hn
  intro T Q fq G b S short _ size err L one
  have bd := (bound G b S short size err).2.1
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : exp (exponent γ n) = (n:ℝ)^(1-γ) := by
    rw [exponent,rpow_def_of_pos h,mul_comm]
  rw [e,rpow_sub h,rpow_one,div_div_cancel₀ h.ne'] at bd
  have sub : L ⊆ quick G b T := by
    intro x hx
    simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using one x hx
  have f := (div_lt_iff₀ (by positivity)).mp bd
  rw [← rpow_natCast,← rpow_add (by norm_num : (0:ℝ)<2)] at f
  exact (Nat.cast_le.mpr (card_le_card sub)).trans_lt (f.trans_eq (by congr 1; ring))

/-- Polynomial size gives a stretched exponential conditional bound. -/
theorem square_power_fraction (η C α : ℝ) (pos : 0 < η) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (T:ℝ) < squareCutoff (exponent ((1+α)/2)) n → (Fintype.card Q:ℝ) ≤ (n:ℝ)^C →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(-((n:ℝ)^α)) := by
  let γ := (1+α)/2
  have y : 0 < γ := by unfold γ; linarith
  have h : γ < 1 := by unfold γ; linarith
  have z : 0 < γ-α := by unfold γ; linarith
  filter_upwards [eventually_ge_atTop 1,square_power_count η pos h,dense_fibers,
    tendsto_natCast_atTop_atTop.eventually (logarithmic_space (2*C) 12 y),
    ((tendsto_rpow_atTop z).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)]
    with n hn bounded den lg big
  intro T Q fq G b short poly err
  obtain ⟨ne,_,dens⟩ := den b
  have sz : (Fintype.card Q:ℝ) ≤ (2:ℝ)^(C * logb 2 n) := by
    have nn : (0:ℝ) < n := by exact_mod_cast hn
    rw [← logb_rpow_eq_mul_logb_of_pos nn,rpow_logb (by norm_num) (by norm_num) (by positivity)]
    exact poly
  have hs := nonnegativeSpace G sz
  have v := bounded G b _ short hs sz err (quick G b T) (fun x hx ↦ by
    simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using hx)
  have n₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨ne,fractional n₀ (Finset.card_pos.mpr ne) dens v (by linarith) big⟩


/-- Except for the stated fraction, every accepting path meets the real cutoff. -/
theorem square_every_path (C α : ℝ) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (Fintype.card Q:ℝ) ≤ (n:ℝ)^C → (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ∀ u : ℝ, u ≤ squareCutoff (exponent ((1+α)/2)) n →
        ((exceptions G b u).card:ℝ) / (fiber n b).card < (2:ℝ)^(-((n:ℝ)^α)) := by
  have grow : Tendsto (exponent ((1+α)/2)) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by linarith : 0 < 1-(1+α)/2)
  filter_upwards [eventually_ge_atTop 1,square_power_fraction 1 C α (by norm_num) lo hi,
    (grow.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)]
    with n hn frac pos
  intro Q fq G b poly exactOn
  change 1 < exponent ((1+α)/2) n at pos
  have x : 0 < exponent ((1+α)/2) n := by linarith
  have p : 0 < squareCutoff (exponent ((1+α)/2)) n := by unfold squareCutoff; positivity
  let T := ⌈squareCutoff (exponent ((1+α)/2)) n⌉₊-1
  obtain ⟨below,cut⟩ := strict_integer p
  have err : ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card:ℝ) ≤
      (2:ℝ)^((1-(1:ℝ))*n) := by
    have empty : events (fun x ↦ G.Short T x ∧ quartic n x ≠ b) = ∅ := by
      ext x
      simp only [events,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,
        iff_false]
      rintro ⟨⟨w,path,ok,_⟩,bad⟩
      exact bad ((exactOn x).mp ⟨w,path,ok⟩)
    rw [empty,Finset.card_empty,Nat.cast_zero]
    positivity
  obtain ⟨ne,bd⟩ := frac G b below poly err
  refine ⟨ne,?_⟩
  intro u le
  have sub : exceptions G b u ⊆ quick G b T := by
    intro x h
    simp only [exceptions,quick,events,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
    refine ⟨h.1,?_⟩
    by_contra bad
    apply h.2
    refine ⟨(exactOn x).mpr h.1,?_⟩
    intro w path ok
    exact le.trans (le_of_not_gt (fun lt ↦ bad ⟨w,path,ok,(cut _).mp lt⟩))
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card sub)) (Nat.cast_nonneg _)) bd

end Branching.Program.SuperlinearTime
end
