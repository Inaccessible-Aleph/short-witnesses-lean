import QuadraticCoverage

/- Exact graph statements for the encoded quadratic. All the graph hypotheses concern the
   same test cutoff. No external prime theorem is introduced as a constant. -/
noncomputable section
namespace Branching.Program.Encoded
open Finset Witness TraceBias Real Filter Coding
open scoped Classical Topology
open HarmonicBound HarmonicBound.Separation
open Branching.Program.Encoded.Coverage
namespace Applications

set_option maxHeartbeats 1600000

/-- The two threshold charges for the actual quadratic, with arbitrary bit owners. -/
theorem subcubes {n q : ℕ} [Fact q.Prime] {J V : Type} [Fintype J]
    (owner : J → Fin n) (code : J → ZMod q → Bool)
    (G : Graph J V) (T : ℕ) (h : 2 ≤ n) (p : n < q) :
    let enc := fun x : Vec n q ↦ fun j ↦ code j (x (owner j))
    let R := Subcubes.bound (Fintype.card J) T
    (win G T enc:ℝ) ≤ min ((q:ℝ)*R + factor n q * (err G T enc:ℝ))
      ((q:ℝ)*2^n*R + ((3+√(5:ℝ))/2)*(err G T enc:ℝ)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have c := Subcubes.meshulam (sylvester q n) owner code G T
    (by simp [sylvester]) (sylvester_mix (by omega))
  rw [ZMod.card,Fintype.card_fin,eWin,eErr] at c
  exact c

/-- The least prime and the finite logarithmic lower bound with no auxiliary gap premise. -/
theorem least_log {θ δ : ℝ} (half : 1/2 ≤ θ) (interval : Transfer.LeftInterval θ)
    (dl : θ < δ) (du : δ < 1) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := first n
      ∃ _prime : Fact q.Prime, n < q ∧ q < 2*n ∧
        (∀ p : ℕ, n ≤ p → p.Prime → q ≤ p) ∧ Nat.clog 2 q = d+1 ∧
        ∃ (V : Type) (G : Graph (Fin n × Fin (d+1)) V) (T : ℕ),
          Finite V ∧ DAG G ∧ (T:ℝ) ≤ δ*(n*(d+1):ℕ) ∧
          (errors (sylvester q n) Prod.fst binary G T).card = 0 ∧
          0 < (correct (sylvester q n) Prod.fst binary G T).card ∧
          δ*(n*(d+1):ℕ)-2*n-3*((d+1:ℕ):ℝ)+4 ≤
            logb 2 ((correct (sylvester q n) Prod.fst binary G T).card:ℝ) := by
  filter_upwards [Transfer.choose_scale half dl du (ε:=1) (by norm_num),
    Transfer.choose_prime half interval,
    Transfer.least_pair half interval δ 1 1 dl du (by norm_num) (by norm_num)] with d s p a
  obtain ⟨k,kd,kp,_,fee,_,scale⟩ := s
  obtain ⟨q',prime,lo,hi,_⟩ := p k kd kp scale
  obtain ⟨pr,big,bot,top,mini,width,_⟩ := a
  exact ⟨pr,bot,top,mini,width,PrimeWindows.finite_lower (d:=d) rfl big bot
    ((mini q' lo.le prime).trans hi) kd du fee⟩

/-- Includes equality at the error transition, uniformly for all admissible primes. -/
theorem common_rate {δ η ε : ℝ} (low : 0 < η) (fit : η ≤ δ)
    (tie : η ≤ 1-δ) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, ∀ [Fact q.Prime], 2^d < q → q < 2*2^d →
      BinaryAchieved q (2^d) δ η (η+ε) False ∧
      Ceiling q (2^d) (d+1) δ η η (2*(d+1:ℝ)+3*↑(2^d:ℕ)+2) := by
  filter_upwards [error_closed δ η ε low (by linarith) fit ep,
    eventually_ge_atTop 2] with d a hd
  intro q pr bot top
  have b : 2 ≤ (2:ℕ)^d := by have := Nat.lt_two_pow_self (n:=d); omega
  have u := ordinary_rate δ η b (b.trans_lt bot) (word_width rfl bot top.le).symm
  rw [min_eq_right tie] at u
  rw [Nat.cast_add,Nat.cast_one] at u
  exact ⟨a q bot top.le,u⟩

/-- Drop the artificial error parameter completely at zero errors. -/
theorem edge_zero {θ : ℝ} (half : 1/2 ≤ θ) (lt : θ < 1)
    (interval : Transfer.LeftInterval θ) (δ : ℝ) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := lastPrime n
      ∃ _prime : Fact q.Prime, n < q ∧ q < 2*n ∧ Nat.clog 2 q = d+1 ∧
        ∀ (V : Type) (G : Graph (Fin n × Fin (d+1)) V) (T : ℕ),
          (T:ℝ) ≤ δ*(n*(d+1):ℕ) → (err G T (std (q:=q))) = 0 →
          (win G T (std (q:=q)):ℝ)/(pos (sylvester q n)).card ≤
            (2:ℝ)^(-((1/θ)*(1-δ))*(n*(d+1):ℕ) + (3*(d+1:ℝ)+7*n+2)) := by
  filter_upwards [Transfer.right_rate half lt interval δ ((1/θ)*(1-δ))] with d r
  obtain ⟨pr,_,lo,hi,_,width,c⟩ := r
  refine ⟨pr,lo,hi,width,?_⟩
  intro V G T low z
  rw [min_self] at c
  have z' : (errors (sylvester (lastPrime (2^d)) (2^d)) Prod.fst binary G T).card = 0 := by
    rw [eErr]
    exact z
  have g := (c V G T low (by rw [z',Nat.cast_zero]; positivity)).2
  rw [eWin] at g
  exact g

/-- The zero-error condition and both inclusions in the optimum for every common
    injective word code. The competing graph need not be acyclic. -/
theorem optimum {n q w : ℕ} [Fact q.Prime] (odd : 2 < q)
    (enc : ZMod q → Fin w → Bool) (inj : Function.Injective enc) (T : ℕ) :
    let M := sylvester q n
    let F := Optimum.Eligible M enc inj T
    (∃ (V : Type) (G : Graph (Fin n × Fin w) V), Finite V ∧ DAG G ∧
      (errors M Prod.fst (coded enc) G T).card = 0 ∧
      ∀ x, G.Short T (bits Prod.fst (coded enc) x) ↔ F x) ∧
    ∀ (V : Type) (G : Graph (Fin n × Fin w) V),
      (errors M Prod.fst (coded enc) G T).card = 0 →
      ∀ x, G.Short T (bits Prod.fst (coded enc) x) → F x := by
  let M := sylvester q n
  have zero : ∀ i, M i i = 0 := by simp [M,sylvester]
  obtain ⟨V,G,f,g,a⟩ := Optimum.attained M enc inj zero (sylvester_mix odd) T
  refine ⟨⟨V,G,f,g,?_,a⟩,?_⟩
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ne,acc⟩ := wrong.mp hx
    exact ne ((a x).mp acc).1
  · intro W D emp
    apply Optimum.necessary M enc inj zero (sylvester_mix odd) T D
    intro y hy
    by_contra bad
    have h : y ∈ errors M Prod.fst (coded enc) D T := wrong.mpr ⟨bad,hy⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨y,h⟩)) emp

/-- A coverage statement in exactly the win/err interface of the quantitative rates. -/
theorem empty {δ : ℝ} (bhp : PrimeInterval) (small : δ < 19/40) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := lastPrime n
      ∃ _prime : Fact q.Prime, n < q ∧ q < 2*n ∧
        (∀ p : ℕ, p < 2*n → p.Prime → p ≤ q) ∧
        ∀ (V : Type) (G : Graph (Fin n × Fin (d+1)) V) (T : ℕ),
          (T:ℝ) ≤ δ*(n*(d+1):ℕ) → err G T (std (q:=q)) = 0 →
          win G T (std (q:=q)) = 0 := by
  filter_upwards [Optimum.empty_last bhp δ small] with d r
  obtain ⟨pr,lo,hi,greatest,h⟩ := r
  refine ⟨pr,lo,hi,greatest,?_⟩
  intro V G T budget none
  have e : (errors (sylvester (lastPrime (2^d)) (2^d)) Prod.fst binary G T).card = 0 := by
    rw [eErr]
    exact none
  suffices z : (correct (sylvester (lastPrime (2^d)) (2^d)) Prod.fst binary G T).card = 0 by
    rw [eWin] at z
    exact z
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact h T V G (by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc] using budget)
    e x (right.mp hx).2

end Applications
end Branching.Program.Encoded
end
