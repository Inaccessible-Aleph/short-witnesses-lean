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

/-- Both finite covers of the small cells share the same spectral error term. -/
theorem sylvesterCoverage {n q : ℕ} [Fact q.Prime] {J V : Type} [Fintype J]
    (d : ℕ) (hn : n = 2^d) (h : 2 ≤ n) (p : n < q)
    (owner : J → Fin n) (code : J → ZMod q → Bool)
    (G : Graph J V) (T : ℕ) :
    let enc := fun x : Vec n q ↦ fun j ↦ code j (x (owner j))
    let D := min (monomials (Fintype.card J) T : ℝ) (Subcubes.bound (Fintype.card J) T)
    (win G T enc:ℝ) ≤ min ((q:ℝ)*D + factor n q * (err G T enc:ℝ))
      ((q:ℝ)*2^n*D + (2 + 2 / (3 * √(n:ℝ)))*(err G T enc:ℝ)) := by
  have a := Sylvester.arbitraryCode d hn owner code G T h p
  have b := Sylvester.subcubeBound d hn owner code G T h p
  dsimp only
  rcases le_total (monomials (Fintype.card J) T : ℝ) (Subcubes.bound (Fintype.card J) T) with h₁ | h₂
  · rw [min_eq_left h₁]
    exact a
  · rw [min_eq_right h₂]
    exact b

/-- Fix a single exceptional set of negatives. Every short positive has
a certificate on the remaining domain, and one finite DAG realizes all
such certificates at once. The encoding may have collisions. -/
lemma promiseCertificates {X J : Type} [Fintype X] [Fintype J]
    (enc : X → J → Bool) (P D : Set X) (T : ℕ) :
    let eligible := fun x ↦ x ∈ P ∧ ∃ s : Finset J, s.card ≤ T ∧
      ∀ y, (∀ j ∈ s, enc y j = enc x j) → y ∈ P ∨ y ∈ D
    (∀ (V : Type) (G : Graph J V),
      (∀ y, G.Short T (enc y) → y ∈ P ∨ y ∈ D) →
      ∀ x ∈ P, G.Short T (enc x) → eligible x) ∧
    ∃ (V : Type) (G : Graph J V), Finite V ∧ DAG G ∧
      (∀ y, G.Short T (enc y) → y ∈ P ∨ y ∈ D) ∧
      ∀ x ∈ P, G.Short T (enc x) ↔ eligible x := by
  intro eligible
  constructor
  · rintro V G valid x hx ⟨w, path, fit, len⟩
    let s := (w.map Prod.fst).toFinset
    refine ⟨hx, s, (List.toFinset_card_le _).trans (by simpa using len), ?_⟩
    intro y agree
    refine valid y ⟨w, path, ?_, len⟩
    intro l hl
    have hl' : l.1 ∈ s := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    exact (agree _ hl').trans (fit _ hl)
  · let B := {x // eligible x}
    have cert (x : B) : ∃ s : Finset J, s.card ≤ T ∧
        ∀ y, (∀ j ∈ s, enc y j = enc x.val j) → y ∈ P ∨ y ∈ D := x.property.2
    choose S size ok using cert
    let v (x : B) := enc x.val
    have agree (y) := Coding.accepts S v size (enc y)
    refine ⟨Coding.State B J, Coding.machine S v, inferInstance, Coding.acyclic S v, ?_, ?_⟩
    · intro y h
      obtain ⟨x, hit⟩ := (agree y).mp h
      exact ok x y hit
    · intro y hy
      rw [agree]
      constructor
      · rintro ⟨x, hit⟩
        refine ⟨hy, S x, size x, ?_⟩
        intro z hz
        exact ok x z fun j hj ↦ (hz j hj).trans (hit j hj)
      · exact fun h ↦ ⟨⟨y,h⟩, fun _ _ ↦ rfl⟩

/-- A gap at the upper end of the binary interval bounds the moment
for every graph at the actual cutoff. -/
lemma upperGap {n q w : ℕ} [Fact q.Prime] {V : Type} {θ : ℝ}
    (d : ℕ) (hn : n = 2^d) (p : 2 < q) (width : w = Nat.clog 2 q)
    (half : 1/2 ≤ θ) (less : θ < 1) (near : (2:ℝ)^w ≤ (q:ℝ) + 2^(θ*w))
    (G : Graph (Fin n × Fin w) V) (T : ℕ) :
    (win G T (std (q:=q)):ℝ) ≤
      (2:ℝ)^(((n*w:ℕ):ℝ) - (1/θ)*(((n*w:ℕ):ℝ)-T) + ((1/θ)*(w+n:ℝ)+4*n)) +
      (2 + 2 / (3 * √(n:ℝ)))*(err G T (std (q:=q)):ℝ) := by
  obtain ⟨b,fit,_,higher⟩ := profile w q (by rw [width]; exact Nat.le_pow_clog (by decide) _)
  have hp : 0 < θ := by linarith
  have l : 1 ≤ 1/θ := (le_div_iff₀ hp).mpr (by linarith)
  have u : 1/θ ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have h := higher (1/θ) _ l u near
  rw [show (1/θ)*(θ*w)=w by field_simp,rpow_natCast] at h
  have cap : moment w q b (1/θ) ≤ (2:ℝ)^(w+4) := by
    rw [pow_add]
    linarith [show (0:ℝ) ≤ 2^w by positivity]
  have room : q ≤ 2^w := by rw [width]; exact Nat.le_pow_clog (by decide) _
  have r := Sylvester.digitMoment d hn p G T room (by positivity : 0 ≤ 1/θ) fit cap
  rw [eWin, eErr] at r
  norm_num only [Nat.cast_ofNat] at r
  exact r

/-- The optimum under a common error budget is attained. One set of
excluded negatives suffices for the entire family of certificates. -/
theorem sharedBudget {X J : Type} [Fintype X] [Fintype J]
    (enc : X → J → Bool) (P : Set X) (T E : ℕ) :
    let cert := fun (D : Finset X) ↦ univ.filter fun x ↦ x ∈ P ∧
      ∃ s : Finset J, s.card ≤ T ∧
        ∀ y, (∀ j ∈ s, enc y j = enc x j) → y ∈ P ∨ y ∈ D
    let win := fun {V : Type} (G : Graph J V) ↦
      univ.filter fun x ↦ x ∈ P ∧ G.Short T (enc x)
    let err := fun {V : Type} (G : Graph J V) ↦
      univ.filter fun x ↦ x ∉ P ∧ G.Short T (enc x)
    ∃ D : Finset X, D.card ≤ E ∧ (∀ x ∈ D, x ∉ P) ∧
      (∀ D' : Finset X, D'.card ≤ E → (∀ x ∈ D', x ∉ P) →
        (cert D').card ≤ (cert D).card) ∧
      (∃ (V : Type) (G : Graph J V), Finite V ∧ DAG G ∧
        (err G).card ≤ E ∧ win G = cert D) ∧
      ∀ (V : Type) (G : Graph J V), (err G).card ≤ E → (win G).card ≤ (cert D).card := by
  intro cert win err
  let B := univ.filter fun D : Finset X ↦ D.card ≤ E ∧ ∀ x ∈ D, x ∉ P
  have live : B.Nonempty := ⟨∅,by simp [B]⟩
  obtain ⟨D,hD,maximal⟩ := exists_max_image B (fun S ↦ (cert S).card) live
  have ok := (mem_filter.mp hD).2
  refine ⟨D,ok.1,ok.2,fun S a b ↦ maximal S (mem_filter.mpr ⟨mem_univ _,a,b⟩),?_,?_⟩
  · obtain ⟨V,G,fin,dag,sound,accept⟩ := (promiseCertificates enc P (↑D) T).2
    refine ⟨V,G,fin,dag,le_trans (card_le_card ?_) ok.1,?_⟩
    · intro x hx
      obtain ⟨_,neg,hit⟩ := mem_filter.mp hx
      exact (sound x hit).resolve_left neg
    · ext x
      simp only [win,cert,mem_filter,mem_univ,true_and]
      exact ⟨fun h ↦ (accept x h.1).mp h.2,fun h ↦ ⟨h.1,(accept x h.1).mpr h⟩⟩
  · intro V G bound
    have neg : ∀ x ∈ err G, x ∉ P := fun _ hx ↦ (mem_filter.mp hx).2.1
    have sound : ∀ x, G.Short T (enc x) → x ∈ P ∨ x ∈ (↑(err G) : Set X) := by
      intro x hx
      by_cases h : x ∈ P
      · exact Or.inl h
      exact Or.inr (mem_filter.mpr ⟨mem_univ _,h,hx⟩)
    apply le_trans _ (maximal (err G) (mem_filter.mpr ⟨mem_univ _,bound,neg⟩))
    apply card_le_card
    intro x hx
    obtain ⟨_,a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(promiseCertificates enc P (↑(err G)) T).1 V G sound x a b⟩

/-- The weighted pair bound and both independent subcube counts. -/
theorem weightedCoverage {n q : ℕ} [Fact q.Prime] {J V : Type} [Fintype J]
    (d : ℕ) (hn : n = 2^d) (h : 2 ≤ n) (p : n < q)
    (owner : J → Fin n) (code : J → ZMod q → Bool)
    (G : Graph J V) (T : ℕ) :
    let enc := fun x : Vec n q ↦ fun j ↦ code j (x (owner j))
    let D := min (monomials (Fintype.card J) T : ℝ) (Subcubes.bound (Fintype.card J) T)
    (win G T enc:ℝ) ≤ min ((q:ℝ)*D + factor n q * (err G T enc:ℝ))
      ((q:ℝ)*2^n*D + (7/4 + 2 / (3 * √(n:ℝ)))*(err G T enc:ℝ)) := by
  have a := Sylvester.Weighted.arbitraryCode d hn owner code G T h p
  have b := Sylvester.Weighted.subcubeBound d hn owner code G T h p
  dsimp only
  rcases le_total (monomials (Fintype.card J) T : ℝ) (Subcubes.bound (Fintype.card J) T) with h₁ | h₂
  · rw [min_eq_left h₁]
    exact a
  · rw [min_eq_right h₂]
    exact b

/-- A gap at the upper end of the binary interval bounds the moment
for every graph at the actual cutoff. -/
lemma weightedGap {n q w : ℕ} [Fact q.Prime] {V : Type} {θ : ℝ}
    (d : ℕ) (hn : n = 2^d) (h : 2 ≤ n) (p : n < q) (width : w = Nat.clog 2 q)
    (half : 1/2 ≤ θ) (less : θ < 1) (near : (2:ℝ)^w ≤ (q:ℝ) + 2^(θ*w))
    (G : Graph (Fin n × Fin w) V) (T : ℕ) :
    (win G T (std (q:=q)):ℝ) ≤
      (2:ℝ)^(((n*w:ℕ):ℝ) - (1/θ)*(((n*w:ℕ):ℝ)-T) + ((1/θ)*(w+n:ℝ)+4*n)) +
      (7/4 + 2 / (3 * √(n:ℝ)))*(err G T (std (q:=q)):ℝ) := by
  obtain ⟨b,fit,_,higher⟩ := profile w q (by rw [width]; exact Nat.le_pow_clog (by decide) _)
  have hp : 0 < θ := by linarith
  have l : 1 ≤ 1/θ := (le_div_iff₀ hp).mpr (by linarith)
  have u : 1/θ ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have hm := higher (1/θ) _ l u near
  rw [show (1/θ)*(θ*w)=w by field_simp,rpow_natCast] at hm
  have cap : moment w q b (1/θ) ≤ (2:ℝ)^(w+4) := by
    rw [pow_add]
    linarith [show (0:ℝ) ≤ 2^w by positivity]
  have room : q ≤ 2^w := by rw [width]; exact Nat.le_pow_clog (by decide) _
  have r := Sylvester.Weighted.digitMoment d hn h p G T room (by positivity : 0 ≤ 1/θ) fit cap
  rw [eWin, eErr] at r
  norm_num only [Nat.cast_ofNat] at r
  exact r

end Applications
end Branching.Program.Encoded
end
