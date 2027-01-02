import LightFibres

/-!
# The mixed-input hypothesis on any fixed endpoint class

The exchange condition is a statement about pairs of inputs and individual
slot budgets. It precedes all choices of colors and perturbations.
-/

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy Real
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q}
  {p t T : ℕ} {s B : Finset (Bits X)} {v : Bits X → ℕ → Word X} {c : ℕ → Fin 3}
  {target : Bits X → Prop} {w : Fin 3 → I ↪ X}

variable {q : Q} {l : List ℕ} {ts : List Q} {g : ℕ → ℕ} {k : ℕ}

/-- Two members of the class agree off a pair of pools. If they have
equal labels, each of the two ways of mixing them must reach the next
vertex in the allowed number of tests. The slot index counts from the end. -/
def exchanges (G : Graph X Q) (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (w : Fin 3 → I ↪ X) : Q → List ℕ → List Q → Prop
  | q, [], ts => ts = [] ∧ q = G.sink
  | q, a::l, t::ts =>
    (∀ y x z i j, i ≠ j → x ∈ s → z ∈ s →
      (∀ k, (∀ r, w i r ≠ k) → x k = y k) →
      (∀ k, (∀ r, w j r ≠ k) → z k = y k) →
      v x l.length = v z l.length →
      ∃ u, G.Piece a q t u ∧ Fits y u) ∧ G.exchanges s v w t l ts
  | _, _::_, [] => False

omit [Fintype X] [Fintype I] in
/-- The exchange rule at each slot permits the two required neighbors to be mixed. -/
theorem exchanges.mixed (ex : G.exchanges s v w q l ts) (c : ℕ → Fin 3) (t : ℕ) :
    G.mixed s v c (change (t:=t) w) q l ts := by
  induction l generalizing q ts with
  | nil => exact ex
  | cons a l ih =>
    cases ts with
    | nil => exact ex
    | cons r ts =>
      simp only [exchanges] at ex
      refine ⟨?_,ih ex.2⟩
      intro y i j d e ne _ _ hi hj eq
      exact ex.1 y _ _ i j ne hi hj (fun k hk ↦ unchanged_off_pool (w i) y d k hk)
        (fun k hk ↦ unchanged_off_pool (w j) y e k hk) eq

omit [Fintype X] [Fintype I] in
/-- The segments supplied by the exchange rule concatenate within the deadline. -/
theorem exchanges.compatible (inside : ∀ j < p, g j < k)
    (ex : G.exchanges s (fun x ↦ v x ∘ g) w G.source l ts) (len : l.length = p)
    (b : l.sum = T) (t : ℕ) (c : ℕ → Fin 3) :
    G.compatible s T k v c (change (t:=t) w) :=
  group_compatible inside (mixed_compatible (ex.mixed (c ∘ g) t) len b)


end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open Protection LightSites
set_option exponentiation.threshold 400
variable {l y u φ q : ℝ} {k h : ℕ}

variable {ξ : ℝ} {m r : ℕ} {M : Model m k}

variable {g : ℕ → ℕ} {v : W N → ℕ → Word (Fin N)}

/-- The half-string law is arbitrary at each point of any nonempty subclass. -/
theorem label_entropy (P : Partition G L T p)
    (hn : 5 ≤ N)
    (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (inside : ∀ j < p, g j < k)
    (ex : G.exchanges P.domain (fun x ↦ v x ∘ g) (threePools N) G.source P.lengths P.endpoints)
    (sub : B ⊆ P.domain) (ne : B.Nonempty) (ht : 0 < t) (tn : t ≤ N/5) (c : ℕ → Fin 3)
    (U : Fin 3 → Trial B (Fin t → Fin (N/5))) :
    min ((D:ℝ)*log 2) (t * (log (((N/5:ℕ):ℝ)/t)/4 - 46)) ≤
      4 * (deficit N B.card * log 2) + expenditure P.domain v c k (threePools N) U + log 2 :=
  midpoint_bound hn ht tn err sub ne (fun x hx ↦ (ok x (P.sub (sub hx))).1)
    v c (ex.compatible inside P.length P.budget t c) U

/-- Supports are arbitrary sets chosen at the starts. -/
theorem label_volume (P : Partition G L T p)
    (hn : 5 ≤ N) (hd : D ≤ N)
    (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (inside : ∀ j < p, g j < k)
    (ex : G.exchanges P.domain (fun x ↦ v x ∘ g) (threePools N) G.source P.lengths P.endpoints)
    (C : W N → ℕ → Finset (Fin N)) {d : ℕ} (dp : 0 < d)
    (first : 128 * loadMoment P.domain C k 1 ≤ d)
    (second : loadMoment P.domain C k 2 ≤ exp (-(12*d))) :
    (D:ℝ) < (2 + 2 * volumeCharge P.domain v C k) * exp (432*d) :=
  list_tradeoff P.nonempty hn hd (fun x hx ↦ (ok x (P.sub hx)).1) err C v
    (ex.compatible inside P.length P.budget) dp first second

/-- The average second moment of the support sizes suffices. -/
theorem label_certificates (P : Partition G L T p)
    (hn : 5 ≤ N) (hd : D ≤ N)
    (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (inside : ∀ j < p, g j < k)
    (ex : G.exchanges P.domain (fun x ↦ v x ∘ g) (threePools N) G.source P.lengths P.endpoints)
    (M : Model N k) (dom : M.X = P.domain) (Z : OrderedLabels M v)
    (hp : 0 < h) (lp : 0 ≤ l)
    (few : ∀ i, 32*missed M (univ.map (threePools N i)) h l ≤ P.domain.card*(N/5))
    (low : groupMoment M ≤ exp (-(2^228*(1+l)))) :
    (D:ℝ) < exp (2^228*(1+l))*h*(1+deficit N P.domain.card+k) := by
  rw [← dom] at few ⊢
  refine guard_budget M v Z hn hd ?_ err ?_ lp hp few low
  · rw [dom]
    exact (fun x hx ↦ (ok x (P.sub hx)).1)
  · rw [dom]
    exact ex.compatible inside P.length P.budget


end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open Protection LightSites
set_option exponentiation.threshold 400
variable {l y u φ q : ℝ} {k h : ℕ}

variable {ξ : ℝ} {m r : ℕ} {M : Model m k}

variable {g : ℕ → ℕ} {v : W N → ℕ → Word (Fin N)}

/-- The same failing set works for all refinements on every large section. -/
theorem label_sections (P : Partition G L T p)
    (hn : 5 ≤ N)
    (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (inside : ∀ j < p, g j < k)
    (ex : G.exchanges P.domain (fun x ↦ v x ∘ g) (threePools N) G.source P.lengths P.endpoints)
    (ht : 0 < t) (ub : exp 352 ≤ u) (room : 16*(t:ℝ)*u^100 ≤ ((N/5:ℕ):ℝ))
    (cap : deficit N P.domain.card ≤ t) (far : (u^t)^20 ≤ (2:ℝ)^D)
    (few : 2*(k:ℝ)+2 ≤ t/u) :
    ∃ (i : Fin 3) (B : Finset (W N)), B.Nonempty ∧ B ⊆ P.domain ∧ P.domain.card ≤ 8*B.card ∧
    ∀ (m : ℕ) (e : Fin m ↪ Fin (N/5)) (x : W N) (M : Model m k) (ξ y : ℝ),
      refinesOn B v (e.trans (threePools N i)) x M →
      ((N/5:ℕ):ℝ) ≤ m*u → Window ξ y → exp (6*y) ≤ u → lightFibre M t ξ y →
      8 * ((m:ℝ)*(1/u))^2 < av M.X (squares M) :=
  fibre_obstruction v P.nonempty (ex.compatible inside P.length P.budget t)
    (fun x hx ↦ (ok x (P.sub hx)).1) err hn ht ub room cap far few


end Branching.Program.SuperlinearTime
end
