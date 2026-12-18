import Layout

/-! Actual Boolean inputs, with the common deterministic and nondeterministic
bounds bundled into one proposition. No field is visible in this proposition. -/
namespace Branching.Program.Family

open TraceBias TraceBias.Cube Witness Witness.Graph Information Rename
open Branching.Program.Dyadic
open scoped Classical

variable {K Q : Type} {N S T d t : Nat}

abbrev Boolean (N : Nat) := Bits (Fin N) → Bool

def Computes (A : Machine (Fin N) Q) (F : Boolean N) (T : Nat) : Prop :=
  ∀ x, ∃ r ≤ T, A.ask (A.run x r A.entry) = none ∧ A.report (A.run x r A.entry) = F x

def Time (N S T d : Nat) : Prop :=
  3*N*Quartic.logRatio N S < 50*T + 15*N*(69+(Quartic.logRatio N S).log2+d)

noncomputable def successRate (A : Machine (Fin N) Q) (F : Boolean N) (T : Nat) :=
  accuracy (List.finRange N) F A T

def Correct (G : Graph (Fin N) Q) (F : Boolean N) (b : Bool) : Prop :=
  ∀ x, G.Accepts x ↔ F x = b

def Witnesses (G : Graph (Fin N) Q) (F : Boolean N) (b : Bool) (t : Nat) : Prop :=
  ∀ x, F x = b → G.Short (t*N) x

def HasReadWitness (G : Graph (Fin N) Q) (F : Boolean N) (b : Bool) (t : Nat) : Prop :=
  ∀ x, F x = b → ∃ v, G.Walk G.source v G.sink ∧ Fits x v ∧ ∀ i, uses v i ≤ (t:Rat)

def Covers (G : Graph (Fin N) Q) (es : List (Edge (Fin N) Q)) : Prop :=
  ∀ q e r, G.edge q e r → (q,e,r) ∈ es

structure Bounds (F : Boolean N) : Prop where
  exact_time : ∀ {Q : Type} {S T : Nat}, 1 ≤ S → S ≤ N/5 →
    ∀ (A : Machine (Fin N) Q) (qs : List Q), (∀ q, q ∈ qs) →
      qs.length ≤ 2^S → Computes A F T → Time N S T 0
  average_time : ∀ {Q : Type} {S T d : Nat}, 1 ≤ S → S ≤ N/5 →
    ∀ (A : Machine (Fin N) Q) (qs : List Q), (∀ q, q ∈ qs) →
      qs.length ≤ 2^S → tiny (2^d) < 2*successRate A F T-1 → Time N S T d
  mixture_time : ∀ {Q I : Type} {S T d : Nat}, 1 ≤ S → S ≤ N/5 →
    ∀ (A : I → Machine (Fin N) Q) (μ : Mass I), IsAverage μ →
    ∀ (qs : List Q), (∀ q, q ∈ qs) → qs.length ≤ 2^S →
      tiny (2^d) < 2*(μ fun i ↦ successRate (A i) F T)-1 → Time N S T d
  edge_bound : ∀ {Q : Type} {t : Nat} {b : Bool}, ∀ (G : Graph (Fin N) Q),
    Correct G F b → Witnesses G F b t →
    ∀ es, Covers G es → 2^(N/shortConstant t) ≤ es.length+1

variable {F : Boolean N} {b : Bool} {G : Graph (Fin N) Q}

open Certificate Sample in
theorem total_reads (v : Word (Fin N)) (h : ∀ i, uses v i ≤ (t:Rat)) :
    v.length ≤ t*N := by
  have b := count_le v (fun _ ↦ 1)
    (fun z ↦ Mass.count (List.finRange N) (fun i ↦ ind (z.1 = i)))
    (fun z _ ↦ on_list (List.finRange N) (fun i ↦ z.1 = i) (List.mem_finRange z.1) rfl)
  rw [Mass.commute_count,constant,Rat.mul_one] at b
  have c := count_le (List.finRange N) (uses v) (fun _ ↦ (t:Rat)) (fun i _ ↦ h i)
  rw [constant] at c
  change _ ≤ ((List.finRange N).length:Rat)*(t:Rat) at c
  rw [List.length_finRange] at c
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.mul_comm]
  exact Rat.le_trans b c

theorem read_witnesses (br : HasReadWitness G F b t) : Witnesses G F b t := by
  intro x h
  obtain ⟨v,w,f,k⟩ := br x h
  exact ⟨v,w,f,total_reads v k⟩

theorem Bounds.read_edges (hb : Bounds F) (ex : Correct G F b)
    (br : HasReadWitness G F b t) (es : List (Edge (Fin N) Q)) (cov : Covers G es) :
    2^(N/shortConstant t) ≤ es.length+1 :=
  hb.edge_bound G ex (read_witnesses br) es cov

theorem Bounds.read_twice (hb : Bounds F) (ex : Correct G F b)
    (sem : SemanticTwo G) (es : List (Edge (Fin N) Q)) (cov : Covers G es) :
    2^(N/shortConstant 2) ≤ es.length+1 := by
  apply hb.read_edges ex _ es cov
  intro x h
  obtain ⟨v,w,f⟩ := (ex x).mpr h
  exact ⟨v,w,f,sem x v w f⟩

variable (C : Chart N K)
open Lean.Grind
variable [Field K] [IsCharP K 2]

theorem Chart.bounds (hn : 5 ≤ N) (per : ∀ x : K, x^(2^degree N) = x) :
    Bounds C.bit := by
  have lo : 5*(N/5) ≤ N := by omega
  have hi : N ≤ 5*(N/5)+4 := by omega
  constructor
  · intro Q S T hs sn A qs all size sol
    apply Quartic.total_length (C.data hn hs sn per) (machine C.point A) qs all size lo hi
    intro y off
    obtain ⟨r,l,a,h⟩ := sol (y ∘ C.point)
    refine ⟨r,l,?_⟩
    rw [machine_run]
    change (A.ask (A.run (y ∘ C.point) r A.entry)).map _ = none ∧
      A.report (A.run (y ∘ C.point) r A.entry) = _
    rw [a,h,C.on_cube y off]
    exact ⟨rfl,rfl⟩
  · intro Q S T d hs sn A qs all size adv
    apply Quartic.average_length (C.data hn hs sn per) (machine C.point A) qs all size lo hi
    rw [machine_success (f:=C.point) (fun h ↦ C.inj h) C.parts (List.finRange N) rfl]
    exact adv
  · intro Q I S T d hs sn A μ av qs all size adv
    apply Quartic.mixture_length (C.data hn hs sn per) (fun i ↦ machine C.point (A i))
      μ av qs all size lo hi
    have h : (μ fun i ↦ Dyadic.success (machine C.point (A i)) C.parts (degree N) T) =
        μ fun i ↦ successRate (A i) C.bit T := by
      apply μ.congr
      intro i
      exact machine_success (f:=C.point) (fun h ↦ C.inj h) C.parts (List.finRange N) rfl _ _ (A i)
    rw [h]
    exact adv
  · intro Q t b G ex br es cov
    have xe : ExactOn (graph C.point G) C.parts (degree N) b := by
      intro y off
      rw [graph_accepts,ex (y ∘ C.point),C.on_cube y off]
    have xb : Brief (graph C.point G) C.parts t := by
      intro y _ a
      rw [graph_short,C.total]
      exact br _ ((ex _).mp ((graph_accepts _ _ _).mp a))
    have u := short_edges (graph C.point G) (C.data hn (Nat.le_refl 1) (by omega) per)
      C.distinct C.initial (by rw [C.total]; exact hi) (graph_legal G C.parts C.has)
      xe xb _ (graph_edges C.point G es cov)
    rw [C.total,List.length_map] at u
    exact u

end Branching.Program.Family
