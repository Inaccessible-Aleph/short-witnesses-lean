import UnitCount
import UnitDAG
import EarlyPowers

/-! An exact acyclic graph with a linear-time subfamily on each target fiber. -/
noncomputable section
namespace Branching.Program.Paper.Fast
open TraceBias Family Family.Formula UnitRow Witness
open scoped Classical
variable {I A : Type} [Field A] {N : ℕ}

def probe (i k : I) : Instr I A :=
  ⟨k,fun _ ↦ false,fun s e ↦
    ((s.1.1,s.1.2 && (e == decide (k = i))),s.2)⟩

def addU (f : I → A) (i k : I) : Instr I A :=
  ⟨k,fun _ ↦ false,fun s e ↦
    (s.1,s.2.1 + (if e then weight f i k else 0),s.2.2)⟩

def addZ (f : I → A) (i k : I) : Instr I A :=
  ⟨k,fun _ ↦ false,fun s e ↦
    (s.1,s.2.1,s.2.2 + (if e then weight f i k else 0))⟩

def scan (f : I → A) (i : I) (u y z : List I) : Code I A :=
  y.map (probe i) ++ (u.map (addU f i) ++ z.map (addZ f i))

omit [Field A] in
theorem probe_ok (x : Bits I) (i : I) (y : List I) (s : Reg A) :
    play x (y.map (probe i)) s =
      ((s.1.1,s.1.2 && decide (unitAt y i x)),s.2) := by
  induction y generalizing s with
  | nil => simp [play,unitAt]
  | cons j y ih =>
    have eq : unitAt (j::y) i x ↔ (x j = true ↔ j = i) ∧ unitAt y i x := by
      simp [unitAt]
    rw [List.map_cons,play,ih]
    simp only [probe,eq]
    by_cases h : j = i <;> cases x j <;> simp [h]

theorem sumU (x : Bits I) (f : I → A) (i : I) (u : List I) (s : Reg A) :
    play x (u.map (addU f i)) s = (s.1,s.2.1 + pole f i x u,s.2.2) := by
  induction u generalizing s with
  | nil => simp [play,pole]
  | cons k u ih =>
    rw [List.map_cons,play,ih]
    simp [addU,pole,part,add_assoc]

theorem sumZ (x : Bits I) (f : I → A) (i : I) (z : List I) (s : Reg A) :
    play x (z.map (addZ f i)) s = (s.1,s.2.1,s.2.2 + pole f i x z) := by
  induction z generalizing s with
  | nil => simp [play,pole]
  | cons k z ih =>
    rw [List.map_cons,play,ih]
    simp [addZ,pole,part,add_assoc]

theorem scan_ok (x : Bits I) (f : I → A) (i : I) (u y z : List I) :
    play x (scan f i u y z) ((false,true),0,0) =
      ((false,decide (unitAt y i x)),pole f i x u,pole f i x z) := by
  rw [scan,play_append,play_append,probe_ok,sumU,sumZ]
  simp

theorem scan_plain (f : I → A) (i : I) (u y z : List I) : plain (scan f i u y z) := by
  intro o ho s
  simp only [scan,List.mem_append,List.mem_map] at ho
  rcases ho with ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ <;> rfl

attribute [local instance] Canonical.irr Canonical.charTwo
abbrev R (N : ℕ) := Canonical.K N
def pass1 (i : Fin N) : Code (Fin N) (R N) :=
  scan (Canonical.table N).point i (rows N) (left N) (right N)

def guard (i : Fin N) (b : Bool) : Instr (Fin N) (R N) :=
  ⟨i,fun s ↦ s.1.2 && (hit (degree N) s.2.1 s.2.2 == b),fun s _ ↦ ((false,false),s.2)⟩

def slow (N : ℕ) : Code (Fin N) (R N) :=
  ((gates (Canonical.table N)).flatMap Example.put).map lift

def program (i : Fin N) (b : Bool) : Code (Fin N) (R N) :=
  pass1 i ++ guard i b :: slow N

theorem scan_length (i : Fin N) : (pass1 i).length = N := by
  have h : rows N ++ (left N ++ right N) = List.finRange N := by
    unfold left right
    rw [List.take_append_drop]
    unfold rows rest
    rw [List.take_append_drop]
  have a := congrArg List.length h
  simp only [List.length_append,List.length_finRange] at a
  simp only [pass1,scan,List.length_append,List.length_map]
  omega

theorem accepts_fast (x : Bits (Fin N)) (i : Fin N) (b : Bool) :
    (guard i b).stop (play x (pass1 i) ((false,true),0,0)) = true ↔
      unitAt (left N) i x ∧ row i x = b := by
  rw [pass1,scan_ok]
  simp [guard,row]

theorem exact_iff (hn : 4096 ≤ N/5) {i : Fin N} (hi : i ∈ left N) (b : Bool)
    (x : Bits (Fin N)) :
    (graph (program i b) b).Accepts x ↔ Canonical.quartic N x = b := by
  rw [accepts,program,pass (pass1 i) _ _ (scan_plain _ _ _ _ _),yes,accepts_fast,slow,fallback]
  change (_ ∧ _ ∨ Example.yes b x _ (false,false)) ↔ _
  rw [Example.evaluate,Bool.false_xor,← (quartic_degree hn).1 x]
  exact or_iff_right_of_imp (fun h ↦ (on_unit hn hi h.1).trans h.2)

theorem short (hn : 4096 ≤ N/5) {i : Fin N} (hi : i ∈ left N) (b : Bool)
    (x : Bits (Fin N)) (hx : target i b x) : (graph (program i b) b).Short N x := by
  have e := (accepts_fast x i b).mpr ⟨hx.1,(on_unit hn hi hx.1).symm.trans hx.2⟩
  have w := early (b:=b) (pass1 i) (guard i b) (slow N) ((false,true),0,0)
    (own (program i b)) (scan_plain _ _ _ _ _) e
  rw [scan_length] at w
  exact w

theorem size (hn : 5 ≤ N) [Fintype (R N)] (i : Fin N) (b : Bool) :
    Fintype.card (Node (program i b)) ≤ 8192*N^6 := by
  have h1 : 1 ≤ N^4 := Nat.one_le_pow _ _ (by omega)
  have h2 : N ≤ N^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < N)
      (by decide : 1 ≤ 4)
  have a : (program i b).length + 1 ≤ 7*N^4 := by
    rw [program,List.length_append,scan_length,List.length_cons,slow,List.length_map,
      Example.put_length]
    have h := gate_bound (Canonical.table N)
    omega
  have q : Fintype.card (R N) ≤ 16*N := by
    rw [← Nat.card_eq_fintype_card,Canonical.order_field]
    exact (room hn).trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
  apply (capacity _).trans
  have t := Nat.mul_le_mul a (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left q 2))
  have e : 7*N^4*(4*(16*N)^2) = 7168*N^6 := by ring
  rw [e] at t
  have h6 : 1 ≤ N^6 := Nat.one_le_pow _ _ (by omega)
  omega

/-- An exact acyclic graph with at least one fast extension per assignment
off Y and the three selected coordinates. Both signs use the same row. -/
theorem exact_dag (hn : 4096 ≤ N/5) :
    ∃ i ∈ left N, ∀ b : Bool,
      ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
        (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 8192*N^6 ∧
        (∀ x, G.Accepts x ↔ Canonical.quartic N x = b) ∧
        (∀ x, target i b x → G.Short N x) ∧
        2^N ≤ (Finset.univ.filter (target i b)).card * 2^(N/5+3) := by
  let : _root_.Finite (R N) :=
    Finite.of_injective (Canonical.ordered N).equivFun (Canonical.ordered N).equivFun.injective
  let := Fintype.ofFinite (R N)
  obtain ⟨i,hi,h⟩ := cardinality hn
  refine ⟨i,hi,fun b ↦ ⟨Node (program i b),inferInstance,graph (program i b) b,rank,
    fun _ _ _ e ↦ dag e,size (by omega) i b,exact_iff hn hi b,short hn hi b,h b⟩⟩

end Branching.Program.Paper.Fast
end
