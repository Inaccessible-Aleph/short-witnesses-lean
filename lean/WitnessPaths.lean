import WitnessBias

/-!
# Lower estimate for split witness records

A record has two sets of literal words, red and blue. Any compatible pair
can be spliced to an accepting path. Only one particular pair is selected
at each point of Ω. Off Ω the residual test still quantifies over all blue
words. False positives are charged under the original uniform input law.
-/
namespace Branching.Program.Witness

open TraceBias TraceBias.Cube Sample
open scoped Classical
open Lean.Grind

variable {K : Type} {s w m : Nat}

abbrev Word (K : Type) := List (K × Bool)

def Fits (x : Bits K) (u : Word K) : Prop :=
  ∀ p ∈ u, x p.1 = p.2

def support (u : Word K) : List K := u.map Prod.fst

theorem fits_append {x : Bits K} {u v : Word K} :
    Fits x (u ++ v) ↔ Fits x u ∧ Fits x v := by
  simp [Fits]
  grind

theorem transfer {x y : Bits K} {u : Word K} (h : Fits x u)
    (e : ∀ i ∈ support u, y i = x i) : Fits y u := by
  intro p hp
  exact (e p.1 (List.mem_map_of_mem hp)).trans (h p hp)

theorem common {x y : Bits K} {u : Word K} (h : Fits x u)
    (e : Fits y u) (i : K) (hi : i ∈ support u) : y i = x i := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  exact (e p hp).trans (h p hp).symm

/-- The closure property is only used for two paths at the same endpoints. -/
structure Split (K : Type) where
  accepts : Bits K → Prop
  red : Word K → Prop
  blue : Word K → Prop
  splice : ∀ (u v : Word K) (x : Bits K), red u → blue v →
    Fits x u → Fits x v → accepts x
  Ω : Bits K → Prop
  chooseR : Bits K → Word K
  chooseB : Bits K → Word K
  actual : ∀ x, Ω x → red (chooseR x) ∧ Fits x (chooseR x) ∧
    blue (chooseB x) ∧ Fits x (chooseB x)

namespace Split

variable (D : Split K) (P : Parts K)

noncomputable def R (x : Bits K) (a : P.Dir) : Bool :=
  decide (D.Ω x) && clear (support (D.chooseR x)) a.val

noncomputable def G (j : Trial K) (x : Bits K) : Bool :=
  decide (∃ v, D.blue v ∧ Fits x v ∧ clear (support v) j.1 = true ∧
    clear (support v) j.2 = true)

theorem transport (j : Trial K) (x y : Bits K) (e : ∀ i, i ∉ j.1 ++ j.2 → x i = y i)
    (h : D.G j x = true) : D.G j y = true := by
  simp only [G,decide_eq_true_eq,clear] at h ⊢
  obtain ⟨v,hv,fv,h₁,h₂⟩ := h
  exact ⟨v,hv,transfer fv (fun i hi ↦ (e i (fun t ↦
    (List.mem_append.mp t).elim (h₁ i hi) (h₂ i hi))).symm),h₁,h₂⟩

theorem blind (j : Trial K) : Blind (j.1 ++ j.2) (D.G j) := by
  intro x y e
  exact Bool.eq_iff_iff.mpr ⟨D.transport j x y e,
    D.transport j y x (fun i hi ↦ (e i hi).symm)⟩

theorem accepted (j : Trial K) (x : Bits K) (a b : P.Dir)
    (ha : D.R P x a = true) (hb : D.R P x b = true)
    (g : D.G j (P.shifted a b x) = true) : D.accepts (P.shifted a b x) := by
  simp only [R,Bool.and_eq_true,decide_eq_true_eq,clear] at ha hb
  obtain ⟨v,hv,fv,_⟩ := _root_.of_decide_eq_true g
  have r := D.actual x ha.1
  apply D.splice _ v _ r.1 hv _ fv
  apply transfer r.2.1
  intro i hi
  simp [Parts.shifted,turnList,ha.2 i hi,hb.2 i hi]

/-- A marked pair gives the same red word at both ends and the row sets
are disjoint. No assumption on the number of blue paths is used. -/
def Match (x : Bits K) (a b : P.Dir) : Prop :=
  D.Ω x ∧ D.Ω (P.shifted a b x) ∧ (∀ i ∈ a.val, i ∉ b.val) ∧
    D.chooseR x = D.chooseR (P.shifted a b x)

theorem red_on (x : Bits K) (a b : P.Dir) (h : D.Match P x a b) :
    D.R P x a = true ∧ D.R P x b = true := by
  have p := (D.actual x h.1).2.1
  have q := (D.actual _ h.2.1).2.1
  rw [← h.2.2.2] at q
  have t (i : K) (hi : i ∈ support (D.chooseR x)) : i ∉ a.val ∧ i ∉ b.val := by
    have z := common p q i hi
    by_cases ha : i ∈ a.val
    · have hb := h.2.2.1 i ha
      simp [Parts.shifted, turnList, ha, hb] at z
    by_cases hb : i ∈ b.val
    · simp [Parts.shifted, turnList, ha, hb] at z
    exact ⟨ha,hb⟩
  simp only [R,Bool.and_eq_true,clear,decide_eq_true_eq]
  exact ⟨⟨h.1,fun i hi ↦ (t i hi).1⟩,⟨h.1,fun i hi ↦ (t i hi).2⟩⟩

noncomputable def mark (x : Bits K) (a b : P.Dir) : Bool :=
  decide (D.Match P x a b)

noncomputable def passes (x : Bits K) (a b : P.Dir) (j : Trial K) : Bool :=
  D.R P x a && D.R P x b && D.G j (P.shifted a b x)

theorem marked_passes (x : Bits K) (a b : P.Dir) (j : Trial K) :
    Leaf.bit (D.mark P x a b) * Sizes.avoid (support (D.chooseB (P.shifted a b x))) j ≤
      Leaf.bit (D.passes P x a b j) := by
  let v := D.chooseB (P.shifted a b x)
  by_cases h : D.Match P x a b
  · have both := D.red_on P x a b h
    have u := (D.actual _ h.2.1).2.2
    by_cases k : clear (support v) j.1 = true ∧ clear (support v) j.2 = true
    · have g : D.G j (P.shifted a b x) = true :=
        decide_eq_true ⟨v,u.1,u.2,k.1,k.2⟩
      dsimp only [v] at k
      simp [mark,passes,h,Sizes.avoid,both.1,both.2,Leaf.bit,g,k.1,k.2]
    · have z : Sizes.avoid (support v) j = 0 := by
        simp only [Sizes.avoid,Leaf.bit]
        split <;> split <;> simp_all
      rw [z,Rat.mul_zero]
      exact Leaf.bit_pos _
  · simp only [mark,decide_eq_true_eq,Leaf.bit,h,↓reduceIte,Rat.zero_mul]
    split <;> decide

theorem charge (q u t : Bool) (acc : Prop) (ok : q = true → acc) :
    Leaf.bit q - 2 * Leaf.bit (decide (acc ∧ t ≠ u)) ≤
      Leaf.bit q * (Polar.sign u * Polar.sign t) := by
  by_cases z : acc
  · cases q <;> cases u <;> cases t <;> simp [z,Leaf.bit,Polar.sign] <;> decide +kernel
  · have e : q = false := Bool.eq_false_iff.mpr (fun k ↦ z (ok k))
    simp [e,z,Leaf.bit] <;> decide +kernel

variable [Field K]

noncomputable def fp (m : Nat) (b : Bool) (x : Bits K) : Rat :=
  Leaf.bit (decide (D.accepts x ∧ P.output m x ≠ b))

noncomputable def price (m : Nat) (c : Bool) (x : Bits K) (a b : P.Dir)
    (j : Trial K) : Rat :=
  Leaf.bit (D.R P x a) * (Leaf.bit (D.R P x b) *
    kernel P m c (D.G j) (P.shifted a b x) ())

theorem pay (m : Nat) (c : Bool) (x : Bits K) (a b : P.Dir) (j : Trial K) :
    Leaf.bit (D.mark P x a b) * Sizes.avoid (support (D.chooseB (P.shifted a b x))) j -
      2 * D.fp P m c (P.shifted a b x) ≤ D.price P m c x a b j := by
  have h := D.marked_passes P x a b j
  have k : D.passes P x a b j = true → D.accepts (P.shifted a b x) := by
    simp only [passes,Bool.and_eq_true]
    exact fun t ↦ D.accepted P _ _ _ _ t.1.1 t.1.2 t.2
  have g := charge _ c (P.output m (P.shifted a b x)) _ k
  have e (r t : Bool) : Leaf.bit (r && t) = Leaf.bit r * Leaf.bit t := by
    cases r <;> cases t <;> simp [Leaf.bit]
  simp only [passes, e, Rat.mul_assoc] at h g
  simp only [price, kernel, Parts.amplitude, fp]
  have sub {p q : Rat} (d : p ≤ q) (r : Rat) : p - r ≤ q - r := by grind
  exact Rat.le_trans (sub h _) g

variable (L : Sizes P)

/-- A fixed lower bound for the success probability of the blue trial. -/
def chanceB {P : Parts K} (L : Sizes P) := L.probY L.y * L.probZ L.z

omit [Field K] in
theorem guaranteed (v : List K) (h : L.enough v) : chanceB L ≤ L.hit v :=
  product_mono (Sizes.chance_nonneg L.y_len) (Sizes.chance_nonneg L.z_len)
    (chance_mono L.y_len h.1) (chance_mono L.z_len h.2)

def Enough : Prop := ∀ y, D.Ω y → L.enough (support (D.chooseB y))

theorem paid (e : D.Enough P L) (m : Nat) (c : Bool) (x : Bits K) (a b : P.Dir) :
    Leaf.bit (D.mark P x a b) * chanceB L - 2 * D.fp P m c (P.shifted a b x) ≤
      L.V (D.price P m c x a b) := by
  have h := L.V.mono _ _ (D.pay P m c x a b)
  rw [L.V.sub,L.V.scale,L.V_avoid,L.av.const] at h
  refine Rat.le_trans ?_ h
  by_cases q : D.Match P x a b
  · have g := guaranteed P L _ (e _ q.2.1)
    simp only [mark,Leaf.bit,decide_eq_true_eq,q,↓reduceIte,Rat.one_mul]
    grind
  · simp only [mark,Leaf.bit,decide_eq_true_eq,q,↓reduceIte,Rat.zero_mul]
    exact Rat.le_refl

noncomputable def freq : Rat :=
  law P.all fun x ↦ L.A fun a ↦ L.A fun b ↦ Leaf.bit (D.mark P x a b)

noncomputable def error (m : Nat) (c : Bool) : Rat := law P.all (D.fp P m c)

noncomputable def test (m : Nat) (c : Bool) (j : Trial K) : Rat :=
  signed P m c L.A (D.R P) (D.G j)

omit [Field K] in
theorem moved (f : Bits K → Rat) :
    (law P.all fun x ↦ L.A fun a ↦ L.A fun b ↦ f (P.shifted a b x)) =
      law P.all f := by
  have av : IsAverage L.A := rows_avg P L.row_len
  rw [(law_avg _).swap L.A]
  simp only [(law_avg _).swap L.A,P.shifted_preserves _ _ f,av.const]

theorem lower (e : D.Enough P L) (m : Nat) (c : Bool) :
    D.freq P L * chanceB L - 2 * D.error P m c ≤ L.V (D.test P L m c) := by
  have h := (law P.all).mono _ _ (fun x ↦ L.A.mono _ _ (fun a ↦
    L.A.mono _ _ (D.paid P L e m c x a)))
  simp only [Mass.sub, Mass.scale, Mass.right] at h
  rw [moved P L (D.fp P m c)] at h
  simp only [← L.av.swap] at h
  simp only [price,Mass.scale] at h
  exact h

omit [Field K] in
theorem draw_bound (xs : List K) (h : s ≤ xs.length) (f : List K → Rat) (v : Rat)
    (ok : ∀ l, l.Sublist xs → l.length = s → f l ≤ v) :
    draw xs s h f ≤ v := by
  have k : draw xs s h f ≤ draw xs s h (fun _ ↦ v) := by
    simp only [draw,Mass.uniform_eval,size_choices]
    refine Rat.mul_le_mul_of_nonneg_left (count_le _ _ _ ?_)
      (Rat.le_of_lt (Rat.inv_pos.mpr (ways_pos h)))
    intro l hl
    exact ok _ (mem_choices.mp hl).1 (mem_choices.mp hl).2
  rw [(draw_avg _ _).const] at k
  exact k

variable [IsCharP K 2]

theorem upper (period : ∀ x : K, x^(2^m) = x) (lo : 64*2^m ≤ w*w)
    (hi : w ≤ 2^m) (space : w+8*L.s ≤ L.r) (c : Bool) :
    sq (sq (L.V (D.test P L m c))) ≤
      L.rareCost + ((2 : Rat)^((w+31)/32))⁻¹ := by
  refine Rat.le_trans (L.av.fourth _) ?_
  rw [Sizes.V,Mass.pair_eval]
  refine draw_bound _ _ _ _ ?_
  intro y hy ly
  refine draw_bound _ _ _ _ ?_
  intro z hz lz
  exact signed_bound P (s:=L.s) hy hz (by omega) (by omega) period lo hi L.row_len
    c (D.R P) (D.blind (y,z))

/-- Finite matching inequality. The left side uses a frequency averaged
on the *full* input cube. Neither witnesses nor false positives are counted
more than once for a given input and row pair. -/
theorem collision (period : ∀ x : K, x^(2^m) = x) (lo : 64*2^m ≤ w*w)
    (hi : w ≤ 2^m) (space : w+8*L.s ≤ L.r) (c : Bool)
    (e : D.Enough P L) {v : Rat} (vn : 0 ≤ v)
    (small : v ≤ D.freq P L * chanceB L - 2 * D.error P m c) :
    sq (sq v) ≤ L.rareCost + ((2 : Rat)^((w+31)/32))⁻¹ := by
  have h := Rat.le_trans small (D.lower P L e m c)
  exact Rat.le_trans (sq_mono (sq_nonneg _) (sq_mono vn h)) (D.upper P L period lo hi space c)

/-- If every accepted point has the indicated output then no loss term is needed. -/
theorem exact_collision (period : ∀ x : K, x^(2^m) = x) (lo : 64*2^m ≤ w*w)
    (hi : w ≤ 2^m) (space : w+8*L.s ≤ L.r) (c : Bool)
    (e : D.Enough P L) (sound : ∀ x, D.accepts x → P.output m x = c) :
    sq (sq (D.freq P L * chanceB L)) ≤ L.rareCost + ((2 : Rat)^((w+31)/32))⁻¹ := by
  have u : 0 ≤ D.freq P L := (law _).nonneg fun _ ↦
    L.A.nonneg fun _ ↦ L.A.nonneg fun _ ↦ Leaf.bit_pos _
  have z : D.error P m c = 0 := by
    have f (x : Bits K) : D.fp P m c x = 0 := by
      have n : ¬ (D.accepts x ∧ P.output m x ≠ c) := fun t ↦ t.2 (sound x t.1)
      simp [fp,n,Leaf.bit]
    simpa only [error,funext f] using (law P.all).zero
  refine D.collision P L period lo hi space c e (Rat.mul_nonneg u
    (Rat.mul_nonneg (Sizes.chance_nonneg L.y_len) (Sizes.chance_nonneg L.z_len))) ?_
  rw [z]
  grind

end Split
end Branching.Program.Witness
