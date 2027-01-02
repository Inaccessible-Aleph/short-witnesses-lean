import TensorContraction

/-!
# Two shifts and a random sample of rows

The two messages share the full center. Cauchy–Schwarz eliminates one
message in each direction, leaving the mixed sign. A separate multiplier
can inspect every bit outside a list of row positions sampled with
replacement. Flipping the sampled positions removes the multiplier and
reduces the estimate to the moment of the original row characters.
-/

noncomputable section
namespace Branching.ThreeReturns
open Finset Real TraceBias Mixture Walk Program.ClockEntropy
open scoped Classical
variable {A B I J X : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J] [Fintype X]
  {n t h : ℕ}

/-! ## Two contractions and the row test -/

/-- A rectangle may use Hilbert space messages. Only their pointwise norms enter. -/
theorem vector_rectangle (f : A → J → ℝ) (g : B → J → ℝ) (k : A → B → ℝ)
    (hf : ∀ a, energy (f a) ≤ 1) (hg : ∀ b, energy (g b) ≤ 1) :
    (avg fun a ↦ avg fun b ↦ pairing (g b) (f a) * k a b)^4 ≤
      avg fun a ↦ avg fun d ↦ avg fun b ↦ avg fun e ↦
        k a b * k d b * (k a e * k d e) := by
  have c := vector_cut g (fun a b j ↦ f a j * k a b) hg
  have e (a d b) : pairing (fun j ↦ f a j * k a b) (fun j ↦ f d j * k d b) =
      pairing (f a) (f d) * (k a b * k d b) := by
    unfold pairing
    rw [sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  have z (a b) : pairing (g b) (fun j ↦ f a j * k a b) = pairing (g b) (f a) * k a b := by
    simp only [pairing,sum_mul,mul_assoc]
  simp only [z,e,avg_mul] at c
  rw [show 4 = 2*2 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (_root_.sq_nonneg _) c 2).trans ((square_le_avg _).trans ?_)
  refine avg_mono fun a ↦ (square_le_avg _).trans (avg_mono fun d ↦ ?_)
  rw [mul_pow,← avg_square (fun b ↦ k a b * k d b)]
  exact mul_le_of_le_one_left (_root_.sq_nonneg _) (pairing_unit (hf a) (hf d))

/-- Sampling with replacement multiplies the one-draw means. -/
theorem product_draws (v : I → ℝ) (h : ℕ) :
    (avg fun z : Fin h → I ↦ ∏ j, v (z j)) = (avg v)^h := by
  simp only [avg_eq,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow]
  rw [← Fintype.prod_sum (fun _ : Fin h ↦ v)]
  simp

omit [Fintype I] in
/-- Average over flips at the sampled sites. For signs this selects the
samples on which every row character is positive.
The multiplier can inspect all bits except those sampled. -/
theorem filter_rows (w : I ↪ X) (F : Bits X → ℝ) (V : Bits X → I → ℝ)
    (act : ∀ i x, F (Cube.flip (w i) x) = F x * V x i)
    (st : ∀ i x, V (Cube.flip (w i) x) = V x)
    (z : Fin h → I) (g : Bits X → ℝ)
    (hs : ∀ j x, g (Cube.flip (w (z j)) x) = g x)
    (S : Finset (Fin h)) :
    avg (fun x ↦ F x * g x) =
      avg (fun x ↦ F x * g x * ∏ j ∈ S, ((1 + V x (z j)) / 2)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let a (x) := F x * g x * ∏ d ∈ s, ((1 + V x (z d)) / 2)
    let e := Function.Involutive.toPerm _ (Cube.flip_flip (w (z j)))
    have step (x) : a (e x) = a x * V x (z j) := by
      change a (Cube.flip (w (z j)) x) = _
      unfold a
      rw [act,hs,st]
      ring
    rw [ih]
    calc
      _ = (avg a + avg (fun x ↦ a (e x))) / 2 := by
        rw [show avg (fun x ↦ a (e x)) = avg a from av_relabel e a]
        change avg a = _
        ring
      _ = _ := by
        rw [← avg_add,div_eq_mul_inv,← avg_factor]
        refine avg_congr fun x ↦ ?_
        rw [step,prod_insert hj]
        unfold a
        ring

/-- A bounded multiplier that is insensitive on the sampled rows
can contribute only through the upper tail of the row average. -/
theorem sampled_rows [Nonempty I] (w : I ↪ X)
    (F : Bits X → ℝ) (V : Bits X → I → ℝ) (g : (Fin h → I) → Bits X → ℝ)
    (sg : ∀ i x, V x i ^ 2 = 1)
    (act : ∀ i x, F (Cube.flip (w i) x) = F x * V x i)
    (st : ∀ i x, V (Cube.flip (w i) x) = V x)
    (hs : ∀ z j x, g z (Cube.flip (w (z j)) x) = g z x)
    (cap : ∀ z x, F x * g z x ≤ 1) (t : ℕ) :
    (avg fun x ↦ avg fun z ↦ F x * g z x) ≤
      (3/4)^h + 2^(4*t) * avg (fun x ↦ (avg (V x))^(4*t)) := by
  let L (x) (i) := (1 + V x i)/2
  have pos (x i) : 0 ≤ L x i := by
    unfold L
    nlinarith [sg i x, _root_.sq_nonneg (1 + V x i)]
  have h1 (z) : (avg fun x ↦ F x * g z x) ≤
      avg (fun x ↦ ∏ j, L x (z j)) := by
    rw [filter_rows w F V act st z (g z) (hs z) univ]
    exact avg_mono fun x ↦ mul_le_of_le_one_left
      (prod_nonneg fun j _ ↦ pos x (z j)) (cap z x)
  rw [avg_swap]
  refine (avg_mono h1).trans ?_
  rw [avg_swap,← avg_mul,← avg_const (A := Bits X) ((3/4:ℝ)^h),← avg_add]
  refine avg_mono fun x ↦ ?_
  rw [product_draws]
  have m : avg (L x) = (1+avg (V x))/2 := by
    simp only [L,div_eq_mul_inv,avg_factor,avg_add,avg_const]
  have top : avg (L x) ≤ 1 := by
    apply avg_bound
    intro i
    unfold L
    nlinarith [sg i x,_root_.sq_nonneg (1-V x i)]
  have p : 0 ≤ avg (L x) := by
    rw [avg_eq]
    exact div_nonneg (sum_nonneg fun i _ ↦ pos x i) (Nat.cast_nonneg _)
  rw [← mul_pow]
  by_cases a : avg (V x) ≤ 1/2
  · refine le_add_of_le_of_nonneg (pow_le_pow_left₀ p (by linarith) _)
      (Even.pow_nonneg (by exact Even.mul_right ⟨2,rfl⟩ t) _)
  · refine le_add_of_nonneg_of_le (by positivity)
      ((pow_le_one₀ p top).trans (one_le_pow₀ (by linarith)))

/-! ## The two shifts -/

/-- A center and two independent address strings in the first two pools. -/
def slide (w : Fin 3 → I ↪ X) (x : Bits X) (a b : Fin t → I) :=
  move (w 1) b (move (w 0) a x)

omit [Fintype I] [Fintype X] in
/-- We use the same center for the forward and the reverse description. -/
theorem slide_inv (w : Fin 3 → I ↪ X) (x : Bits X) (a b : Fin t → I) :
    slide w (slide w x a b) a b = x := by
  unfold slide
  rw [move_comm (w 0) (w 1) a b, move_twice, move_twice]

omit [Fintype I] in
/-- Uniform weights are unchanged by translating the center. -/
theorem slide_mean (w : Fin 3 → I ↪ X) (a b : Fin t → I) (f : Bits X → ℝ) :
    avg f = avg (fun x ↦ f (slide w x a b)) := by
  let e := ((move_twice (w 0) a).toPerm _).trans ((move_twice (w 1) b).toPerm _)
  exact (av_relabel e f).symm

/-- The four entries left after contracting the two messages. -/
def boxProduct (w : Fin 3 → I ↪ X) (s : Bits X → ℝ) (x : Bits X) (a d b e : Fin t → I) :=
  s (slide w x a b) * s (slide w x d b) * (s (slide w x a e) * s (slide w x d e))

omit [Fintype I] [Fintype X] in
/-- An ignored variable is also ignored by the product of all four translates. -/
theorem boxProduct_flip (w : Fin 3 → I ↪ X) (s : Bits X → ℝ)
    (i : X) (hs : ∀ y, s (Cube.flip i y) = s y) (x : Bits X) (a d b e : Fin t → I) :
    boxProduct w s (Cube.flip i x) a d b e = boxProduct w s x a d b e := by
  simp only [boxProduct,slide,move_flip,hs]

omit [Fintype I] [Fintype X] in
/-- Multiplicativity permits a separate bound on the factor that ignores the sample. -/
theorem boxProduct_mul (w : Fin 3 → I ↪ X) (s f : Bits X → ℝ)
    (x : Bits X) (a d b e : Fin t → I) :
    boxProduct w (fun y ↦ s y * f y) x a d b e =
      boxProduct w s x a d b e * boxProduct w f x a d b e := by
  unfold boxProduct
  ring

/-- Swap a pair of consecutive independent variables with an outer one. -/
theorem avg_two (f : A → B → J → ℝ) :
    (avg fun a ↦ avg fun b ↦ avg (f a b)) =
      avg (fun j ↦ avg fun a ↦ avg fun b ↦ f a b j) := by
  rw [avg_swap (A:=J) (B:=A)]
  exact avg_congr fun _ ↦ avg_swap _

/-- Swap a quadruple of independent words with a conditioning variable. -/
theorem avg_four (f : A → A → A → A → B → ℝ) :
    (avg fun a ↦ avg fun d ↦ avg fun b ↦ avg fun e ↦ avg (f a d b e)) =
      avg (fun z ↦ avg fun a ↦ avg fun d ↦ avg fun b ↦ avg fun e ↦ f a d b e z) := by
  rw [avg_swap (A:=B) (B:=A)]
  exact avg_congr fun _ ↦ avg_out _

/-- Move to the common center and eliminate the messages. -/
theorem two_messages (w : Fin 3 → I ↪ X) (s : Bits X → ℝ)
    (f g : Bits X → (Fin t → I) → J → ℝ)
    (hf : ∀ v a, energy (f v a) ≤ 1) (hg : ∀ v b, energy (g v b) ≤ 1) :
    (avg fun x ↦ avg fun a ↦ avg fun b ↦
      pairing (g (slide w x a b) b) (f (slide w x a b) a) * s x)^4 ≤
      avg fun a : Fin t → I ↦ avg fun d ↦ avg fun b ↦ avg fun e ↦
        avg (fun x ↦ boxProduct w s x a d b e) := by
  rw [← avg_two,avg_four]
  have tr (a b : Fin t → I) :
      (avg fun x ↦ pairing (g (slide w x a b) b) (f (slide w x a b) a) * s x) =
       avg (fun v ↦ pairing (g v b) (f v a) * s (slide w v a b)) := by
    rw [slide_mean w a b]
    simp only [slide_inv]
  simp_rw [tr]
  rw [avg_two]
  exact (fourth_le_avg _).trans (avg_mono fun v ↦
    vector_rectangle (f v) (g v) (fun a b ↦ s (slide w v a b)) (hf v) (hg v))

/-- The sampled test is inside the sign average. In particular it need not
factor through either of the two messages. -/
theorem sampled_test (w : Fin 3 → I ↪ X) (s : Bits X → ℝ)
    (B : (Fin h → I) → Bits X → ℝ)
    (f g : Bits X → (Fin t → I) → J → ℝ)
    (hf : ∀ v a, energy (f v a) ≤ 1) (hg : ∀ v b, energy (g v b) ≤ 1) :
    (avg fun x ↦ (avg fun a ↦ avg fun b ↦
        pairing (g (slide w x a b) b) (f (slide w x a b) a)) *
        (s x * avg (fun z ↦ B z x)))^4 ≤
      avg fun a : Fin t → I ↦ avg fun d ↦ avg fun b ↦ avg fun e ↦
        avg fun x ↦ avg (fun z ↦ boxProduct w s x a d b e * boxProduct w (B z) x a d b e) := by
  simp_rw [avg_swap (A:=Bits X) (B:=Fin h → I)]
  rw [avg_four]
  have aux (u c : ℝ) (x : Bits X) :
      u * (c * avg (fun z ↦ B z x)) = avg (fun z ↦ u * (c * B z x)) := by
    simp only [avg_mul]
  simp_rw [aux]
  rw [avg_swap]
  refine (fourth_le_avg _).trans (avg_mono fun z ↦ ?_)
  refine le_trans ?_ ((two_messages w (fun x ↦ s x * B z x) f g hf hg).trans_eq ?_)
  · simp only [avg_factor]
    exact le_rfl
  · simp only [boxProduct_mul]

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.Program.Family.Pools
open TraceBias TraceBias.Block Finset ThreeReturns ThreeReturns.Walk Witness.Graph Mixture
open scoped Classical
variable {K J : Type} [Field K] [CharP K 2] [Fintype J] {N n t h : ℕ} {C : Chart N K}
    (W : Pools C n) (per : ∀ x : K, x^(2^degree N) = x)

/-! ## The quartic on the original coordinates -/

include per in
/-- Averaging the two-prefix product against a test missing a list of row bits. -/
theorem sampled_product [Nonempty (Fin n)]
    (u : Bool) (a d b e : Fin (2*t) → Fin n)
    (B : (Fin h → Fin n) → Bits (Fin N) → ℝ)
    (st : ∀ z j y, B z (Cube.flip (W.w 2 (z j)) y) = B z y)
    (cap : ∀ z y, B z y ^ 2 ≤ 1) :
    (avg fun x ↦ avg fun z ↦ boxProduct W.w (targetSign C u) x a d b e *
        boxProduct W.w (B z) x a d b e) ≤
        (3/4)^h + 2^(4*t) * rowBias W.w (targetSign C u) a d b e := by
  let w := Pole.weight (W.paired 0 a d) (W.paired 1 b e)
  let V (x : Bits (Fin N)) (i : Fin n) := parity (C.rowBit w x (C.point (W.w 2 i)))
  have m (x) : boxProduct W.w (targetSign C u) x a d b e = C.mixedSign w x := by
    have v := W.mixed_corners per u a d b e a (move (W.w 2) a x)
    unfold corners translate at v
    dsimp only at v
    rw [move_twice (W.w 2) a x] at v
    refine Eq.trans ?_ v
    unfold boxProduct slide
    ring
  have eq : rowBias W.w (targetSign C u) a d b e =
      avg fun x ↦ (avg (V x))^(4*t) := by
    rw [W.row_identity per]
    refine avg_ext fun x ↦ ?_
    rw [avg_eq,Fintype.card_fin,div_pow,← W.row_set,
      sum_image (g:=fun j ↦ C.point (W.w 2 j)) (C.inj.comp (W.w 2).injective).injOn]
  simp_rw [eq,m]
  refine le_trans ?_ ((sampled_rows (W.w 2) (C.mixedSign w) V
    (fun z x ↦ boxProduct W.w (B z) x a d b e)
    (fun i x ↦ parity_squared _) (fun i x ↦ C.mixed_move per w x (W.rows i))
    (fun i x ↦ by unfold V; rw [C.row_invariant w x (W.rows i)])
    (fun z j x ↦ boxProduct_flip W.w _ _ (st z j) _ _ _ _ _) ?_ t).trans ?_)
  · exact le_of_eq (avg_ext fun _ ↦ rfl)
  swap
  · exact le_of_eq (congrArg (fun r : ℝ ↦ (3/4)^h + 2^(4*t)*r) (avg_ext fun _ ↦ rfl))
  intro z x
  have z1 : (C.mixedSign w x * boxProduct W.w (B z) x a d b e)^2 ≤ 1 :=
    small_product (parity_squared _).le (small_product
      (small_product (cap z _) (cap z _)) (small_product (cap z _) (cap z _)))
  exact le_of_not_gt fun gt ↦ (not_lt_of_ge z1) (one_lt_pow₀ gt (by decide))

include per in
/-- The constant term comes from the sample. The second term includes both
possibilities that the two copies of a prefix direction coincide. -/
theorem sampled_cancellation (hn : 5 ≤ N) (ht : 0 < t) (tn : t ≤ n)
    (u : Bool) (B : (Fin h → Fin n) → Bits (Fin N) → ℝ)
    (st : ∀ z j y, B z (Cube.flip (W.w 2 (z j)) y) = B z y)
    (cap : ∀ z y, B z y ^ 2 ≤ 1)
    (f g : Bits (Fin N) → (Fin (2*t) → Fin n) → J → ℝ)
    (hf : ∀ v a, energy (f v a) ≤ 1) (hg : ∀ v b, energy (g v b) ≤ 1) :
    (avg fun x ↦ (avg fun a ↦ avg fun b ↦
      pairing (g (slide W.w x a b) b) (f (slide W.w x a b) a)) *
      (targetSign C u x * avg (fun z ↦ B z x)))^4 ≤
      (3/4)^h + 2^(4*t) * (3 * momentBound n t) := by
  have np := ht.trans_le tn
  have : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  refine le_trans ?_ ((sampled_test W.w (targetSign C u) B f g hf hg).trans ?_)
  · exact le_of_eq (congrArg (fun r : ℝ ↦ r^4) (avg_ext fun x ↦
      congrArg₂ (· * ·) (avg_ext fun a ↦ avg_ext fun b ↦ rfl)
        (congrArg (targetSign C u x * ·) (avg_ext fun z ↦ rfl))))
  have m := fun (a d b e : Fin (2*t) → Fin n) ↦
    (W.sampled_product per u a d b e B st cap).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (W.all_rows per hn ht tn u a d b e) (show (0:ℝ) ≤ 2^(4*t) by positivity)) ((3/4:ℝ)^h))
  refine le_trans ?_ ((avg_mono fun a ↦ avg_mono fun d ↦ avg_mono fun b ↦ avg_mono fun e ↦
    m a d b e).trans ?_)
  · exact le_of_eq (avg_ext fun a ↦ avg_ext fun d ↦ avg_ext fun b ↦ avg_ext fun e ↦
      avg_ext fun x ↦ avg_ext fun z ↦ rfl)
  simp only [avg_add,avg_const,avg_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have p₀ := coincidence (W.w 0) ht np
  have p₁ := coincidence (W.w 1) ht np
  linarith only [p₀,p₁]

end Branching.Program.Family.Pools
end
