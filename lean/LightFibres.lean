import LightCoordinates

/-!
# Choosing a section and its remaining coordinates

The hard pool and the set of starts are fixed before the selection rule.
Replacing an ordered certificate is allowed if it determines the old word
on that section. The information cost concerns the choice of coordinates.
-/

/-! ## Changing certificates inside a fiber -/

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {N n m p T t r : ℕ} {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model m p}
  {w : Fin 3 → Fin n ↪ Fin N} {i : Fin 3}

/-- Fill the coordinates of the small cube and leave all other bits as in the base point. -/
def insertBits (e : Fin m ↪ Fin N) (x : W N) (z : W m) : W N :=
  Function.extend e z x

/-- An inserted bit has its original value on the chosen coordinate. -/
theorem insert_at (e : Fin m ↪ Fin N) (x : W N) (z : W m) (j : Fin m) :
    insertBits e x z (e j) = z j := e.injective.extend_apply z x j

/-- An internal change lifts to the corresponding change on the full cube. -/
theorem insert_change (e : Fin m ↪ Fin N) (x : W N) (z : W m)
    (d : Fin t → Fin m) :
    insertBits e x (move (Function.Embedding.refl _) d z) =
      move e d (insertBits e x z) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    change insertBits e x (move _ (Fin.tail d) (Cube.flip (d 0) z)) =
      move e (Fin.tail d) (Cube.flip (e (d 0)) (insertBits e x z))
    rw [ih]
    congr 1
    funext j
    by_cases h : ∃ a, e a = j
    · obtain ⟨a,rfl⟩ := h
      rw [insert_at]
      simp [Cube.flip,insert_at,e.injective.eq_iff]
    rw [insertBits,Function.extend_apply' _ _ _ h]
    have ne : j ≠ e (d 0) := fun eq ↦ h ⟨d 0,eq.symm⟩
    simp [Cube.flip,ne,insertBits,Function.extend_apply' _ _ _ h]

/-- A string on a smaller pool acts through its embedding in the larger pool. -/
theorem pool_move (u : Fin n ↪ Fin N) (e : Fin m ↪ Fin n)
    (d : Fin t → Fin m) (x : W N) :
    move (e.trans u) d x = move u (fun j ↦ e (d j)) x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    exact ih (Fin.tail d) (Cube.flip (u (e (d 0))) x)

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {N n m p T t r : ℕ} {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model m p}
  {w : Fin 3 → Fin n ↪ Fin N} {i : Fin 3}

/-- All points belong to the chosen fiber. Each of its new labels
determines the old one, with no consistency required between fibers. -/
def refinesOn (A : Finset (W N)) (v : W N → ℕ → Word (Fin N))
    (e : Fin m ↪ Fin N) (x : W N) (M : Model m p) : Prop :=
  (∀ z ∈ M.X, insertBits e x z ∈ A) ∧
  ∀ j : Fin p, ∀ z ∈ M.X, ∀ z' ∈ M.X, M.f j z = M.f j z' →
    v (insertBits e x z) j = v (insertBits e x z') j

/-- Code finite ordered classes by words of distinct lengths. -/
def numbered (M : Model m p) (j : Fin m) (z : W m) (a : ℕ) : Word (Fin m) :=
  if h : a < p then List.replicate (M.f ⟨a,h⟩ z) (j,true) else []

/-- Encoding the labels by their numbers preserves the ordering requirement. -/
theorem ordered_numbered (M : Model m p) (j : Fin m) : OrderedLabels M (numbered M j) := by
  intro a z _ z' _
  simp only [numbered,dite_eq_left a.isLt]
  exact ⟨fun h ↦ by rw [h],fun h ↦ by simpa using congrArg List.length h⟩

/-- Each successful restricted string gives a different successful string in the original pool.
-/
theorem lift_success {e : Fin m ↪ Fin n} {x : W N}
    (refine : refinesOn A v (e.trans (w i)) x M)
    (sub : A ⊆ Ω) (j : Fin m) {z : W m} (hz : z ∈ M.X) (c : ℕ → Fin 3) (t : ℕ) :
    (success M.X (numbered M j) c p
      (change (t:=t) (fun _ ↦ Function.Embedding.refl (Fin m))) z i).card ≤
    (success Ω v c p (change (t:=t) w) (insertBits (e.trans (w i)) x z) i).card := by
  refine card_le_card_of_injOn (fun d a ↦ e (d a)) ?_ ?_
  · intro d hd
    simp only [Finset.mem_coe,success,mem_filter,mem_univ,true_and] at hd
    obtain ⟨hd,lab⟩ := hd
    have step : insertBits (e.trans (w i)) x
        (change (t:=t) (fun _ ↦ Function.Embedding.refl _) z i d) =
        change (t:=t) w (insertBits (e.trans (w i)) x z) i (fun j ↦ e (d j)) :=
            (insert_change (e.trans (w i)) x z d).trans (pool_move (w i) e d _)
    apply in_success
    · rw [← step]
      exact sub (refine.1 _ hd)
    intro a ha h
    have eq := (ordered_numbered M j ⟨a,ha⟩ _ hd z hz).mpr (lab a ha h)
    rw [← step]
    exact refine.2 ⟨a,ha⟩ _ hd _ hz eq
  intro d _ d' _ he
  exact funext fun k ↦ e.injective (congrFun he k)

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {N n m p T t r : ℕ} {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model m p}
  {w : Fin 3 → Fin n ↪ Fin N} {i : Fin 3}
open Protection
variable {d y a q : ℝ}

/-- The hypothesis on the tail is averaged over both the input and the site. -/
def lightFibre (M : Model m p) (t : ℕ) (d y : ℝ) : Prop :=
  M.U = univ ∧ 16*M.delta ≤ (t:ℝ)*exp (-(32*y/d^4)) ∧
  av M.X (fun z ↦ ∑ j, loadTail M (y/log 3) z j) ≤ m * exp (-(16*y))

/-- A light tail and a small deficit give entropy at the sample density. -/
theorem lightFibre.income (F : lightFibre M t d y)
    (win : Window d y) (pos : 0 < t) (tm : t ≤ m) :
    exp (-(4*y*(1+8192*d))) * ((t:ℝ)/2) ≤ M.H (log 3) ((t:ℝ)/2/m) := by
  have mp := pos.trans_le tm
  have eq : M.U.card = m := by rw [F.1,card_univ,Fintype.card_fin]
  have nU : 0 < M.U.card := eq.symm ▸ mp
  let θ := (t:ℝ)/2/m
  have top : θ ≤ 1 := by
    unfold θ
    rw [div_le_iff₀ (by positivity : (0:ℝ) < m),one_mul]
    linarith [show (t:ℝ) ≤ m by exact_mod_cast tm]
  have th : 0 < θ := by unfold θ; positivity
  have cash : M.size θ = (t:ℝ)/2 := by
    unfold Model.size θ
    rw [eq];field_simp
  let x := log θ - 32*y/d^4
  have xe : x + 32*y/d^4 = log θ := sub_add_cancel _ _
  have room : x + 32*y/d^4 ≤ 0 := by rw [xe];exact log_nonpos th.le top
  have init : 8*M.delta ≤ M.size (exp x) := by
    unfold x Model.size
    rw [exp_sub,exp_log th,← mul_div_assoc,show (M.U.card:ℝ) * θ = _ from cash]
    have h := F.2.1
    rw [exp_neg,← div_eq_mul_inv] at h
    rw [div_right_comm]
    linarith
  have rare : av M.X (fun z ↦ ∑ j ∈ M.U,loadTail M (y/log 3) z j) ≤
      M.U.card * exp (-(16*y)) := by rw [eq,F.1];exact F.2.2
  have lp : 0 < log 3 := log_pos (by norm_num)
  obtain ⟨l,hl,h⟩ := Window.light_tail M win nU lp room init rare
  have lower := h.trans (Schedule.density_mono M nU lp.le hl.2 room)
  rw [xe,exp_log th,Model.F,cash] at lower
  exact (le_div_iff₀ (by positivity : (0:ℝ) < t/2)).mp lower

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {N n m p T t r : ℕ} {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model m p}
  {w : Fin 3 → Fin n ↪ Fin N} {i : Fin 3}
open Protection
variable {d y a q : ℝ}

/-- All bounds refer to the new certificates on the small cube.
The threshold counts strings in the original pool, without renormalization. -/
structure FibreBound (M : Model m p) (t r : ℕ) (d y a q : ℝ) : Prop where
  light : lightFibre M t d y
  cost : av M.X (squares M) ≤ 8 * ((m:ℝ)*q)^2
  small : 4*(t:ℝ) ≤ m*a
  count : (r:ℝ) ≤ ((m:ℝ)*a/4)^(2*t)
  price : M.delta + 2*p + a*t/log 2 + 24*t*q + 2 <
    exp (-(4*y*(1+8192*d))) * ((t:ℝ)/2)

/-- The return and entropy inequalities preclude a section meeting all the cheap bounds. -/
theorem FibreBound.excludes (F : FibreBound M t r d y a q)
    (win : Window d y) (pos : 0 < t) (ap : 0 < a) (au : a ≤ 1) (qp : 0 ≤ q)
    {e : Fin m ↪ Fin n} {x : W N} (fine : refinesOn A v (e.trans (w i)) x M)
    (sub : A ⊆ Ω)
    (bad : ∀ x ∈ A, Fintype.card (Fin p → Fin 3) ≤
        8 * (univ.filter fun c : Fin p → Fin 3 ↦ scarce Ω v w p t r i x (shade c)).card) :
    False := by
  have tm : t ≤ m := by
    have us := mul_le_mul_of_nonneg_left au (show (0:ℝ) ≤ m by positivity)
    exact_mod_cast (show (t:ℝ) ≤ m by linarith [F.small])
  have mp := pos.trans_le tm
  let j : Fin m := ⟨0,mp⟩
  let u := fun _ : Fin 3 ↦ Function.Embedding.refl (Fin m)
  have localBad (z) (hz : z ∈ M.X) : Fintype.card (Fin p → Fin 3) ≤
      8 * (univ.filter fun c : Fin p → Fin 3 ↦
        scarce M.X (numbered M j) u p t r i z (shade c)).card := by
    refine (bad _ (fine.1 z hz)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt
      (lift_success fine sub j hz (shade c) t) (mem_filter.mp hc).2⟩
  have cash : (Fintype.card (Fin m):ℝ) * ((t:ℝ)/2/m) = t/2 := by
    rw [Fintype.card_fin];field_simp
  have top : (t:ℝ)/2/m ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < m),one_mul]
    linarith [show (t:ℝ) ≤ m by exact_mod_cast tm]
  have all : M.U = univ.map (u i) := by simp [F.light.1,u]
  have cap := (ordered_numbered M j).scarce_cap (Subset.rfl) i u all ap au pos
    (by simpa using tm) (by positivity) top cash (by simpa using F.small)
    (r:=r) (by simpa using F.count) qp (by simpa using F.cost) localBad
  exact F.price.not_ge ((F.light.income win pos tm).trans cap)

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {N n m p T t r : ℕ} {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model m p}
  {w : Fin 3 → Fin n ↪ Fin N} {i : Fin 3}
open Protection
variable {d y a q : ℝ}

/-- The pool and the set of centers have been fixed. All other choices,
including the new order and the density parameter, are local. -/
def lightRestriction (A : Finset (W N)) (v : W N → ℕ → Word (Fin N))
    (u : Fin n ↪ Fin N) (p t r : ℕ) : Prop :=
  ∃ (m : ℕ) (e : Fin m ↪ Fin n) (x : W N) (M : Model m p) (d y a q : ℝ),
    refinesOn A v (e.trans u) x M ∧ Window d y ∧ 0 < a ∧ a ≤ 1 ∧ 0 ≤ q ∧
    FibreBound M t r d y a q

/-- If every large subclass has a suitable restriction, the three returns give signed mass. -/
theorem fibre_returns {Q : Type} {G : Graph (Fin N) Q}
    (target : W N → Prop) (ne : Ω.Nonempty) (pos : ∀ x ∈ Ω, target x)
    (ht : 0 < t) (ok : ∀ c, G.compatible Ω T p v c (change (t:=t) w))
    (all : ∀ i (A : Finset (W N)), A.Nonempty → A ⊆ Ω → Ω.card ≤ 8*A.card →
        lightRestriction A v (w i) p t r) :
    G.signedMass Ω T p t r v w target := by
  let h := fun (i : Fin 3) x (c : Fin p → Fin 3) ↦
    r ≤ (success Ω v (shade c) p (change (t:=t) w) x i).card
  rcases joint_count Ω h with ⟨c,hc⟩|⟨i,large⟩
  · let B := Ω.filter fun x ↦ ∀ i, h i x c
    have bp : (Ω.card:ℝ)/4 ≤ B.card := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
      norm_cast
      convert! hc using 4
    have ret (x) (hx : x ∈ B) (j : Fin 3) := (mem_filter.mp hx).2 j
    have b := signed_of_compatible Ω B v (shade c) (change (t:=t) w) target
      (ok _) (fun y hy ↦ pos y (mem_filter.mp hy).1) (r:=r) ret
    exact ⟨shade c,(sub_le_sub (mul_le_mul_of_nonneg_right bp (by positivity)) (le_refl _)).trans b⟩
  let A := Ω.filter fun x ↦ Fintype.card (Fin p → Fin 3) ≤
    8 * (univ.filter fun c : Fin p → Fin 3 ↦ scarce Ω v w p t r i x (shade c)).card
  have big : Ω.card ≤ 8*A.card := by
    simp only [h,not_le] at large
    unfold A scarce
    convert! large using 4
    congr!
  have ne : A.Nonempty := card_pos.mp (by have := ne.card_pos; omega)
  have sub : A ⊆ Ω := filter_subset _ _
  obtain ⟨m,e,x,M,d,y,a,q,lab,win,ap,au,qp,F⟩ := all i A ne sub big
  exact (F.excludes win ht ap au qp lab sub (fun _ hx ↦ (mem_filter.mp hx).2)).elim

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

/-- The normalization in the count remains that of the full pool. -/
theorem wide_face (hi : 352 ≤ u) (ht : 0 < t)
    (room : 16*(t:ℝ)*u^100 ≤ n) (wide : (n:ℝ) ≤ m*u) :
    4*(t:ℝ) ≤ m*(1/u) ∧
    ((⌈(n:ℝ)/u^3⌉₊:ℝ))^(2*t) ≤ ((m:ℝ)*(1/u)/4)^(2*t) := by
  have lo := return_threshold hi ht room
  have up : 0 < u := by linarith
  have ge : (n:ℝ)*(1/u^2) ≤ m*(1/u) := by field_simp;exact wide.trans_eq (mul_comm _ _)
  exact ⟨lo.1.trans ge,lo.2.trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right ge (by norm_num)) _)⟩

/-- The section entropy pays the repair, disclosure and rounding costs. -/
theorem face_price (F : lightFibre M t ξ y) (win : Window ξ y)
    (ht : 0 < t) (hi : 352 ≤ u) (ub : exp (6*y) ≤ u)
    (few : 2*(k:ℝ)+2 ≤ t/u) :
    M.delta + 2*k + 1/u*t/log 2 + 24*t*(1/u) + 2 <
      exp (-(4*y*(1+8192*ξ))) * ((t:ℝ)/2) := by
  obtain ⟨lp,lh,yp,cap⟩ := win
  have xp : ξ ≤ 1 := by linarith
  have yp' : 128 ≤ y := by
    nlinarith only [mul_le_of_le_one_left (show 0 ≤ y by linarith)
        (pow_le_one₀ lp.le xp (n:=4)),cap]
  have high : (128:ℝ)*exp (5*y) ≤ u := by
    rw [show (6:ℝ)*y = y+5*y by ring,exp_add] at ub
    exact (mul_le_mul_of_nonneg_right (show 128 ≤ exp y by linarith [add_one_le_exp y])
      (exp_pos _).le).trans ub
  have e1 : exp (-(32*y/ξ^4)) ≤ exp (-(5*y)) := by
    rw [exp_le_exp,neg_le_neg_iff,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_of_le_one_right (show 0 ≤ 5*y by linarith)
        (pow_le_one₀ lp.le xp (n:=4)),yp']
  have e2 : exp (-(5*y)) ≤ exp (-(4*y*(1+8192*ξ))) := by
    rw [exp_le_exp,neg_le_neg_iff]
    nlinarith only [mul_le_mul_of_nonneg_left lh (show 0 ≤ y by linarith),yp']
  have up : 0 < u := by linarith
  have pay : (128:ℝ)*(t/u) ≤ t*exp (-(5*y)) := by
    rw [exp_neg]
    field_simp
    exact high
  have logcap : 1/u*t/log 2 ≤ 2*((t:ℝ)/u) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) half_log_two).trans_eq ?_
    ring
  have del := F.2.1.trans (mul_le_mul_of_nonneg_left e1 (by positivity))
  linarith [show t * (1/u) = (t:ℝ)/u by ring, mul_le_mul_of_nonneg_left e2
    (show (0:ℝ) ≤ t by positivity),show (0:ℝ) < t * exp (-(5*y)) by positivity]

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

/-- The same labels and coloring are used for the splices on all three pools.
The orders inside the small cubes may be unrelated. -/
theorem fibre_obstruction (v : W N → ℕ → Word (Fin N)) (ne : A.Nonempty)
    (ok : ∀ c, G.compatible A T k v c (change (t:=t) (threePools N)))
    (pos : ∀ x ∈ A, quartic N x = b)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (hn : 5 ≤ N) (ht : 0 < t) (ub : exp 352 ≤ u)
    (room : 16*(t:ℝ)*u^100 ≤ ((N/5:ℕ):ℝ))
    (cap : deficit N A.card ≤ t) (far : (u^t)^20 ≤ (2:ℝ)^D)
    (few : 2*(k:ℝ)+2 ≤ t/u) :
    ∃ (i : Fin 3) (B : Finset (W N)), B.Nonempty ∧ B ⊆ A ∧ A.card ≤ 8*B.card ∧
    ∀ (m : ℕ) (e : Fin m ↪ Fin (N/5)) (x : W N) (M : Model m k) (ξ y : ℝ),
      refinesOn B v (e.trans (threePools N i)) x M →
      ((N/5:ℕ):ℝ) ≤ m*u → Window ξ y → exp (6*y) ≤ u → lightFibre M t ξ y →
      8 * ((m:ℝ)*(1/u))^2 < av M.X (squares M) := by
  have hi : 352 ≤ u := by linarith [add_one_le_exp 352]
  have up : 0 < u := by linarith
  have hu : 1/u ≤ 1 := (div_le_one up).mpr (by linarith)
  have tm : t ≤ N/5 := by
    have h1 := return_threshold hi ht room
    have cap := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (N/5))
      (show 1/u^2 ≤ 1 from (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith)))
    exact_mod_cast (show (t:ℝ) ≤ ((N/5:ℕ):ℝ) by linarith [h1.1])
  let r := ⌈((N/5:ℕ):ℝ)/u^3⌉₊^(2*t)
  have many : (((N/5:ℕ):ℝ)/u^3)^(2*t) ≤ (r:ℝ) := by
    unfold r;rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  by_contra! h
  apply signed_obstruction G b A ne v hn ht tm ub (by linarith) room cap err far many (p:=k)
  apply fibre_returns _ ne pos ht ok
  intro i B bn bs big
  obtain ⟨m,e,x,M,ξ,y,refine,wide,win,s,F,price⟩ := h i B bn bs big
  have sc := wide_face hi ht room wide
  refine ⟨m,e,x,M,ξ,y,1/u,1/u,refine,win,by positivity,hu,by positivity,F,
    price,sc.1,?_,face_price F win ht hi s few⟩
  unfold r
  rw [Nat.cast_pow]
  exact sc.2

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {N n m p T t r : ℕ} {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model m p}
  {w : Fin 3 → Fin n ↪ Fin N} {i : Fin 3}

/-- Local coordinates of all points with the indicated exterior values. -/
def sectionAt (A : Finset (W N)) (e : Fin m ↪ Fin N) (x : W N) :=
  univ.filter fun z : W m ↦ insertBits e x z ∈ A

/-- Some choice of exterior bits attains the average size of a section. -/
theorem largest_section (ne : A.Nonempty) (e : Fin m ↪ Fin N) :
    ∃ x : W N, (sectionAt A e x).Nonempty ∧
      A.card ≤ 2^(N-m)*(sectionAt A e x).card := by
  let S : Finset (Fin N) := (univ.map e)ᶜ
  let f (x : W N) := fun j : S ↦ x j
  let g (b : S → Bool) := A.filter fun x ↦ f x = b
  obtain ⟨b,_,top⟩ := exists_max_image univ (fun b ↦ (g b).card) univ_nonempty
  have bound : A.card ≤ 2^(N-m)*(g b).card := by
    have h := sum_le_sum top
    have c : Fintype.card (S → Bool) = 2^(N-m) := by
      rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
      simp only [S,card_compl,card_map,card_univ,Fintype.card_fin]
    rw [sum_const,card_univ,c,smul_eq_mul] at h
    refine le_trans (le_of_eq ?_) h
    simpa [g] using (sum_fiberwise A f (fun _ ↦ (1:ℕ))).symm
  have bn : (g b).Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left (ne.card_pos.trans_le bound))
  obtain ⟨x,hx⟩ := bn
  have back {y : W N} (hy : y ∈ g b) : insertBits e x (y ∘ e) = y := by
    funext i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      exact insert_at e x _ j
    rw [insertBits,Function.extend_apply' _ _ _ h]
    have is : i ∈ S := by simpa [S] using h
    exact congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) ⟨i,is⟩
  have inc : (g b).card ≤ (sectionAt A e x).card := by
    refine card_le_card_of_injOn (fun y ↦ y ∘ e) ?_ ?_
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,(back hy).symm ▸ (mem_filter.mp hy).1⟩
    intro y hy z hz he
    exact (back hy).symm.trans ((congrArg (insertBits e x) he).trans (back hz))
  exact ⟨x,card_pos.mp ((card_pos.mpr ⟨x,hx⟩).trans_le inc),bound.trans (Nat.mul_le_mul_left _ inc)⟩

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {N n m p T t r : ℕ} {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model m p}
  {w : Fin 3 → Fin n ↪ Fin N} {i : Fin 3}
variable {P : Model N p} {e : Fin m ↪ Fin N} {x : W N}
  (sub : A ⊆ P.X) (ne : (sectionAt A e x).Nonempty)

/-- Delete the fixed literals, with the same order on the surviving classes. -/
def onSection : Model m p where
  X := sectionAt A e x
  U := univ
  f j z := P.f j (insertBits e x z)
  c j b v := P.c j b (e v)
  ne := ne
  right j z hz v b h := by
    have u := P.right j _ (sub (mem_filter.mp hz).2) (e v) b h
    rwa [insert_at] at u
  later j z hz z' hz' h := by
    obtain ⟨v,b,hv,bad⟩ := P.later j _ (sub (mem_filter.mp hz).2) _
      (sub (mem_filter.mp hz').2) h
    by_cases hv' : ∃ i, e i = v
    · obtain ⟨i,rfl⟩ := hv'
      rw [insert_at] at bad
      exact ⟨i,b,hv,bad⟩
    have hit := P.right j _ (sub (mem_filter.mp hz).2) v b hv
    simp only [insertBits,Function.extend_apply' _ _ _ hv'] at hit bad
    exact (bad hit).elim

/-- The ordered model on a section determines the original labels there. -/
theorem onSection_refines (Z : OrderedLabels P v) :
    refinesOn A v e x (onSection sub ne) := by
  constructor
  · exact fun _ hz ↦ (mem_filter.mp hz).2
  intro j z hz z' hz' eq
  exact (Z j _ (sub (mem_filter.mp hz).2) _ (sub (mem_filter.mp hz').2)).mp eq

/-- Removing fixed literals cannot increase the sum of squared support sizes. -/
theorem onSection_square (z : W m) :
    squares (onSection sub ne) z ≤ squares P (insertBits e x z) := by
  unfold squares
  apply sum_le_sum
  intro j _
  refine pow_le_pow_left₀ ?_ ?_ _
  · unfold supportPrice;positivity
  unfold supportPrice
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn e ?_ e.injective.injOn
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩

/-- Restriction preserves the degree of each surviving site. -/
theorem onSection_degree (z : W m) (a : Fin m) :
    (onSection sub ne).degree z a = P.degree (insertBits e x z) (e a) := by rfl

end Branching.Program.Witness.Graph
end

/-! ## Information needed to choose a restriction -/

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset
open scoped Classical
variable {X J : Type} [Fintype J] {B : Finset X} (Q : Trial B J)

/-- The input is uniform on B. -/
def outputMass (j : J) := (∑ x ∈ B, Q.q x j)/(B.card:ℝ)

/-- Mutual information in bits, including arbitrary private randomization. -/
def information :=
  (∑ x ∈ B, ∑ j, Q.q x j * (log (Q.q x j) - log (Q.outputMass j))) /
    ((B.card:ℝ)*log 2)

/-- This is the joint mass of an event before division by the number of starts. -/
def weight (E : X → J → Prop) := ∑ x ∈ B, ∑ j, if E x j then Q.q x j else 0

/-- The output law is normalized and is positive at all observed values. -/
theorem outputMass_prob (ne : B.Nonempty) :
    (∀ j, 0 ≤ Q.outputMass j) ∧ ∑ j, Q.outputMass j = 1 ∧
      ∀ x ∈ B, ∀ j, 0 < Q.q x j → 0 < Q.outputMass j := by
  have p : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  unfold outputMass
  refine ⟨fun j ↦ div_nonneg (sum_nonneg fun x h ↦ Q.nonneg x h j) p.le,?_,?_⟩
  · rw [← Finset.sum_div,sum_comm]
    simp only [sum_congr rfl (fun x h ↦ Q.norm x h),sum_const,nsmul_eq_mul,mul_one,div_self p.ne']
  intro x hx j h
  exact div_pos (sum_pos' (fun a ha ↦ Q.nonneg a ha j) ⟨x,hx,h⟩) p

/-- A product reference assigning half its mass to the event cells. -/
def doubled (E : X → J → Prop) (u : ℝ) (x : X) (j : J) :=
  if E x j then Q.outputMass j*u/2 else Q.outputMass j/2

/-- The event test against the product of the marginals has bounded total mass. -/
theorem event_dominance (E : X → J → Prop) (ne : B.Nonempty) {u : ℝ}
    (small : ∀ j, ((B.filter fun x ↦ E x j).card:ℝ)*u ≤ B.card) :
    (∑ x ∈ B, ∑ j, Q.doubled E u x j) ≤ B.card := by
  obtain ⟨pos,tot,_⟩ := Q.outputMass_prob ne
  rw [sum_comm]
  have h (j : J) : ∑ x ∈ B, Q.doubled E u x j ≤ (B.card:ℝ)*Q.outputMass j := by
    have est : ∑ x ∈ B, Q.doubled E u x j ≤
        ∑ x ∈ B, ((if E x j then Q.outputMass j*u/2 else 0)+Q.outputMass j/2) := by
      apply sum_le_sum;intro x _
      unfold doubled
      split <;> linarith [pos j]
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at est
    linarith only [est,mul_le_mul_of_nonneg_right (small j) (pos j)]
  refine (sum_le_sum fun j _ ↦ h j).trans_eq ?_
  rw [← mul_sum,tot,mul_one]

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset
open scoped Classical
variable {X J : Type} [Fintype J] {B : Finset X} (Q : Trial B J)

/-- If every fixed choice has a small useful set, the randomized
selector must convey information proportional to its success probability. -/
theorem event_information (E : X → J → Prop) (ne : B.Nonempty) {u : ℝ} (up : 0 < u)
    (small : ∀ j, ((B.filter fun x ↦ E x j).card:ℝ)*u ≤ B.card) :
    Q.weight E * logb 2 u ≤ (B.card:ℝ)*(Q.information+1) := by
  obtain ⟨pos,_,hit⟩ := Q.outputMass_prob ne
  have p : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  have lp : 0 < log 2 := log_pos (by norm_num)
  have term (x : X) (hx : x ∈ B) (j : J) :
      (if E x j then Q.q x j else 0) * log u ≤
        Q.q x j * (log (Q.q x j) - log (Q.outputMass j)) +
        Q.q x j * log 2 + (Q.doubled E u x j - Q.q x j) := by
    have nn : 0 ≤ Q.doubled E u x j := by
      unfold doubled
      have := pos j
      split <;> positivity
    rcases (Q.nonneg x hx j).eq_or_lt with e|e
    · simp [← e,nn]
    have r := hit x hx j e
    have ap : 0 < Q.doubled E u x j := by unfold doubled;split <;> positivity
    have b := tangent e.le nn (fun _ ↦ ap)
    unfold doubled at *
    by_cases ok : E x j
    · simp only [ite_eq_left ok] at b ⊢
      rw [log_div (mul_pos r up).ne' (by norm_num),log_mul r.ne' up.ne'] at b
      linarith
    simp only [ite_eq_right ok] at b ⊢
    rw [log_div r.ne' (by norm_num)] at b
    linarith
  have sums := sum_le_sum (s:=B) fun x h ↦ sum_le_sum (s:=univ) fun j _ ↦ term x h j
  have one : ∑ x ∈ B, ∑ j, Q.q x j = B.card := by
    simp [sum_congr rfl (fun x hx ↦ Q.norm x hx)]
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,one] at sums
  unfold weight information logb
  field_simp
  linarith only [sums,Q.event_dominance E ne small]

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset
open scoped Classical
variable {X J : Type} [Fintype J] {B : Finset X} (Q : Trial B J)

/-- Select one output after specifying an arbitrary large set B' of centers. -/
theorem common_choice (ne : B.Nonempty) {B' : Finset X} (sub : B' ⊆ B)
    (large : B.card ≤ 8*B'.card) (f : X → J → ℝ) (nn : ∀ x j, 0 ≤ f x j)
    {a : ℝ} (ap : 0 < a)
    (cost : 32*(∑ x ∈ B, ∑ j, Q.q x j*f x j) ≤ B.card*a) :
    ∃ j, ∃ C : Finset X, C.Nonempty ∧ C ⊆ B' ∧
      (∀ x ∈ C, f x j ≤ a) ∧
      logb 2 B.card - logb 2 C.card ≤ 11*(Q.information+1) := by
  have p : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  let E (x : X) (j : J) := x ∈ B' ∧ f x j ≤ a
  let inst (x : X) (j : J) : Decidable (E x j) := Classical.propDecidable _
  have hit : (3:ℝ)/32 * B.card ≤ Q.weight E := by
    have term (x) (hx : x ∈ B) (j) :
        (if x ∈ B' then Q.q x j else 0)*a ≤
          (if E x j then Q.q x j else 0)*a + Q.q x j*f x j := by
      have q := Q.nonneg x hx j
      unfold E
      split_ifs with h h' h'
      · linarith [mul_nonneg q (nn x j)]
      · simpa [h] using mul_le_mul_of_nonneg_left
          (le_of_not_ge (fun t ↦ h' ⟨h,t⟩)) q
      · exact (h h'.1).elim
      simpa using mul_nonneg q (nn x j)
    have z := sum_le_sum (s:=B) fun x hx ↦ sum_le_sum (s:=univ) fun j _ ↦ term x hx j
    simp only [sum_add_distrib,← sum_mul] at z
    have eq : (∑ x ∈ B, ∑ j, if x ∈ B' then Q.q x j else 0) = B'.card := by
      simp only [← ite_sum_zero,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
      rw [sum_congr rfl (fun x hx ↦ Q.norm x (sub hx))]
      simp
    rw [eq] at z
    have b : (B.card:ℝ) ≤ 8*B'.card := by exact_mod_cast large
    apply le_of_mul_le_mul_right _ ap
    unfold weight
    linarith only [cost,z,mul_le_mul_of_nonneg_right b ap.le]
  have jp : Nonempty J := by
    obtain ⟨x,hx⟩ := ne
    by_contra! h
    simpa using Q.norm x hx
  let C (j : J) := B.filter fun x ↦ E x j
  obtain ⟨j,_,top⟩ := exists_max_image univ (fun j ↦ (C j).card) univ_nonempty
  have cp : 0 < (C j).card := by
    by_contra! fail
    have none (x) (hx : x ∈ B) (d) : ¬ E x d := by
      intro h
      have k := (card_pos.mpr (show (C d).Nonempty from ⟨x,mem_filter.mpr ⟨hx,h⟩⟩)).trans_le
        (top d (mem_univ _))
      exact k.not_ge fail
    have z : Q.weight E = 0 := by
      apply sum_eq_zero;intro x hx
      exact sum_eq_zero fun d _ ↦ ite_eq_right (none x hx d)
    linarith
  refine ⟨j,C j,card_pos.mp cp,fun _ h ↦ (mem_filter.mp h).2.1,fun _ h ↦ (mem_filter.mp h).2.2,?_⟩
  have cp' : (0:ℝ) < (C j).card := by exact_mod_cast cp
  have est := Q.event_information E ne (div_pos p cp') (fun d ↦
    (mul_le_mul_of_nonneg_right (show ((C d).card:ℝ) ≤ (C j).card by
      exact_mod_cast top d (mem_univ _)) (div_pos p cp').le).trans_eq (mul_div_cancel₀ _ cp'.ne'))
  have pos : 0 ≤ logb 2 ((B.card:ℝ) / (C j).card) :=
    logb_nonneg (by norm_num) ((one_le_div cp').mpr
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))))
  rw [← logb_div p.ne' cp'.ne']
  apply le_of_mul_le_mul_left _ p
  linarith only [est,mul_le_mul_of_nonneg_right hit pos,mul_nonneg p.le pos]

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy History Real Partition ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {N n m p T t r : ℕ} {A Ω : Finset (W N)}
  {v : W N → ℕ → Word (Fin N)} {M : Model m p}
  {w : Fin 3 → Fin n ↪ Fin N} {i : Fin 3}
variable {P : Model N p} {e : Fin m ↪ Fin N} {x : W N}
  (sub : A ⊆ P.X) (ne : (sectionAt A e x).Nonempty)

open Protection

/-- Fraction of sites above threshold, measured on the original input. -/
def fractionOver (P : Model N p) (e : Fin m ↪ Fin N) (y : ℝ) (x : W N) :=
  (∑ j, loadTail P (y/log 3) x (e j))/(m:ℝ)

/-- The fraction of sites above the threshold is nonnegative. -/
theorem fraction_nonneg (P : Model N p) (e : Fin m ↪ Fin N) (y : ℝ) (x : W N) :
    0 ≤ fractionOver P e y x :=
  div_nonneg (sum_nonneg fun _ _ ↦ by unfold loadTail; split <;> norm_num) (by positivity)

/-- The size estimate for a section bounds its deficit by that of the larger set. -/
theorem onSection_deficit (small : A.card ≤ 2^(N-m)*(sectionAt A e x).card)
    (ap : A.Nonempty) :
    (onSection sub ne).delta ≤ N - bits A := by
  have mn : m ≤ N := by simpa using Fintype.card_le_of_injective e e.injective
  have le : (A.card:ℝ) ≤ (2:ℝ)^(N-m)*(sectionAt A e x).card := by exact_mod_cast small
  have u := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast ap.card_pos : (0:ℝ) < A.card) le
  have np : (0:ℝ) < (sectionAt A e x).card := by exact_mod_cast ne.card_pos
  rw [logb_mul (by positivity) np.ne',logb_pow,
      show logb 2 2 = 1 from div_self (log_pos (by norm_num : (1:ℝ)<2)).ne',
    mul_one,Nat.cast_sub mn] at u
  change (m:ℝ) - logb 2 (sectionAt A e x).card ≤ (N:ℝ) - logb 2 A.card
  linarith

/-- A small deficit and a bound on the fraction of heavy sites give a light section. -/
theorem onSection_light (small : A.card ≤ 2^(N-m)*(sectionAt A e x).card) (ap : A.Nonempty)
    (mp : 0 < m) {d y : ℝ}
    (size : 16*(N-bits A) ≤ (t:ℝ)*exp (-(32*y/d^4)))
    (each : ∀ z ∈ A, fractionOver P e y z ≤ exp (-(16*y))) :
    lightFibre (onSection sub ne) t d y := by
  refine ⟨rfl,le_trans (mul_le_mul_of_nonneg_left
    (onSection_deficit sub ne small ap) (by norm_num)) size,?_⟩
  apply av_bound (onSection sub ne).ne
  intro z hz
  have u := each _ (mem_filter.mp hz).2
  rw [fractionOver,div_le_iff₀ (by positivity : (0:ℝ) < m),mul_comm (exp _)] at u
  exact u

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

/-- The failing pool and failing set of centers are uniform over all
recertifications, all sizes and all local tail parameters. -/
theorem endpoint_fibres [Fintype Q] (ne : L.Nonempty) (hp : 0 < p)
    (hn : 5 ≤ N) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (ht : 0 < t) (ub : exp 352 ≤ u) (room : 16*(t:ℝ)*u^100 ≤ ((N/5:ℕ):ℝ))
    (cap : deficit N L.card + p*S ≤ t) (far : (u^t)^20 ≤ (2:ℝ)^D) :
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∀ (k : ℕ) (g : ℕ → ℕ) (v : W N → ℕ → Word (Fin N)), 2*(k:ℝ)+2 ≤ t/u →
    (∀ j < p, g j < k) →
    (∀ c, (fun x ↦ v x ∘ g) = P.word ∨ G.mixed P.domain (fun x ↦ v x ∘ g) (c ∘ g)
      (change (t:=t) (threePools N)) G.source P.lengths P.endpoints) →
    ∃ (i : Fin 3) (B : Finset (W N)), B.Nonempty ∧ B ⊆ P.domain ∧ P.domain.card ≤ 8*B.card ∧
    ∀ (m : ℕ) (e : Fin m ↪ Fin (N/5)) (x : W N) (M : Model m k) (ξ y : ℝ),
      refinesOn B v (e.trans (threePools N i)) x M →
      ((N/5:ℕ):ℝ) ≤ m*u → Window ξ y → exp (6*y) ≤ u → lightFibre M t ξ y →
      8 * ((m:ℝ)*(1/u))^2 < av M.X (squares M) := by
  obtain ⟨P,sz⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) hp
  refine ⟨P,sz,?_⟩
  intro k g v few inside rel
  exact fibre_obstruction v P.nonempty
    (fun c ↦ group_compatible inside (partition_compatible P (rel c)))
    (fun _ hx ↦ (ok _ (P.sub hx)).1) err hn ht ub room
    ((endpoint_loss ne P space sz).trans cap) far few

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

/-- Information obstruction on the original endpoint class, in bits.
The selector's output can be any random set, using a fixed enumeration of its sites. -/
theorem joint_restriction (P : Partition G L T p)
    (hn : 5 ≤ N) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (ht : 0 < t) (ub : exp 352 ≤ u) (room : 16*(t:ℝ)*u^100 ≤ ((N/5:ℕ):ℝ))
    (cap : deficit N P.domain.card ≤ t) (far : (u^t)^20 ≤ (2:ℝ)^D)
    (few : 2*(p:ℝ)+2 ≤ t/u)
    (cheap : (((T+p-1)/p:ℕ):ℝ)*T ≤ (((N/5:ℕ):ℝ)/u^2)^2) :
    ∃ (i : Fin 3) (B : Finset (W N)), B.Nonempty ∧ B ⊆ P.domain ∧ P.domain.card ≤ 8*B.card ∧
    (∀ (m : ℕ) (e : Fin m ↪ Fin (N/5)) (x : W N) (M : Model m p) (ξ y : ℝ),
      refinesOn B P.word (e.trans (threePools N i)) x M →
      ((N/5:ℕ):ℝ) ≤ m*u → Window ξ y → exp (6*y) ≤ u → lightFibre M t ξ y →
      8 * ((m:ℝ)*(1/u))^2 < av M.X (squares M)) ∧
    ∀ (J : Type) [Fintype J] (Z : Trial P.domain J)
      (m : J → ℕ) (e : ∀ j, Fin (m j) ↪ Fin (N/5)) (ξ y : ℝ),
      (∀ j, ((N/5:ℕ):ℝ) ≤ m j*u) → Window ξ y → exp (6*y) ≤ u →
      32*(∑ x ∈ P.domain, ∑ j, Z.q x j *
         fractionOver (originalLines P) ((e j).trans (threePools N i)) y x)
          ≤ P.domain.card * exp (-(16*y)) →
      (t:ℝ)*exp (-(32*y/ξ^4)) <
        16*(deficit N P.domain.card + 11*(Z.information+1)) := by
  obtain ⟨i,B,ne,sub,large,fail⟩ := fibre_obstruction P.word P.nonempty
    (fun _ ↦ partition_compatible P (Or.inl rfl)) (fun _ hx ↦ (ok _ (P.sub hx)).1)
    err hn ht ub room cap far few
  refine ⟨i,B,ne,sub,large,fail,?_⟩
  intro J _ Z m e ξ y wide win cost tail
  obtain ⟨j,C,cn,cs,each,loss⟩ := Z.common_choice P.nonempty sub large
    (fun x j ↦ fractionOver (originalLines P) ((e j).trans (threePools N i)) y x)
    (fun x j ↦ fraction_nonneg _ _ _ _) (exp_pos _) tail
  let E := (e j).trans (threePools N i)
  obtain ⟨x,nz,sz⟩ := largest_section cn E
  have use : C ⊆ (originalLines P).X := cs.trans sub
  let M := onSection use nz
  have inside : OrderedLabels (originalLines P) P.word :=
    fun j _ hx _ hy ↦ P.label_eq univ P.nonempty (Subset.refl _) j hx hy
  have fine : refinesOn B P.word E x M := ⟨fun _ hz ↦ cs (mem_filter.mp hz).2,
    (onSection_refines use nz inside).2⟩
  have up : 0 < u := (exp_pos _).trans_le ub
  have mp : 0 < m j := by
    by_contra! bad
    have z := wide j
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,zero_mul] at z
    have z' : N/5 ≤ 0 := by exact_mod_cast z
    omega
  by_contra! h
  have all : lightFibre M t ξ y := by
    refine onSection_light use nz sz cn mp ?_ each
    unfold deficit at h
    unfold bits
    linarith only [loss,h]
  apply (fail _ (e j) x M _ _ fine (wide j) win cost all).not_ge
  apply av_bound M.ne
  intro z hz
  refine (onSection_square use nz z).trans ((original_prices P (use (mem_filter.mp hz).2)).trans
    (cheap.trans ?_))
  have comp : ((N/5:ℕ):ℝ) / u^2 ≤ m j * (1/u) := by
    field_simp
    simpa [mul_comm] using wide j
  have pw := pow_le_pow_left₀ (by positivity) comp 2
  exact pw.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

end Branching.Program.SuperlinearTime
end
