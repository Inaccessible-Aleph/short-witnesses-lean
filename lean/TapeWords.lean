import TapeArithmetic

namespace Branching.Program.TuringSimulation

variable {X : Type} {W : World X} {f g : X → ℕ}

theorem ends (a i : ℕ) : a >>> (i+1) = 0 ↔ a.log2 ≤ i := by
  by_cases h : a = 0
  · subst a
    simp
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _),← Nat.log2_lt h]
  omega

def P.log (p : P W f) : P W (fun x ↦ (f x).log2) := by
  obtain ⟨a,ha⟩ := p.small
  let A (x : X) (i : ℕ) := Min.min i (f x).log2
  have bd : Bounded W f A := ⟨a,fun x i h ↦ (Nat.min_le_left i _).trans (h.trans (ha x))⟩
  have t : P W (fun x ↦ A x (f x)) := by
    refine cycle p ((zero W).eq fun x ↦ by simp [A]) bd fun m hm ↦ ?_
    have h := acc hm bd
    have r := (p.lift (stage_ext (c:=f) (A:=A) hm)).shr (index p).succ
    exact (r.branch h h.succ).eq (fun q ↦ by unfold A; simp only [ends]; split <;> omega)
  exact t.eq fun _ ↦ Nat.min_eq_right (Nat.log2_le_self _)

def P.double (p : P W f) : P W (fun x ↦ 2*f x) :=
  (p.add p).eq fun _ ↦ by omega

def P.timesPow (p : P W f) (q : P W g) (small : Small W (fun x ↦ f x * 2^g x)) :
    P W (fun x ↦ f x * 2^g x) := by
  obtain ⟨b,hb⟩ := small
  let A (x : X) (j : ℕ) := f x * 2^j
  have bd : Bounded W g A := ⟨b,fun x _ h ↦ (Nat.mul_le_mul_left (f x)
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)).trans (hb x)⟩
  refine cycle (A:=A) (c:=g) q (p.eq fun x ↦ by simp [A]) bd fun m hm ↦ ?_
  exact (acc hm bd).double.eq fun _ ↦ by unfold A; rw [pow_succ]; ring

theorem shift_zero {a n : ℕ} (h : a ≤ n) : a >>> n = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (lt_of_le_of_lt h Nat.lt_two_pow_self)

theorem join_xor (z : ℕ) (u v : Bool) (h : z.testBit 0 = (u ^^ v)) :
    2 * (z/2) + (if (if u then 1 else 0) = (if v then 1 else 0) then 0 else 1) = z := by
  rw [Nat.testBit_zero] at h
  cases u <;> cases v <;> simp at h ⊢ <;> omega

theorem xor_step (a b t : ℕ) :
    2 * ((a >>> (t+1)) ^^^ (b >>> (t+1))) +
      (if (if a.testBit t then 1 else 0) = (if b.testBit t then 1 else 0) then 0 else 1)
      = (a >>> t) ^^^ (b >>> t) := by
  rw [Nat.shiftRight_add,Nat.shiftRight_add b,Nat.shiftRight_eq_div_pow _ 1,
    Nat.shiftRight_eq_div_pow _ 1,pow_one,← Nat.xor_div_two]
  have h := Nat.testBit_xor (a >>> t) (b >>> t) 0
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.add_zero] at h
  exact join_xor _ _ _ h

def P.xor (p : P W f) (q : P W g) : P W (fun x ↦ f x ^^^ g x) := by
  let c (x : X) := f x + g x
  have pc : P W c := p.add q
  obtain ⟨d,hd⟩ := pc.small
  let A (x : X) (i : ℕ) := (f x >>> (c x-i)) ^^^ (g x >>> (c x-i))
  have bd : Bounded W c A := by
    refine ⟨d,fun x i _ ↦ le_trans ?_ (hd x)⟩
    have r (a : ℕ) : a >>> (c x-i) ≤ a := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
    have h := Nat.add_le_add (r (f x)) (r (g x))
    unfold A
    have e := Unary.merge_bound (c x) _ _ ((r (f x)).trans (Nat.le_add_right _ (g x)))
      ((r (g x)).trans (Nat.le_add_left _ (f x)))
    rw [Unary.merge_spec _ _ _ ((r (f x)).trans (Nat.le_add_right _ (g x)))
      ((r (g x)).trans (Nat.le_add_left _ (f x)))] at e
    exact e.trans h
  have base : P W (fun x ↦ A x 0) := (zero W).eq fun x ↦ by
    simp [A,c,shift_zero (Nat.le_add_right (f x) (g x)),shift_zero (Nat.le_add_left (g x) (f x))]
  have s : P W (fun x ↦ A x (c x)) := by
    refine cycle pc base bd fun m hm ↦ ?_
    have ext := stage_ext (A:=A) (c:=c) hm
    have k := (pc.lift ext).sub (index pc).succ
    have e := ((p.lift ext).bit k).equal ((q.lift ext).bit k)
    have d1 := e.branch (constant _ 1) (zero _)
    apply ((acc hm bd).double.add d1).eq
    intro u
    have h := u.lt
    have r := xor_step (f u.x) (g u.x) (c u.x - (u.i+1))
    rw [show c u.x - (u.i+1) + 1 = c u.x - u.i by omega] at r
    unfold A
    split_ifs at * <;> omega
  exact s.eq fun _ ↦ by simp [A]

end Branching.Program.TuringSimulation
