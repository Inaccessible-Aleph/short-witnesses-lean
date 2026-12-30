import TapePrimitives

namespace Branching.Program.TuringSimulation

variable {X : Type} {W : World X} {c : X → ℕ} {A : X → ℕ → ℕ} {m : ℕ}

def frame (s : Store) (m a k i : ℕ) := put (put (put s m a) (m+1) k) (m+2) i

structure Stage (W : World X) (c : X → ℕ) (A : X → ℕ → ℕ) (m : ℕ) where
  x : X
  i : ℕ
  lt : i < c x
  s : Store
  ok : Ready W m x s

def stage (W : World X) (c : X → ℕ) (A : X → ℕ → ℕ) (m : ℕ) :
    World (Stage W c A m) where
  input q := W.input q.x
  base := m+3
  pos := by omega
  bank q := frame q.s m (A q.x q.i) (c q.x-q.i) q.i

theorem stage_ext (h : W.base ≤ m) :
    Ext (stage W c A m) W (fun q ↦ q.x) := by
  refine ⟨fun _ ↦ rfl,by simp [stage]; omega,fun q j a b ↦ ?_⟩
  change frame q.s m (A q.x q.i) (c q.x-q.i) q.i j = _
  unfold frame
  rw [away _ _ (by omega),away _ _ (by omega),away _ _ (by omega)]
  exact q.ok.fixed _ a b

def index (p : P W c) : P (stage W c A m) (fun q ↦ q.i) := by
  obtain ⟨d,h⟩ := p.small
  exact reg (j:=m+2) (by omega) (by simp [stage]) (fun _ ↦ here ..)
    ⟨d,fun q ↦ q.lt.le.trans (h q.x)⟩

def Bounded (W : World X) (c : X → ℕ) (A : X → ℕ → ℕ) :=
  { b : Budget // ∀ x i, i ≤ c x → A x i ≤ b (W.input x).n }

def acc (h : W.base ≤ m) (b : Bounded W c A) :
    P (stage W c A m) (fun q ↦ A q.x q.i) := by
  obtain ⟨d,t⟩ := b
  have := W.pos
  exact reg (j:=m) (by omega) (by simp [stage]) (by simp [stage,frame,put])
    ⟨d,fun q ↦ t q.x q.i q.lt.le⟩

def advance (m : ℕ) :=
  clear m ;;ₕ send (m+3) m ;;ₕ down (m+1) ;;ₕ up (m+2)

theorem advance_run {w : Input} (s : Store) {a b k i : ℕ} (z : s (m+3) = 0) :
    Run w (advance m) (put (frame s m a k i) (m+3) b)
      (frame s m b (k-1) (i+1)) (a*2+b*4+8) := by
  let u := frame s m a k i
  have e : u m = a := by simp [u,frame,put]
  have f : u (m+1) = k := by simp [u,frame,put]
  have g : u (m+2) = i := by simp [u,frame]
  have p := clear_run (w:=w) (a:=m) (n:=a) (s:=put u (m+3) b) (by simp [put,e])
  rw [swap (show m+3 ≠ m by omega)] at p
  have q := send_run (w:=w) (show m+3 ≠ m by omega) (here (put u m 0) (m+3) b)
    (by simp [put])
  have zz : put (put u m 0) (m+3) 0 = put u m 0 := by
    have eq : put u m 0 (m+3) = 0 := by simp [u,frame,put,z]
    have l := restore (put u m 0) (m+3)
    rw [eq] at l
    exact l
  rw [again,zz,again] at q
  have r := dec (w:=w) (show put u m b (m+1) = k by simp [put,f])
  have t := inc (w:=w) (show put (put u m b) (m+1) (k-1) (m+2) = i by simp [put,g])
  have run := p.seq (q.seq (r.seq t))
  have fin : put (put (put u m b) (m+1) (k-1)) (m+2) (i+1) =
      frame s m b (k-1) (i+1) := by
    funext j
    simp only [u,frame,put]
    split_ifs <;> rfl
  rw [fin] at run
  exact run.mono (by omega)

def cycle (pc : P W c) (pa : P W (fun x ↦ A x 0)) (bd : Bounded W c A)
    (body : ∀ m, W.base ≤ m → P (stage W c A m) (fun q ↦ A q.x (q.i+1))) :
    P W (fun x ↦ A x (c x)) := by
  intro m hm
  obtain ⟨a,u,ha⟩ := pa m hm
  obtain ⟨b,v,hb⟩ := pc (m+1) (by omega)
  obtain ⟨d,hd⟩ := bd
  obtain ⟨p,z,hp⟩ := body m hm (m+3) le_rfl
  let iter := p ;;ₕ advance m
  let loop := Code.loop (.off (m+1)) iter
  refine ⟨a ;;ₕ b ;;ₕ loop ;;ₕ clear (m+2),u+v+v*(z+d*6+10)+v*2+d+6,fun x ↦ ?_⟩
  let n := (W.input x).n
  have nv := (hb x).1
  refine ⟨by have := hd x (c x) le_rfl; simp; omega,fun s r ↦ ?_⟩
  let S (i : ℕ) := frame s m (A x i) (c x-i) i
  have atCount (i : ℕ) : S i (m+1) = c x-i := by simp [S,frame,put]
  have t := repeat_run (w:=W.input x) (g:=.off (m+1)) (body:=iter)
    (n:=c x) (t:=z n+d n*6+9) S (by simp [Test.on,atCount]) (fun i h ↦ by
      refine ⟨by simp [Test.on,atCount]; omega,?_⟩
      let q : Stage W c A m := ⟨x,i,h,s,r⟩
      have ready : Ready (stage W c A m) (m+3) q (S i) := by
        have := W.pos
        refine ⟨?_,fun _ _ _ ↦ rfl,?_⟩
        · simp [S,frame,put,show 0 ≠ m by omega,r.home]
        · intro j hj
          unfold S frame
          rw [away _ _ (by omega),away _ _ (by omega),away _ _ (by omega)]
          exact r.free _ (by omega)
      have step : Run (W.input x) p (S i) (put (S i) (m+3) (A x (i+1))) (z n) :=
        (hp q).2 _ ready
      have next := step.seq (advance_run s (m:=m) (a:=A x i) (k:=c x-i)
        (i:=i) (b:=A x (i+1)) (r.free _ (by omega)))
      rw [Nat.sub_sub] at next
      have h1 : A x i ≤ d n := hd x i h.le
      have h2 : A x (i+1) ≤ d n := hd x _ h
      exact next.mono (by omega))
  have st : S 0 = put (put s m (A x 0)) (m+1) (c x) := by
    simp only [S,frame,Nat.sub_zero]
    have zz : put (put s m (A x 0)) (m+1) (c x) (m+2) = 0 := by
      simp [put,r.free (m+2) (by omega)]
    have tmp := restore (put (put s m (A x 0)) (m+1) (c x)) (m+2)
    rw [zz] at tmp
    exact tmp
  have e := clear_run (w:=W.input x) (show S (c x) (m+2) = c x by simp [S,frame])
  have en : put (S (c x)) (m+2) 0 = put s m (A x (c x)) := by
    funext j
    have h1 := r.free (m+1) (by omega)
    have h2 := r.free (m+2) (by omega)
    simp only [S,frame,put,Nat.sub_self]
    split_ifs <;> grind
  rw [en] at e
  rw [st] at t
  have g := ((ha x).2 s r).seq (((hb x).2 _ (r.push hm (A x 0))).seq (t.seq e))
  refine g.mono ?_
  simp only [add_val,mul_val,val2,val6,val10]
  have l := Nat.mul_le_mul_right (z n+d n*6+10) nv
  simp only [n] at *
  rw [show ∀ a : ℕ, a+9+1 = a+10 by omega]
  omega

end Branching.Program.TuringSimulation
