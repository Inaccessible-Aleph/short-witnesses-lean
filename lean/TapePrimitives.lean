import TapeMoves

namespace Branching.Program.TuringSimulation

variable {X : Type} {W : World X} {f g h : X → ℕ}

def zero (W : World X) : P W (fun _ ↦ 0) := by
  intro m hm
  refine ⟨.skip,1,fun x ↦ ⟨Nat.zero_le _,fun s r ↦ ?_⟩⟩
  rw [show put s m 0 = s by rw [←r.free m le_rfl,restore]]
  exact Run.skip _

def P.succ (p : P W f) : P W (fun x ↦ f x + 1) := by
  intro m hm
  obtain ⟨c,b,hc⟩ := p m hm
  refine ⟨c ;;ₕ up m,b+2,fun x ↦ ⟨by have := (hc x).1; simp; omega,fun s r ↦ ?_⟩⟩
  have z := ((hc x).2 s r).seq (inc (here _ _ _))
  rw [again] at z
  exact z

def P.pred (p : P W f) : P W (fun x ↦ f x - 1) := by
  intro m hm
  obtain ⟨c,b,hc⟩ := p m hm
  refine ⟨c ;;ₕ down m,b+2,fun x ↦ ⟨by have := (hc x).1; simp; omega,fun s r ↦ ?_⟩⟩
  have z := ((hc x).2 s r).seq (dec (here _ _ _))
  rw [again] at z
  exact z

def constant (W : World X) : (k : ℕ) → P W (fun _ ↦ k)
  | 0 => zero W
  | k+1 => (constant W k).succ

def reg {j : ℕ} (a : 0 < j) (b : j < W.base)
    (e : ∀ x, W.bank x j = f x) (p : Small W f) : P W f := by
  obtain ⟨t,ht⟩ := p
  intro m hm
  refine ⟨split j m (m+1) ;;ₕ send (m+1) j,t*10+3,fun x ↦ ?_⟩
  have := ht x
  refine ⟨by simp; omega,fun s r ↦ ?_⟩
  exact (copy_run (by omega : j ≠ m) (by omega : j ≠ m+1) (by omega)
    ((r.fixed j a b).trans (e x)) (r.free m le_rfl) (r.free _ (by omega))).mono
      (by simp; omega)

def P.branch (p : P W f) (q : P W g) (r : P W h) :
    P W (fun x ↦ if f x = 0 then g x else h x) := by
  intro m hm
  obtain ⟨a,u,ha⟩ := p m hm
  obtain ⟨b,v,hb⟩ := q m hm
  obtain ⟨c,z,hc⟩ := r m hm
  refine ⟨a ;;ₕ .fork (.off m) (clear m ;;ₕ c) b, u*3+v+z+6,fun x ↦ ?_⟩
  have := (ha x).1
  have bv := (hb x).1
  have cv := (hc x).1
  refine ⟨by simp; split <;> omega,fun s hs ↦ ?_⟩
  by_cases e : f x = 0
  · rw [ite_eq_left e]
    have t := (ha x).2 s hs
    rw [e,show put s m 0 = s by rw [←hs.free m le_rfl,restore]] at t
    exact (t.seq (Run.no (by simp [Test.on,hs.free m le_rfl]) ((hb x).2 s hs))).mono
      (by simp; omega)
  · rw [ite_eq_right e]
    have t := clear_run (w:=W.input x) (here s m (f x))
    rw [again,← hs.free m le_rfl,restore] at t
    exact (((ha x).2 s hs).seq (Run.yes (by simp [Test.on,e])
      (t.seq ((hc x).2 s hs)))).mono (by simp; omega)

def value (w : Input) (i : ℕ) := if (w.cell i).getD false then 1 else 0

def P.read (p : P W f) : P W (fun x ↦ value (W.input x) (f x)) := by
  intro m hm
  have h := W.pos
  obtain ⟨a,u,ha⟩ := p m hm
  refine ⟨a ;;ₕ send m 0 ;;ₕ .fork .one (up m) .skip ;;ₕ clear 0, u*7+10,fun x ↦ ?_⟩
  refine ⟨by simp [value]; split <;> omega,fun s hs ↦ ?_⟩
  have ne : m ≠ 0 := by omega
  have t := send_run (w:=W.input x) ne (here s m (f x)) ((away _ _ ne.symm).trans hs.home)
  have e : put s m 0 = s := by rw [←hs.free m le_rfl,restore]
  rw [again,e] at t
  let v := value (W.input x) (f x)
  have k : Run (W.input x) (.fork .one (up m) .skip) (put s 0 (f x))
      (put (put s m v) 0 (f x)) 2 := by
    cases u : ((W.input x).cell (f x)).getD false
    · rw [show v = 0 by simp [v,value,u],e]
      exact Run.no (by simp [Test.on,u]) (.skip _)
    · rw [swap ne,show v = 1 by simp [v,value,u]]
      exact Run.yes (by simp [Test.on,u]) (inc ((away _ _ ne).trans (hs.free m le_rfl)))
  have j := clear_run (w:=W.input x) (here (put s m v) 0 (f x))
  have clear0 := restore (put s m v) 0
  rw [away _ _ ne.symm, hs.home] at clear0
  rw [again,clear0] at j
  have := (ha x).1
  exact (((ha x).2 s hs).seq (t.seq (k.seq j))).mono (by simp; omega)

def length (W : World X) : P W (fun x ↦ (W.input x).n) := by
  intro m hm
  have h := W.pos
  have ne : m ≠ 0 := by omega
  refine ⟨.loop .data (up 0 ;;ₕ up m) ;;ₕ clear 0,size*6+3,fun x ↦
    ⟨by simp; omega,fun s hs ↦ ?_⟩⟩
  let w := W.input x
  let S (i : ℕ) := put (put s m i) 0 i
  have z : S 0 = s := by
    unfold S
    rw [show put s m 0 = s by rw [←hs.free m le_rfl,restore],show put s 0 0 = s from by have z := restore s 0; rw [hs.home] at z; exact z]
  have a := repeat_run (w:=w) (g:=.data) (body:=up 0 ;;ₕ up m) (t:=3) (n:=w.n) S
    (by simp [Test.on,S,Input.cell]) (fun i hi ↦ by
      refine ⟨by simp [Test.on,S,Input.cell,hi],?_⟩
      have t := (inc (w:=w) (here (put s m i) 0 i)).seq
        (inc (show put (S i) 0 (i+1) m = i by simp [S,away _ _ ne]))
      unfold S at *
      rw [again,swap ne.symm,again] at t
      exact t)
  rw [z] at a
  have b := clear_run (w:=w) (here (put s m w.n) 0 w.n)
  have clear0 := restore (put s m w.n) 0
  rw [away _ _ ne.symm, hs.home] at clear0
  rw [again,clear0] at b
  exact (a.seq b).mono (by simp [w]; omega)

end Branching.Program.TuringSimulation
