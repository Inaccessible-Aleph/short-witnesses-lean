import PaperHeadMachine
import PaperHeadCost

namespace Branching.Program.Paper.Head

variable {p c : Code} {w : Input} {k : Label} {s r : Store} {t : ℕ}

theorem fork_tick {g : Test} {a b : Code} {z : Bool} (h : Test.on w s g = z) :
    Trip p w (.fork g a b :: k) s ((if z then a else b) :: k) s 1 := by
  exact Trip.unit (l:=.fork g a b :: k) (z:=z)
    (by cases g <;> exact h) rfl

theorem loop_tick {g : Test} {a : Code} {z : Bool} (h : Test.on w s g = z) :
    Trip p w (.loop g a :: k) s (if z then a :: .loop g a :: k else k) s 1 := by
  exact Trip.unit (l:=.loop g a :: k) (z:=z)
    (by cases g <;> exact h) rfl

/-- Instruction simulation for every continuation and every source store. -/
theorem simulate (h : Run w c s r t) (p : Code) (k : Label) :
    Trip p w (c :: k) s k r t := by
  induction h generalizing k with
  | move => exact Trip.move _ _
  | skip => exact Trip.unit (l:=.skip :: k) (z:=false) rfl rfl
  | @seq a b s r v t u _ _ ha hb =>
    have start : Trip p w (.seq a b :: k) s (a :: b :: k) s 1 :=
      Trip.unit (l:=.seq a b :: k) (z:=false) rfl rfl
    exact (start.trans ((ha _).trans (hb _))).mono (by omega)
  | @yes g a b s r t h _ ha =>
    have start : Trip p w (.fork g a b :: k) s (a::k) s 1 :=
      fork_tick (a:=a) (b:=b) h
    exact (start.trans (ha _)).mono (by omega)
  | @no g a b s r t h _ hb =>
    have start : Trip p w (.fork g a b :: k) s (b::k) s 1 :=
      fork_tick (a:=a) (b:=b) h
    exact (start.trans (hb _)).mono (by omega)
  | stop h => exact loop_tick h
  | @next g a s r v t u h _ _ ha hb =>
    have start : Trip p w (.loop g a :: k) s (a :: .loop g a :: k) s 1 :=
      loop_tick (a:=a) h
    exact (start.trans ((ha _).trans (hb _))).mono (by omega)
  | mono _ le ih => exact (ih k).mono le

def boot (p : Code) : Config p := (start p,fun _ ↦ 0)

def Accepts (p : Code) (w : Input) (bit : Bool) (bound : ℕ) :=
  ∃ j ≤ bound, (tick (p:=p) w)^[j] (boot p) =
    (stop p,fun i ↦ if i.val = 1 then (if bit then 1 else 0) else 0)

def source : World Input := ⟨id,1,by decide,fun _ _ ↦ 0⟩

theorem realize {f : Input → Bool} (h : P source (fun w ↦ if f w then 1 else 0)) :
    ∃ (p : Code) (d : ℕ), ∀ w : Input, Accepts p w (f w) ((w.n+2)^d) := by
  obtain ⟨p,b,hp⟩ := h 1 le_rfl
  obtain ⟨d,hd⟩ := b.good.power
  refine ⟨p,d,fun w ↦ ?_⟩
  have run := (hp w).2 (fun _ ↦ 0) ⟨rfl,fun _ _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  obtain ⟨_,j,le,e⟩ := simulate run p [] (start p).property
  exact ⟨j,le.trans (hd w.n),e⟩

end Branching.Program.Paper.Head
