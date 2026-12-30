import TapeComplexity

namespace Branching.Program.TuringSimulation

def clear (a : ℕ) := Code.loop (.off a) (down a)
def send (a b : ℕ) := Code.loop (.off a) (down a ;;ₕ up b)
def split (a b c : ℕ) := Code.loop (.off a) (down a ;;ₕ up b ;;ₕ up c)

variable {w : Input} {a b c n : ℕ} {s : Store}

theorem clear_run (ha : s a = n) :
    Run w (clear a) s (put s a 0) (n*2+1) := by
  let S (i : ℕ) := put s a (n-i)
  have st : S 0 = s := by simp [S,← ha]
  have en : S n = put s a 0 := by simp [S]
  have t := repeat_run (w:=w) (n:=n) (t:=1) (g:=.off a) (body:=down a) S
    (by simp [Test.on,S]) (fun j h ↦ by
      refine ⟨by simp [Test.on,S]; omega,?_⟩
      have d := dec (w:=w) (s:=S j) (i:=a) (a:=n-j) (by simp [S])
      simpa only [S,again,Nat.sub_sub] using d)
  rwa [st,en] at t

theorem send_run (ab : a ≠ b) (ha : s a = n) (hb : s b = 0) :
    Run w (send a b) s (put (put s a 0) b n) (n*4+1) := by
  let S (i : ℕ) := put (put s a (n-i)) b i
  have st : S 0 = s := by simp [S,← ha]; exact hb ▸ restore s b
  have en : S n = put (put s a 0) b n := by simp [S]
  have t := repeat_run (w:=w) (n:=n) (t:=3) (g:=.off a) (body:=down a ;;ₕ up b) S
    (by simp [Test.on,S,away _ _ ab]) (fun j h ↦ by
      have h1 : S j a = n-j := by simp [S,away _ _ ab]
      refine ⟨by simp [Test.on,h1]; omega,?_⟩
      have d := dec (w:=w) h1
      have k : put (S j) a (n-j-1) b = j := by rw [away _ _ ab.symm]; simp [S]
      have r := d.seq (inc k)
      rw [show put (put (S j) a (n-j-1)) b (j+1) = S (j+1) by
        unfold S; rw [swap ab.symm,again,again,Nat.sub_sub]] at r
      exact r)
  rwa [st,en] at t

theorem split_run (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : s a = n)
    (hb : s b = 0) (hc : s c = 0) :
    Run w (split a b c) s (put (put (put s a 0) b n) c n) (n*6+1) := by
  let S (i : ℕ) := put (put (put s a (n-i)) b i) c i
  have st : S 0 = s := by
    simp only [S,Nat.sub_zero,← ha,restore]
    rw [show put s b 0 = s by rw [←hb,restore],← hc,restore]
  have en : S n = put (put (put s a 0) b n) c n := by simp [S]
  have t := repeat_run (w:=w) (n:=n) (t:=5) (g:=.off a)
    (body:=down a ;;ₕ up b ;;ₕ up c) S
    (by simp [Test.on,S,away _ _ ac,away _ _ ab]) (fun j h ↦ by
      have h1 : S j a = n-j := by simp [S,away _ _ ac,away _ _ ab]
      refine ⟨by simp [Test.on,h1]; omega,?_⟩
      have h2 : put (S j) a (n-j-1) b = j := by
        rw [away _ _ ab.symm]; simp [S,away _ _ bc]
      have h3 : put (put (S j) a (n-j-1)) b (j+1) c = j := by
        rw [away _ _ bc.symm,away _ _ ac.symm]; simp [S]
      have r := (dec (w:=w) h1).seq ((inc h2).seq (inc h3))
      rw [show put (put (put (S j) a (n-j-1)) b (j+1)) c (j+1) = S (j+1) by
        unfold S
        rw [swap ac.symm,swap ab.symm,again,swap bc.symm,again,again,Nat.sub_sub]] at r
      exact r)
  rwa [st,en] at t

theorem copy_run (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : s a = n)
    (hb : s b = 0) (hc : s c = 0) :
    Run w (split a b c ;;ₕ send c a) s (put s b n) (n*10+3) := by
  have r := (split_run (w:=w) ab ac bc ha hb hc).seq (send_run ac.symm (here _ _ n)
    (by rw [away _ _ ac,away _ _ ab,here]))
  rw [again,swap bc,swap ac,show put s c 0 = s by rw [←hc,restore],
    swap ab.symm,again,← ha,restore,ha] at r
  apply r.mono
  omega

end Branching.Program.TuringSimulation
