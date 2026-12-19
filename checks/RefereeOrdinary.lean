import PublicClaims

/- Test the *ordinary* strong read-once model of Jukna and Razborov,
   ECCC TR96-037, section 4. Guess nodes have two choices. Test nodes
   read the real input. Multiple accepting sinks are allowed. -/
namespace Branching.Program.RefereeJR
open TraceBias Witness Information Family Family.Canonical

inductive Op (I Q : Type) where
  | accept | reject
  | guess (a b : Q)
  | test (i : I) (next : Bool → Q)

variable {I Q : Type} {D : Q → Op I Q} {x : Bits I} {q : Q}

-- List all tested indices in the order of the accepting computation.
inductive Run (D : Q → Op I Q) (x : Bits I) : Q → List I → Prop where
  | stop {a} : D a = .accept → Run D x a []
  | pick {a u v r l} : D a = .guess u v → (r = u ∨ r = v) →
      Run D x r l → Run D x a l
  | read {a i f l} : D a = .test i f → Run D x (f (x i)) l → Run D x a (i::l)

inductive Arc (D : Q → Op I Q) : Option Q → Option (I × Bool) → Option Q → Prop where
  | done {a} : D a = .accept → Arc D (some a) none none
  | guess {a u v r} : D a = .guess u v → (r = u ∨ r = v) →
      Arc D (some a) none (some r)
  | bit {a i f} (b : Bool) : D a = .test i f →
      Arc D (some a) (some (i,b)) (some (f b))

def graph (D : Q → Op I Q) (s : Q) : Graph I (Option Q) := ⟨Arc D,some s,none⟩

theorem project (s : Q) {is : List I} (h : Run D x q is) :
    ∃ w, (graph D s).Walk (some q) w none ∧ Fits x w ∧ w.map Prod.fst = is := by
  induction h with
  | stop e => exact ⟨[],.silent (Arc.done e) (.empty _),by simp [Fits],rfl⟩
  | pick e z _ ih =>
    obtain ⟨w,a,b,c⟩ := ih
    exact ⟨w,.silent (Arc.guess e z) a,b,c⟩
  | @read a i f l e _ ih =>
    obtain ⟨w,g,b,c⟩ := ih
    exact ⟨(i,x i)::w,.query (Arc.bit (x i) e) g,
      by simpa [Fits] using b,by simp [c]⟩

theorem noSteps {s : Q} {w : Word I} {t : Option Q}
    (h : (graph D s).Walk none w t) : w = [] := by
  cases h with
  | empty => rfl
  | silent e _ => cases e
  | query e _ => cases e

theorem recover {s : Q} {w : Word I} {a z : Option Q}
    (h : (graph D s).Walk a w z) (ok : Fits x w) (ha : a = some q) (hz : z = none) :
    Run D x q (w.map Prod.fst) := by
  induction h generalizing q with
  | empty => simp_all
  | @silent a t u v e r ih =>
    subst a
    change Arc D (some q) none t at e
    cases e with
    | done d =>
      rw [noSteps r]
      exact .stop d
    | guess d eq => exact .pick d eq (ih ok rfl hz)
  | @query a t u v lab e r ih =>
    subst a
    change Arc D (some q) (some lab) t at e
    cases e with
    | @bit _ i f b d =>
      have he : x i = b := ok (i,b) (by simp)
      subst b
      exact .read d (ih (fun p m ↦ ok p (List.mem_cons_of_mem _ m)) rfl hz)

theorem ordinaryStrong {N : ℕ} [Fintype Q] (hN : 5 ≤ N)
    (large : 4*shortConstant 1*(8*shortConstant 1+4) ≤ N)
    (M : Q → Op (Fin N) Q) (s : Q) (b : Bool)
    (exactOn : ∀ x, (∃ is, Run M x s is) ↔ quartic N x = b)
    (quota : ∀ x, (∃ is, Run M x s is) → ∃ is, Run M x s is ∧ is.Nodup) :
    2^(N/(4*shortConstant 1)) ≤ Fintype.card Q + 1 := by
  rw [← Fintype.card_option]
  apply Review.one_short (t:=1) (b:=b) hN large (graph M s)
  · intro y
    rw [← exactOn y]
    constructor
    · rintro ⟨w,h,f⟩
      exact ⟨_,recover h f rfl rfl⟩
    · rintro ⟨is,u⟩
      obtain ⟨w,h,f,_⟩ := project s u
      exact ⟨_,h,f⟩
  · intro y hy
    obtain ⟨is,u,nd⟩ := quota y ((exactOn y).mpr hy)
    obtain ⟨w,h,f,e⟩ := project s u
    refine ⟨w,h,f,?_⟩
    have le := is.toFinset.card_le_univ
    rw [List.toFinset_card_of_nodup nd,Fintype.card_fin,← e,List.length_map] at le
    simpa using le

#check ordinaryStrong
#print axioms ordinaryStrong
end Branching.Program.RefereeJR
