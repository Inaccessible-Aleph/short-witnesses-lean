import CellSplit
import BinaryCells

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

theorem xor_bound (x y : ℕ) : x ^^^ y ≤ x+y := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases z : y = 0
    · simp [z]
    have u : (x ^^^ y)/2 ≤ x/2+y/2 := by
      rw [Nat.xor_div_two]; exact ih _ (by omega) _
    by_cases e : x%2=0 ∧ y%2=0
    · have t := Nat.testBit_xor x y 0
      simp only [Nat.testBit_zero,e.1,e.2] at t
      have d : (x ^^^ y)%2 ≠ 1 := by simpa only [Bool.false_xor,decide_eq_false_iff_not,show decide (0=1) = false by decide] using t
      omega
    omega

theorem clear_bit {x k : ℕ} (h : x.testBit k = true) :
    ∃ y < x, y.testBit k = false ∧ ∀ j, j ≠ k → y.testBit j = x.testBit j := by
  induction k generalizing x with
  | zero =>
    rw [Nat.testBit_zero,decide_eq_true_eq] at h
    refine ⟨2*(x/2),by omega,?_,?_⟩
    · rw [Nat.testBit_zero,decide_eq_false_iff_not]; omega
    · rintro (_|j) ne
      · contradiction
      · rw [Nat.testBit_succ,Nat.testBit_succ,show 2*(x/2)/2 = x/2 by omega]
  | succ k ih =>
    rw [Nat.testBit_succ] at h
    obtain ⟨y,l,f,g⟩ := ih h
    have e : (2*y+x%2)/2 = y := by omega
    refine ⟨2*y+x%2,by omega,by rw [Nat.testBit_succ,e,f],?_⟩
    rintro (_|j) ne
    · rw [Nat.testBit_zero,Nat.testBit_zero,show (2*y+x%2)%2 = x%2 by omega]
    · rw [Nat.testBit_succ,Nat.testBit_succ,e]; exact g j (by omega)

def silent (v : ℕ) (s : Finset ℕ) :=
  (range v).filter fun y ↦ ∀ j ∈ s, y.testBit j = false

theorem many_silent (v : ℕ) (s : Finset ℕ) :
    v ≤ 2^s.card * (silent v s).card := by
  induction s using Finset.induction_on with
  | empty => simp [silent]
  | @insert k s ks ih =>
    let t := silent v s
    let p := fun y : ℕ ↦ y.testBit k = true
    let f := fun y : ℕ ↦ y ^^^ 2^k
    have d : (t.filter p).card ≤ (silent v (insert k s)).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        obtain ⟨u,h⟩ := mem_filter.mp hx
        obtain ⟨l,g⟩ := mem_filter.mp u
        obtain ⟨y,ly,c,e⟩ := clear_bit (show x.testBit k = true from h)
        have fy : f x = y := by
          apply Nat.eq_of_testBit_eq
          intro j
          by_cases a : k = j
          · subst j; simp [f,Nat.testBit_xor,c,show x.testBit k = true from h]
          · simp [f,Nat.testBit_xor,a,e j (Ne.symm a)]
        rw [fy]
        refine mem_filter.mpr ⟨mem_range.mpr (ly.trans (mem_range.mp l)),?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl|r
        · exact c
        · exact (e j (fun b ↦ ks (b ▸ r))).trans (g j r)
      · intro x _ y _ h
        have e := congrArg (fun a ↦ a ^^^ 2^k) h
        dsimp [f] at e
        rwa [Nat.xor_assoc,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.xor_zero] at e
    have d' : (t.filter fun y ↦ ¬p y).card ≤ (silent v (insert k s)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨u,h⟩ := mem_filter.mp hx
      obtain ⟨l,g⟩ := mem_filter.mp u
      exact mem_filter.mpr ⟨l,by simp only [forall_mem_insert]; exact ⟨by simpa [p] using h,g⟩⟩
    have c := card_filter_add_card_filter_not (s:=t) p
    rw [card_insert_of_notMem ks,pow_succ,mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (show t.card ≤ _ by omega))

theorem side_mem {I J K : Type} [Fintype J] [Fintype K] (owner : J → I)
    (code : J → K → Bool) (s : Finset J) (x : I → K) (i : I) (a : K)
    (h : ∀ j ∈ s, owner j = i → code j a = code j (x i)) : a ∈ side owner code s x i :=
  mem_filter.mpr ⟨mem_univ _,h⟩

variable {n q w : ℕ} [Fact q.Prime]
theorem side_bound (s : Finset (Fin n × Fin w)) (x : Fin n → ZMod q) (i : Fin n) :
    q - (x i).val ≤ 2^(tests s i).card * (side Prod.fst binary s x i).card := by
  let t := (tests s i).image fun j ↦ j.2.val
  let u := (x i).val
  refine (many_silent _ t).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) card_image_le) ?_)
  have val (j) (hj : j ∈ silent (q-u) t) : u ^^^ j < q := by
    have a := mem_range.mp (mem_filter.mp hj).1
    exact (xor_bound _ _).trans_lt (by omega)
  apply card_le_card_of_injOn (fun j ↦ ((u ^^^ j : ℕ) : ZMod q))
  · intro j hj
    apply side_mem
    intro k hk e
    have c := (mem_filter.mp hj).2 k.2.val (mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,e⟩,rfl⟩)
    unfold binary
    rw [ZMod.val_natCast_of_lt (val j hj),Nat.testBit_xor,c,Bool.xor_false]
  · intro j hj k hk h
    have m := congrArg ZMod.val h
    dsimp only at m
    rw [ZMod.val_natCast_of_lt (val j hj),ZMod.val_natCast_of_lt (val k hk)] at m
    simpa [← Nat.xor_assoc] using congrArg (fun r ↦ u ^^^ r) m

end Branching.Program.Paper.Encoded.HarmonicBound
end
