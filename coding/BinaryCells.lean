import ChargeRecovery
import CellAPI

/-! A single-symbol certificate of length s in the ordinary binary code
    puts the value among the last 2^s residues. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

open Reconstruction
variable {n q w : ℕ} [Fact q.Prime] {V : Type}

def binary (j : Fin n × Fin w) (x : ZMod q) := x.val.testBit j.2.val

theorem toggle (k x : ℕ) : ∃ y ≤ x + 2^k, y ≠ x ∧
    ∀ j : ℕ, j ≠ k → y.testBit j = x.testBit j := by
  induction k generalizing x with
  | zero =>
    refine ⟨2 * (x/2) + (1-x%2),by omega,by omega,?_⟩
    rintro (_|j) ne
    · contradiction
    · rw [Nat.testBit_succ,Nat.testBit_succ,show (2*(x/2)+(1-x%2))/2 = x/2 by omega]
  | succ k ih =>
    obtain ⟨y,h,d,f⟩ := ih (x/2)
    refine ⟨2*y+x%2,by rw [pow_succ]; omega,by omega,?_⟩
    rintro (_|j) ne
    · rw [Nat.testBit_zero,Nat.testBit_zero,show (2*y+x%2)%2 = x%2 by omega]
    · rw [Nat.testBit_succ,Nat.testBit_succ,show (2*y+x%2)/2 = y by omega]
      exact f _ (by omega)

abbrev tests (s : Finset (Fin n × Fin w)) (i : Fin n) := s.filter fun j ↦ j.1 = i

theorem tail (s : Finset (Fin n × Fin w)) (x : Fin n → ZMod q) (i : Fin n)
    (small : (@Finset.image _ _ (fun a b ↦ Classical.propDecidable (a = b)) (fun y : Fin n → ZMod q ↦ y i) (cells Prod.fst (binary (q:=q)) s (fun j ↦ bits Prod.fst binary x j.val))).card ≤ 1) :
    q - 1 - (x i).val < 2^(tests s i).card := by
  let t := (tests s i).card
  by_contra! h
  obtain ⟨k,hk,hk'⟩ : ∃ k ∈ range (t+1), k ∉ (tests s i).image (fun j ↦ j.2.val) := by
    by_contra! all
    have a := (card_le_card (show range (t+1) ⊆ _ from fun k b ↦ all k b)).trans card_image_le
    rw [card_range] at a
    exact Nat.not_succ_le_self _ a
  obtain ⟨y,b,ne,e⟩ := toggle k (x i).val
  have d := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ t by simpa using hk)
  have val := ZMod.val_lt (x i)
  have l : y < q := by unfold t at d; omega
  let z : Fin n → ZMod q := Function.update x i (y : ZMod q)
  have ze : z i = y := Function.update_self ..
  have eq : z i = x i := by
    apply frozen small
    · refine in_cell.mpr (fun j ↦ ?_)
      change (z j.val.1).val.testBit j.val.2.val = (x j.val.1).val.testBit j.val.2.val
      by_cases a : j.val.1 = i
      · rw [a,ze,ZMod.val_natCast_of_lt l]
        exact e _ (fun c ↦ hk' (mem_image.mpr ⟨_,mem_filter.mpr ⟨j.property,a⟩,c⟩))
      · rw [show z j.val.1 = x j.val.1 from Function.update_of_ne a ..]
    · exact in_cell.mpr (fun _ ↦ rfl)
  exact ne ((ZMod.val_natCast_of_lt l).symm.trans (congrArg ZMod.val (ze.symm.trans eq)))

abbrev Rest (i : Fin n) := ↥((univ : Finset (Fin n)).erase i)
def profile (T : ℕ) (i : Fin n) (p : Rest i → Fin (w+1)) :=
  (univ : Finset (Fin n → ZMod q)).filter fun x ↦
    (∑ j, (p j).val) ≤ T ∧ ∀ j : Rest i, q-1-(x j.val).val < 2^(p j).val

theorem fiber (T : ℕ) (i : Fin n) (p : Rest i → Fin (w+1)) :
    (profile (q:=q) T i p).card ≤ q * 2^T := by
  by_cases b : (∑ j, (p j).val) ≤ T
  · let F : ↥(profile (q:=q) T i p) → ZMod q × ((j : Rest i) → Fin (2^(p j).val)) :=
      fun x ↦ (x.val i,fun j ↦ ⟨q-1-(x.val j.val).val,(mem_filter.mp x.property).2.2 j⟩)
    have inj : Function.Injective F := by
      intro x y h
      apply Subtype.ext
      funext j
      by_cases c : j = i
      · subst j; exact congrArg Prod.fst h
      let r : Rest i := ⟨j,mem_erase.mpr ⟨c,mem_univ _⟩⟩
      have e : q-1-(x.val j).val = q-1-(y.val j).val := congrArg (fun z ↦ (z.2 r).val) h
      apply ZMod.val_injective
      have := ZMod.val_lt (x.val j)
      have := ZMod.val_lt (y.val j)
      omega
    have m := Fintype.card_le_of_injective F inj
    rw [Fintype.card_coe,Fintype.card_prod,ZMod.card,Fintype.card_pi] at m
    simp only [Fintype.card_fin,prod_pow_eq_pow_sum] at m
    exact m.trans (Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide) b))
  · simp only [profile,b,false_and,filter_false,card_empty,Nat.zero_le]

def covered (n q w T : ℕ) [Fact q.Prime] :=
  univ.biUnion fun i : Fin n ↦ univ.biUnion fun p : Rest i → Fin (w+1) ↦ profile (q:=q) T i p

theorem cost (T : ℕ) :
    (covered n q w T).card ≤ n*q*(w+1)^(n-1)*2^T := by
  apply card_biUnion_le.trans
  have k (i : Fin n) : (univ.biUnion fun p : Rest i → Fin (w+1) ↦ profile (q:=q) T i p).card ≤
      (w+1)^(n-1)*(q * 2^T) := by
    apply card_biUnion_le.trans
    simpa [Rest,Fintype.card_fun,card_erase_of_mem] using
      sum_le_card_nsmul univ (fun p : Rest i → Fin (w+1) ↦ (profile (q:=q) T i p).card)
        (q*2^T) (fun p _ ↦ fiber T i p)
  apply (sum_le_card_nsmul _ _ _ (fun i _ ↦ k i)).trans
  simp only [card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

theorem inside (T : ℕ) (s : Finset (Fin n × Fin w)) (sT : s.card ≤ T)
    (x : Fin n → ZMod q) (i : Fin n)
    (small : ∀ j, j ≠ i → (@Finset.image _ _ (fun a b ↦ Classical.propDecidable (a = b)) (fun y : Fin n → ZMod q ↦ y j) (cells Prod.fst (binary (q:=q)) s (fun r ↦ bits Prod.fst binary x r.val))).card ≤ 1) : x ∈ covered n q w T := by
  have c (j : Fin n) : (tests s j).card ≤ w := by
    have a : Set.InjOn (Prod.snd : Fin n × Fin w → Fin w) (tests s j) := by
      intro u hu v hv e
      exact Prod.ext (((mem_filter.mp hu).2).trans (mem_filter.mp hv).2.symm) e
    simpa using card_le_card_of_injOn Prod.snd (fun _ _ ↦ mem_univ _) a
  let p : Rest i → Fin (w+1) := fun j ↦ ⟨_,Nat.lt_succ_of_le (c j.val)⟩
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨p,mem_univ _,
    mem_filter.mpr ⟨mem_univ _,?_,fun j ↦ tail s x _ (small j.val (mem_erase.mp j.property).1)⟩⟩⟩
  change (∑ j : Rest i, (tests s j.val).card) ≤ T
  rw [← sum_subtype _ (fun _ ↦ Iff.rfl) (fun j ↦ (tests s j).card)]
  exact (sum_card_fiberwise_eq_card_filter s (univ.erase i) Prod.fst).le.trans
    ((card_filter_le ..).trans sT)

/-- Ordinary binary digits of the least nonnegative residue. -/
theorem binary_finite [Nonempty (Fin n)] (A : Fin n → Fin n → ZMod q)
    (G : Graph (Fin n × Fin w) V) (T : ℕ)
    (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    (correct A Prod.fst binary G T).card ≤ n*q*(w+1)^(n-1)*2^T +
      (n + n.choose 2) * (errors A Prod.fst binary G T).card := by
  let E := errors A Prod.fst binary G T
  have sub : correct A Prod.fst binary G T ⊆ covered n q w T ∪ charges A E := by
    intro x hx
    by_cases far : x ∈ charges A E
    · exact mem_union_right _ far
    obtain ⟨eq,v,path,fit,len⟩ := right.mp hx
    let s := (v.map Prod.fst).toFinset
    let C := cells Prod.fst (binary (q:=q)) s (fun j ↦ bits Prod.fst binary x j.val)
    have h : ∀ y ∈ C, quad A y ≠ 0 → y ∈ E := by
      intro y hy d
      refine wrong.mpr ⟨d,v,path,?_,len⟩
      intro l hl
      have j : l.1 ∈ s := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
      exact (in_cell.mp hy ⟨l.1,j⟩).trans (fit l hl)
    have no : x ∉ E := fun z ↦ (wrong.mp z).1 eq
    obtain ⟨i,u⟩ := one_free A zero mix C E (product _ _ _ _) h
      ((in_cell (x:=x)).mpr (fun _ ↦ rfl)) no far
    exact mem_union_left _ (inside T s ((List.toFinset_card_le _).trans (by simpa using len)) x i u)
  have c := charges_le A E
  rw [Fintype.card_fin] at c
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (cost T) c))

end Branching.Program.Paper.Encoded.Coding
end
