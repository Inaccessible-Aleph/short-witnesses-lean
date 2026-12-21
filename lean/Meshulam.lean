import Strengthening

/- Meshulam's subcube bound, via the local set-pairs inequality (Ellis).
   The last-coordinate recursion avoids any distribution on permutations. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation.Subcubes
open Finset Witness TraceBias Reconstruction
open scoped Classical

set_option maxHeartbeats 1400000
variable {J X : Type}

def wt (a b : ℕ) : ℝ := ((a+b).choose b : ℝ)⁻¹

theorem balance (a b : ℕ) (hb : 0 < b) :
    (b:ℝ) * wt a (b-1) = ((a:ℝ)+b) * wt a b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have t : (((a+k).choose k:ℕ):ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ a+k)).ne'
  have u : (((a+k+1).choose (k+1):ℕ):ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k+1 ≤ a+k+1)).ne'
  unfold wt
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one, ← Nat.add_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv]
  apply (div_eq_div_iff t u).mpr
  rw [mul_comm (↑k.succ : ℝ), ← Nat.cast_add]
  exact_mod_cast (Nat.add_one_mul_choose_eq (a+k) k).symm

private theorem delete_sum (U A B : Finset J) (hu : A ⊆ U) (hv : B ⊆ U)
    (dis : ∀ j ∈ A, j ∉ B) (pos : 0 < B.card) :
    (∑ k ∈ U, if k ∉ A then wt A.card (B.erase k).card else 0) =
      (U.card:ℝ) * wt A.card B.card := by
  let w := wt A.card B.card
  let z := wt A.card (B.card-1)
  have atK (k : J) :
      (if k ∉ A then wt A.card (B.erase k).card else 0) =
        w + (if k ∈ B then z-w else 0) - (if k ∈ A then w else 0) := by
    by_cases h : k ∈ A
    · simp [h,dis k h]
    by_cases g : k ∈ B
    · rw [ite_eq_left h,card_erase_of_mem g,ite_eq_left g,ite_eq_right h]
      unfold z
      ring
    simp [h,g,w]
  simp_rw [atK]
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_mem,sum_ite_mem,
      inter_eq_right.mpr hv, inter_eq_right.mpr hu]
  simp only [sum_const,nsmul_eq_mul]
  change _ = (U.card:ℝ)*w
  have key : (B.card:ℝ)*z = ((A.card:ℝ)+B.card)*w := balance _ _ pos
  linarith

/-- Bollobás' local inequality. A possible last coordinate kills a pair if
    it belongs to the first set, and can otherwise be erased from the second. -/
theorem pairs_bound (U : Finset J) (F : Finset X) (A B : X → Finset J)
    (inside : ∀ i ∈ F, A i ⊆ U ∧ B i ⊆ U)
    (dis : ∀ i ∈ F, ∀ j ∈ A i, j ∉ B i)
    (cross : ∀ i ∈ F, ∀ k ∈ F, i ≠ k → ∃ j ∈ A i, j ∈ B k) :
    (∑ i ∈ F, wt (A i).card (B i).card) ≤ 1 := by
  induction U using Finset.strongInductionOn generalizing F B with
  | _ U ih =>
    by_cases short : ∃ i ∈ F, B i = ∅
    · obtain ⟨i,hi,g⟩ := short
      have only : F = {i} := by
        apply Subset.antisymm _ (singleton_subset_iff.mpr hi)
        intro k hk
        apply mem_singleton.mpr
        by_contra e
        obtain ⟨j,_,hj⟩ := cross k hk i hi e
        simp [g] at hj
      rw [only,sum_singleton,g]
      simp [wt]
    by_cases hF : F.Nonempty
    · have pos (i) (hi : i ∈ F) : 0 < (B i).card :=
        card_pos.mpr (nonempty_iff_ne_empty.mpr fun e ↦ short ⟨i,hi,e⟩)
      obtain ⟨i,hi⟩ := hF
      have up : 0 < (U.card:ℝ) := Nat.cast_pos.mpr
        ((pos i hi).trans_le (card_le_card (inside i hi).2))
      apply le_of_mul_le_mul_left _ up
      rw [mul_one,mul_sum]
      calc
        _ = ∑ i ∈ F, ∑ k ∈ U,
              if k ∉ A i then wt (A i).card ((B i).erase k).card else 0 := by
            refine sum_congr rfl fun i hi ↦ ?_
            exact (delete_sum U _ _ (inside i hi).1 (inside i hi).2 (dis i hi) (pos i hi)).symm
        _ ≤ ∑ _k ∈ U, (1:ℝ) := by
            rw [sum_comm]
            apply sum_le_sum
            intro k hk
            rw [← sum_filter]
            apply ih (U.erase k) (erase_ssubset hk) _ (fun i ↦ (B i).erase k)
            · intro i hi
              obtain ⟨g,out⟩ := mem_filter.mp hi
              exact ⟨fun j jh ↦ mem_erase.mpr ⟨fun e ↦ out (e ▸ jh), (inside i g).1 jh⟩,
                erase_subset_erase k (inside i g).2⟩
            · exact fun i hi j hj hb ↦ dis i (mem_filter.mp hi).1 j hj (mem_of_mem_erase hb)
            · intro i hi l hl h
              obtain ⟨g,out⟩ := mem_filter.mp hi
              obtain ⟨j,hj,t⟩ := cross i g l (mem_filter.mp hl).1 h
              exact ⟨j,hj,mem_erase.mpr ⟨fun e ↦ out (e ▸ hj),t⟩⟩
        _ = _ := by simp
    · simp [not_nonempty_iff_eq_empty.mp hF]

variable [Fintype J]

def diff (p x : J → Bool) : Finset J := univ.filter fun j ↦ p j ≠ x j

def toggle (p : J → Bool) (t : Finset J) : J → Bool :=
  fun j ↦ if j ∈ t then !(p j) else p j

theorem diff_toggle (p : J → Bool) (t : Finset J) : diff p (toggle p t) = t := by
  ext j
  by_cases h : j ∈ t <;> simp [diff,toggle,h]

theorem toggle_diff (p x : J → Bool) : toggle p (diff p x) = x := by
  funext j
  cases a : p j <;> cases b : x j <;> simp [diff,toggle,a,b]

def agrees (p x : J → Bool) (s : Finset J) : Prop := ∀ j ∈ s, p j = x j

def points (p : J → Bool) (s : Finset J) :=
  univ.filter fun x : J → Bool ↦ agrees p x s

def mass (M d : ℕ) : ℝ := ∑ j ∈ range (M-d+1), (M.choose (j+d):ℝ)

theorem mass_reflect {M d : ℕ} (le : d ≤ M) :
    mass M d = ∑ j ∈ range (M-d+1), (M.choose j:ℝ) := by
  rw [mass, ← sum_range_reflect (fun j ↦ (M.choose j:ℝ)) (M-d+1)]
  refine sum_congr rfl fun j hj ↦ ?_
  have g := mem_range.mp hj
  rw [show M-d+1-1-j = M-(j+d) by omega,Nat.choose_symm (by omega : j+d ≤ M)]

theorem positive {M d : ℕ} (le : d ≤ M) : 0 < mass M d := by
  apply sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
  exact ⟨0,mem_range.mpr (by omega),Nat.cast_pos.mpr (Nat.choose_pos (by omega))⟩

theorem total (p : J → Bool) (s : Finset J) :
    (∑ x ∈ points p s, wt (diff p x).card s.card) * (Fintype.card J).choose s.card =
      mass (Fintype.card J) s.card := by
  let t := univ \ s
  have eq : (∑ x ∈ points p s, wt (diff p x).card s.card) =
      ∑ a ∈ t.powerset, wt a.card s.card := by
    apply sum_bij' (fun x _ ↦ diff p x) (fun a _ ↦ toggle p a)
    · intro x hx
      apply mem_powerset.mpr
      intro j hj
      refine mem_sdiff.mpr ⟨mem_univ _,fun h ↦ ?_⟩
      exact (mem_filter.mp hj).2 ((mem_filter.mp hx).2 j h)
    · intro a ha
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro j hj
      have e : j ∉ a := fun h ↦ (mem_sdiff.mp ((mem_powerset.mp ha) h)).2 hj
      simp [toggle,e]
    · exact fun _ _ ↦ toggle_diff ..
    · exact fun _ _ ↦ diff_toggle ..
    · exact fun _ _ ↦ rfl
  have sz : t.card = Fintype.card J - s.card := by
    unfold t
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  rw [eq,sum_powerset,sum_mul,sz,mass]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_powersetCard j t (fun i ↦ wt i s.card),sz,nsmul_eq_mul]
  have h := Nat.choose_mul (n:=Fintype.card J) (k:=j+s.card) (s:=s.card) (by omega)
  rw [Nat.add_sub_cancel] at h
  have pos : 0 < ((j+s.card).choose s.card:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  unfold wt
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_eq_iff pos.ne',mul_comm]
  exact_mod_cast h.symm

/-- Meshulam's estimate for private Boolean points with d fixed coordinates. -/
theorem family (F : Finset X) (z : X → J → Bool) (s : X → Finset J) {d : ℕ}
    (le : d ≤ Fintype.card J) (dim : ∀ i ∈ F, (s i).card = d)
    (priv : ∀ i ∈ F, ∀ k ∈ F, i ≠ k → ∃ j ∈ s k, z i j ≠ z k j) :
    (F.card:ℝ) ≤ (2:ℝ)^Fintype.card J * (Fintype.card J).choose d / mass (Fintype.card J) d := by
  let a := fun (x : J → Bool) i ↦ diff (z i) x
  have one (x : J → Bool) :
      (∑ i ∈ F, if x ∈ points (z i) (s i) then wt (a x i).card (s i).card else 0) ≤ 1 := by
    rw [← sum_filter]
    apply pairs_bound univ _ (a x) s
    · exact fun i _ ↦ ⟨subset_univ _,subset_univ _⟩
    · intro i hi j hj h
      exact (mem_filter.mp hj).2 ((mem_filter.mp (mem_filter.mp hi).2).2 j h)
    · intro i hi k hk ne
      obtain ⟨j,hj,e⟩ := priv i (mem_filter.mp hi).1 k (mem_filter.mp hk).1 ne
      have g := (mem_filter.mp (mem_filter.mp hk).2).2 j hj
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,fun b ↦ e (b.trans g.symm)⟩,hj⟩
  have h := sum_le_sum (s:=univ) (fun x _ ↦ one x)
  rw [sum_comm,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,
      mul_one,Nat.cast_pow,Nat.cast_ofNat] at h
  apply (le_div_iff₀ (positive le)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  rw [sum_mul,← nsmul_eq_mul,← sum_const]
  refine le_of_eq (sum_congr rfl fun i hi ↦ ?_)
  rw [sum_ite_mem,univ_inter,← dim i hi]
  exact (total (z i) (s i)).symm

def bound (M T : ℕ) : ℝ :=
  (2:ℝ)^M * M.choose (min T M) / mass M (min T M)

/-- Restrict only for the private-point count. Each original cell costs at most B. -/
theorem subcover (L : Finset X) (v : X → J → Bool) (B T : ℕ)
    (spec : ∀ x ∈ L, ∃ s : Finset J, s.card ≤ T ∧
      (L.filter fun y ↦ agrees (v x) (v y) s).card ≤ B) :
    (L.card:ℝ) ≤ B * bound (Fintype.card J) T := by
  choose! S size cap using spec
  let f (i : X) := L.filter fun y ↦ agrees (v i) (v y) (S i)
  let covers := L.powerset.filter fun C ↦ L ⊆ C.biUnion f
  have ne : covers.Nonempty := by
    refine ⟨L,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),?_⟩⟩
    intro i hi
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hi,fun _ _ ↦ rfl⟩⟩
  obtain ⟨C,hc,minimal⟩ := exists_min_image covers Finset.card ne
  obtain ⟨sub,cover⟩ := mem_filter.mp hc
  have subL := mem_powerset.mp sub
  have privatePoint (i) (hi : i ∈ C) :
      ∃ x ∈ f i, ∀ k ∈ C, i ≠ k → x ∉ f k := by
    by_contra! h
    have bad : C.erase i ∈ covers := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans subL),?_⟩
      intro x hx
      obtain ⟨k,g,hxk⟩ := mem_biUnion.mp (cover hx)
      by_cases eq : k = i
      · subst k
        obtain ⟨j,m,neq,t⟩ := h x hxk
        exact mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨neq.symm,m⟩,t⟩
      exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨eq,g⟩,hxk⟩
    exact (card_erase_lt_of_mem hi).not_ge (minimal _ bad)
  have pointsExist : ∃ p : X → X, ∀ i ∈ C, p i ∈ f i ∧ ∀ k ∈ C, i ≠ k → p i ∉ f k := by
    by_cases a : Nonempty X
    · let : Inhabited X := Classical.inhabited_of_nonempty a
      choose! p mem no using privatePoint
      exact ⟨p,fun i hi ↦ ⟨mem i hi,no i hi⟩⟩
    exact ⟨id,fun i _ ↦ (a ⟨i⟩).elim⟩
  obtain ⟨p,hp⟩ := pointsExist
  let d := min T (Fintype.card J)
  have pad (i) (hi : i ∈ C) : ∃ s, S i ⊆ s ∧ s ⊆ univ ∧ s.card = d :=
    exists_subsuperset_card_eq (subset_univ (S i))
      (le_min (size _ (subL hi)) (card_le_univ _)) (by rw [card_univ];exact min_le_right ..)
  choose! s inc _ dim using pad
  have priv (i) (hi : i ∈ C) (k) (hk : k ∈ C) (e : i ≠ k) :
      ∃ j ∈ s k, v (p i) j ≠ v (p k) j := by
    by_contra! agree
    apply (hp i hi).2 k hk e
    have g := (mem_filter.mp (hp k hk).1).2
    refine mem_filter.mpr ⟨(mem_filter.mp (hp i hi).1).1,fun j hj ↦ ?_⟩
    exact (g j hj).trans (agree j (inc k hk hj)).symm
  have lim : (C.card:ℝ) ≤ bound (Fintype.card J) T :=
    family C (fun i ↦ v (p i)) s (min_le_right ..) dim priv
  have count : L.card ≤ B*C.card := by
    apply (card_le_card cover).trans
    apply card_biUnion_le.trans
    rw [Nat.mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul C _ B fun i hi ↦ cap i (subL hi)
  exact (Nat.cast_le.mpr count).trans (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg _))

variable {I K V : Type} [Fintype I] [Field K] [Fintype K]
variable (A : I → I → K) (owner : J → I) (code : J → K → Bool) (G : Graph J V) (T : ℕ)

theorem product_bound (B : ℕ) :
    ((small A owner code G T B).card:ℝ) ≤ B * bound (Fintype.card J) T := by
  apply subcover _ (bits owner code)
  intro x hx
  obtain ⟨s,t,h⟩ := (mem_filter.mp hx).2
  refine ⟨s,t,le_trans ?_ h⟩
  rw [← Fintype.card_piFinset]
  apply card_le_card
  intro y hy
  apply Fintype.mem_piFinset.mpr
  intro i
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro j hj e
  subst i
  exact ((mem_filter.mp hy).2 j hj).symm

variable [Nonempty I]

theorem meshulam (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    let q := Fintype.card K
    let n := Fintype.card I
    let R := bound (Fintype.card J) T
    let E := (errors A owner code G T).card
    ((correct A owner code G T).card:ℝ) ≤ min
      ((q:ℝ)*R + factor n q * E)
      ((q:ℝ)*2^n*R + ((3+√(5:ℝ))/2)*E) := by
  apply le_min
  · have h := split_count A owner code G T zero mix
    unfold light at h
    exact h.trans (add_le_add_left (product_bound A owner code G T (Fintype.card K)) _)
  · apply (golden_split A owner code G T zero mix).trans
    apply add_le_add_left
    have c := product_bound A owner code G T (cutoff (Fintype.card I) (Fintype.card K))
    unfold cutoff at c
    push_cast at c
    exact c

end Branching.Program.Paper.Encoded.HarmonicBound.Separation.Subcubes
end
