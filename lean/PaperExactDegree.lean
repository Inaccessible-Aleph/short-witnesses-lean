import PaperNormalForm
import PaperDegree
import TripleGrid

/-! The degree is intrinsic to the Boolean function. -/
noncomputable section
namespace Branching.Program.Paper.ANF
open Family Family.Formula Branching.Program.Finite Finset
open scoped Classical
variable {N : ℕ}

def slots (N : ℕ) := cross (left N) (cross (right N) (cross (rows N) (rows N)))

theorem blocks (N : ℕ) : (rows N ++ (left N ++ right N)).Nodup := by
  unfold left right
  rw [List.take_append_drop]
  unfold rows rest
  rw [List.take_append_drop]
  exact List.nodup_finRange N

theorem distinct (N : ℕ) : (slots N).Nodup := by
  obtain ⟨a,b,_⟩ := List.nodup_append.mp (blocks N)
  have h := List.nodup_append.mp b
  exact Three.cross_nodup h.1 (Three.cross_nodup h.2.1 (Three.cross_nodup a a))

theorem parity_sum {I : Type} [DecidableEq I] (l : List I) (nd : l.Nodup) (p : I → Bool) :
    z (parity l p) = ∑ i ∈ l.toFinset, z (p i) := by
  induction l with
  | nil => simp [parity,z]
  | cons i l ih =>
    have h := List.nodup_cons.mp nd
    rw [parity,xor_z,ih h.2,List.toFinset_cons,sum_insert (by simpa using h.1)]

attribute [local instance] Canonical.irr Canonical.charTwo

def coefficient (N : ℕ) : Slot (Fin N) → Bool :=
  coeff (Family.degree N) (Canonical.table N).point

def normal (N : ℕ) := collect (slots N).toFinset (coefficient N)

theorem anf (N : ℕ) (h : ∀ x, Canonical.quartic N x =
    eval (gates (Canonical.table N)) x) : Represents (Canonical.quartic N) (normal N) := by
  intro s
  rw [h,eval,gates,terms,parity_map,← slots,parity_sum _ (distinct N),normal,expand]
  apply sum_congr rfl
  rintro ⟨i,j,a,b⟩ _
  simp only [gate,coefficient,support,insert_subset_iff,singleton_subset_iff,z]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> grind

theorem pair {i j a b : Fin N} (hi : i ∈ left N) (hj : j ∈ right N)
    (ha : a ∈ rows N) (hb : b ∈ rows N) (ab : a ≠ b) :
    normal N {i,j,a,b} =
      z (coefficient N (i,j,a,b) ^^ coefficient N (i,j,b,a)) := by
  obtain ⟨_,hyz,hux⟩ := List.nodup_append.mp (blocks N)
  have yz := (List.nodup_append.mp hyz).2.2
  let S : Finset (Fin N) := {i,j,a,b}
  let A := (i,j,a,b)
  let B := (i,j,b,a)
  let L := (slots N).toFinset
  have ma : A ∈ L := by simp [A,L,slots,mem_cross,hi,hj,ha,hb]
  have mb : B ∈ L := by simp [B,L,slots,mem_cross,hi,hj,ha,hb]
  have ne : B ≠ A := by simp [A,B,Ne.symm ab]
  have only (t) (ht : t ∈ L) (eq : support t = S) : t = A ∨ t = B := by
    obtain ⟨u,v,c,d⟩ := t
    simp only [L,List.mem_toFinset,slots,mem_cross] at ht
    obtain ⟨uL,vR,cU,dU⟩ := ht
    have uS : u ∈ S := eq ▸ (by simp [support] : u ∈ support (u,v,c,d))
    have vS : v ∈ S := eq ▸ (by simp [support] : v ∈ support (u,v,c,d))
    have eq1 : u = i := by
      have x := yz u uL j hj
      have y := hux a ha u (List.mem_append.mpr (.inl uL))
      have w := hux b hb u (List.mem_append.mpr (.inl uL))
      simp only [S,mem_insert,mem_singleton] at uS
      grind
    have eq2 : v = j := by
      have x := yz i hi v vR
      have y := hux a ha v (List.mem_append.mpr (.inr vR))
      have w := hux b hb v (List.mem_append.mpr (.inr vR))
      simp only [S,mem_insert,mem_singleton] at vS
      grind
    subst u v
    have am : a ∈ support (i,j,c,d) := eq.symm ▸ (by simp [S] : a ∈ S)
    have bm : b ∈ support (i,j,c,d) := eq.symm ▸ (by simp [S] : b ∈ S)
    have ai := hux a ha i (List.mem_append.mpr (.inl hi))
    have aj := hux a ha j (List.mem_append.mpr (.inr hj))
    have bi := hux b hb i (List.mem_append.mpr (.inl hi))
    have bj := hux b hb j (List.mem_append.mpr (.inr hj))
    simp only [support,mem_insert,mem_singleton] at am bm
    simp only [A,B,Prod.mk.injEq]
    grind
  let f := fun t ↦ if support t = S then z (coefficient N t) else 0
  change ∑ t ∈ L, f t = _
  rw [xor_z,← sum_erase_add _ _ ma, sum_eq_single B]
  · have e : support B = S := by ext x; simp [B,S,support,or_comm]
    rw [show f B = z (coefficient N B) from ite_eq_left e,
      show f A = z (coefficient N A) from ite_eq_left rfl,add_comm]
  · intro t ht n
    obtain ⟨v,m⟩ := mem_erase.mp ht
    exact ite_eq_right (fun h ↦ (only _ m h).elim v n)
  · exact fun h ↦ False.elim (h (mem_erase.mpr ⟨ne,mb⟩))

theorem exact_degree (hn : 4096 ≤ N/5) :
    AtMost (Canonical.quartic N) 4 ∧ ¬ AtMost (Canonical.quartic N) 3 := by
  obtain ⟨h,i,hi,j,hj,a,ha,b,hb,nd,w⟩ := quartic_degree hn
  have rep := anf N h
  refine ⟨⟨normal N,rep,collect_bound _ _⟩,?_⟩
  rintro ⟨f,p,small⟩
  have card : ({i,j,a,b} : Finset (Fin N)).card = 4 := by
    simpa using List.toFinset_card_of_nodup nd
  have ab : a ≠ b := by simp at nd; tauto
  have v := small _ (show 3 < ({i,j,a,b} : Finset (Fin N)).card by omega)
  rw [unique p rep,pair hi hj ha hb ab] at v
  change (coefficient N (i,j,a,b) ^^ coefficient N (i,j,b,a)) = true at w
  rw [w] at v
  exact one_ne_zero v

end Branching.Program.Paper.ANF
