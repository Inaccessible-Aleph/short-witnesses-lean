import PaperClockStep

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

namespace Model
variable {n p : ℕ} (M : Model n p) {K s t : ℝ}

theorem fair_bill (hs : 0 ≤ s) {X : Cell (Fin n)} (sub : X ⊆ M.X) (k : Fin n) :
    M.bill (1/2) (fair n) X s k ≤ av X (fun x ↦ 3*s*M.degree x k) := by
  rw [bill,eav]
  apply av_le
  intro x hx
  have e := mul_le_mul_of_nonneg_left (M.light_prob hs x k) (by norm_num : (0:ℝ) ≤ 3)
  rw [mul_assoc]
  apply le_trans _ e
  rw [← times]
  apply monoE (exp_pos _).le (surv_le hs)
  intro I _
  rw [M.stamp_eq (sub hx)]
  split
  · rw [mul_one]; exact half_price
  · simp [literal]

theorem start_cell (hs : 0 ≤ s) (D : List (Fin n)) (nd : D.Nodup) {x : W n} (hx : x ∈ M.X) :
    let V := extCell M.X D x
    2*bits V - (D.length:ℝ) - av V (fun y ↦ 3*s*∑ k ∈ D.toFinset, M.degree y k) ≤
      E (exp (-s)) (allL p)
        (fun I ↦ av V fun y ↦ bits (V.filter fun z ↦ M.tag I z = M.tag I y)) := by
  intro V
  have sub : V ⊆ M.X := fun _ h ↦ (cell_iff.mp h).1
  have ne : V.Nonempty := ⟨x,inside _ _ hx⟩
  have fixed : ∀ y ∈ V, ∀ z ∈ V, ∀ k ∉ D.toFinset, y k = z k := by
    intro y hy z hz k hk
    have out := mt List.mem_toFinset.mpr hk
    exact ((cell_iff.mp hy).2.2 k out).trans ((cell_iff.mp hz).2.2 k out).symm
  have e := M.averaged_price ne sub (fair n) D.toFinset fixed
    (by norm_num : (0:ℝ)<1/2) (by norm_num) hs
  have h := sum_le_sum (s:=D.toFinset) fun k _ ↦ M.fair_bill hs sub k
  simp only [fair_log V ne,sum_const,nsmul_eq_mul,mul_one,List.toFinset_card_of_nodup nd] at e
  simp_rw [mul_sum,av_sum]
  linarith

theorem start_mask (hs : 0 ≤ s) (D : List (Fin n)) (nd : D.Nodup) :
    (D.length:ℝ) - 2*(n - bits M.X) - av M.X (fun x ↦ 3*s*∑ k ∈ D.toFinset, M.degree x k)
      ≤ M.clockH D s := by
  let V := extCell M.X D
  have a := av_le (X:=M.X) fun x hx ↦ M.start_cell hs D nd hx
  have b := tower M.X (fun _ ↦ (0:ℕ)) D
    (fun _ x ↦ 3*s*∑ k ∈ D.toFinset, M.degree x k)
  let f := fun (I : List (Fin p)) (Y : Cell (Fin n)) (x : W n) ↦
    bits (Y.filter fun y ↦ M.tag I y = M.tag I x)
  have e : av M.X (fun x ↦ E (exp (-s)) (allL p)
      fun I ↦ av (V x) (f I (V x))) = M.clockH D s := by
    rw [← eav,clockH]
    apply eqE
    intro I _
    refine (tower M.X (fun _ ↦ (0:ℕ)) D (f I)).trans ?_
    apply av_eq
    intro x _
    apply congrArg bits
    ext y
    simp only [Y,cell,mem_filter,true_and]
    tauto
  change av M.X (fun x ↦ av (extCell M.X D x) (fun y ↦ 3*s*∑ k ∈ D.toFinset, M.degree y k)) = _ at b
  rw [av_sub,av_sub,av_mul,av_const M.ne,b,e] at a
  linarith [exterior M.X M.ne D nd]

def size (t : ℝ) := (M.U.card:ℝ)*t
def H (s t : ℝ) := E t M.U.toList fun D ↦ M.clockH D s
def L (s t : ℝ) := E t M.U.toList fun D ↦ M.clockSum D s
def F (s t : ℝ) := M.H s t / M.size t
def G (s t : ℝ) := (M.L s t - M.H s t) / M.size t

def Budget (K : ℝ) := ∀ x ∈ M.X, (M.load x : ℝ) ≤ K*M.U.card
def delta := (n:ℝ) - bits M.X

theorem start (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : t ≤ 1) (bu : M.Budget K) :
    M.size t - 2*M.delta - 3*s*K*M.size t ≤ M.H s t := by
  have a := monoE ht hu M.U.toList fun D hd ↦ M.start_mask hs D (hd.nodup M.U.nodup_toList)
  rw [minus,minus,lengthE,con,eav,Finset.length_toList] at a
  have b : av M.X (fun x ↦ E t M.U.toList
      fun D ↦ 3*s*∑ k ∈ D.toFinset, M.degree x k) ≤ 3*s*K*M.size t := by
    apply av_bound M.ne
    intro x hx
    rw [times,restrictSum _ _ M.U.nodup_toList,toList_toFinset]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((M.load_le x).trans (bu x hx)) ht)
        (show 0 ≤ 3*s by positivity)).trans_eq
    unfold size
    ring
  exact (sub_le_sub_left b _).trans a

end Model
end Branching.Program.Paper.ClockProof
