import ClockWindow
noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Paper Paper.ClockProof
open scoped Classical

open Logarithm
variable {H m D p E N n t j a S d : ℕ}

namespace Scales
variable (c : Scales H m D p E)
include c

theorem costs : 18*p ≤ E ∧ 2*p ≤ spacing (D+7) ∧ 2^demand D ≤ E := by
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  obtain ⟨_,_,dp,_,_⟩ := c.scales
  have h : 1024 ≤ p := by omega
  have h2 : 1024^2 ≤ p^2 := Nat.pow_le_pow_left h _
  have pp : 0 < p := by omega
  have l : 18*p ≤ E := by
    calc
      _ ≤ p*p := Nat.mul_le_mul_right _ (by omega)
      _ ≤ p^4 := by rw [← pow_two]; exact Nat.pow_le_pow_right pp (by decide)
      _ ≤ E := by rw [c.he]; exact Nat.lt_two_pow_self.le
  have r : spacing (D+7) = p*256*(D+8) := by
    rw [spacing,show D+7+1=D+8 by omega,pow_add,← c.hp]
    norm_num
  refine ⟨l,?_,?_⟩
  · rw [r]
    exact le_trans (by omega : 2*p ≤ p*256) (Nat.le_mul_of_pos_right _ (by omega))
  have b : demand D ≤ p^4 := by
    rw [demand,r]
    calc
      _ ≤ 64*(p*256*(2*p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 32768*p^2 := by ring
      _ ≤ p^2*p^2 := Nat.mul_le_mul_right _ (by omega)
      _ = p^4 := by ring
  rw [c.he]
  exact Nat.pow_le_pow_right (by decide) b

theorem budgets (size : n ≤ N) (len : N ≤ 9*n) (small : j*E^2 ≤ 2*N)
    (low : N ≤ j^2) (nn : 5 ≤ N) :
    2 ≤ j ∧ N ≤ (p*j)^2 ∧ 2*j ≤ n ∧ 4096*(p*j) ≤ n ∧
    2^demand D*(p*j) ≤ n ∧ 7*(p*j)+2 ≤ N/H := by
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  obtain ⟨l,_,d⟩ := c.costs
  have jp : 2 ≤ j := by
    by_contra! h
    have y := Nat.pow_le_pow_left (show j ≤ 1 by omega) 2
    omega
  have pj := Nat.le_mul_of_pos_left j (by omega : 0 < p)
  have b : E*(p*j) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < E)
    calc
      _ = p*(j*E^2) := by ring
      _ ≤ p*(18*n) := Nat.mul_le_mul_left _ (by omega)
      _ = 18*p*n := by ring
      _ ≤ E*n := Nat.mul_le_mul_right _ l
  have col := (Nat.mul_le_mul_right (p*j) (by omega : 4096 ≤ E)).trans b
  refine ⟨jp,low.trans (Nat.pow_le_pow_left pj _),by omega,col,
    (Nat.mul_le_mul_right _ d).trans b, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  calc
    _ ≤ 9*(p*j)*H := Nat.mul_le_mul_right _ (by omega)
    _ = 9*H*(p*j) := by ring
    _ ≤ E*(p*j) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ N := b.trans size

theorem pack (ht : 2^20*(t+1) ≤ H) (pn : p ≤ N) (len : N ≤ 9*n) :
    ∃ a : ℕ, t*N ≤ p*a ∧ p*a ≤ H*n ∧
      ∀ b : ℕ, b*H ≤ p → 8192*(b*a) ≤ n := by
  obtain ⟨hh,hp,_,_⟩ := c.enough
  have h : 0 < p := by omega
  let a := t*N/p+1
  have u : t*N ≤ p*a ∧ p*a ≤ (t+1)*N := by
    unfold a
    rw [mul_add,mul_one,add_mul,one_mul]
    have d := Nat.div_add_mod (t*N) p
    have r := Nat.mod_lt (t*N) h
    omega
  have v : 8192*(p*a) ≤ H*n := by
    calc
      _ ≤ 8192*((t+1)*(9*n)) := Nat.mul_le_mul_left _ (u.2.trans (Nat.mul_le_mul_left _ len))
      _ = (73728*(t+1))*n := by ring
      _ ≤ H*n := Nat.mul_le_mul_right _ (by omega)
  refine ⟨a,u.1,by omega,?_⟩
  intro b hb
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < H)
  rw [show H*(8192*(b*a))=8192*((b*H)*a) by ring]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)).trans v

end Scales


variable {K Q : Type} {ts : List Q} {ls : List (Bits K)} {q : Q}
variable (P : Parts K) (G : Graph K Q)

theorem all_budget (ok : G.Legal P) (nu : P.all.Nodup)
    (recOK : ∀ x ∈ ls, G.AtRecord a x q ts) :
    Budget (atStep P G a q ts) (indices ts.length) ls P.all a := by
  induction ts generalizing q with
  | nil => simp [Budget,indices]
  | cons t ts ih =>
    intro j hj x hx
    rw [List.length_cons,indices] at hj
    simp only [AtRecord] at recOK
    rcases List.mem_cons.mp hj with e|e
    · rw [atStep,ite_eq_left e]
      apply book_budget _ _ nu
      obtain ⟨v,hv,f⟩ := (recOK x hx).1
      have m := first_fits x (G.book P a q t) ⟨v,(G.book_iff P ok).mpr hv,f⟩
      exact ((G.book_iff P ok).mp m.1).2
    rw [tailStep P G e]
    exact ih (fun x hx ↦ (recOK x hx).2) _ e x hx
end Branching.Program.Strong
end
