import Std

/- Independent referee calculation. All logarithms in the accompanying note are
base two. The algebraic part needs only natural numbers. We retain one extra
factor of the reserve to absorb every size below the original cutoff. -/
namespace AnonymousAudit

def cap (p : Nat) := 2^(64*(2^(p+8)*(p+8)) + 2^(2*p+16)+700)

private theorem combine {k d a u b : Nat}
    (hd : d ≤ k) (ha : a ≤ k) (hb : b ≤ k) (hu : u ≤ k) :
    u + (d+a+b + (d+a+b)) ≤ k * 8 := by omega

theorem upper (p : Nat) : 80*(p+1)*(cap p*cap p) ≤ 2^(2^(2*p+25)) := by
  have dh : 64 * (2^(p+8)*(p+8)) ≤ 2^(2*p+22) := calc
    _ ≤ 2^6 * (2^(p+8)*2^(p+8)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))
    _ = _ := by rw [←Nat.pow_add, ←Nat.pow_add]; congr 1; omega
  have hh : 2^(2*p+16) ≤ 2^(2*p+22) := Nat.pow_le_pow_right (by decide) (by omega)
  have h7 : 700 ≤ 2^(2*p+22) :=
    Nat.le_trans (show 700 ≤ 2^10 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have hp : p+8 ≤ 2^(2*p+22) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega))
  have k : 80*(p+1) ≤ 2^(p+8) := calc
    _ ≤ 2^7*2^(p+1) := Nat.mul_le_mul (by decide) (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = _ := by rw [←Nat.pow_add]; congr 1; omega
  unfold cap
  refine Nat.le_trans (Nat.mul_le_mul_right _ k) ?_
  rw [←Nat.pow_add, ←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 2*p+25 = (2*p+22)+3 by omega, Nat.pow_add 2 (2*p+22)]
  exact combine dh hh h7 hp

def slots (i : Nat) := i * 2^(4*i)
def tower (i : Nat) := 2^(2^(2^(5*i+5)))

theorem simplify (i : Nat) : 80*(slots i+1)*(cap (slots i)*cap (slots i)) ≤ tower i := by
  have s : slots i ≤ 2^(5*i) := calc
    _ ≤ 2^i * 2^(4*i) := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = _ := by rw [←Nat.pow_add]; congr 1; omega
  refine Nat.le_trans (upper (slots i)) ?_
  unfold tower
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.pow_add 2 (5*i) 5]
  have pos : 0 < 2^(5*i) := Nat.pow_pos (by decide)
  omega

/-- Remove the square-reserve threshold before choosing the time parameter. -/
theorem all_sizes (n p r c : Nat) (hc : 0 < c) (hr : 0 < r)
    (bound : r*r ≤ n/5 → n < 80*(p+1)*r*c) :
    n < 80*(p+1)*(r*r)*c := by
  by_cases large : r*r ≤ n/5
  · exact Nat.lt_of_lt_of_le (bound large) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hr)))
  · have small : n < 5*(r*r) := by omega
    have le : 5 ≤ 80*(p+1) := by omega
    exact Nat.lt_of_lt_of_le small (Nat.le_trans (Nat.mul_le_mul_right _ le)
      (Nat.le_mul_of_pos_right _ hc))

theorem finite (n i c : Nat) (hc : 0 < c)
    (bound : cap (slots i)*cap (slots i) ≤ n/5 →
      n < 80*(slots i+1)*cap (slots i)*c) :
    n < tower i * c :=
  Nat.lt_of_lt_of_le
    (all_sizes n (slots i) (cap (slots i)) c hc (Nat.pow_pos (by decide)) bound)
    (Nat.mul_le_mul_right _ (simplify i))

#print axioms simplify
#print axioms finite
end AnonymousAudit
