import TailAdvance

/-!
# Escalating the cutoff only at batch boundaries

The same initial table controls the cost of all the later thresholds.
The number of batches and each loss are independent of the input size.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {h v p A a w n k b M d : Nat} {r : Rat}
variable {K I : Type} {ls : List (Bits K)} {us : List K} {g : Bits K → K → Rat}

theorem offset_caps (pos : 1 ≤ v) (hv : (h:Rat) ≤ big v) (hp : 8*v ≤ p)
    (c : ceiling n ≤ big v) :
    4*big (2*v+1)*(h:Rat) ≤ big p ∧
    4*big (2*v+1)*(h:Rat)*ceiling n ≤ big (8*v) := by
  have m : 4*big (2*v+1)*(h:Rat) ≤ big (3*v+3) := by
    have u := Rat.mul_le_mul_of_nonneg_left hv (big_nn (2+(2*v+1)))
    rw [big_prod,show 2+(2*v+1)+v=3*v+3 by omega,←big_prod 2 (2*v+1)] at u
    exact u
  have z := product_mono (Rat.mul_nonneg (Rat.mul_nonneg
    (show (0:Rat) ≤ 4 by decide) (big_nn (2*v+1))) Rat.natCast_nonneg) (big_nn v) m c
  rw [big_prod] at z
  exact ⟨Rat.le_trans m (big_mono (by omega)),Rat.le_trans z (big_mono (by omega))⟩

theorem offset_price (D : Resolution n k r) (ha : 0 < a)
    (pos : 1 ≤ v) (hv : (h:Rat) ≤ big v) (hp : 8*v ≤ p)
    (c : ceiling n ≤ big v)
    (long : 16*big p*((n:Rat)+1) ≤ harmonic a w)
    (fine : 16*big p*slack n k r ≤ 1) (ls : List (Bits K)) :
    big (2*v+1)*(h:Rat)*offset n k r (8*v) ls a w ≤ harmonic a w*card ls := by
  obtain ⟨u,z⟩ := offset_caps pos hv hp c
  have m := Rat.mul_le_mul_of_nonneg_right u (show 0 ≤ (n:Rat)+1 by grind)
  have l := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt (slack_pos D))
  have t := Rat.mul_le_mul_of_nonneg_right z (tiny_nn (8*v))
  rw [two_one] at t
  have a₀ := Rat.mul_nonneg (harmonic_nn ha w) (card_nn ls)
  have l₁ := Rat.mul_le_mul_of_nonneg_right
    (show 4*big (2*v+1)*(h:Rat)*((n:Rat)+1) ≤ harmonic a w by
      have := Rat.mul_nonneg (big_nn p) (show 0 ≤ (n:Rat)+1 by grind)
      grind) (card_nn ls)
  have l₂ := Rat.mul_le_mul_of_nonneg_right
    (show 4*big (2*v+1)*(h:Rat)*slack n k r ≤ 1 by
      have := Rat.mul_nonneg (big_nn p) (Rat.le_of_lt (slack_pos D))
      grind) a₀
  have l₃ := Rat.mul_le_mul_of_nonneg_right t a₀
  unfold offset jointCost
  grind

theorem keep_batch {m x y z : Rat} (pos : 1 ≤ v) (yn : 0 ≤ y)
    (before : m ≤ big v*x)
    (step : x ≤ big v*(y+(h:Rat)*z))
    (paid : big (2*v+1)*(h:Rat)*z ≤ m) :
    m ≤ big (4*v)*y := by
  have l := Rat.mul_le_mul_of_nonneg_left step (big_nn v)
  have a : big (2*v+1) = big v * big v * 2 := by
    rw [big_prod,show v+v=2*v by omega,eq_exp,Rat.pow_succ,←eq_exp]
  rw [a] at paid
  have b := Rat.mul_le_mul_of_nonneg_right (big_mono (show 2*v+1 ≤ 4*v by omega)) yn
  rw [a] at b
  grind

variable (T : I → Test K) (rs ps : List I)

theorem phase_bound (D : Resolution n k r) (nd : ls.Nodup) (nu : us.Nodup)
    (ha : 0 < a) (hi : a+w ≤ us.length)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (old : ∀ j ∈ rs, (T j).Valid ls)
    (R : ∀ j, Tail T rs ps g (A*j) j) (bound : tariff g ls us ≤ card us*card ls)
    (pos : 0 < h) (room : 1024*A*h ≤ b) (hp : 8*h ≤ p)
    (vv : 1 ≤ v) (hv : (h:Rat) ≤ big v) (c : ceiling n ≤ big v)
    (long : 16*big p*((n:Rat)+1) ≤ harmonic a w)
    (fine : 16*big p*slack n k r ≤ 1)
    (small : v*4^M ≤ h) (length : ps.length=b+M*h)
    (before : harmonic a w*card ls ≤ big v*potential T rs us ls k a w) :
    ∃ red blue : List I, blue.length=b ∧ rs ⊆ red ∧
      (∀ j ∈ ps, j ∈ red ∨ j ∈ blue) ∧
      harmonic a w*card ls ≤ big (v*4^M)*potential T red us ls k a w := by
  induction M generalizing rs ps v with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_mul,Nat.add_zero] at length ⊢
    exact ⟨rs,ps,length,List.Subset.refl _,fun _ e ↦ Or.inr e,before⟩
  | succ m ih =>
    have turn : v*4^(m+1) = 4*v*4^m := by rw [Nat.pow_succ]; grind
    rw [turn] at small ⊢
    have hs : v ≤ h :=
      Nat.le_trans (show v ≤ 4*v by omega)
        (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) small)
    have hr : 1024*A*h ≤ b + m*h := by omega
    rw [Nat.succ_mul,←Nat.add_assoc] at length
    obtain ⟨x,y,sy,rsub,ysub,vx,co,step⟩ :=
      tail_batch T rs ps D nd nu ha hi valid old (R (8*v)) bound pos hs hr length
    have start := keep_batch vv (potential_nonneg T x D.fine ha us ls w)
      before step (offset_price D ha vv hv (by omega : 8*v ≤ p) c long fine ls)
    have e := big_mono (show v ≤ 4*v by omega)
    obtain ⟨red,blue,size,sub,cover,f⟩ := ih (v:=4*v) x y
      (fun j hj ↦ valid j (ysub.subset hj)) vx
      (fun j ↦ Tail.restrict T rs ps (R j) rsub ysub)
      (by omega) (Rat.le_trans hv e) (Rat.le_trans c e) small sy start
    refine ⟨red,blue,size,fun _ hj ↦ sub (rsub hj),?_,f⟩
    intro j hj
    rcases co j hj with l|l
    · exact Or.inl (sub l)
    exact cover j l

theorem no_read_layer (D : Resolution n k r) {all : List K}
    (nd : ls.Nodup) (na : all.Nodup) (sub : us.Sublist all)
    (fix : ∀ x ∈ ls, ∀ y ∈ ls, Outside all x y)
    (dense : big all.length ≤ big d * card ls)
    (valid : ∀ j ∈ ps, (T j).Valid ls) {m : Nat} (budget : Budget T ps ls us m)
    (cap : 8192*(b*m) ≤ us.length) (ha : 16*d+16 ≤ a) (hi : a+w ≤ us.length)
    (pos : 0 < h) (room : 1024*A*h ≤ b) (hp : 8*h ≤ p)
    (vv : 1 ≤ v) (hv : (h:Rat) ≤ big v) (c : ceiling n ≤ big v)
    (long : 16*big p*((n:Rat)+1) ≤ harmonic a w)
    (fine : 16*big p*slack n k r ≤ 1) (precise : 128*prec k ≤ 1)
    (small : v*4^M ≤ h) (length : ps.length=b+M*h) (len : ps.length=A*b)
    (ne : ps ≠ []) :
    ∃ (red blue : List I) (j : Nat),
      blue.length=b ∧ (∀ i ∈ ps, i ∈ red ∨ i ∈ blue) ∧ a < j ∧ j ≤ a+w ∧
        (j:Rat)*card ls ≤ 4*big p*H T red us ls k j := by
  obtain ⟨r₀,y,size,u,base,high,bound⟩ := miss_base T ps ne len ls us
  have old (j : I) (hj : j ∈ r₀) := valid j (u hj)
  have cheap : Budget T r₀ ls us m := fun j hj ↦ budget j (u hj)
  have start := first_potential T r₀ D.fine precise nd na sub fix dense old cheap
    (size.symm ▸ cap) ha hi
  have l : 0 < a := by omega
  have i := Rat.mul_le_mul_of_nonneg_right (big_mono vv)
    (potential_nonneg T r₀ D.fine l us ls w)
  change 2*potential T r₀ us ls k a w ≤ _ at i
  obtain ⟨red,blue,sz,_,co,e⟩ :=
    phase_bound T r₀ ps D nd (sub.nodup na) l hi valid old
      (tail_miss T r₀ ps base high) bound pos room hp vv hv c long fine small length
      (Rat.le_trans start i)
  have u₀ := Rat.mul_pos (Rat.mul_pos (show (0:Rat) < 16 by decide) (big_pos p)) (s_pos n)
  rw [Rat.natCast_add] at u₀
  have z := Rat.mul_le_mul_of_nonneg_right
    (show big (v*4^M) ≤ 4*big p by
      have := big_mono (show v*4^M ≤ p by omega)
      have := big_nn p
      grind) (potential_nonneg T red D.fine l us ls w)
  obtain ⟨j,lo,up,mass⟩ := locate T red l (show 0 < harmonic a w by grind) (Rat.le_trans e z)
  exact ⟨red,blue,j,sz,co,lo,up,mass⟩

end Branching.Program.Information
