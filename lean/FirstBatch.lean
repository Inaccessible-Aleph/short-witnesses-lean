import JointTest

/-!
# An inexpensive first block of disclosures

One product comparison for the entire block suffices. The size of the
support of an individual test is bounded on the actual input only.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K I : Type} {ls : List (Bits K)} {xs us : List K} {k a w s d : Nat}
variable (T : I → Test K) (rs : List I)

theorem record_outside {f : Bits K × List Nat}
    (x : Bits K) (hx : x ∈ fiber ls (record T rs xs) f) : Outside xs x f.1 := by
  have p := congrArg Prod.fst (mem_fiber.mp hx).2
  change hide xs x = f.1 at p
  intro i hi
  simpa [hide,hi] using congrFun p i

theorem first_block (nd : ls.Nodup) (nx : xs.Nodup) (hk : 0 < k)
    (v : ∀ j ∈ rs, (T j).Valid ls) :
    32*volume T [] xs k ls ≤ 16*volume T rs xs k ls +
      card ls*(card xs*(17+16*prec k)+80*prec k)+64*tariff (totalTouch T rs) ls xs := by
  obtain ⟨J,u,eq,t⟩ := joint T rs v
  let B := fun _ : Unit ↦ J
  have e : volume T rs xs k ls = volume B [()] xs k ls := by
    apply count_agree
    intro x hx
    unfold value
    rw [joint_cell T rs eq xs x hx]
  have e₀ : volume T [] xs k ls = volume B [] xs k ls := rfl
  let P := card xs*(17+16*prec k)+80*prec k
  let f := fun x ↦ Mass.count xs (totalTouch T rs x)
  have h : Mass.count ls (fun x ↦ 16*(drops B [] xs k ls [()] x + value B [] xs k ls x)) ≤
      Mass.count ls (fun x ↦ P+64*f x) := by
    apply by_cells ls (record B [] xs)
    intro i
    let ys := fiber ls (record B [] xs) i
    have sub : ys ⊆ ls := fun _ m ↦ (mem_fiber.mp m).1
    have h := J.info (u.restrict J sub) (nd.filter _) nx i.1 (record_outside B [])
      (plain K) (plain_strong K) (by decide) hk
    have b := plain_total hk xs ys
    have c := plain_bound T rs hk t xs ys
    rw [Mass.scale,Mass.add,drop_record,on_record,Mass.count_cons,Mass.count_nil,
      Rat.add_zero,Mass.add,constant,Mass.scale]
    change 16*(entropy k ys J.pick + bulk k ys) ≤ card ys*P+64*tariff (totalTouch T rs) ys xs
    unfold P
    grind
  rw [Mass.scale,Mass.add,drops_sum,Mass.count_cons,Mass.count_nil,Rat.add_zero,Mass.add,
    constant,Mass.scale] at h
  rw [e,e₀]
  unfold f P at h
  unfold volume tariff at *
  grind

def Budget (ls : List (Bits K)) (us : List K) (m : Nat) : Prop :=
  ∀ j ∈ rs, ∀ x ∈ ls, Mass.count us ((T j).touch x) ≤ (m:Rat)

theorem block_budget {m : Nat} (h : Budget T rs ls us m)
    (cap : 8192*(rs.length*m) ≤ us.length) :
    tariff (totalTouch T rs) ls us ≤ card us*(card ls*tiny 13) := by
  have z : (8192:Rat)*(card rs*(m:Rat)) ≤ card us := by
    have q := Rat.natCast_le_natCast.mpr cap
    rw [Rat.natCast_mul,Rat.natCast_mul] at q
    exact q
  have p : card rs*(m:Rat) ≤ card us*tiny 13 := by
    have q := Rat.mul_le_mul_of_nonneg_right z (tiny_nn 13)
    have e : (8192:Rat)*tiny 13 = 1 := two_one 13
    have t := congrArg (fun x ↦ x*(card rs*(m:Rat))) e
    grind
  rw [show card us*(card ls*tiny 13)=card ls*(card us*tiny 13) by grind,←constant]
  apply count_le
  intro x hx
  unfold totalTouch
  rw [Mass.commute_count]
  have q := count_le rs _ (fun _ ↦ (m:Rat)) (fun j hj ↦ h j hj x hx)
  rw [constant] at q
  exact Rat.le_trans q p

theorem first_average (hk : 0 < k) (nd : ls.Nodup) (nu : us.Nodup)
    (v : ∀ j ∈ rs, (T j).Valid ls) {m : Nat} (b : Budget T rs ls us m)
    (cap : 8192*(rs.length*m) ≤ us.length) (hs : 0 < s) (h : s ≤ us.length) :
    32*H T [] us ls k s ≤ 16*H T rs us ls k s +
      card ls*((s:Rat)*(17+16*prec k)+80*prec k)+64*((s:Rat)*(card ls*tiny 13)) := by
  let f := fun xs ↦ 32*volume T [] xs k ls
  let g := fun xs ↦ 16*volume T rs xs k ls +
    card ls*((s:Rat)*(17+16*prec k)+80*prec k)+64*tariff (totalTouch T rs) ls xs
  have a : layer us s f ≤ layer us s g := by
    apply layer_le h
    intro xs u e
    have t := first_block T rs nd (u.nodup nu) hk v
    rw [show card xs = (s:Rat) by rw [card,e]] at t
    exact t
  unfold f g at a
  rw [Mass.scale,Mass.add,Mass.add,Mass.scale,(avg_layer us s).const,Mass.scale] at a
  have := tariff_cap nu hs h (block_budget T rs b cap)
  unfold H
  grind

theorem first_rate (hk : 0 < k) (fine : 128*prec k ≤ 1) {all : List K}
    (nd : ls.Nodup) (na : all.Nodup) (sub : us.Sublist all)
    (fix : ∀ x ∈ ls, ∀ y ∈ ls, Outside all x y)
    (dense : big all.length ≤ big d * card ls)
    (v : ∀ j ∈ rs, (T j).Valid ls) {m : Nat} (b : Budget T rs ls us m)
    (cap : 8192*(rs.length*m) ≤ us.length)
    (a : 16*d+16 ≤ s) (h : s ≤ us.length) :
    card ls ≤ 2*rate T rs us ls k s := by
  have hs : 0 < s := by omega
  have e := H_start T hk nd na sub fix dense h
  have g := first_average T rs hk nd (sub.nodup na) v b cap hs h
  rw [rescale T rs us ls k hs] at g
  have z := Rat.natCast_le_natCast.mpr a
  rw [Rat.natCast_add,Rat.natCast_mul] at z
  have p := Rat.mul_le_mul_of_nonneg_right fine (Rat.natCast_nonneg (a:=s))
  have j : 8192*tiny 13=1 := two_one 13
  have l : 8*(s:Rat)+((s:Rat)*(17+16*prec k)+80*prec k)+64*((s:Rat)*tiny 13)
      ≤ 32*((s:Rat)-(d:Rat)-prec k) := by
    have := congrArg (fun x ↦ x*(s:Rat)) j
    grind
  have := Rat.mul_le_mul_of_nonneg_left l (card_nn ls)
  apply Rat.le_of_mul_le_mul_left _ (rn hs)
  grind

theorem first_potential (hk : 0 < k) (fine : 128*prec k ≤ 1) {all : List K}
    (nd : ls.Nodup) (na : all.Nodup) (sub : us.Sublist all)
    (fix : ∀ x ∈ ls, ∀ y ∈ ls, Outside all x y)
    (dense : big all.length ≤ big d * card ls)
    (v : ∀ j ∈ rs, (T j).Valid ls) {m : Nat} (b : Budget T rs ls us m)
    (cap : 8192*(rs.length*m) ≤ us.length)
    (ha : 16*d+16 ≤ a) (h : a+w ≤ us.length) :
    harmonic a w*card ls ≤ 2*potential T rs us ls k a w := by
  unfold harmonic potential
  rw [←Mass.right,←Mass.scale]
  apply count_le
  intro s hs
  have := between hs
  have u := first_rate T rs hk fine nd na sub fix dense v b cap (s:=s+1) (by omega) (by omega)
  have q := Rat.mul_le_mul_of_nonneg_left u
    (Rat.le_of_lt (Rat.inv_pos.mpr (rn (show 0 < s by omega))))
  unfold term
  grind

end Branching.Program.Information
