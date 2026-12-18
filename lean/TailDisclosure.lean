import TrimCosts
import FirstBatch

/-!
# One disclosure with a tail budget

The prefix supplies one table of weights for all layers. Coordinates
already certified are removed separately in each record class.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K I : Type} {ls : List (Bits K)} {xs us : List K}
variable {n k d z s : Nat} {r : Rat} {g : Bits K → K → Rat}

theorem combine_tail {q j v d a b c g h o u : Rat}
    (hu : 0 ≤ u) (hq : 33*u ≤ q) (hj : 1 ≤ j) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (one : c ≤ g+j*(v*(8*a+2*b)))
    (two : o ≤ 33*c+j*(v*(66*(d+1)*(a+b)))) :
    q*(d*(c-h))+u*o+q*(v*((3*d+2)*b)) ≤
    q*d*(g-h)+33*u*g+q*j*v*(16*(d+1)*(a+b)) := by
  have qp : 0 ≤ q := by grind
  have jp : 0 ≤ j := by grind
  have m := Rat.mul_le_mul_of_nonneg_left one (Rat.mul_nonneg qp hd)
  have m' := Rat.mul_le_mul_of_nonneg_left one hu
  have l := Rat.mul_le_mul_of_nonneg_left two hu
  have z := Rat.mul_le_mul_of_nonneg_right hq
    (Rat.mul_nonneg (Rat.mul_nonneg jp hv) ha)
  have z' := Rat.mul_le_mul_of_nonneg_right hq
    (Rat.mul_nonneg (Rat.mul_nonneg jp hv) hb)
  have z'' := Rat.mul_le_mul_of_nonneg_right hq
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg jp hv) hd) (Rat.add_nonneg ha hb))
  have t := Rat.mul_le_mul_of_nonneg_right hj
    (Rat.mul_nonneg (Rat.mul_nonneg qp hv) (Rat.mul_nonneg (show 0 ≤ 3*d+2 by grind) hb))
  have v₀ := Rat.mul_nonneg (Rat.mul_nonneg qp jp) hv
  have i := Rat.mul_nonneg v₀ ha
  have i' := Rat.mul_nonneg v₀ hb
  have w := Rat.mul_nonneg v₀ (Rat.mul_nonneg hd ha)
  have w' := Rat.mul_nonneg v₀ (Rat.mul_nonneg hd hb)
  grind

variable (T : I → Test K) (rs ps : List I)

theorem tail_cell (D : Resolution n k r) (nd : ls.Nodup) (ds : xs.Nodup)
    (x : Bits K) (fixed : ∀ y ∈ ls, Outside xs y x)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (old : ∀ j ∈ rs, (T j).Valid ls)
    (same : ∀ x ∈ ls, ∀ y ∈ ls, Agree T rs x y) (R : Tail T rs ps g d z)
    (hq : 33*(d:Rat) ≤ card ps) (hj : 1 ≤ card xs) :
    Mass.count ps (fun j ↦ entropy k ls (T j).pick) ≤
      card ps*(n:Rat)*(marginals k ls xs-bulk k ls) +
        33*(d:Rat)*marginals k ls xs + card ps*card xs*card ls*slack n k r +
        card ps*ceiling n*tiny z*tariff g ls xs := by
  by_cases e : ls = []
  · subst ls
    simp only [entropy,marginals,bulk,tariff,card,List.length_nil,Mass.count_nil, Mass.zero]
    grind
  obtain ⟨F,u,cap,h⟩ := safe_rates D e
  have a := count_le xs _ _ (fun i _ ↦ (h i).1)
  rw [Mass.add,constant] at a
  have b := count_le xs _ _ (fun i _ ↦ (h i).2)
  rw [Mass.add,Mass.scale,constant] at b
  have cost := weighted_expense T rs ps cap R ls xs
  have p := count_le ps _ _ (fun j hj ↦ (trimTest T rs (T j)).info
    (trim_valid T rs (T j) (valid j hj) old same) nd ds x fixed F u D.nonzero D.fine)
  rw [Mass.add,Mass.add,constant,constant] at p
  have w := combine_tail (h:=bulk k ls) Rat.natCast_nonneg hq hj (card_nn ls) Rat.natCast_nonneg
    (Rat.le_of_lt D.positive) (Rat.le_of_lt (prec_pos D.fine)) a b
  change Mass.count ps (fun j ↦ entropy k ls (T j).pick) ≤
    card ps * ((n:Rat)*(Test.crossTotal k F ls xs-bulk k ls)) +
      Mass.count ps (fun j ↦ (trimTest T rs (T j)).expense k F ls xs) +
      card ps * (card ls*((3*(n:Rat)+2)*prec k)) at p
  unfold Test.crossTotal at p
  unfold slack marginals
  grind

theorem tail_disclosure (xs : List K) (D : Resolution n k r)
    (nd : ls.Nodup) (ds : xs.Nodup)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (old : ∀ j ∈ rs, (T j).Valid ls)
    (R : Tail T rs ps g d z)
    (hq : 33*(d:Rat) ≤ card ps) (hj : 1 ≤ card xs) :
    Mass.count ps (fun j ↦ volume T rs xs k ls - volume T (j::rs) xs k ls) ≤
      card ps*(n:Rat)*(gains T rs xs k ls-volume T rs xs k ls) +
        33*(d:Rat)*gains T rs xs k ls + card ps*card xs*card ls*slack n k r +
        card ps*ceiling n*tiny z*tariff g ls xs := by
  let f := gain T rs xs k ls
  let v := value T rs xs k ls
  let p := fun x ↦ card ps*(n:Rat)*(f x-v x) + 33*(d:Rat)*f x + card ps*card xs*slack n k r
    + card ps*ceiling n*tiny z*Mass.count xs (g x)
  have e : Mass.count ls (drops T rs xs k ls ps) ≤ Mass.count ls p := by
    apply by_cells ls (record T rs xs)
    intro i
    let ys := fiber ls (record T rs xs) i
    have sub : ys ⊆ ls := fun _ hx ↦ (mem_fiber.mp hx).1
    have eq (x : Bits K) (hx : x ∈ ys) (y : Bits K) (hy : y ∈ ys) : Agree T rs x y :=
      ((record_eq T rs xs x y).mp ((mem_fiber.mp hx).2.trans (mem_fiber.mp hy).2.symm)).2
    have h := tail_cell T rs ps D (ls:=ys) (nd.filter _) ds i.1 (record_outside T rs)
      (fun j hj ↦ Test.Valid.restrict _ (valid j hj) sub)
      (fun j hj ↦ Test.Valid.restrict _ (old j hj) sub) eq R hq hj
    unfold p f v
    rw [drop_record,Mass.add,Mass.add,Mass.add,Mass.scale,Mass.sub,Mass.scale,constant,
      Mass.scale,gain_record T rs xs k ls i ds,on_record]
    unfold ys tariff at h
    grind
  unfold p f v at e
  rw [Mass.add,Mass.add,Mass.add,Mass.scale,Mass.sub,Mass.scale,constant,Mass.scale,
    gains_sum,drops_sum] at e
  unfold volume at e ⊢
  unfold tariff
  grind

def jointCost (n k : Nat) (r : Rat) (z : Nat) := slack n k r + ceiling n*tiny z

theorem tail_average (D : Resolution n k r)
    (nd : ls.Nodup) (nu : us.Nodup) (h : s+1 ≤ us.length)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (old : ∀ j ∈ rs, (T j).Valid ls)
    (R : Tail T rs ps g d z) (bound : tariff g ls us ≤ card us*card ls)
    (hq : 33*(d:Rat) ≤ card ps) :
    Mass.count ps (fun j ↦ H T rs us ls k (s+1) - H T (j::rs) us ls k (s+1)) ≤
      (card ps*(n:Rat)+33*(d:Rat))*(((s+1:Nat):Rat)*(H T rs us ls k (s+1)-H T rs us ls k s)
        - H T rs us ls k (s+1)) + 33*(d:Rat)*H T rs us ls k (s+1) +
        card ps*((s+1:Nat):Rat)*card ls*jointCost n k r z := by
  let cost := fun xs ↦
    Mass.count ps (fun j ↦ volume T rs xs k ls - volume T (j::rs) xs k ls)
  let price := fun xs ↦ card ps*(n:Rat)*(gains T rs xs k ls-volume T rs xs k ls) +
    33*(d:Rat)*gains T rs xs k ls + card ps*((s+1:Nat):Rat)*card ls*slack n k r +
      card ps*ceiling n*tiny z*tariff g ls xs
  have a : layer us (s+1) cost ≤ layer us (s+1) price := by
    apply layer_le h
    intro xs u l
    have t := tail_disclosure T rs ps xs D nd (u.nodup nu) valid old R hq
      (show 1 ≤ card xs by rw [card,l]; exact Rat.natCast_le_natCast.mpr (Nat.succ_pos s))
    rw [show card xs = ((s+1:Nat):Rat) by rw [card,l]] at t
    exact t
  unfold cost price at a
  rw [Mass.commute_count,Mass.add,Mass.add,Mass.add,Mass.scale,Mass.sub,Mass.scale,
    (avg_layer us (s+1)).const,Mass.scale,gain_average T rs nu h] at a
  simp only [Mass.sub (layer us (s+1))] at a
  have b := Rat.mul_le_mul_of_nonneg_left (tariff_cap nu (Nat.succ_pos s) h bound)
    (Rat.mul_nonneg (Rat.mul_nonneg (card_nn ps) (ceiling_nn n)) (tiny_nn z))
  unfold H at a ⊢
  unfold jointCost
  grind

theorem tail_term (D : Resolution n k r)
    (nd : ls.Nodup) (nu : us.Nodup) (hs : 0 < s) (h : s+1 ≤ us.length)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (old : ∀ j ∈ rs, (T j).Valid ls)
    (R : Tail T rs ps g d z) (bound : tariff g ls us ≤ card us*card ls)
    (hq : 33*(d:Rat) ≤ card ps) :
    Mass.count ps (fun j ↦ term T rs us ls k s - term T (j::rs) us ls k s) ≤
      (card ps*(n:Rat)+33*(d:Rat))*(rate T rs us ls k (s+1) - rate T rs us ls k s) +
       33*(d:Rat)*term T rs us ls k s + (s:Rat)⁻¹*(card ps*card ls*jointCost n k r z) := by
  have a := tail_average T rs ps D nd nu h valid old R bound hq
  have e (ws : List I) :
      H T ws us ls k (s+1) = ((s+1:Nat):Rat)*((s:Rat)*term T ws us ls k s) := by
    rw [rescale T ws us ls k (Nat.succ_pos s),term_eq T ws us ls k hs]
  simp only [e,Mass.sub,Mass.scale,constant] at a
  rw [rescale T rs us ls k hs,Rat.natCast_add] at a
  rw [Mass.sub,constant,term_eq T rs us ls k hs]
  apply Rat.le_of_mul_le_mul_left _ (rn hs)
  rw [Rat.mul_add,←Rat.mul_assoc (s:Rat) (s:Rat)⁻¹,
     Rat.mul_inv_cancel _ (Rat.ne_of_gt (rn hs)),Rat.one_mul]
  apply Rat.le_of_mul_le_mul_left _ (s_pos s)
  rw [Rat.natCast_add]
  grind


variable {a w : Nat}

theorem tail_sum (D : Resolution n k r) (nd : ls.Nodup) (nu : us.Nodup)
    (ha : 0 < a) (h : a+w ≤ us.length)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (old : ∀ j ∈ rs, (T j).Valid ls)
    (R : Tail T rs ps g d z) (bound : tariff g ls us ≤ card us*card ls)
    (hq : 33*(d:Rat) ≤ card ps) :
    Mass.count ps (fun j ↦
      potential T rs us ls k a w - potential T (j::rs) us ls k a w) ≤
    (card ps*(n:Rat)+33*(d:Rat))*(rate T rs us ls k (a+w) - rate T rs us ls k a) +
      33*(d:Rat)*potential T rs us ls k a w +
        harmonic a w*(card ps*card ls*jointCost n k r z) := by
  have b := count_le (List.range' a w) _ _ (fun s hs ↦ tail_term T rs ps D nd nu
    (s:=s) (by have := between hs; omega) (by have := between hs; omega) valid old R bound hq)
  rw [Mass.commute_count,Mass.add,Mass.add,Mass.scale,telescope,Mass.scale,Mass.right] at b
  simp only [Mass.sub (Mass.count (List.range' a w))] at b
  exact b

end Branching.Program.Information
