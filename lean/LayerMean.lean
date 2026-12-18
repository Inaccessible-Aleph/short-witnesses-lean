import CellInformation

/-!
# Uniform layers of the erasure process

All observations at a given step use the same list of labels. The free
coordinates are a uniformly chosen sublist of prescribed length. Dropping
one of the free coordinates uniformly gives the exact previous layer.
-/
namespace Branching.Program.Information

open TraceBias Certificate Logarithm Sample Color Branching.Program.Dyadic
open scoped Classical

variable {K I : Type} {n k j s : Nat} {r : Rat}
variable {us xs : List K} {ls : List (Bits K)}

theorem card_choices (us : List K) (s : Nat) :
    card (choices us s) = ways us.length s := by
  have h := size_choices us s
  unfold Mass.size at h
  rw [constant,Rat.mul_one] at h
  exact h

theorem erase_head {u : K} (h : u ∉ xs) (f : List K → Rat) :
    Mass.count (u::xs) (fun a ↦ f ((u::xs).erase a)) =
      f xs + Mass.count xs (fun a ↦ f (u::xs.erase a)) := by
  rw [Mass.count_cons,List.erase_cons_head]
  apply congrArg (fun z ↦ f xs + z)
  apply count_agree
  intro a ha
  have ne : u ≠ a := by intro e; exact h (e ▸ ha)
  rw [List.erase_cons_tail (by simpa using ne)]

noncomputable def perMark (f : List K → Rat) (xs : List K) :=
  Mass.count xs fun a ↦ f (xs.erase a)

theorem erase_total (nd : us.Nodup) (s : Nat) (f : List K → Rat) :
    Mass.count (choices us (s+1)) (perMark f) =
      (card us-(s:Rat))*Mass.count (choices us s) f := by
  induction us generalizing f s with
  | nil =>
    cases s <;> simp only [choices,Mass.count_nil,card,List.length_nil] <;> grind
  | cons u us ih =>
    obtain ⟨h,r⟩ := List.nodup_cons.mp nd
    have a : Mass.count (choices us s) (fun xs ↦ perMark f (u::xs)) =
        Mass.count (choices us s) f +
          Mass.count (choices us s) (perMark (fun ys ↦ f (u::ys))) := by
      rw [←Mass.add]
      exact count_agree _ _ _ (fun xs hx ↦
        erase_head (fun z ↦ h ((mem_choices.mp hx).1.subset z)) f)
    rw [choices,count_join,count_map,a,ih r]
    have e : card (u::us) = card us + 1 := by simp [card,Rat.natCast_add]
    cases s with
    | zero =>
      simp only [choices,Mass.count_cons,Mass.count_nil,perMark]
      grind
    | succ s =>
      rw [ih r, show choices (u::us) (s+1) = choices us (s+1) ++ (choices us s).map (u :: ·) by rw [choices],count_join,count_map]
      rw [Rat.natCast_add]
      grind

theorem marked_ways (nd : us.Nodup) (s : Nat) :
    ways us.length (s+1)*((s+1:Nat):Rat) =
      (card us-(s:Rat))*ways us.length s := by
  have a := erase_total nd s (fun _ ↦ 1)
  have h : Mass.count (choices us (s+1)) (perMark fun _ ↦ 1) =
      ways us.length (s+1)*((s+1:Nat):Rat) := by
    rw [←card_choices,←constant]
    apply count_agree
    intro xs hx
    unfold perMark
    rw [constant,Rat.mul_one,card,(mem_choices.mp hx).2]
  rw [h,constant,card_choices,Rat.mul_one] at a
  exact a

/-- Outside the range of available layer sizes we use the singleton empty
set. Every theorem requiring a positive or exact size includes that premise. -/
noncomputable def layer (us : List K) (s : Nat) : Mass (List K) :=
  if h : s ≤ us.length then draw us s h else draw us 0 (Nat.zero_le _)

theorem avg_layer (us : List K) (s : Nat) : IsAverage (layer us s) := by
  unfold layer
  split <;> exact draw_avg _ _

theorem layer_eval (h : s ≤ us.length) (f : List K → Rat) :
    layer us s f = (ways us.length s)⁻¹ * Mass.count (choices us s) f := by
  rw [layer,dite_eq_left h,draw,Mass.uniform_eval,size_choices]

theorem layer_le (h : s ≤ us.length) {f g : List K → Rat}
    (a : ∀ xs, xs.Sublist us → xs.length=s → f xs ≤ g xs) :
    layer us s f ≤ layer us s g := by
  rw [layer_eval h,layer_eval h]
  exact Rat.mul_le_mul_of_nonneg_left
    (count_le _ _ _ (fun xs hx ↦ a xs (mem_choices.mp hx).1 (mem_choices.mp hx).2))
    (Rat.le_of_lt (Rat.inv_pos.mpr (ways_pos h)))

theorem layer_eq (h : s ≤ us.length) {f g : List K → Rat}
    (a : ∀ xs, xs.Sublist us → xs.length=s → f xs = g xs) :
    layer us s f = layer us s g := by
  rw [layer_eval h,layer_eval h,
    count_agree _ _ _ (fun xs hx ↦ a xs (mem_choices.mp hx).1 (mem_choices.mp hx).2)]

theorem erase_avg (nd : us.Nodup) (h : s+1 ≤ us.length) (f : List K → Rat) :
    layer us (s+1) (perMark f) = ((s+1:Nat):Rat)*layer us s f := by
  have l : s ≤ us.length := by omega
  have a := marked_ways nd s
  have b := ways_pos h
  have c := ways_pos l
  have p := congrArg (fun t ↦ (ways us.length (s+1))⁻¹ * t * (ways us.length s)⁻¹) a
  rw [←Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt b), Rat.one_mul,
    ←Rat.mul_assoc (ways _ _)⁻¹, Rat.mul_assoc _ (ways _ s),
    Rat.mul_inv_cancel _ (Rat.ne_of_gt c), Rat.mul_one] at p
  rw [layer_eval h, layer_eval l, erase_total nd, ←Rat.mul_assoc,←p,Rat.mul_assoc]

variable (T : I → Test K) (rs : List I)

noncomputable def H (us : List K) (ls : List (Bits K)) (k s : Nat) :=
  layer us s (fun xs ↦ volume T rs xs k ls)

theorem gain_average (nd : us.Nodup) (h : s+1 ≤ us.length) (ls : List (Bits K)) (k : Nat) :
    layer us (s+1) (fun xs ↦ gains T rs xs k ls) =
      ((s+1:Nat):Rat)*(H T rs us ls k (s+1)-H T rs us ls k s) := by
  let f := fun xs ↦ volume T rs xs k ls
  have eq : layer us (s+1) (fun xs ↦ gains T rs xs k ls) =
      layer us (s+1) (fun xs ↦ ((s+1:Nat):Rat)*f xs-perMark f xs) := by
    apply layer_eq h
    intro xs _ a
    unfold gains
    rw [Mass.sub,constant,card,a]
    rfl
  rw [eq,Mass.sub,Mass.scale,erase_avg nd h]
  unfold H f
  grind

theorem H_nn (hk : 0 < k) (us : List K) (ls : List (Bits K)) (s : Nat) :
    0 ≤ H T rs us ls k s :=
  (layer us s).nonneg (fun xs ↦ volume_nn T rs xs hk ls)

theorem H_le (hk : 0 < k) (nd : ls.Nodup) (h : s ≤ us.length) :
    H T rs us ls k s ≤ card ls * (s:Rat) := by
  rw [←(avg_layer us s).const (card ls * (s:Rat))]
  apply layer_le h
  intro xs _ a
  have b := volume_le T rs xs hk nd
  rw [show card xs = (s:Rat) by rw [card,a]] at b
  exact b

theorem H_start (hk : 0 < k) {d : Nat} {all : List K}
    (nd : ls.Nodup) (na : all.Nodup) (sub : us.Sublist all)
    (fix : ∀ x ∈ ls, ∀ y ∈ ls, Outside all x y)
    (dense : big all.length ≤ big d * card ls) (h : s ≤ us.length) :
    card ls*((s:Rat)-(d:Rat)-prec k) ≤ H T [] us ls k s := by
  rw [←(avg_layer us s).const (card ls*((s:Rat)-(d:Rat)-prec k))]
  apply layer_le h
  intro xs u a
  have b := initial_volume T xs hk nd na (u.trans sub) fix dense
  rw [show card xs = (s:Rat) by rw [card,a]] at b
  exact b

theorem average_step (ps : List I) (D : Resolution n k r)
    (nd : ls.Nodup) (nu : us.Nodup) (h : s+1 ≤ us.length)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (R : Reads T ps ls) (hq : 66 ≤ card ps) :
    Mass.count ps (fun j ↦ H T rs us ls k (s+1) - H T (j::rs) us ls k (s+1)) ≤
      (card ps*(n:Rat)+66)*(((s+1:Nat):Rat)*(H T rs us ls k (s+1)-H T rs us ls k s)
        - H T rs us ls k (s+1)) + 66*H T rs us ls k (s+1) +
        card ps*((s+1:Nat):Rat)*card ls*slack n k r := by
  let cost := fun xs ↦
    Mass.count ps (fun j ↦ volume T rs xs k ls - volume T (j::rs) xs k ls)
  let price := fun xs ↦ card ps*(n:Rat)*(gains T rs xs k ls-volume T rs xs k ls) +
    66*gains T rs xs k ls + card ps*((s+1:Nat):Rat)*card ls*slack n k r
  have a : layer us (s+1) cost ≤ layer us (s+1) price := by
    apply layer_le h
    intro xs u l
    have t := disclosure T rs xs ps D nd (u.nodup nu) valid R hq
      (show 1 ≤ card xs by rw [card,l]; exact Rat.natCast_le_natCast.mpr (Nat.succ_pos s))
    rw [show card xs = ((s+1:Nat):Rat) by rw [card,l]] at t
    exact t
  unfold cost price at a
  rw [Mass.commute_count,Mass.add,Mass.add,Mass.scale,Mass.sub,Mass.scale,
    (avg_layer us (s+1)).const,gain_average T rs nu h] at a
  simp only [Mass.sub (layer us (s+1))] at a
  unfold H at a ⊢
  grind

noncomputable def rate (us : List K) (ls : List (Bits K)) (k s : Nat) :=
  (s:Rat)⁻¹ * H T rs us ls k s

theorem rescale (us : List K) (ls : List (Bits K)) (k : Nat) (hs : 0 < s) :
    H T rs us ls k s = (s:Rat)*rate T rs us ls k s := by
  rw [rate,←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (rn hs)),Rat.one_mul]

theorem rate_nonneg (hk : 0 < k) (us : List K) (ls : List (Bits K)) (hs : 0 < s) :
    0 ≤ rate T rs us ls k s :=
  Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (rn hs))) (H_nn T rs hk us ls s)

theorem rate_le (hk : 0 < k) (nd : ls.Nodup) (hs : 0 < s) (h : s ≤ us.length) :
    rate T rs us ls k s ≤ card ls := by
  apply Rat.le_of_mul_le_mul_left _ (rn hs)
  rw [←rescale T rs us ls k hs,Rat.mul_comm]
  exact H_le T rs hk nd h

theorem prec_two (hk : 0 < k) : prec k ≤ 2 := by
  have h : 1 ≤ (k:Rat) := Rat.natCast_le_natCast.mpr hk
  have b := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr (rn hk)))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (rn hk))] at b
  unfold prec
  grind

theorem initial_rate (hk : 0 < k) {d : Nat} {all : List K}
    (nd : ls.Nodup) (na : all.Nodup) (sub : us.Sublist all)
    (fix : ∀ x ∈ ls, ∀ y ∈ ls, Outside all x y)
    (dense : big all.length ≤ big d * card ls)
    (a : 2*d+4 ≤ s) (h : s ≤ us.length) :
    card ls ≤ 2 * rate T [] us ls k s := by
  have e := H_start T hk nd na sub fix dense h
  have b := Rat.natCast_le_natCast.mpr a
  rw [Rat.natCast_add,Rat.natCast_mul] at b
  have c := Rat.mul_le_mul_of_nonneg_left
    (show (s:Rat) ≤ 2*((s:Rat)-(d:Rat)-prec k) by have := prec_two hk; grind) (card_nn ls)
  have g : 0 < s := by omega
  rw [rescale T [] us ls k g] at e
  apply Rat.le_of_mul_le_mul_left _ (rn g)
  grind

noncomputable def term (us : List K) (ls : List (Bits K)) (k s : Nat) :=
  (s:Rat)⁻¹ * rate T rs us ls k (s+1)

theorem term_eq (us : List K) (ls : List (Bits K)) (k : Nat) (hs : 0 < s) :
    rate T rs us ls k (s+1) = (s:Rat)*term T rs us ls k s := by
  rw [term,←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (rn hs)),Rat.one_mul]

/-- Harmonic weighting makes the correlation correction telescope. -/
theorem term_step (ps : List I) (D : Resolution n k r)
    (nd : ls.Nodup) (nu : us.Nodup) (hs : 0 < s) (h : s+1 ≤ us.length)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (R : Reads T ps ls) (hq : 66 ≤ card ps) :
    Mass.count ps (fun j ↦ term T rs us ls k s - term T (j::rs) us ls k s) ≤
      (card ps*(n:Rat)+66)*(rate T rs us ls k (s+1) - rate T rs us ls k s) +
       66*term T rs us ls k s + (s:Rat)⁻¹*(card ps*card ls*slack n k r) := by
  have a := average_step T rs ps D nd nu h valid R hq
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

end Branching.Program.Information
