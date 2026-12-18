import TailDisclosure

/-!
# Disclosing a batch with a fixed threshold

Over h steps with at least 1024 A h remaining labels, the inverse
potential loss is at most 2^v, apart from an explicit additive term.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {h v A a w n k s b : Nat} {r : Rat}
variable {K I : Type} {ls : List (Bits K)} {us : List K} {g : Bits K → K → Rat}

def multiplier (h v : Nat) := (1+(2*(h:Rat))⁻¹)^v

theorem base_nn (pos : 0 < h) : 1 ≤ 1+(2*(h:Rat))⁻¹ := by
  have := Rat.inv_pos.mpr (show 0 < 2*(h:Rat) by have := rn pos; grind)
  grind

theorem multiplier_one (pos : 0 < h) (v : Nat) : 1 ≤ multiplier h v := by
  have a := raise_le (base_nn pos) (Nat.zero_le v)
  rw [Rat.pow_zero] at a
  exact a

theorem multiplier_cap (pos : 0 < h) (v : Nat) : multiplier h v ^ h ≤ big v := by
  let x := 1+(2*(h:Rat))⁻¹
  have e : 2*(h:Rat)*(x-1)=1 := by
    have l : 0 < 2*(h:Rat) := by have := rn pos; grind
    have z := Rat.mul_inv_cancel _ (Rat.ne_of_gt l)
    unfold x
    grind
  have u := forward_price h (show (1:Rat) ≤ 1 by decide) (base_nn pos)
  change x^h-1^h ≤ (h:Rat)*(x-1)*x^h at u
  rw [opower] at u
  have l : x^h ≤ 2 := by
    have := congrArg (fun z ↦ z*x^h) e
    grind
  unfold multiplier
  rw [pow_pow,Nat.mul_comm v h,←pow_pow]
  exact pow_mon v (Rat.pow_nonneg (show 0 ≤ x by have : 1 ≤ x := base_nn pos; grind)) l

theorem step_room {q : Rat} (pos : 0 < h) (small : v ≤ h)
    (room : 1024*(A:Rat)*(h:Rat) ≤ q) (nonempty : 0 < q) :
    33*((A*(8*v):Nat):Rat) < q ∧
    q ≤ (q-33*((A*(8*v):Nat):Rat))*multiplier h v := by
  rw [Rat.natCast_mul,Rat.natCast_mul]
  have p := rn pos
  have hp : 0 < 2*(h:Rat) := by grind
  have l := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr small)
    (Rat.natCast_nonneg (a:=A))
  have u : 0 < q-33*((A:Rat)*(8*(v:Rat))) := by grind
  refine ⟨by grind,?_⟩
  have up := Rat.mul_le_mul_of_nonneg_left (bernoulli v (base_nn pos)) (Rat.le_of_lt u)
  have z := Rat.mul_le_mul_of_nonneg_left up (Rat.le_of_lt hp)
  have eq := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have ae := congrArg (fun t ↦ t*((v:Rat)*(q-33*((A:Rat)*(8*(v:Rat)))))) eq
  have h₁ := Rat.mul_le_mul_of_nonneg_right room (Rat.natCast_nonneg (a:=v))
  have h₂ := Rat.mul_le_mul_of_nonneg_right l (Rat.natCast_nonneg (a:=v))
  have h₃ := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=A))
    (Rat.le_of_lt p)) (Rat.natCast_nonneg (a:=v))
  unfold multiplier
  apply Rat.le_of_mul_le_mul_left _ hp
  grind

def offset (n k : Nat) (r : Rat) (z : Nat) (ls : List (Bits K)) (a w : Nat) :=
  card ls*((n:Rat)+1)+harmonic a w*card ls*jointCost n k r z

theorem offset_nn (D : Resolution n k r) (z : Nat) (ls : List (Bits K))
    (ha : 0 < a) (w : Nat) : 0 ≤ offset n k r z ls a w := by
  have u := Rat.mul_nonneg (ceiling_nn n) (tiny_nn z)
  have l := slack_pos D
  exact Rat.add_nonneg (Rat.mul_nonneg (card_nn ls) (by grind))
    (Rat.mul_nonneg (Rat.mul_nonneg (harmonic_nn ha w) (card_nn ls))
      (by unfold jointCost; grind))

variable (T : I → Test K) (rs ps : List I)

theorem tail_best (D : Resolution n k r) (nd : ls.Nodup) (nu : us.Nodup)
    (ha : 0 < a) (hi : a+w ≤ us.length)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (old : ∀ j ∈ rs, (T j).Valid ls)
    (R : Tail T rs ps g (A*(8*v)) (8*v)) (bound : tariff g ls us ≤ card us*card ls)
    (pos : 0 < h) (small : v ≤ h)
    (room : 1024*A*h ≤ ps.length) (ne : ps ≠ []) :
    ∃ j ∈ ps, potential T rs us ls k a w ≤
      multiplier h v*(potential T (j::rs) us ls k a w + offset n k r (8*v) ls a w) := by
  have room' := Rat.natCast_le_natCast.mpr room
  rw [Rat.natCast_mul,Rat.natCast_mul] at room'
  obtain ⟨p,e⟩ := step_room (q:=card ps) (A:=A) pos small room' (card_pos ne)
  let f := fun j ↦ potential T (j::rs) us ls k a w
  obtain ⟨i,mi,m⟩ := Witness.Graph.maximize ps ne f
  refine ⟨i,mi,?_⟩
  have b := tail_sum T rs ps D nd nu ha hi valid old R bound (Rat.le_of_lt p)
  rw [Mass.sub,constant] at b
  have c := count_le ps f (fun _ ↦ f i) m
  rw [constant] at c
  unfold f at c
  have l := Rat.mul_le_mul_of_nonneg_left
    (show rate T rs us ls k (a+w) - rate T rs us ls k a ≤ card ls by
      have := rate_le T rs D.fine nd (show 0 < a+w by omega) hi
      have := rate_nonneg T rs D.fine us ls ha
      grind)
    (Rat.add_nonneg (Rat.mul_nonneg (card_nn ps) (Rat.natCast_nonneg (a:=n)))
      (Rat.mul_nonneg (show (0:Rat) ≤ 33 by decide)
        (Rat.natCast_nonneg (a:=A*(8*v)))))
  have t := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt p) (card_nn ls)
  have j := Rat.mul_le_mul_of_nonneg_right e (Rat.add_nonneg
    (potential_nonneg T (i::rs) D.fine ha us ls w) (offset_nn D (8*v) ls ha w))
  apply Rat.le_of_mul_le_mul_left _ (show 0 < card ps-33*((A*(8*v):Nat):Rat) by grind)
  unfold offset at j ⊢
  grind

theorem repeat_charge {x y z toll f : Rat} (s : Nat) (one : 1 ≤ f) (nn : 0 ≤ toll)
    (step : x ≤ f*(y+toll)) (rest : y ≤ f^s*(z+(s:Rat)*toll)) :
    x ≤ f^(s+1)*(z+((s+1:Nat):Rat)*toll) := by
  have p : 0 ≤ f := by grind
  have b := raise_le one (Nat.zero_le s)
  rw [Rat.pow_zero] at b
  have l := Rat.mul_le_mul_of_nonneg_left rest p
  have t := Rat.mul_le_mul_of_nonneg_right b (Rat.mul_nonneg p nn)
  rw [Rat.pow_succ,Rat.natCast_add]
  grind

theorem tail_repeat (D : Resolution n k r) (nd : ls.Nodup) (nu : us.Nodup)
    (ha : 0 < a) (hi : a+w ≤ us.length)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (old : ∀ j ∈ rs, (T j).Valid ls)
    (R : Tail T rs ps g (A*(8*v)) (8*v)) (bound : tariff g ls us ≤ card us*card ls)
    (pos : 0 < h) (small : v ≤ h)
    (room : 1024*A*h ≤ b) (length : ps.length=b+s) :
    ∃ red blue : List I, blue.length=b ∧ rs ⊆ red ∧ blue.Sublist ps ∧
      (∀ j ∈ red, (T j).Valid ls) ∧ (∀ j ∈ ps, j ∈ red ∨ j ∈ blue) ∧
      potential T rs us ls k a w ≤
        multiplier h v ^ s * (potential T red us ls k a w +
          (s:Rat)*offset n k r (8*v) ls a w) := by
  induction s generalizing ps rs with
  | zero =>
    refine ⟨rs,ps,by omega,List.Subset.refl _,List.Sublist.refl _,old,
      fun j hj ↦ Or.inr hj,?_⟩
    rw [Rat.pow_zero]
    grind
  | succ s ih =>
    obtain ⟨i,mi,step⟩ := tail_best T rs ps D nd nu ha hi valid old R bound pos small
      (by omega) (List.length_pos_iff.mp (by omega))
    have sub : (ps.erase i).Sublist ps := List.erase_sublist
    have e : (ps.erase i).length = b+s := by rw [List.length_erase_of_mem mi]; omega
    have add (j : I) (hj : j ∈ i::rs) : (T j).Valid ls := by
      rcases List.mem_cons.mp hj with eq|m
      · subst j; exact valid i mi
      exact old j m
    obtain ⟨red,blue,size,prev,shr,good,new,rem⟩ := ih (i::rs) (ps.erase i)
      (fun j hj ↦ valid j (sub.subset hj)) add
      (Tail.restrict T rs ps R (fun _ hj ↦ List.mem_cons_of_mem _ hj) sub) e
    refine ⟨red,blue,size,fun _ hj ↦ prev (List.mem_cons_of_mem _ hj),shr.trans sub,good,?_,?_⟩
    · intro j hj
      by_cases neq : j = i
      · subst j; exact Or.inl (prev List.mem_cons_self)
      exact new j ((List.mem_erase_of_ne neq).mpr hj)
    exact repeat_charge s (multiplier_one pos v) (offset_nn D (8*v) ls ha w) step rem

theorem tail_batch (D : Resolution n k r) (nd : ls.Nodup) (nu : us.Nodup)
    (ha : 0 < a) (hi : a+w ≤ us.length)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (old : ∀ j ∈ rs, (T j).Valid ls)
    (R : Tail T rs ps g (A*(8*v)) (8*v)) (bound : tariff g ls us ≤ card us*card ls)
    (pos : 0 < h) (small : v ≤ h)
    (room : 1024*A*h ≤ b) (length : ps.length=b+h) :
    ∃ red blue : List I, blue.length=b ∧ rs ⊆ red ∧ blue.Sublist ps ∧
      (∀ j ∈ red, (T j).Valid ls) ∧ (∀ j ∈ ps, j ∈ red ∨ j ∈ blue) ∧
      potential T rs us ls k a w ≤
        big v * (potential T red us ls k a w + (h:Rat)*offset n k r (8*v) ls a w) := by
  obtain ⟨red,blue,sz,u,t,v₀,co,e⟩ :=
    tail_repeat T rs ps D nd nu ha hi valid old R bound pos small room length
  exact ⟨red,blue,sz,u,t,v₀,co,Rat.le_trans e
    (Rat.mul_le_mul_of_nonneg_right (multiplier_cap pos v)
      (Rat.add_nonneg (potential_nonneg T red D.fine ha us ls w)
        (Rat.mul_nonneg Rat.natCast_nonneg (offset_nn D (8*v) ls ha w))))⟩

end Branching.Program.Information
