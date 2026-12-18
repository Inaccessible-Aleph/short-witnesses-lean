import LayerMean

/-!
# Harmonic averaging and deterministic disclosure

Summing the fixed-layer inequalities over a range of sizes makes the
total-correlation correction telescope. A single next test, independent
of both the erasure set and all previously observed answers, can be chosen.
-/
namespace Branching.Program.Information

open TraceBias Certificate Logarithm Sample Color Branching.Program.Dyadic
open scoped Classical

variable {K I : Type} {n k j s a w b p : Nat} {r : Rat}
variable {us : List K} {ls : List (Bits K)} {ps : List I}

theorem between (h : s ∈ List.range' a w) : a ≤ s ∧ s < a+w := by
  obtain ⟨i,hi,e⟩ := List.mem_range'.mp h
  omega

theorem telescope (a w : Nat) (f : Nat → Rat) :
    Mass.count (List.range' a w) (fun j ↦ f (j+1)-f j) = f (a+w)-f a := by
  induction w generalizing a with
  | zero => rw [List.range'_zero,Mass.count_nil,Nat.add_zero]; grind
  | succ w ih =>
    rw [List.range'_succ,Mass.count_cons,ih,show a+1+w=a+w.succ by omega]
    grind

def harmonic (a w : Nat) := Mass.count (List.range' a w) (fun s ↦ (s:Rat)⁻¹)

theorem harmonic_join (a b c : Nat) :
    harmonic a (b+c) = harmonic a b + harmonic (a+b) c := by
  unfold harmonic
  rw [←List.range'_append,Nat.one_mul,count_join]

theorem harmonic_nn (ha : 0 < a) (w : Nat) : 0 ≤ harmonic a w := by
  unfold harmonic
  rw [←(Mass.count (List.range' a w)).zero]
  exact count_le _ _ _ (fun _ h ↦ Rat.le_of_lt (Rat.inv_pos.mpr (rn
    (Nat.lt_of_lt_of_le ha (between h).1))))

theorem harmonic_double (ha : 0 < a) : 1 ≤ 2*harmonic a a := by
  have h := count_le (List.range' a a) (fun _ ↦ ((a+a:Nat):Rat)⁻¹)
    (fun s ↦ (s:Rat)⁻¹) (fun s hs ↦ reciprocal
      (rn (Nat.lt_of_lt_of_le ha (between hs).1))
      (Rat.natCast_le_natCast.mpr (Nat.le_of_lt (between hs).2)))
  rw [constant,card,List.length_range'] at h
  have b := Rat.mul_inv_cancel ((a+a:Nat):Rat) (Rat.ne_of_gt (rn (show 0 < a+a by omega)))
  rw [Rat.natCast_add] at b h
  unfold harmonic
  grind

/-- Explicitly obtain any prescribed harmonic length. -/
theorem long_interval (ha : 0 < a) (j : Nat) :
    ∃ w : Nat, a+w=2^j*a ∧ (j:Rat) ≤ 2*harmonic a w := by
  induction j with
  | zero =>
    exact ⟨0,by simp,by have := harmonic_nn ha 0; grind⟩
  | succ j ih =>
    obtain ⟨w,e,h⟩ := ih
    refine ⟨w+(a+w),?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,←e]
      omega
    rw [harmonic_join,Rat.natCast_add]
    have := harmonic_double (show 0 < a+w by omega)
    grind

variable (T : I → Test K) (rs : List I)

noncomputable def potential (us : List K) (ls : List (Bits K)) (k a w : Nat) :=
  Mass.count (List.range' a w) (term T rs us ls k)

theorem potential_nonneg (hk : 0 < k) (ha : 0 < a)
    (us : List K) (ls : List (Bits K)) (w : Nat) :
    0 ≤ potential T rs us ls k a w := by
  unfold potential
  rw [←(Mass.count (List.range' a w)).zero]
  exact count_le _ _ _ (fun s h ↦ Rat.mul_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (rn (Nat.lt_of_lt_of_le ha (between h).1))))
    (rate_nonneg T rs hk us ls (Nat.succ_pos s)))

theorem initial_mass (hk : 0 < k) {d : Nat} {all : List K}
    (nd : ls.Nodup) (na : all.Nodup) (sub : us.Sublist all)
    (fix : ∀ x ∈ ls, ∀ y ∈ ls, Outside all x y)
    (dense : big all.length ≤ big d * card ls)
    (ha : 2*d+4 ≤ a) (h : a+w ≤ us.length) :
    harmonic a w * card ls ≤ 2 * potential T [] us ls k a w := by
  unfold harmonic potential
  rw [←Mass.right,←Mass.scale]
  apply count_le
  intro s hs
  have := between hs
  have b := initial_rate T hk nd na sub fix dense (s:=s+1) (by omega) (by omega)
  have c := Rat.mul_le_mul_of_nonneg_left b
    (Rat.le_of_lt (Rat.inv_pos.mpr (rn (show 0 < s by omega))))
  unfold term
  grind

theorem summed (D : Resolution n k r) (nd : ls.Nodup) (nu : us.Nodup)
    (ha : 0 < a) (h : a+w ≤ us.length)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (R : Reads T ps ls) (hq : 66 ≤ card ps) :
    Mass.count ps (fun j ↦
      potential T rs us ls k a w - potential T (j::rs) us ls k a w) ≤
    (card ps*(n:Rat)+66)*(rate T rs us ls k (a+w) - rate T rs us ls k a) +
      66*potential T rs us ls k a w +
        harmonic a w*(card ps*card ls*slack n k r) := by
  have b := count_le (List.range' a w) _ _ (fun s hs ↦ term_step T rs ps D nd nu
    (s:=s) (by have := between hs; omega) (by have := between hs; omega) valid R hq)
  rw [Mass.commute_count,Mass.add,Mass.add,Mass.scale,telescope,Mass.scale,Mass.right] at b
  simp only [Mass.sub (Mass.count (List.range' a w))] at b
  exact b

def toll (n k : Nat) (r : Rat) (ls : List (Bits K)) (a w : Nat) :=
  2*(card ls*((n:Rat)+1)+harmonic a w*card ls*slack n k r)

theorem toll_nn (D : Resolution n k r) (ls : List (Bits K)) (ha : 0 < a) (w : Nat) :
    0 ≤ toll n k r ls a w :=
  Rat.mul_nonneg (by decide) (Rat.add_nonneg (Rat.mul_nonneg (card_nn ls) (by grind))
    (Rat.mul_nonneg (Rat.mul_nonneg (harmonic_nn ha w) (card_nn ls))
      (Rat.le_of_lt (slack_pos D))))

theorem select_next (D : Resolution n k r) (nd : ls.Nodup) (nu : us.Nodup)
    (ha : 0 < a) (h : a+w ≤ us.length)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (R : Reads T ps ls) (hq : 132 ≤ ps.length) :
    ∃ j ∈ ps, potential T rs us ls k a w + toll n k r ls a w ≤
      2*(potential T (j::rs) us ls k a w + toll n k r ls a w) := by
  have e : ps ≠ [] := List.length_pos_iff.mp (by omega)
  let f := fun j ↦ potential T (j::rs) us ls k a w
  obtain ⟨i,hi,g⟩ := Witness.Graph.maximize ps e f
  refine ⟨i,hi,?_⟩
  have a₁ : 132 ≤ card ps := Rat.natCast_le_natCast.mpr hq
  have a₂ : 66 ≤ card ps := by grind
  have t := summed T rs D nd nu ha h valid R a₂
  rw [Mass.sub,constant] at t
  have m := count_le ps f (fun _ ↦ f i) g
  rw [constant] at m
  unfold f at m
  have p := Rat.mul_le_mul_of_nonneg_right a₁ (potential_nonneg T rs D.fine ha us ls w)
  have q := Rat.mul_le_mul_of_nonneg_left
    (show rate T rs us ls k (a+w) - rate T rs us ls k a ≤ card ls by
      have := rate_le T rs D.fine nd (show 0 < a+w by omega) h
      have := rate_nonneg T rs D.fine us ls ha
      grind)
    (Rat.add_nonneg (Rat.mul_nonneg (card_nn ps) (Rat.natCast_nonneg (a:=n)))
      (show (0:Rat) ≤ 66 by decide))
  have z := Rat.mul_le_mul_of_nonneg_right a₂ (card_nn ls)
  apply Rat.le_of_mul_le_mul_left _ (card_pos e)
  unfold toll
  grind

theorem sublist_sum {l₁ l₂ : List I} (sub : l₁.Sublist l₂)
    (f : I → Rat) (pos : ∀ i, 0 ≤ f i) :
    Mass.count l₁ f ≤ Mass.count l₂ f := by
  induction sub with
  | slnil => exact Rat.le_refl
  | cons i _ ih =>
    rw [Mass.count_cons]
    have := pos i
    grind
  | cons_cons i _ ih =>
    rw [Mass.count_cons,Mass.count_cons]
    grind

theorem Reads.restrict {qs : List I} (R : Reads T ps ls) (s : qs.Sublist ps) :
    Reads T qs ls := by
  intro x hx i
  exact Rat.le_trans (sublist_sum s _ (fun j ↦ (T j).touch_nn x i)) (R x hx i)

/-- Stop with b tests unannounced. The list of all indices is covered by
the disclosed and undisclosed lists. -/
theorem iterate (D : Resolution n k r) (nd : ls.Nodup) (nu : us.Nodup)
    (ha : 0 < a) (h : a+w ≤ us.length) (hb : 132 ≤ b)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (R : Reads T ps ls)
    (length : ps.length = b+p) :
    ∃ red blue : List I, blue.length=b ∧
      (∀ j ∈ rs, j ∈ red) ∧ (∀ j ∈ ps, j ∈ red ∨ j ∈ blue) ∧
      potential T rs us ls k a w + toll n k r ls a w ≤
        big p * (potential T red us ls k a w + toll n k r ls a w) := by
  induction p generalizing ps rs with
  | zero =>
    rw [Nat.add_zero] at length
    exact ⟨rs,ps,length,fun _ e ↦ e,fun _ e ↦ Or.inr e,by rw [big0,Rat.one_mul]; exact Rat.le_refl⟩
  | succ p ih =>
    obtain ⟨i,hi,step⟩ := select_next T rs D nd nu ha h valid R (by omega)
    have sub : (ps.erase i).Sublist ps := List.erase_sublist
    have e : (ps.erase i).length = b+p := by rw [List.length_erase_of_mem hi]; omega
    obtain ⟨red,blue,size,old,new,deficit⟩ := ih (i::rs)
      (fun j hj ↦ valid j (sub.subset hj)) (Reads.restrict T R sub) e
    refine ⟨red,blue,size,fun j hj ↦ old j (List.mem_cons_of_mem _ hj),?_,?_⟩
    · intro j hj
      by_cases neq : j = i
      · subst j; exact Or.inl (old i List.mem_cons_self)
      exact new j ((List.mem_erase_of_ne neq).mpr hj)
    rw [eq_exp,Rat.pow_succ,←eq_exp]
    grind

theorem remove_toll (D : Resolution n k r) (ha : 0 < a)
    (long : 16*big p*((n:Rat)+1) ≤ harmonic a w)
    (fine : 16*big p*slack n k r ≤ 1)
    {start finish : Rat}
    (start_ok : harmonic a w * card ls ≤ 2*start)
    (stop : start + toll n k r ls a w ≤ big p * (finish + toll n k r ls a w)) :
    harmonic a w*card ls ≤ 4*big p*finish := by
  have l := Rat.mul_le_mul_of_nonneg_right long (card_nn ls)
  have t := Rat.mul_le_mul_of_nonneg_right fine
    (Rat.mul_nonneg (harmonic_nn ha w) (card_nn ls))
  have z := toll_nn D ls ha w
  unfold toll at stop z
  grind

theorem locate (ha : 0 < a) (pos : 0 < harmonic a w)
    (e : harmonic a w*card ls ≤ 4*big p*potential T rs us ls k a w) :
    ∃ j, a < j ∧ j ≤ a+w ∧ (j:Rat)*card ls ≤ 4*big p*H T rs us ls k j := by
  have ne : List.range' a w ≠ [] := by
    intro h
    unfold harmonic at pos
    rw [h,Mass.count_nil] at pos
    grind
  obtain ⟨s,m,g⟩ := Witness.Graph.maximize _ ne (fun i ↦ rate T rs us ls k (i+1))
  have u : potential T rs us ls k a w ≤ harmonic a w*rate T rs us ls k (s+1) := by
    unfold potential harmonic
    rw [←Mass.right]
    exact count_le _ _ _ (fun i hi ↦ Rat.mul_le_mul_of_nonneg_left (g i hi)
      (Rat.le_of_lt (Rat.inv_pos.mpr (rn (Nat.lt_of_lt_of_le ha (between hi).1)))))
  have z := Rat.mul_le_mul_of_nonneg_left u
    (Rat.mul_nonneg (show (0:Rat) ≤ 4 by decide) (big_nn p))
  have v : card ls ≤ 4*big p*rate T rs us ls k (s+1) := by
    apply Rat.le_of_mul_le_mul_left _ pos
    grind
  have f := between m
  refine ⟨s+1,by omega,by omega,?_⟩
  rw [rescale T rs us ls k (Nat.succ_pos s)]
  have b := Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt (s_pos s))
  grind

/-- A deterministic small complement and a common layer of high remaining
log cardinality. No step conditions its choice on the realized input. -/
theorem high_layer (ps : List I) (D : Resolution n k r) {d : Nat} {all : List K}
    (nd : ls.Nodup) (na : all.Nodup) (sub : us.Sublist all)
    (fix : ∀ x ∈ ls, ∀ y ∈ ls, Outside all x y)
    (dense : big all.length ≤ big d * card ls)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (R : Reads T ps ls)
    (ha : 2*d+4 ≤ a) (h : a+w ≤ us.length) (hb : 132 ≤ b)
    (length : ps.length = b+p)
    (long : 16*big p*((n:Rat)+1) ≤ harmonic a w)
    (fine : 16*big p*slack n k r ≤ 1) :
    ∃ (red blue : List I) (j : Nat),
      blue.length=b ∧ (∀ i ∈ ps, i ∈ red ∨ i ∈ blue) ∧ a < j ∧ j ≤ a+w ∧
        (j:Rat)*card ls ≤ 4*big p*H T red us ls k j := by
  have a₀ : 0 < a := by omega
  obtain ⟨red,blue,size,_,cover,step⟩ :=
    iterate T [] D nd (sub.nodup na) a₀ h hb valid R length
  have e := remove_toll D a₀ long fine (initial_mass T D.fine nd na sub fix dense ha h) step
  have y := Rat.mul_pos (Rat.mul_pos (show (0:Rat) < 16 by decide) (big_pos p)) (s_pos n)
  rw [Rat.natCast_add] at y
  obtain ⟨j,u,v,z⟩ := locate T red a₀ (show 0 < harmonic a w by grind) e
  exact ⟨red,blue,j,size,cover,u,v,z⟩

end Branching.Program.Information
