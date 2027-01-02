import PartialWitnesses

/-!
# Collective multiplicity at a single input

Group the slots into buckets. For each input, omitting a few buckets
makes many positions simultaneously free in both prefix pools. The cost
of omitting them is measured in row sites. If the slots with large lists
after the two shifts have another short row certificate at the start,
the two certificates put this pair in the exceptional set for small menus.
The same two-message estimate gives a conditional entropy lower bound
for any name decoding a common tuple at both ends of a retained pair.
-/

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}

namespace TwoShifts
open Rectangles Rectangles.Slots
variable {J : Type} [Fintype J] {h : ℕ}

variable [choice : SamplingPools N]

/-! ## Many free sites at each input -/

section
variable {n d g : ℕ}

/-- All incidences at many sites can be covered by at most d(p/g+1) slots.
The argument needs no independence between sites. -/
theorem select_buckets (gp : 0 < g) (dg : d ≤ g) (S : Finset (Fin n))
    (A : Fin n → Finset (Fin p)) (hs : ∀ i ∈ S, (A i).card ≤ d) :
    ∃ E : Finset (Fin n), ∃ U : Finset (Fin p), S.card ≤ g^d * E.card ∧
      U.card ≤ d * (p/g + 1) ∧ ∀ i ∈ E, A i ⊆ U := by
  let c (k : Fin p) : Fin g := ⟨k.val % g, Nat.mod_lt _ gp⟩
  have count (a : Fin g) : (univ.filter fun k ↦ c k = a).card ≤ p/g + 1 := by
    rw [← card_range (p/g+1)]
    refine card_le_card_of_injOn (fun k : Fin p ↦ k.val/g) (fun k _ ↦
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right k.isLt.le))) ?_
    intro i hi k hk e
    have q := congrArg Fin.val ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
    change i.val % g = k.val % g at q
    change i.val/g = k.val/g at e
    exact Fin.ext (by rw [← Nat.div_add_mod i.val g,e,q,Nat.div_add_mod])
  have codes (i : Fin n) : ∃ l : Fin d → Fin g, i ∈ S →
      ∀ k ∈ A i, ∃ j, l j = c k := by
    by_cases hi : i ∈ S
    · obtain ⟨l,h⟩ := extend_sample ((A i).image c).toList
        (t:=d) (by rw [length_toList]; exact card_image_le.trans (hs i hi))
        (by simpa using dg)
      exact ⟨l,fun _ k hk ↦ h (c k) (mem_toList.mpr (mem_image.mpr ⟨k,hk,rfl⟩))⟩
    exact ⟨fun _ ↦ ⟨0,gp⟩, fun h ↦ (hi h).elim⟩
  choose f hf using codes
  let part (l) := S.filter fun i ↦ f i = l
  have : Nonempty (Fin g) := ⟨⟨0,gp⟩⟩
  obtain ⟨l,_,top⟩ := exists_max_image univ (fun l ↦ (part l).card) univ_nonempty
  let U (j) := univ.filter fun k ↦ c k = l j
  refine ⟨part l,univ.biUnion U,?_,?_,?_⟩
  · have z := card_eq_sum_card_fiberwise (s:=S) (t:=univ) (f:=f) (fun _ _ ↦ mem_univ _)
    unfold part
    refine z.trans_le ((sum_le_sum top).trans_eq ?_)
    simp [part]
  · refine card_biUnion_le.trans ((sum_le_sum (fun j _ ↦ count (l j))).trans_eq ?_)
    simp
  intro i hi k hk
  obtain ⟨hi,e⟩ := mem_filter.mp hi
  obtain ⟨j,q⟩ := hf i hi k hk
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,by rw [← e,q]⟩⟩

end

section
variable (P : Partition G L T p)

/-- Count the slots using a site at the chosen input. -/
def incident (x : W N) (w : Fin (N/5) ↪ Fin N) (i : Fin (N/5)) :=
  univ.filter fun k : Fin p ↦ w i ∈ (support (P.word x k)).toFinset

omit choice in
/-- Distinct incidences are charged to the original test budget. -/
theorem incidence_bound {x : W N} (hx : x ∈ P.domain) (w : Fin (N/5) ↪ Fin N) :
    (∑ i, (incident P x w i).card) ≤ T := by
  have one (k : Fin p) : (univ.filter fun i ↦
      w i ∈ (support (P.word x k)).toFinset).card ≤ (P.word x k).length := by
    have c := card_le_card_of_injOn (s:=univ.filter fun i ↦
      w i ∈ (support (P.word x k)).toFinset) (t:=(support (P.word x k)).toFinset)
      w (fun _ h ↦ (mem_filter.mp h).2) w.injective.injOn
    exact c.trans ((List.toFinset_card_le _).trans (by simp [support]))
  unfold incident
  simp only [card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  refine (sum_le_sum fun k _ ↦ one k).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (P.word x k).length)]
  exact P.total x hx

omit choice in
/-- At least half the pool consists of sites used in at most d slots. -/
theorem light_half {d : ℕ} (dp : 0 < d) (time : 2*T ≤ d*(N/5))
    {x : W N} (hx : x ∈ P.domain) (w : Fin (N/5) ↪ Fin N) :
    N/5 ≤ 2 * (univ.filter fun i ↦ (incident P x w i).card ≤ d).card := by
  let C (i) := (incident P x w i).card
  have sz := card_filter_add_card_filter_not (s:=univ) (fun i ↦ C i ≤ d)
  rw [card_univ,Fintype.card_fin] at sz
  have h : (univ.filter fun i ↦ ¬ C i ≤ d).card * d ≤ T := by
    rw [← smul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum ?_) (le_trans (sum_le_univ_sum_of_nonneg (f:=C)
      (fun _ ↦ Nat.zero_le _)) (incidence_bound P hx w))
    exact fun _ hi ↦ (lt_of_not_ge (mem_filter.mp hi).2).le
  have z : 2 * (univ.filter fun i ↦ ¬ C i ≤ d).card ≤ N/5 := by
    apply Nat.le_of_mul_le_mul_right _ dp
    rw [mul_assoc,mul_comm (N/5)]
    exact (Nat.mul_le_mul_left 2 h).trans time
  change N/5 ≤ 2 * (univ.filter fun i ↦ C i ≤ d).card
  omega

end

/-- The two sets of free indices can depend on the starting input. -/
structure FreePools (P : Partition G L T p) (x : W N) (d g : ℕ) where
  omitSlots : Finset (Fin p)
  first : Finset (Fin (N/5))
  second : Finset (Fin (N/5))
  small : omitSlots.card ≤ 2*(d*(p/g+1))
  large₁ : N/5 ≤ 2*g^d*first.card
  large₂ : N/5 ≤ 2*g^d*second.card
  avoids₁ : ∀ i ∈ first, incident P x (choice.pools.w 0) i ⊆ omitSlots
  avoids₂ : ∀ i ∈ second, incident P x (choice.pools.w 1) i ⊆ omitSlots

/-- Group slots into buckets and keep a most frequent pattern in each pool.
Only the sum of lengths at the current input matters here. -/
theorem free_pools {d g : ℕ} (dp : 0 < d) (dg : d ≤ g)
    (time : 2*T ≤ d*(N/5)) (P : Partition G L T p) {x : W N} (hx : x ∈ P.domain) :
    Nonempty (FreePools P x d g) := by
  have pool (i : Fin 3) : ∃ E : Finset (Fin (N/5)), ∃ U : Finset (Fin p),
      N/5 ≤ 2*g^d*E.card ∧ U.card ≤ d * (p/g+1) ∧
      ∀ k ∈ E, incident P x (choice.pools.w i) k ⊆ U := by
    let A := incident P x (choice.pools.w i)
    let S := univ.filter fun k ↦ (A k).card ≤ d
    obtain ⟨E,U,h₁,h₂,h₃⟩ := select_buckets (dp.trans_le dg) dg S A
      (fun k hk ↦ (mem_filter.mp hk).2)
    refine ⟨E,U,?_,h₂,h₃⟩
    rw [mul_assoc]
    exact (light_half P dp time hx (choice.pools.w i)).trans (Nat.mul_le_mul_left _ h₁)
  obtain ⟨E,U,e,s,b⟩ := pool 0
  obtain ⟨F,V,f,l,c⟩ := pool 1
  exact ⟨⟨U ∪ V,E,F,(card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add s l),
    e,f,fun i h ↦ (b i h).trans subset_union_left,fun i h ↦ (c i h).trans subset_union_right⟩⟩

omit choice in
/-- The price in total capacity, not the number of possible words. -/
theorem omitted_budget {d g n : ℕ} (dp : 0 < d)
    (size : 1024*d*d ≤ g) (gp : g ≤ p) (time : T+p ≤ d*n) :
    256 * (2 * (d * (p/g+1)) * ((T+p-1)/p)) ≤ n := by
  have g0 := (show 0 < 1024*d*d by positivity).trans_le size
  have a : (p/g+1)*g ≤ 2*p := by
    rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) gp
  have b : p*((T+p-1)/p) ≤ d*n :=
    (Nat.mul_div_le _ _).trans ((Nat.sub_le _ _).trans time)
  apply Nat.le_of_mul_le_mul_right _ g0
  calc
    _ = 512 * d * ((p/g+1)*g) * ((T+p-1)/p) := by ring
    _ ≤ 512 * d * (2*p) * ((T+p-1)/p) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
    _ = 1024 * d * (p * ((T+p-1)/p)) := by ring
    _ ≤ 1024 * d * (d*n) := Nat.mul_le_mul_left _ b
    _ = n*(1024*d*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ size

section
variable {d g : ℕ} {P : Partition G L T p} {x : W N}

/-- Both independent strings stay inside their respective pools of free indices. -/
def allowed (A : FreePools P x d g) (a c : Draw N t) :=
  (∀ i, a i ∈ A.first) ∧ ∀ i, c i ∈ A.second

/-- The same word survives both changes throughout the retained slots. -/
theorem survives_omissions (A : FreePools P x d g) (hx : x ∈ P.domain) {a c : Draw N t}
    (hit : allowed A a c) : live P A.omitSlots x (slide (choice.pools.w) x a c) := by
  intro k hk r hr
  have used : r.1 ∈ (support (P.word x k)).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have first : move (choice.pools.w 0) a x r.1 = x r.1 := by
    by_contra h
    obtain ⟨i,hi⟩ := visited _ _ h
    exact mem_compl.mp hk (A.avoids₁ _ (hit.1 i) (mem_filter.mpr
      ⟨mem_univ _,by rw [hi];exact used⟩))
  let y := move (choice.pools.w 0) a x
  have second : move (choice.pools.w 1) c y r.1 = y r.1 := by
    by_contra h
    obtain ⟨i,hi⟩ := visited _ _ h
    exact mem_compl.mp hk (A.avoids₂ _ (hit.2 i) (mem_filter.mpr
      ⟨mem_univ _,by rw [hi];exact used⟩))
  exact (second.trans first).trans
    ((slot_spec (P.valid x hx) k (k.isLt.trans_eq P.length.symm)).1 r hr)

/-- The selected words pay for all row sites jointly, counting each slot only once. -/
theorem omitted_rows (dp : 0 < d) (size : 1024*d*d ≤ g) (gp : g ≤ p)
    (room : T+p ≤ d*(N/5)) (A : FreePools P x d g) (hx : x ∈ P.domain) :
    256 * (testedRows P A.omitSlots x).card ≤ N/5 := by
  have h : (testedRows P A.omitSlots x).card ≤ (sites P A.omitSlots x).card :=
    card_le_card_of_injOn (choice.pools.w 2) (fun _ h ↦ (mem_filter.mp h).2)
      (choice.pools.w 2).injective.injOn
  exact (Nat.mul_le_mul_left _ (h.trans ((sites_bound P A.omitSlots hx).trans
    (Nat.mul_le_mul_right _ A.small)))).trans (omitted_budget dp size gp room)

end

/-! ## The slots with large lists -/

section
variable (P : Partition G L T p)

/-- Slots with more than an exponential number of distinct matching words. -/
def rich (u : ℝ) (v : W N) := univ.filter fun k : Fin p ↦
  exp u < ((catalogue P.domain P.word k v).card:ℝ)

/-- The observer can force all the passages in R at once by fixing a
small number of row bits. The other blocks may be fixed in full. -/
def shortCertificate (R : Finset (Fin p)) (x : W N) :=
  ∃ S : Finset (Fin (N/5)), 256*S.card ≤ N/5 ∧
    complete (passes P R) ((Sᶜ).image (choice.pools.w 2)) x

/-- Two sets of slots with separate certificates have a joint one. -/
theorem combine {U V : Finset (Fin p)} {x : W N}
    (a : shortCertificate P U x) (b : shortCertificate P V x) : easy P (U ∪ V) x := by
  obtain ⟨E,s,h⟩ := a
  obtain ⟨F,t,k⟩ := b
  refine ⟨E ∪ F,by have := card_union_le E F; omega,?_⟩
  intro y eq i hi
  rcases mem_union.mp hi with e|e
  · exact complete_mono (image_mono _ (compl_subset_compl.mpr subset_union_left)) h y eq i e
  exact complete_mono (image_mono _ (compl_subset_compl.mpr subset_union_right)) k y eq i e

omit choice in
/-- Counting choices separately gives an upper bound on the joint menu. -/
theorem after_rich (pp : 0 < p) {u : ℝ} (hu : 0 ≤ u) (U : Finset (Fin p)) (v : W N) :
    ((menu P (U ∪ rich P (u/p) v) v).card:ℝ) ≤ exp u := by
  refine (Nat.cast_le.mpr (menu_bound P _ v)).trans ?_
  rw [Nat.cast_prod]
  have power : (∏ _k : Fin p, exp (u/p)) = exp u := by
    rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,
      mul_div_cancel₀ _ (show (p:ℝ) ≠ 0 by positivity)]
  rw [← power]
  refine prod_le_prod₀ (fun k _ ↦ Nat.cast_nonneg _) fun k _ ↦ ?_
  split
  · rw [Nat.cast_one]
    exact one_le_exp (by positivity)
  next h =>
    by_contra! q
    exact h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,q⟩))

end

section
variable {d g : ℕ} {P : Partition G L T p} {x : W N}

omit choice in
/-- Independent uniform addresses in a fixed set have the prescribed product probability. -/
theorem stays (S : Finset (Fin (N/5))) :
    (avg fun a : Draw N t ↦ if ∀ i, a i ∈ S then (1:ℝ) else 0) =
        ((S.card:ℝ)/(N/5:ℕ))^(2*t) := by
  let v (i : Fin (N/5)) : ℝ := if i ∈ S then 1 else 0
  have m : avg v = (S.card:ℝ)/(N/5:ℕ) := by
    simp only [v,avg_eq,Fintype.card_fin,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,mul_one]
  rw [← m,← product_draws]
  refine avg_congr fun a ↦ ?_
  split
  · next e => simp [v,e]
  next e =>
    push Not at e
    obtain ⟨i,hi⟩ := e
    exact (prod_eq_zero (mem_univ i) (show v (a i) = 0 by simp [v,hi])).symm

/-- Both pools are paid at the input where their sets were constructed. -/
theorem free_probability (hn : 5 ≤ N) (A : FreePools P x d g) (gp : 0 < g) :
    exp (-4*t*log (2*(g:ℝ)^d)) ≤
      avg fun a : Draw N t ↦ avg fun c ↦ if allowed A a c then (1:ℝ) else 0 := by
  have b (S : Finset (Fin (N/5))) (hs : N/5 ≤ 2*g^d*S.card) :
      exp (-2*t*log (2*(g:ℝ)^d)) ≤
        avg (fun a : Draw N t ↦ if ∀ i, a i ∈ S then (1:ℝ) else 0) := by
    have nm : (0:ℝ) < (N/5:ℕ) := by exact_mod_cast (show 0 < N/5 by omega)
    rw [stays,show (-2:ℝ)*t*log (2*(g:ℝ)^d) =
      -((2*t:ℕ)*log (2*(g:ℝ)^d)) by push_cast; ring,
      exp_neg,exp_nat_mul,exp_log (by positivity),← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) nm,one_mul,mul_comm (S.card:ℝ)]
    exact_mod_cast hs
  have split (a c : Draw N t) :
      (if allowed A a c then (1:ℝ) else 0) = (if ∀ i, a i ∈ A.first then 1 else 0) *
      (if ∀ i, c i ∈ A.second then 1 else 0) := by
    unfold allowed
    split_ifs <;> simp_all only [not_and,mul_one,mul_zero] <;> tauto
  simp_rw [split,avg_mul,avg_factor]
  have e := b A.first A.large₁
  have f := b A.second A.large₂
  rw [show (-4:ℝ)*t*log (2*(g:ℝ)^d) =
    -2*t*log (2*(g:ℝ)^d) + -2*t*log (2*(g:ℝ)^d) by ring,exp_add]
  exact mul_le_mul e f (exp_pos _).le ((exp_pos _).le.trans e)

end

/-- These are pairs that keep one joint tuple after dropping slots that
are cheap on the row slice. -/
def retained (P : Partition G L T p) (x v : W N) :=
  ∃ R, shortCertificate P R x ∧ live P R x v

/-- Two sets of free addresses provide many pairs having a joint origin. -/
theorem retained_lower {d g : ℕ} (hn : 5 ≤ N) (dp : 0 < d)
    (size : 1024*d*d ≤ g) (gp : g ≤ p) (time : 2*T ≤ d*(N/5))
    (room : T+p ≤ d*(N/5)) (P : Partition G L T p) (t : ℕ) :
    P.domain.card * exp (-4*t*log (2*(g:ℝ)^d)) / (Fintype.card (W N):ℝ) ≤
      prevalence P.domain t (retained P) := by
  have dg : d ≤ g := (show d ≤ 1024*d*d by nlinarith).trans size
  unfold prevalence
  rw [← nsmul_eq_mul,← sum_const]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x hx ↦ ?_) (by positivity)
  obtain ⟨A⟩ := free_pools dp dg time P hx
  have r : shortCertificate P A.omitSlots x := by
    have s := omitted_rows dp size gp room A hx
    exact ⟨_,s,test_rows P A.omitSlots hx⟩
  refine (free_probability (t:=t) hn A (dp.trans_le dg)).trans
    (avg_mono fun a ↦ avg_mono fun c ↦ ?_)
  split
  · next hit =>
    rw [ite_eq_left (show retained P x _ from ⟨_,r,survives_omissions A hx hit⟩)]
  split <;> norm_num

/-- A small joint row certificate has exponentially small mass, even if it
is sought only after seeing which positions have many fitting words. -/
theorem rare (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (hj : 4096 ≤ j) (js : (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (P : Partition G L T p) (pp : 0 < p) {u : ℝ} (hu : 0 ≤ u) :
    prevalence P.domain t (fun x v ↦ retained P x v ∧ shortCertificate P (rich P (u/p) v) x) ≤
      2^p * exp (u-(t:ℝ)*j/7) := by
  refine le_trans ?_ (adaptive_menu hn hd ht hj js err P (Subset.refl _) u)
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦
    avg_mono fun a ↦ avg_mono fun c ↦ ?_) (by positivity)
  split
  · next succ =>
    obtain ⟨⟨R,hR,lv⟩,cheap⟩ := succ
    let v := slide (choice.pools.w) x a c
    have good : smallMenu P (R ∪ rich P (u/p) v) u x v :=
      ⟨combine P hR cheap,fun k hk ↦ lv k
        (mem_compl.mpr fun h ↦ mem_compl.mp hk (mem_union_left _ h)),after_rich P pp hu _ _⟩
    rw [ite_eq_left (show ∃ E, smallMenu P E u x v from ⟨_,good⟩)]
  split <;> norm_num

omit choice in
/-- The decay after restricting the starting input and the two strings. -/
theorem pair_scale {a L : ℝ} (ne : B.Nonempty)
    (pt : p ≤ t) (hj : 4096 ≤ j) (pay : 128 * a ≤ j)
    (cost : deficit N B.card ≤ t)
    (mass : B.card * exp (-4*t*a) / (Fintype.card (W N):ℝ) ≤ L) :
    2^p * exp ((t:ℝ)*j/32-t*j/7) ≤ exp (-(t:ℝ)*j/16) * L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mass (exp_pos _).le)
  have u : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  have l2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 : log (Fintype.card (W N):ℝ) - log B.card ≤ t := by
    rw [← deficit_nat]
    exact (mul_le_mul_of_nonneg_right cost (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) l2)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp,
    log_mul (by positivity) (by positivity),log_exp,log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp]
  have pc : (p:ℝ)*log 2 ≤ t :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) l2).trans (by exact_mod_cast pt)
  linarith only [pc,h1,mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) t),
    show (0:ℝ) ≤ t by positivity]

/-- A small cost on the row slice is exponentially rare even under the conditional
law given the existence of a joint tuple. No small certificate has to be fixed in advance. -/
theorem row_tail {d g : ℕ} (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (dp : 0 < d) (size : 1024*d*d ≤ g) (gp : g ≤ p) (pt : p ≤ t)
    (time : 2*T ≤ d*(N/5)) (room : T+p ≤ d*(N/5))
    (hj : 4096 ≤ j) (pay : 128 * log (2*(g:ℝ)^d) ≤ j) (js : (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (P : Partition G L T p) (cost : deficit N P.domain.card ≤ t) :
    prevalence P.domain t (fun x v ↦ retained P x v ∧
      shortCertificate P (rich P (t*j/32/p) v) x) ≤
      exp (-(t:ℝ)*j/16) * prevalence P.domain t (retained P) := by
  have pp : 0 < p := ((show 0 < 1024*d*d by positivity).trans_le size).trans_le gp
  have jj : 0 < j := by linarith
  exact (rare hn hd ht hj js err P pp (by positivity)).trans
    (pair_scale P.nonempty pt hj pay cost (retained_lower hn dp size gp time room P t))

/-! ## Counting destinations -/

/-- A count on pairs bounds the number of destinations even if the walk
starts from a proper subset of the input cube. -/
theorem destination (hn : 5 ≤ N) (t : ℕ) (A C : Finset (W N))
    (H F : W N → W N → Prop) (cover : ∀ x ∈ A, ∀ v, H x v → F x v ∨ v ∈ C) :
    prevalence A t H ≤ prevalence A t F + (C.card:ℝ) / Fintype.card (W N) := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  have total : prevalence univ t (fun _ v ↦ v ∈ C) = (C.card:ℝ) / Fintype.card (W N) := by
    let f (v) := if v ∈ C then (1:ℝ) else 0
    have h (a d : Draw N t) :
        (avg fun x : W N ↦ f (slide (choice.pools.w) x a d)) = (C.card:ℝ) / Fintype.card (W N) := by
      refine (Family.Pools.avg_ext fun _ ↦ rfl).trans
        ((slide_mean (choice.pools.w) a d f).symm.trans ?_)
      simp only [f,avg_eq,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
        nsmul_eq_mul,mul_one]
      congr!
    rw [prevalence,← avg_eq,← avg_two (J:=W N)]
    refine Eq.trans ?_
      ((avg_congr fun a ↦ (avg_congr (h a)).trans (avg_const _)).trans (avg_const _))
    refine Family.Pools.avg_ext fun a ↦ Family.Pools.avg_ext fun d ↦ Family.Pools.avg_ext fun x ↦ ?_
    unfold f
    split_ifs <;> rfl
  rw [← total]
  unfold prevalence
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_))
  · rw [← sum_add_distrib]
    refine sum_le_sum fun x hx ↦ ?_
    rw [← avg_add]
    refine avg_mono fun a ↦ ?_
    rw [← avg_add]
    refine avg_mono fun d ↦ ?_
    have p := cover x hx (slide (choice.pools.w) x a d)
    split
    · next e =>
      rcases p e with g|g
      · rw [ite_eq_left g]
        split <;> norm_num
      rw [ite_eq_left g]
      split <;> norm_num
    split_ifs <;> norm_num
  · exact fun x _ _ ↦ av_nonneg _ _ fun a _ ↦ av_nonneg _ _ fun d _ ↦ by split <;> norm_num

/-- The number of slots with large lists times the maximum slot capacity
is linear in N. The input need not have a complete accepting path. -/
def many (P : Partition G L T p) (u : ℝ) :=
  univ.filter fun v ↦ ((N/5:ℕ):ℝ) < 256 * ((rich P u v).card:ℝ) * (((T+p-1)/p:ℕ):ℝ)

/-- Even summing the full capacities cannot pay for more row positions. -/
theorem row_sites (P : Partition G L T p) (R : Finset (Fin p)) {x : W N} (hx : x ∈ P.domain)
    (cheap : 256 * R.card * ((T+p-1)/p) ≤ N/5) : shortCertificate P R x := by
  have sub : (testedRows P R x).card ≤ (sites P R x).card :=
    card_le_card_of_injOn (choice.pools.w 2) (fun _ h ↦ (mem_filter.mp h).2)
      (choice.pools.w 2).injective.injOn
  rw [mul_assoc] at cheap
  exact ⟨_, (Nat.mul_le_mul_left _ (sub.trans (sites_bound P R hx))).trans cheap, test_rows P R hx⟩

/-- Many centers have large lists in at least a constant times the ratio
of input length to maximum slot capacity. -/
theorem collective {d g : ℕ} (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (dp : 0 < d) (size : 1024*d*d ≤ g) (gp : g ≤ p) (pt : p ≤ t)
    (time : 2*T ≤ d*(N/5)) (room : T+p ≤ d*(N/5))
    (hj : 4096 ≤ j) (pay : 128 * log (2*(g:ℝ)^d) ≤ j) (js : (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (P : Partition G L T p) (cost : deficit N P.domain.card ≤ t) :
    (1-exp (-(t:ℝ)*j/16)) * P.domain.card * exp (-4*t*log (2*(g:ℝ)^d)) ≤
      ((many P (t*j/32/p)).card:ℝ) := by
  have hi := row_tail hn hd ht dp size gp pt time room hj pay js err P cost
  have lo := retained_lower hn dp size gp time room P t
  let u := t*j/32/p
  have c := destination hn t P.domain (many P u) (retained P)
    (fun x v ↦ retained P x v ∧ shortCertificate P (rich P u v) x) (by
      intro x hx v hit
      by_cases e : ((N/5:ℕ):ℝ) < 256 * ((rich P u v).card:ℝ) * (((T+p-1)/p:ℕ):ℝ)
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,e⟩)
      exact Or.inl ⟨hit,row_sites P (rich P u v) hx (by exact_mod_cast le_of_not_gt e)⟩)
  have z : 0 ≤ 1-exp (-(t:ℝ)*j/16) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) t]))
  apply (div_le_div_iff_of_pos_right (show (0:ℝ) < Fintype.card (W N) by positivity)).mp
  rw [mul_assoc, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left lo z).trans (by unfold u at c; linarith only [c,hi])

/-! ## Conditional entropy at the observed center -/

variable {I U : Type}

/-- Fraction of points in an observation class having a prescribed label. -/
def posterior (A : Finset I) (o : I → U) (l : I → J) (y : U) (z : J) : ℝ :=
  ((A.filter (fun x ↦ o x = y ∧ l x = z)).card:ℝ)/(A.filter (fun x ↦ o x = y)).card

/-- Information of the realized label given the realized observation, in nats. -/
def uncertainty (A : Finset I) (o : I → U) (l : I → J) :=
  av A (fun x ↦ -log (posterior A o l (o x) (l x)))

omit [Fintype J] in
/-- The denominator and numerator are positive at every observed point. -/
theorem observed_pos (A : Finset I) (o : I → U) (l : I → J) {i : I} (hi : i ∈ A) :
    0 < posterior A o l (o i) (l i) := by
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl,rfl⟩⟩))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩))

/-- The square roots of posterior probabilities can be used as messages.
At an unobserved value the vector vanishes. -/
theorem posterior_energy (A : Finset I) (o : I → U) (l : I → J) (y : U) :
    energy (fun z ↦ √(posterior A o l y z)) ≤ 1 := by
  let V := A.filter fun x ↦ o x = y
  have h (z) : (√(posterior A o l y z))^2 =
      ((V.filter fun i ↦ l i = z).card:ℝ)/V.card := by
    rw [sq_sqrt (show 0 ≤ posterior A o l y z by unfold posterior; positivity)]
    simp [V,posterior,filter_filter]
  unfold energy
  simp_rw [h]
  rw [← sum_div,← Nat.cast_sum,← card_eq_sum_card_fiberwise (s:=V) (t:=univ) (f:=l)
    (fun _ _ ↦ mem_univ _)]
  rcases eq_or_ne (V.card:ℝ) 0 with e|e
  · simp [e]
  exact (div_self e).le

omit [Fintype J] in
/-- Jensen in the actual conditional distribution. -/
theorem entropy_of_posterior (A : Finset I) (o : I → U) (l : I → J)
    (ne : A.Nonempty) {u : ℝ}
    (cost : (∑ i ∈ A, posterior A o l (o i) (l i)) ≤ exp (-u)*A.card) :
    u ≤ uncertainty A o l := by
  have e (x) (hx : x ∈ A) :
      1 + u ≤ -log (posterior A o l (o x) (l x)) +
        posterior A o l (o x) (l x) * exp u := by
    have h := observed_pos A o l hx
    have s := log_le_sub_one_of_pos (mul_pos h (exp_pos u))
    rw [log_mul h.ne' (exp_pos _).ne',log_exp] at s
    linarith
  have a := sum_le_sum e
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_mul] at a
  have b := mul_le_mul_of_nonneg_right cost (exp_pos u).le
  rw [mul_right_comm (exp (-u)),← exp_add,neg_add_cancel,exp_zero,one_mul] at b
  rw [uncertainty,av,le_div_iff₀ (Nat.cast_pos.mpr ne.card_pos)]
  linarith

/-- The original input and two independent address strings, including all repetitions. -/
abbrev TrialPoint (N t : ℕ) := W N × (Draw N t × Draw N t)

/-- Common center for the two strings. -/
def view (z : TrialPoint N t) := slide (choice.pools.w) z.1 z.2.1 z.2.2

/-- The uniform experiment conditioned on retaining a tuple. -/
def trials (P : Partition G L T p) (t : ℕ) :=
  (P.domain ×ˢ (univ : Finset (Draw N t × Draw N t))).filter fun z ↦ retained P z.1 (view z)

omit choice in
/-- Expand a sum over trials as the same iterated average as in the two-message bound. -/
theorem trial_sum (B : Finset (W N)) (f : TrialPoint N t → ℝ) :
    (∑ z ∈ B ×ˢ univ, f z) / (Fintype.card (TrialPoint N t):ℝ) =
      (∑ x ∈ B, avg fun a ↦ avg fun c ↦ f (x,a,c)) / (Fintype.card (W N):ℝ) := by
  have eq (x : W N) : (avg fun a ↦ avg fun c ↦ f (x,a,c)) =
      avg (fun z : Draw N t × Draw N t ↦ f (x,z)) :=
    (avg_pair (fun z : Draw N t × Draw N t ↦ f (x,z))).symm
  simp_rw [eq]
  simp only [TrialPoint,Fintype.card_prod,Nat.cast_mul,avg_eq,← sum_div,sum_product]
  rw [div_mul_eq_div_div,div_right_comm]

/-- The probability of the conditioning event is computed on the full cube. -/
theorem trial_mass (P : Partition G L T p) (t : ℕ) :
    ((trials P t).card:ℝ) / Fintype.card (TrialPoint N t) =
    prevalence P.domain t (retained P) := by
  have h := trial_sum P.domain (fun z : TrialPoint N t ↦
    if retained P z.1 (view z) then (1:ℝ) else 0)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact h

section
variable (P : Partition G L T p) (R : TrialPoint N t → Finset (Fin p))

/-- Both the center and the omitted positions are free to the observer. -/
def observation (z : TrialPoint N t) := (view z, R z)

/-- For each trial the decoded tuple must work at both endpoints. There
is no fixed rule for selecting the omitted slots or a common word. -/
def decodes (l : TrialPoint N t → J)
    (w : W N × Finset (Fin p) → J → Fin p → Word (Fin N)) :=
  ∀ z ∈ trials P t, easy P (R z) z.1 ∧
    valid P (R z) (w (observation R z) (l z)) z.1 ∧
    valid P (R z) (w (observation R z) (l z)) (view z)

variable (l : TrialPoint N t → J)
    (w : W N × Finset (Fin p) → J → Fin p → Word (Fin N))

/-- A fresh posterior draw matches the actual name with this probability. -/
def confidence (z : TrialPoint N t) :=
  posterior (trials P t) (observation R) l (observation R z) (l z)

/-- For a fixed omitted set, the probability of the realized
name is one term of the overlap. No independence of the name from the
choice of the omitted slots is assumed. -/
theorem label_mass (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (hj : 4096 ≤ j) (js : (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (ok : decodes P R l w) (E : Finset (Fin p)) :
    (∑ z ∈ (trials P t).filter (fun z ↦ R z = E), confidence P R l z) /
      (Fintype.card (TrialPoint N t):ℝ) ≤ exp (-(t:ℝ)*j/7) := by
  let f (v) := w (v,E)
  let r (v) (i) := √(posterior (trials P t) (observation R) l (v,E) i)
  let k (z : TrialPoint N t) := share P E f r z.1 (view z)
  have norm (v) : energy (r v) ≤ 1 := posterior_energy _ _ _ _
  have bound := prediction (B:=P.domain) hn hd ht hj js err P E f r norm
  have sub : (trials P t).filter (fun z ↦ R z = E) ⊆
      (P.domain.filter (easy P E)) ×ˢ univ := by
    intro z hz
    obtain ⟨a,q⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp a).1).1,
      q ▸ (ok z a).1⟩,mem_univ _⟩
  refine le_trans ?_ ((trial_sum (P.domain.filter (easy P E)) k).trans_le bound)
  refine div_le_div_of_nonneg_right (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=k) sub (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by split <;> positivity))) (by positivity)
  refine sum_le_sum fun z hz ↦ ?_
  obtain ⟨a,q⟩ := mem_filter.mp hz
  subst E
  unfold k share
  refine le_trans ?_ (single_le_sum (fun i _ ↦ ?_) (mem_univ (l z)))
  · split
    · exact (sq_sqrt (observed_pos _ (observation R) l a).le).symm.le
    next fail => exact (fail (ok z a).2).elim
  · split <;> positivity

end

/-- The conditional entropy conclusion under the original two-shift law
restricted to retained pairs. The choice of what to omit can inspect the
original bit string and both complete address strings. -/
theorem midpoint_entropy {d g : ℕ} (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (dp : 0 < d) (size : 1024*d*d ≤ g) (gp : g ≤ p) (pt : p ≤ t)
    (time : 2*T ≤ d*(N/5)) (room : T+p ≤ d*(N/5))
    (hj : 4096 ≤ j) (pay : 128 * log (2*(g:ℝ)^d) ≤ j) (js : (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (P : Partition G L T p) (cost : deficit N P.domain.card ≤ t)
    (R : TrialPoint N t → Finset (Fin p)) (l : TrialPoint N t → J)
    (w : W N × Finset (Fin p) → J → Fin p → Word (Fin N))
    (ok : decodes P R l w) :
    (trials P t).Nonempty ∧
      (∑ z ∈ trials P t, confidence P R l z) ≤ exp (-(t:ℝ)*j/16) * (trials P t).card ∧
      t*j/16 ≤ uncertainty (trials P t) (observation R) l := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  have low := retained_lower hn dp size gp time room P t
  rw [← trial_mass] at low
  have cp : 0 < P.domain.card := P.nonempty.card_pos
  have ne : (trials P t).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_div] at low
    exact low.not_gt (by positivity)
  have cap := pair_scale P.nonempty pt hj pay cost low
  have sum : (∑ z ∈ trials P t, confidence P R l z) ≤
      exp (-(t:ℝ)*j/16)*(trials P t).card := by
    have h := sum_le_sum (s:=univ) fun E _ ↦ label_mass P R l w hn hd ht hj js err ok E
    rw [← sum_div,sum_fiberwise,sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h
    rw [← mul_div_assoc] at cap
    refine (div_le_div_iff_of_pos_right
      (show (0:ℝ) < Fintype.card (TrialPoint N t) by positivity)).mp ?_
    refine h.trans (le_trans ?_ cap)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by nlinarith [Nat.cast_nonneg (α:=ℝ) t])) (by positivity)
  exact ⟨ne,sum,entropy_of_posterior _ _ _ ne (by rw [neg_div',← neg_mul]; exact sum)⟩

/-- A name for the actual words selected at the source. -/
def actual (P : Partition G L T p) (R : TrialPoint N t → Finset (Fin p))
    (z : TrialPoint N t) := names P (R z) z.1

/-- The entropy lower bound has an instance using the original witnesses.
The selected tuple can vary with the omitted set. -/
theorem actual_instance (P : Partition G L T p) (t : ℕ) :
    ∃ R : TrialPoint N t → Finset (Fin p),
      decodes P R (actual P R) (fun y ↦ words P y.1) := by
  have pt (z : TrialPoint N t) : ∃ E, z ∈ trials P t →
      shortCertificate P E z.1 ∧ live P E z.1 (view z) := by
    by_cases h : z ∈ trials P t
    · obtain ⟨E,hE⟩ := (mem_filter.mp h).2
      exact ⟨E,fun _ ↦ hE⟩
    exact ⟨∅,fun e ↦ (h e).elim⟩
  choose R cert using pt
  refine ⟨R,?_⟩
  intro z hz
  have hx := (mem_product.mp (mem_filter.mp hz).1).1
  obtain ⟨⟨S,sz,h⟩,lv⟩ := cert z hz
  refine ⟨⟨S,by omega,h⟩,?_⟩
  have step (y) (fit : live P (R z) z.1 y) :
      valid P (R z) (words P (view z) (actual P R z)) y := by
    intro k hk
    simp only [words,actual,names,mem_compl.mp hk,↓reduceIte,key_word]
    exact ⟨in_language (P.valid z.1 hx) k (k.isLt.trans_eq P.length.symm),fit k hk⟩
  exact ⟨step z.1 (fun k _ ↦ (slot_spec (P.valid z.1 hx) k
    (k.isLt.trans_eq P.length.symm)).1),step _ lv⟩

/-! ## Consequences for a graph -/

/-- A single scale for the tail at the two inputs, the count of centers,
the one-sided estimate and the posterior bound. Here d is the length h
of the bucket list. The input deficit is computed separately from L. -/
def jointPrediction (P : Partition G L T p) (t d g : ℕ) (j : ℝ) :=
  let u := t*j/32/p
  let B := P.domain
  let w := exp (-4*t*log (2*(g:ℝ)^d))
  let e := exp (-(t:ℝ)*j/16)
  (B.card * w / (Fintype.card (W N):ℝ) ≤ prevalence B t (retained P)) ∧
  (prevalence B t (fun x v ↦ retained P x v ∧ shortCertificate P (rich P u v) x) ≤
    e * prevalence B t (retained P)) ∧
  ((1-e) * B.card * w ≤ ((many P u).card:ℝ)) ∧
  (∀ R, prevalence B t (avoids P R) ≤ exp (-(t:ℝ)*j/7)) ∧
  (∀ a, prevalence B t (fun x v ↦ ∃ R, smallMenu P R a x v) ≤
    2^p * exp (a-(t:ℝ)*j/7)) ∧
  (∃ R : TrialPoint N t → Finset (Fin p), decodes P R (actual P R) (fun y ↦ words P y.1)) ∧
  ∀ (J : Type) [Fintype J] (R : TrialPoint N t → Finset (Fin p))
    (l : TrialPoint N t → J) (c : W N × Finset (Fin p) → J → Fin p → Word (Fin N)),
    decodes P R l c → (trials P t).Nonempty ∧
    (∑ z ∈ trials P t, confidence P R l z) ≤ e * (trials P t).card ∧
      t*j/16 ≤ uncertainty (trials P t) (observation R) l

/-- Any sufficiently large endpoint class at the original deadline suffices.
The number of slots can start at a quadratic function of the time per bit. -/
theorem class_multiplicity [Fintype Q] {d g : ℕ}
    (hn : 5 ≤ N) (hd : D ≤ N) (ne : L.Nonempty)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 2 * max T N ≤ d*(N/5))
    (size : 1024*d*d ≤ g) (gp : g ≤ p)
    (hj : 4096 ≤ j) (pay : 128 * log (2*(g:ℝ)^d) ≤ j)
    (room : p * exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (sz : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    jointPrediction P ⌈D*exp (-j)⌉₊ d g j := by
  let w := S + deficit N L.card + 2
  let t := ⌈D*exp (-j)⌉₊
  have one : 1 ≤ w := by unfold w; linarith [nonnegativeSpace G space,deficit_nonneg L ne]
  have wp : 0 < w := by linarith
  have pp := ((show 0 < 1024*d*d by positivity).trans_le size).trans_le gp
  have low : p*w ≤ D*exp (-j) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    change (p:ℝ)*exp j ≤ D/w at room
    rw [mul_right_comm]
    exact (le_div_iff₀ wp).mp room
  have up : (p:ℝ) ≤ D*exp (-j) := (le_mul_of_one_le_right (by positivity) one).trans low
  have pn : p ≤ N := by
    have e : exp (-j) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact_mod_cast up.trans ((mul_le_of_le_one_right (by positivity) e).trans (Nat.cast_le.mpr hd))
  have pt : p ≤ t := by exact_mod_cast up.trans (Nat.le_ceil _)
  have ht : 0 < t := pp.trans_le pt
  have js : (t:ℝ)*exp j ≤ 2*D := by
    have ht' : (t:ℝ) ≤ 2*(D*exp (-j)) := by
      unfold t
      linarith only [up,show (1:ℝ) ≤ p by exact_mod_cast pp,
        Nat.ceil_lt_add_one (by positivity : 0 ≤ D*exp (-j))]
    refine (mul_le_mul_of_nonneg_right ht' (exp_pos _).le).trans_eq ?_
    rw [exp_neg]
    field_simp
  have cost : deficit N P.domain.card ≤ t := by
    have l : p*w ≤ t := low.trans (Nat.le_ceil _)
    linarith only [l,record_cost P ne pp sz space]
  have tt : 2*T ≤ d*(N/5) := by omega
  have sum : T+p ≤ d*(N/5) := by omega
  exact ⟨retained_lower hn dp size gp tt sum P t,
    row_tail hn hd ht dp size gp pt tt sum hj pay js err P cost,
    collective hn hd ht dp size gp pt tt sum hj pay js err P cost,
    one_sided hn hd ht hj js err P,adaptive_menu hn hd ht hj js err P (Subset.refl _),
    actual_instance P t,fun _ _ R l c ↦ midpoint_entropy hn hd ht dp size gp pt tt sum hj pay
      js err P cost R l c⟩

/-- From the original graph to a common class with many local alternatives. -/
theorem graph_multiplicity [Fintype Q] (hn : 5 ≤ N) (hd : D ≤ N) (ne : L.Nonempty)
    (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (room : p * exp j ≤ budgetRatio N D S L.card) :
    let d := 18*max 1 ⌈(T:ℝ)/N⌉₊
    let g := 1024*d*d
    g ≤ p → 4096 ≤ j → 128 * log (2*(g:ℝ)^d) ≤ j →
      ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
        jointPrediction P ⌈D*exp (-j)⌉₊ d g j := by
  intro d g gp hj pay
  let K := max 1 ⌈(T:ℝ)/N⌉₊
  have kp : 1 ≤ K := le_max_left _ _
  have tt : T ≤ K*N := by
    have z : (T:ℝ) ≤ K*N := (div_le_iff₀ (by positivity : (0:ℝ)<N)).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
    exact_mod_cast z
  have both : max T N ≤ K*N := max_le tt (Nat.le_mul_of_pos_left _ kp)
  have time : 2 * max T N ≤ d*(N/5) := calc
    _ ≤ 2 * (K*(9*(N/5))) := Nat.mul_le_mul_left 2 (both.trans
      (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by change _ = 18*K*(N/5); ring
  have dp : 0 < d := Nat.mul_pos (by decide) kp
  have pp : 0 < p := (show 0 < 1024*d*d by positivity).trans_le gp
  obtain ⟨P,sz⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) pp
  exact ⟨P,sz,class_multiplicity hn hd ne space err dp time le_rfl gp hj pay room P sz⟩

end TwoShifts
end Branching.Program.SuperlinearTime
end
