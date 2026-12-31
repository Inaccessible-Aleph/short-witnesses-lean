import QuadraticCoverage

/-! At the right edge the allowed errors can determine the exact rate.
    At small finite budgets the assignment of words matters. -/
noncomputable section
namespace Branching.Program.Encoded
open Finset Witness TraceBias Real Filter Coding
open HarmonicBound HarmonicBound.Separation
open scoped Classical Topology
set_option maxHeartbeats 2400000

theorem greatestPrimeRate {θ δ η ε : ℝ} (half : 1/2 ≤ θ) (lt : θ < 1)
    (interval : Transfer.LeftInterval θ) (low : 0 < η) (small : δ < 1)
    (fit : η ≤ δ) (edge : η ≤ (1-δ)/θ) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := lastPrime n
      ∃ _prime : Fact q.Prime, n < q ∧ q < 2*n ∧
        (∀ p : ℕ, p < 2*n → p.Prime → p ≤ q) ∧ Nat.clog 2 q = d+1 ∧
        BinaryAchieved q n δ η (η+ε) False ∧
        Ceiling q n (d+1) δ η η (ε*(n*(d+1):ℕ)) := by
  filter_upwards [Transfer.right_rate half lt interval δ η,
    error_closed δ η ε low small fit ep, eventually_ge_atTop ⌈12/ε⌉₊] with d r a h
  obtain ⟨pr,big,lo,hi,last,width,u⟩ := r
  have e : η ≤ 1/θ*(1-δ) := by convert edge using 1; ring
  rw [min_eq_right e] at u
  refine ⟨pr,lo,hi,last,width,a _ lo hi.le,?_⟩
  intro V G T time err
  obtain ⟨p,w⟩ := u V G T time err
  refine ⟨p,w.trans (rpow_le_rpow_of_exponent_le (by norm_num) (add_le_add le_rfl ?_))⟩
  have hd : 12 / ε ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  have bound : 12 ≤ ε * (d+1:ℝ) := by linarith [(div_le_iff₀ ep).mp hd]
  have n : (d:ℝ)+1 ≤ ((2^d:ℕ):ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n:=d))
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  nlinarith only [n, Nat.cast_nonneg (α:=ℝ) d,
    mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) (2^d:ℕ))]

namespace Optimum

theorem relabel {K L : Type} [Field K] [Fintype L] {enc : K → L → Bool}
    (inj : Function.Injective enc) (e : Equiv.Perm K) (x : K) :
    cost (enc ∘ e) (inj.comp e.injective) x = cost enc inj (e x) := by
  apply Nat.le_antisymm
  · obtain ⟨s,h,g⟩ := Nat.find_spec (exists_set enc inj (e x))
    exact Nat.find_min' (exists_set _ (inj.comp e.injective) x)
      ⟨s,h,fun y hy ↦ e.injective (g (e y) hy)⟩
  · obtain ⟨s,h,g⟩ := Nat.find_spec (exists_set _ (inj.comp e.injective) x)
    refine Nat.find_min' (exists_set enc inj (e x)) ⟨s,h,?_⟩
    intro y hy
    obtain ⟨z,rfl⟩ := e.surjective y
    exact congrArg e (g z hy)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev Five := ZMod 5
abbrev word := digits (q:=5) 3
def exchange : Equiv.Perm Five := Equiv.swap 0 4
theorem wordInj : Function.Injective word := binary_injective (by decide : 5 ≤ 2^3)
theorem permInj : Function.Injective (word ∘ exchange) := wordInj.comp exchange.injective

theorem profile (x : Five) :
    cost word wordInj x = if x = 4 then 1 else if x = 0 then 3 else 2 := by
  rw [cost_formula (by decide : 5 ≤ 2^3)]
  exact (by decide +kernel : ∀ z : Five, (forced 3 5 z.val).card =
    if z = 4 then 1 else if z = 0 then 3 else 2) x

abbrev form := sylvester 5 4
abbrev Point := Fin 4 → Five

local instance (priority := high) : DecidableEq (Fin 4) := fun a b ↦ Classical.propDecidable (a = b)

theorem onlyLine {enc : Five → Fin 3 → Bool} (inj : Function.Injective enc)
    {a : Five} (cheap : ∀ x, 1 ≤ cost enc inj x ∧ (cost enc inj x = 1 ↔ x = a))
    {x : Point} (h : Eligible form enc inj 3 x) :
    quad form (fun _ ↦ a) = 0 ∧ ∃ i, ∀ j, j ≠ i → x j = a := by
  obtain ⟨zero,pay | ⟨i,line,pay⟩⟩ := h
  · have h := sum_le_sum (s:=univ) (fun j _ ↦ (cheap (x j)).1)
    simp at h
    omega
  have same (j) (ne : j ≠ i) : x j = a := by
    apply (cheap _).2.mp
    have z := sum_le_sum (s:=(univ.erase i).erase j) (fun k _ ↦ (cheap (x k)).1)
    rw [← add_sum_erase _ _ (mem_erase.mpr ⟨ne,mem_univ _⟩)] at pay
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ _⟩),
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at z
    have := (cheap (x j)).1
    omega
  refine ⟨?_,i,same⟩
  have e : (fun _ ↦ a : Point) = x + spike i (a-x i) := by
    funext j
    by_cases b : j = i
    · simp [b,spike]
    · simp [spike,b,same j b]
  rw [e, affine form x i (by simp [form,sylvester]),zero,line]
  ring

theorem ordinaryEmpty : (certified form word wordInj 3).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have e := (onlyLine wordInj (a:=4)
    (fun z ↦ by rw [profile]; split_ifs <;> simp_all) (mem_filter.mp hx).2).1
  exact (by decide +kernel : quad form (fun _ ↦ 4) ≠ 0) e

def axes : Finset Point := insert 0 ((univ : Finset (Fin 4 × {v : Five // v ≠ 0})).image
  fun p ↦ spike p.1 p.2.val)

theorem axisCard : axes.card = 17 := by
  have hinj : Function.Injective (fun p : Fin 4 × {v : Five // v ≠ 0} ↦ spike p.1 p.2.val) := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have e := congrFun h i
    by_cases g : i = j
    · subst j
      simp [spike] at e
      exact Prod.ext rfl (Subtype.ext e)
    · simp [spike,g,u.property] at e
  have hzero : (0 : Point) ∉ (univ : Finset (Fin 4 × {v : Five // v ≠ 0})).image
      (fun p ↦ spike p.1 p.2.val) := by
    intro h
    obtain ⟨⟨i,u⟩,_,e⟩ := mem_image.mp h
    exact u.property (by simpa [spike] using congrFun e i)
  rw [axes,card_insert_of_notMem hzero,card_image_of_injective _ hinj,card_univ,
    Fintype.card_prod,Fintype.card_fin]
  have v : Fintype.card {v : Five // v ≠ 0} = 4 := by
    simp [Five,ZMod.card]
  rw [v]

theorem switchedAxes : certified form (word ∘ exchange) permInj 3 = axes := by
  have price (z : Five) : 1 ≤ cost (word ∘ exchange) permInj z ∧
      (cost (word ∘ exchange) permInj z = 1 ↔ z = 0) := by
    rw [relabel wordInj exchange,profile]
    have r : exchange z = 4 ↔ z = 0 := by
      rw [← exchange.injective.eq_iff (a:=z) (b:=0)]
      simp [exchange]
    split_ifs <;> simp_all
  ext x
  simp only [certified,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨i,same⟩ := (onlyLine permInj price h).2
    by_cases g : x i = 0
    · exact mem_insert.mpr (Or.inl (funext fun j ↦ by
        by_cases b : j = i
        · simpa [b] using g
        · exact same j b))
    · refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨(i,⟨x i,g⟩),mem_univ _,?_⟩))
      funext j
      by_cases b : j = i
      · simp [b,spike]
      · simp [b,spike,same j b]
  · have live (i : Fin 4) (v : Five) : Eligible form (word ∘ exchange) permInj 3 (spike i v) := by
      have z (t : Five) : quad form (spike i t) = 0 := by
        unfold quad bil
        apply sum_eq_zero
        intro j _
        by_cases g : j = i
        · subst j
          apply sum_eq_zero
          intro k _
          by_cases eq : k = i
          · simp [eq,form,sylvester]
          · simp [spike,eq]
        · simp [spike,g]
      have e : spike i v + spike i (1:Five) = spike i (v+1) := by
        funext j; by_cases b : j = i <;> simp [spike,b]
      refine ⟨z _,Or.inr ⟨i,by rw [e,z],?_⟩⟩
      have c : ∑ j ∈ univ.erase i, cost (word ∘ exchange) permInj (spike i v j) =
          ∑ _j ∈ univ.erase i, (1:ℕ) := sum_congr rfl fun j hj ↦
        (price _).2.mpr (by simp [spike,(mem_erase.mp hj).1])
      rw [c,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      decide
    intro h
    rcases mem_insert.mp h with rfl | h
    · simpa [show spike (0:Fin 4) (0:Five) = 0 by ext; simp [spike]] using live 0 0
    · obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact live _ _

theorem switchedCount : (certified form (word ∘ exchange) permInj 3).card = 17 :=
  by rw [switchedAxes,axisCard]

def ExactCount (enc : Five → Fin 3 → Bool) (k : ℕ) : Prop :=
  (∃ (V : Type) (G : Graph (Fin 4 × Fin 3) V), Finite V ∧ DAG G ∧
    (errors form Prod.fst (coded enc) G 3).card = 0 ∧
    (correct form Prod.fst (coded enc) G 3).card = k) ∧
  (∀ (V : Type) (G : Graph (Fin 4 × Fin 3) V),
    (errors form Prod.fst (coded enc) G 3).card = 0 →
    (correct form Prod.fst (coded enc) G 3).card ≤ k)

theorem graphCount {enc : Five → Fin 3 → Bool} (inj : Function.Injective enc)
    {k : ℕ} (size : (certified form enc inj 3).card = k) : ExactCount enc k := by
  obtain ⟨_,_,⟨V,G,fin,dag,sound,win⟩,upper,_⟩ :=
    codebook (by decide : 2 ≤ 4) (by decide : 4 < 5) enc inj 3
  exact ⟨⟨V,G,fin,dag,sound,(congrArg Finset.card win).trans size⟩,
    fun W F h ↦ (card_le_card (upper W F h)).trans size.le⟩

theorem labelDependence :
    (∀ x, cost (word ∘ exchange) permInj x = cost word wordInj (exchange x)) ∧
    ExactCount word 0 ∧ ExactCount (word ∘ exchange) 17 :=
  ⟨relabel wordInj exchange,graphCount wordInj ordinaryEmpty,graphCount permInj switchedCount⟩

end Optimum
end Branching.Program.Encoded
end

noncomputable section
namespace Branching.Program.Encoded
open Finset Witness TraceBias Real Filter Coding
open HarmonicBound HarmonicBound.Separation
open scoped Classical Topology

/-- Fractions attainable on the legal field domain. -/
def coverages (n q w : ℕ) [Fact q.Prime] (δ η : ℝ) : Set ℝ :=
  {z | ∃ (V : Type) (G : Graph (Fin n × Fin w) V) (T : ℕ), (T:ℝ) ≤ δ*(n*w:ℕ) ∧
      ((errors (sylvester q n) Prod.fst binary G T).card:ℝ) ≤ (2:ℝ)^((1-η)*(n*w:ℕ)) ∧
      z = ((correct (sylvester q n) Prod.fst binary G T).card:ℝ) / (pos (sylvester q n)).card}

/-- The finite set of possible numerators has a maximum when nonempty. -/
theorem maximumCoverage {n q w : ℕ} [Fact q.Prime] {δ η : ℝ}
    (ne : (coverages n q w δ η).Nonempty) :
    IsGreatest (coverages n q w δ η) (sSup (coverages n q w δ η)) := by
  have fin : (coverages n q w δ η).Finite := by
    apply ((Set.finite_Iic (Fintype.card (Fin n → ZMod q))).image
      (fun k : ℕ ↦ (k:ℝ) / (pos (sylvester q n)).card)).subset
    rintro z ⟨V,G,T,_,_,rfl⟩
    exact ⟨_,Finset.card_le_univ _,rfl⟩
  obtain ⟨a,ha⟩ := ne
  have hf : fin.toFinset.Nonempty := ⟨a,fin.mem_toFinset.mpr ha⟩
  have hg : IsGreatest (coverages n q w δ η) (fin.toFinset.max' hf) :=
    ⟨fin.mem_toFinset.mp (Finset.max'_mem _ hf),
     fun _ hx ↦ Finset.le_max' _ _ (fin.mem_toFinset.mpr hx)⟩
  rw [hg.csSup_eq]
  exact hg

def greatestExponent (δ η : ℝ) (d : ℕ) :=
  let n : ℕ := 2^d
  let q := lastPrime n
  if h : q.Prime then
    letI : Fact q.Prime := ⟨h⟩
    (-logb 2 (sSup (coverages n q (d+1) δ η))) / (n*(d+1):ℕ)
  else 0

theorem greatestPrimeLimit {θ δ η : ℝ} (half : 1/2 ≤ θ) (lt : θ < 1)
    (interval : Transfer.LeftInterval θ) (low : 0 < η) (small : δ < 1)
    (fit : η ≤ δ) (edge : η ≤ (1-δ)/θ) :
    Tendsto (greatestExponent δ η) atTop (𝓝 η) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε ep
  filter_upwards [greatestPrimeRate half lt interval low small fit edge (half_pos ep)] with d hd
  let n : ℕ := 2^d
  let q := lastPrime n
  let M : ℝ := (n*(d+1):ℕ)
  obtain ⟨pr,_,_,_,width,attain,upper⟩ := hd
  let _ : Fact q.Prime := pr
  change Nat.clog 2 q = d+1 at width
  change BinaryAchieved q n δ η (η+ε/2) False at attain
  unfold BinaryAchieved at attain
  dsimp only at attain
  rw [width] at attain
  obtain ⟨V,G,T,_,_,time,_,err,_,win⟩ := attain
  let Z := coverages n q (d+1) δ η
  let z : ℝ := ((correct (sylvester q n) Prod.fst binary G T).card:ℝ) / (pos (sylvester q n)).card
  have hz : z ∈ Z := ⟨V,G,T,time,err,rfl⟩
  have best : IsGreatest Z (sSup Z) := maximumCoverage ⟨z,hz⟩
  have lo : (2:ℝ)^(-(η+ε/2)*M) ≤ sSup Z := win.trans (best.2 hz)
  have hi : sSup Z ≤ (2:ℝ)^(-η*M+ε/2*M) := by
    obtain ⟨W,F,k,t,e,h⟩ := best.1
    exact h.le.trans (upper W F k t e).2
  have b : (1:ℝ) < 2 := by norm_num
  have l := logb_le_logb_of_le b (by positivity) lo
  have u := logb_le_logb_of_le b (lt_of_lt_of_le (by positivity) lo) hi
  rw [logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] at l u
  have m : 0 < M := by unfold M n; positivity
  rw [greatestExponent,dite_eq_left pr.out]
  change dist (-logb 2 (sSup Z) / M) η < ε
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ m]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ m]
    nlinarith

end Branching.Program.Encoded
end
