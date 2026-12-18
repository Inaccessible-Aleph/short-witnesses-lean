import LabelCosts

/-!
# Remaining log cardinality after disclosing selected labels

If F is the set of coordinates still free, the cell of x consists of inputs
agreeing on the complement of F and on the labels already public. We sum
rounded log cardinalities over the original list, without normalizing.
-/
namespace Branching.Program.Information

open TraceBias Certificate Logarithm Sample Color Branching.Program.Dyadic
open scoped Classical

variable {K I X Y : Type} {n k : Nat} {r : Rat}

theorem image_list (ls : List X) (f : X → I) :
    ∃ keys : List I, keys.Nodup ∧ ∀ x ∈ ls, f x ∈ keys := by
  induction ls with
  | nil => exact ⟨[],by simp⟩
  | cons x ls ih =>
    obtain ⟨keys,h,g⟩ := ih
    by_cases a : f x ∈ keys
    · exact ⟨keys,h,by simpa using And.intro a g⟩
    refine ⟨f x::keys,List.nodup_cons.mpr ⟨a,h⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with e|e
    · simp [e]
    exact List.mem_cons_of_mem _ (g y e)

theorem by_cells (ls : List X) (f : X → I) (a b : X → Rat)
    (h : ∀ i, Mass.count (fiber ls f i) a ≤ Mass.count (fiber ls f i) b) :
    Mass.count ls a ≤ Mass.count ls b := by
  obtain ⟨ks,u,c⟩ := image_list ls f
  exact group_le ls f ks u c a b (fun i _ ↦ h i)

theorem filter_eq {f g : X → Bool} {ls : List X} (h : ∀ x ∈ ls, f x = g x) :
    ls.filter f = ls.filter g := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    rw [List.filter_cons,List.filter_cons,h x List.mem_cons_self,
      ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))]

theorem composed {ls : List X} {a : X → I} {b : X → Y} {c : X → K} {x : X} {i : I}
    (hi : a x = i) (h : ∀ y, c y = c x ↔ a y = a x ∧ b y = b x) :
    fiber (fiber ls a i) b (b x) = fiber ls c (c x) := by
  subst i
  unfold fiber
  rw [List.filter_filter]
  apply filter_eq
  intro y _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, h y]
  grind

variable (T : I → Test K) (rs : List I) (xs : List K)

noncomputable def hide (xs : List K) (x : Bits K) : Bits K :=
  fun i ↦ if i ∈ xs then false else x i

noncomputable def record (x : Bits K) : Bits K × List Nat :=
  (hide xs x, rs.map (fun j ↦ (T j).pick x))

def Agree (x y : Bits K) : Prop :=
  ∀ j ∈ rs, (T j).pick x = (T j).pick y

theorem hide_eq (x y : Bits K) :
    hide xs x = hide xs y ↔ Outside xs x y := by
  constructor
  · intro e i hi
    simpa [hide,hi] using congrFun e i
  intro h
  funext i
  unfold hide
  split
  · rfl
  · exact h _ (by assumption)

theorem record_eq (x y : Bits K) :
    record T rs xs x = record T rs xs y ↔ Outside xs x y ∧ Agree T rs x y := by
  simp only [record,Prod.mk.injEq,hide_eq,List.map_inj_left,Agree]

theorem next_iff (j : I) (x y : Bits K) :
    record T (j::rs) xs y = record T (j::rs) xs x ↔
    record T rs xs y = record T rs xs x ∧ (T j).pick y = (T j).pick x := by
  simp only [record, List.map_cons,Prod.mk.injEq,List.cons.injEq]
  grind

theorem drop_iff {i : K} (_hi : i ∈ xs) (nd : xs.Nodup) (x y : Bits K) :
    record T rs (xs.erase i) y = record T rs (xs.erase i) x ↔
    record T rs xs y = record T rs xs x ∧ query i y = query i x := by
  rw [record_eq,record_eq]
  unfold Outside query
  have h (a : K) : a ∈ xs.erase i ↔ a ≠ i ∧ a ∈ xs := nd.mem_erase_iff
  simp only [h]
  grind

noncomputable def cell (ls : List (Bits K)) (x : Bits K) :=
  fiber ls (record T rs xs) (record T rs xs x)

noncomputable def value (k : Nat) (ls : List (Bits K)) (x : Bits K) :=
  lg k (card (cell T rs xs ls x))

noncomputable def volume (k : Nat) (ls : List (Bits K)) :=
  Mass.count ls (value T rs xs k ls)

noncomputable def gains (k : Nat) (ls : List (Bits K)) :=
  Mass.count xs (fun i ↦ volume T rs xs k ls - volume T rs (xs.erase i) k ls)

variable {ls : List (Bits K)} {x : Bits K} {i : Bits K × List Nat}

theorem next_cell (h : x ∈ fiber ls (record T rs xs) i) (j : I) :
    fiber (fiber ls (record T rs xs) i) (T j).pick ((T j).pick x) =
      cell T (j::rs) xs ls x :=
  composed (mem_fiber.mp h).2 (next_iff T rs xs j x)

theorem smaller_cell (h : x ∈ fiber ls (record T rs xs) i)
    {a : K} (ha : a ∈ xs) (nd : xs.Nodup) :
    fiber (fiber ls (record T rs xs) i) (query a) (query a x) =
      cell T rs (xs.erase a) ls x :=
  composed (mem_fiber.mp h).2 (drop_iff T rs xs ha nd x)

noncomputable def gain (k : Nat) (ls : List (Bits K)) (x : Bits K) :=
  Mass.count xs (fun a ↦ value T rs xs k ls x - value T rs (xs.erase a) k ls x)

noncomputable def drops (k : Nat) (ls : List (Bits K)) (ps : List I) (x : Bits K) :=
  Mass.count ps (fun j ↦ value T rs xs k ls x - value T (j::rs) xs k ls x)

theorem gains_sum (k : Nat) (ls : List (Bits K)) :
    Mass.count ls (gain T rs xs k ls) = gains T rs xs k ls := by
  unfold gain gains volume
  rw [Mass.commute_count]
  simp only [Mass.sub]

theorem drops_sum (k : Nat) (ls : List (Bits K)) (ps : List I) :
    Mass.count ls (drops T rs xs k ls ps) =
      Mass.count ps (fun j ↦ volume T rs xs k ls - volume T (j::rs) xs k ls) := by
  unfold drops volume
  rw [Mass.commute_count]
  simp only [Mass.sub]

theorem on_record (k : Nat) (ls : List (Bits K)) (i : Bits K × List Nat) :
    Mass.count (fiber ls (record T rs xs) i) (value T rs xs k ls) =
      bulk k (fiber ls (record T rs xs) i) := by
  unfold bulk
  rw [←constant]
  apply count_agree
  intro x hx
  unfold value cell
  rw [(mem_fiber.mp hx).2]

theorem gain_record (k : Nat) (ls : List (Bits K)) (i : Bits K × List Nat)
    (nd : xs.Nodup) :
    Mass.count (fiber ls (record T rs xs) i) (gain T rs xs k ls) =
      marginals k (fiber ls (record T rs xs) i) xs := by
  unfold gain marginals entropy
  rw [Mass.commute_count]
  apply count_agree
  intro a ha
  apply count_agree
  intro x hx
  unfold bits value
  rw [smaller_cell T rs xs hx ha nd]
  unfold cell
  rw [(mem_fiber.mp hx).2]

theorem drop_record (k : Nat) (ls : List (Bits K)) (ps : List I)
    (i : Bits K × List Nat) :
    Mass.count (fiber ls (record T rs xs) i) (drops T rs xs k ls ps) =
      Mass.count ps (fun j ↦ entropy k (fiber ls (record T rs xs) i) (T j).pick) := by
  unfold drops entropy
  rw [Mass.commute_count]
  apply count_agree
  intro j _
  apply count_agree
  intro x hx
  unfold bits value
  rw [next_cell T rs xs hx j]
  unfold cell
  rw [(mem_fiber.mp hx).2]

/-- The disclosure step simultaneously accounts for every exterior assignment
and every possible previously public list of labels. -/
theorem disclosure (ps : List I) (D : Resolution n k r)
    (nd : ls.Nodup) (ds : xs.Nodup)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (R : Reads T ps ls)
    (hq : 66 ≤ card ps) (hj : 1 ≤ card xs) :
    Mass.count ps (fun j ↦ volume T rs xs k ls - volume T (j::rs) xs k ls) ≤
      card ps*(n:Rat)*(gains T rs xs k ls-volume T rs xs k ls) +
        66*gains T rs xs k ls + card ps*card xs*card ls*slack n k r := by
  let f := gain T rs xs k ls
  let v := value T rs xs k ls
  let g := fun x ↦ card ps*(n:Rat)*(f x-v x) + 66*f x + card ps*card xs*slack n k r
  have e : Mass.count ls (drops T rs xs k ls ps) ≤ Mass.count ls g := by
    apply by_cells ls (record T rs xs)
    intro i
    let ys := fiber ls (record T rs xs) i
    have s : ys ⊆ ls := fun _ hx ↦ (mem_fiber.mp hx).1
    have fixed (x : Bits K) (hx : x ∈ ys) : Outside xs x i.1 := by
      have a := congrArg Prod.fst (mem_fiber.mp hx).2
      change hide xs x = i.1 at a
      intro l hl
      simpa [hide,hl] using congrFun a l
    have h := sum_next T ps D (ls:=ys) (nd.filter _) ds i.1 fixed
      (fun j hj ↦ Test.Valid.restrict _ (valid j hj) s)
      (fun y hy ↦ R y (s hy)) hq hj
    unfold g f v
    rw [drop_record,Mass.add,Mass.add,Mass.scale,Mass.sub,Mass.scale,constant,
      gain_record T rs xs k ls i ds,on_record]
    unfold ys at h
    grind
  unfold g f v at e
  rw [Mass.add,Mass.add,Mass.scale,Mass.sub,Mass.scale,constant,gains_sum,drops_sum] at e
  unfold volume at e ⊢
  grind

/-- Split on the listed coordinates. A unit bound on every monochromatic
sublist yields the obvious power of two bound on the entire list. -/
theorem pack_cells (w : Bits K → Rat) (nd : ls.Nodup)
    (bound : ∀ ys : List (Bits K), ys ⊆ ls → ys.Nodup →
      (∀ x ∈ ys, ∀ y ∈ ys, ∀ i ∈ xs, x i = y i) → Mass.count ys w ≤ 1) :
    Mass.count ls w ≤ big xs.length := by
  induction xs generalizing ls with
  | nil =>
    exact bound ls (fun _ h ↦ h) nd (by simp)
  | cons i xs ih =>
    have a (b : Bool) : Mass.count (fiber ls (query i) b) w ≤ big xs.length := by
      apply ih (nd.filter _)
      intro ys s n h
      apply bound ys (fun _ hy ↦ (mem_fiber.mp (s hy)).1) n
      intro x hx y hy j hj
      rcases List.mem_cons.mp hj with e|e
      · subst j
        exact (mem_fiber.mp (s hx)).2.trans (mem_fiber.mp (s hy)).2.symm
      exact h x hx y hy j e
    rw [split_count ls (query i),List.length_cons,eq_exp,Rat.pow_succ,←eq_exp]
    have := a false
    have := a true
    grind

theorem cell_mem (y : Bits K) :
    y ∈ cell T rs xs ls x ↔ y ∈ ls ∧ Outside xs y x ∧ Agree T rs y x := by
  rw [cell,mem_fiber,record_eq]

theorem cell_self (hx : x ∈ ls) : x ∈ cell T rs xs ls x :=
  mem_fiber.mpr ⟨hx,rfl⟩

theorem size_ge_one (hx : x ∈ ls) : 1 ≤ card (cell T rs xs ls x) :=
  Rat.natCast_le_natCast.mpr (List.length_pos_iff.mpr
    (List.ne_nil_of_mem (cell_self T rs xs hx)))

theorem size_le (nd : ls.Nodup) (x : Bits K) :
    card (cell T rs xs ls x) ≤ big xs.length := by
  rw [← Rat.mul_one (card _),←constant]
  apply pack_cells xs _ (nd.filter _)
  intro ys s u b
  rw [constant,Rat.mul_one]
  have a (y : Bits K) (hy : y ∈ ys) (z : Bits K) (hz : z ∈ ys) : y = z := by
    funext i
    by_cases h : i ∈ xs
    · exact b y hy z hz i h
    exact (((cell_mem T rs xs y).mp (s hy)).2.1 i h).trans
      (((cell_mem T rs xs z).mp (s hz)).2.1 i h).symm
  by_cases g : ys = []
  · subst ys; unfold card; simp; decide
  obtain ⟨y,h⟩ := List.exists_mem_of_ne_nil ys g
  have v := u.length_le_of_subset (l₂:=[y]) (fun z hz ↦ List.mem_singleton.mpr (a z hz y h))
  exact Rat.natCast_le_natCast.mpr v

theorem volume_nn (hk : 0 < k) (ls : List (Bits K)) : 0 ≤ volume T rs xs k ls := by
  unfold volume
  rw [←(Mass.count ls).zero]
  apply count_le
  intro y hy
  have h := lg_mono hk (show (0:Rat)<1 by decide) (size_ge_one T rs xs hy)
  rw [lg_one hk] at h
  exact h

theorem volume_le (hk : 0 < k) (nd : ls.Nodup) :
    volume T rs xs k ls ≤ card ls * card xs := by
  unfold volume
  rw [←constant]
  apply count_le
  intro y hy
  have p := card_pos (List.ne_nil_of_mem (cell_self T rs xs hy))
  have h := lg_mono hk p (size_le T rs xs nd y)
  rw [lg_big hk] at h
  exact h

theorem partition_size (all : List K) :
    (all.filter (fun a ↦ decide (a ∈ xs))).length + (Parts.free all xs).length =
      all.length := by
  unfold Parts.free
  induction all with
  | nil => rfl
  | cons a all ih =>
    by_cases h : a ∈ xs <;> simp [h] at ih ⊢ <;> omega

theorem inv_cells {all : List K} (nd : ls.Nodup)
    (fix : ∀ x ∈ ls, ∀ y ∈ ls, Outside all x y) :
    Mass.count ls (fun x ↦ (card (cell T [] xs ls x))⁻¹) ≤ big (Parts.free all xs).length := by
  apply pack_cells _ _ nd
  intro ys s u b
  by_cases e : ys = []
  · subst ys; rw [Mass.count_nil]; decide
  have p := card_pos e
  have a (x : Bits K) (hx : x ∈ ys) : ys ⊆ cell T [] xs ls x := by
    intro y hy
    apply (cell_mem T [] xs y).mpr
    refine ⟨s hy,?_,by simp [Agree]⟩
    intro i hi
    by_cases h : i ∈ all
    · exact b y hy x hx i (by simp [Parts.free,h,hi])
    exact fix y (s hy) x (s hx) i h
  have h := count_le ys _ (fun _ ↦ (card ys)⁻¹) (fun x hx ↦
    reciprocal p (Rat.natCast_le_natCast.mpr (u.length_le_of_subset (a x hx))))
  rw [constant,Rat.mul_inv_cancel _ (Rat.ne_of_gt p)] at h
  exact h

/-- Starting the process costs the global deficit d, independently of the
number of free coordinates. -/
theorem initial_volume (hk : 0 < k) {d : Nat} {all : List K}
    (nd : ls.Nodup) (na : all.Nodup) (sub : xs.Sublist all)
    (fix : ∀ x ∈ ls, ∀ y ∈ ls, Outside all x y)
    (dense : big all.length ≤ big d * card ls) :
    card ls*(card xs-(d:Rat)-prec k) ≤ volume T [] xs k ls := by
  let a := big xs.length*tiny d
  let f := fun x ↦ a*(card (cell T [] xs ls x))⁻¹
  have pa : 0 < a := Rat.mul_pos (big_pos _) (tiny_pos _)
  have p (x : Bits K) (h : x ∈ ls) : 0 < card (cell T [] xs ls x) :=
    card_pos (List.ne_nil_of_mem (cell_self T [] xs h))
  have u (x : Bits K) (h : x ∈ ls) : 0 < f x :=
    Rat.mul_pos pa (Rat.inv_pos.mpr (p x h))
  have eq := partition_size xs all
  rw [recover _ _ sub na] at eq
  have sp : Mass.count ls f ≤ card ls := by
    unfold f
    rw [Mass.scale]
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (inv_cells T xs nd fix) (Rat.le_of_lt pa))
    have z := Rat.mul_le_mul_of_nonneg_left dense (tiny_nn d)
    rw [←Rat.mul_assoc,Rat.mul_comm (tiny d) (big d),two_one,Rat.one_mul] at z
    unfold a
    rw [Rat.mul_comm _ (tiny d), Rat.mul_assoc, big_prod,eq]
    exact z
  have g := log_sum hk u sp
  have t (x : Bits K) (h : x ∈ ls) :
      card xs-(d:Rat)-prec k - value T [] xs k ls x ≤ lg k (f x) := by
    have l := (lg_mul hk (big_pos xs.length) (tiny_pos d)).1
    rw [lg_big hk,lg_tiny hk] at l
    have e := (lg_mul hk pa (Rat.inv_pos.mpr (p x h))).1
    have w := (lg_inv hk (p x h)).2
    simp only [f,value,card,a] at *
    grind
  have h := Rat.le_trans (count_le ls _ _ t) g
  rw [Mass.sub,constant] at h
  unfold volume
  grind

end Branching.Program.Information
