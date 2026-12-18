import CertificateCube
import RationalLog

/-!
# Logarithmic cost of ordered labels, with explicit rounding error

The source is uniform on a list of distinct inputs. Its class partition
and the conditional reference masses are constructed from the definitions.
-/
namespace Branching.Program.Information

open TraceBias Certificate Logarithm Sample Color
open scoped Classical

variable {K I X : Type} {n k : Nat}

noncomputable def fiber (ls : List X) (T : X → I) (i : I) : List X :=
  ls.filter (fun x ↦ decide (T x = i))

theorem mem_fiber {ls : List X} {T : X → I} {i : I} {x : X} :
    x ∈ fiber ls T i ↔ x ∈ ls ∧ T x = i := by
  simp only [fiber,List.mem_filter,decide_eq_true_eq]

theorem count_fiber (ls : List X) (T : X → I) (i : I) (f : X → Rat) :
    Mass.count (fiber ls T i) f = Mass.count ls (fun x ↦ if i = T x then f x else 0) := by
  induction ls with
  | nil => simp only [fiber,List.filter_nil,Mass.count_nil]
  | cons a ls ih =>
    by_cases h : T a = i
    · have e : fiber (a::ls) T i = a::fiber ls T i := by simp [fiber,h]
      rw [e,Mass.count_cons,Mass.count_cons,ih,ite_eq_left h.symm]
    · have e : fiber (a::ls) T i = fiber ls T i := by simp [fiber,h]
      rw [e,Mass.count_cons,ih,ite_eq_right (Ne.symm h),Rat.zero_add]

theorem regroup (ls : List X) (T : X → I) (labels : List I)
    (nd : labels.Nodup) (covers : ∀ x ∈ ls, T x ∈ labels) (f : X → Rat) :
    (Mass.count labels fun i ↦ Mass.count (fiber ls T i) f) = Mass.count ls f := by
  simp only [count_fiber]
  rw [Mass.commute_count]
  exact count_agree _ _ _ (fun x h ↦ Control.count_one labels (T x) (f x) (covers x h) nd)

theorem group_le (ls : List X) (T : X → I) (labels : List I)
    (nd : labels.Nodup) (covers : ∀ x ∈ ls, T x ∈ labels) (f g : X → Rat)
    (h : ∀ i ∈ labels, Mass.count (fiber ls T i) f ≤ Mass.count (fiber ls T i) g) :
    Mass.count ls f ≤ Mass.count ls g := by
  rw [← regroup ls T labels nd covers f,← regroup ls T labels nd covers g]
  exact count_le _ _ _ h

theorem split_count (ls : List X) (T : X → Bool) (f : X → Rat) :
    Mass.count ls f = Mass.count (fiber ls T false) f + Mass.count (fiber ls T true) f := by
  have a := regroup ls T [false,true] (by decide) (by intro x _; cases T x <;> simp) f
  rwa [Mass.count_cons,Mass.count_cons,Mass.count_nil,Rat.add_zero,eq_comm] at a

noncomputable def val (A : Profile K n) (c : Mask K) (x : Bits K) (i : K) : Rat :=
  match c i with
  | none => A.p i (x i)
  | some _ => 1

def Strong (A : Profile K n) : Prop :=
  ∀ i e, 0 < A.p i e ∧ 0 < A.pin i e

noncomputable def atom (A : Profile K n) (c : Mask K) (xs : List K) (x : Bits K) :=
  prod xs (val A c x)

variable {ls : List (Bits K)} {c : Mask K} {Y : Bits K → Prop}
  {xs : List K} {x : Bits K} {A : Profile K n}

theorem val_pos (p : Strong A) (c : Mask K) (x : Bits K) (i : K) :
    0 < val A c x i := by
  unfold val
  split
  · exact (p _ _).1
  · decide

theorem atom_pos (p : Strong A) (c : Mask K) (x : Bits K) (xs : List K) :
    0 < atom A c xs x := prod_pos (fun i _ ↦ val_pos p c x i)

theorem one_point (nd : ls.Nodup)
    (h : ∀ y ∈ ls, Y y ∧ Outside [] y x) :
    (Mass.count ls fun _ ↦ (1:Rat)) ≤ Witness.Graph.ind (Y x) := by
  cases ls with
  | nil => rw [Mass.count_nil]; exact Witness.Graph.ind_pos _
  | cons a l =>
    have e (z) (k : z ∈ a::l) : z = x := funext fun i ↦ (h _ k).2 i (by simp)
    have z := e a (by simp)
    have t : l = [] := by
      cases l with
      | nil => rfl
      | cons b m =>
        have r := e b (by simp)
        have u := (List.nodup_cons.mp nd).1
        exact False.elim (u (by simp [z,r]))
    have g : Y x := z ▸ (h a (by simp)).1
    rw [t,Mass.count_cons,Mass.count_nil,Rat.add_zero,Witness.Graph.ind_on g]
    exact Rat.le_refl

theorem reduce_out {i : K} {b : Bool} {y : Bits K}
    (o : Outside (i::xs) y x) (e : y i = b) : Outside xs y (put i b x) := by
  intro j hj
  by_cases k : j = i
  · subst j
    simpa [put] using e
  · simpa [put,k] using o j (by simp [k,hj])

theorem volume_dominates (A : Profile K n) (nd : ls.Nodup)
    (good : ∀ y ∈ ls, Y y ∧ Outside xs y x ∧ Satisfies c y) :
    Mass.count ls (atom A c xs) ≤ A.volume c Y xs x := by
  induction xs generalizing ls x with
  | nil =>
    exact one_point nd (fun y hy ↦ ⟨(good y hy).1,(good y hy).2.1⟩)
  | cons i xs ih =>
    rw [Profile.volume]
    cases ci : c i with
    | some e =>
      have b (y) (hy : y ∈ ls) : Y y ∧ Outside xs y (put i e x) ∧ Satisfies c y := by
        obtain ⟨m,o,s⟩ := good y hy
        exact ⟨m,reduce_out o (s i e ci),s⟩
      have z : atom A c (i::xs) = atom A c xs := by
        funext y
        simp [atom,prod,val,ci]
      rw [z]
      exact ih nd b
    | none =>
      let T (y : Bits K) := y i
      have bound (b : Bool) : Mass.count (fiber ls T b) (atom A c (i::xs)) ≤
          A.p i b * A.volume c Y xs (put i b x) := by
        have q (y) (hy : y ∈ fiber ls T b) :
            Y y ∧ Outside xs y (put i b x) ∧ Satisfies c y := by
          obtain ⟨h,e⟩ := mem_fiber.mp hy
          obtain ⟨m,o,s⟩ := good y h
          exact ⟨m,reduce_out o e,s⟩
        have v := ih (nd.filter _) q
        have g := Rat.mul_le_mul_of_nonneg_left v (A.probability i b)
        rw [← Mass.scale] at g
        apply Rat.le_trans _ g
        apply count_le
        intro y hy
        have eq : y i = b := (mem_fiber.mp hy).2
        simp [atom,prod,val,ci,eq]
      rw [split_count ls T]
      exact sum_mono (bound false) (bound true)

theorem force_pos (p : Strong A) (c : Mask K) (xs : List K) :
    0 < A.force c xs := by
  induction xs with
  | nil => rw [Profile.force]; decide
  | cons i xs ih =>
    rw [Profile.force]
    apply Rat.mul_pos _ ih
    split
    · decide
    · exact (p _ _).2

theorem list_pos {U : Type} {l : List U} {f : U → Rat} (ne : l ≠ [])
    (p : ∀ i ∈ l, 0 < f i) : 0 < Mass.count l f := by
  cases l with
  | nil => contradiction
  | cons i l =>
    have h := p i (by simp)
    have nn : 0 ≤ Mass.count l f := by
      rw [← (Mass.count l).zero]
      exact count_le _ _ _ (fun j hj ↦ Rat.le_of_lt (p j (List.mem_cons_of_mem i hj)))
    rw [Mass.count_cons]
    grind

theorem volume_pos (p : Strong A) (nd : ls.Nodup) (ne : ls ≠ [])
    (g : ∀ y ∈ ls, Y y ∧ Outside xs y x ∧ Satisfies c y) :
    0 < A.volume c Y xs x := by
  have d := volume_dominates A nd g
  have b := list_pos ne (fun y _ ↦ atom_pos p c y xs)
  grind

theorem weight_pos (p : Strong A) (nd : xs.Nodup) (c : Mask K)
    (h : 0 < A.volume c Y xs x) (hn : 0 < n) :
    0 < A.weight xs x c Y := by
  have k := A.weight_power hn nd x c Y
  have a := A.weight_nn xs x c Y
  have b := Rat.mul_pos (Rat.pow_pos (n:=n+1) (force_pos p c xs)) (Rat.pow_pos (n:=n) h)
  by_cases e : A.weight xs x c Y = 0
  · rw [e,zpower (Nat.succ_pos _)] at k
    grind
  grind

/-- Information about a list of allowed inputs and an ordered decision
list, after fixing the coordinates outside xs. -/
structure Table (K I : Type) where
  inputs : List (Bits K)
  unique : inputs.Nodup
  xs : List K
  distinct : xs.Nodup
  exterior : Bits K
  fixed : ∀ y ∈ inputs, Outside xs y exterior
  pick : Bits K → I
  cert : I → Mask K
  labels : List I
  keys : labels.Nodup
  covers : ∀ y ∈ inputs, pick y ∈ labels
  correct : ∀ y ∈ inputs, Satisfies (cert (pick y)) y
  later : labels.Pairwise (fun i j ↦ ∀ y, y ∈ inputs ∧ pick y = j → ¬ Satisfies (cert i) y)

namespace Table

variable (T : Table K I) (A : Profile K n)

noncomputable def part (i : I) := fiber T.inputs T.pick i
def event (i : I) (y : Bits K) := y ∈ T.inputs ∧ T.pick y = i
def total := (T.inputs.length:Rat)
noncomputable def size (i : I) := ((T.part i).length:Rat)

noncomputable def W (i : I) := A.weight T.xs T.exterior (T.cert i) (T.event i)
noncomputable def V (i : I) := A.volume (T.cert i) (T.event i) T.xs T.exterior
noncomputable def F (i : I) := A.force (T.cert i) T.xs

theorem inside (i : I) (y : Bits K) (h : y ∈ T.part i) :
    T.event i y ∧ Outside T.xs y T.exterior ∧ Satisfies (T.cert i) y := by
  have z := mem_fiber.mp h
  exact ⟨z,T.fixed _ z.1,z.2 ▸ T.correct _ z.1⟩

theorem part_nd (i : I) : (T.part i).Nodup := T.unique.filter _

theorem part_agree {U : Type} (i : I) (g : I → U) (y : Bits K) (h : y ∈ T.part i) :
    g (T.pick y) = g i := congrArg g (mem_fiber.mp h).2

theorem total_pos {y : Bits K} (h : y ∈ T.inputs) : 0 < T.total :=
  by
    rw [total]
    have b := Mass.size_pos (List.ne_nil_of_mem h)
    rwa [Color.size_cast] at b

theorem size_pos (i : I) (h : T.part i ≠ []) : 0 < T.size i := by
  rw [size,← Color.size_cast]
  exact Mass.size_pos h

theorem sum_W : Mass.count T.labels (T.W A) ≤ 1 := by
  apply A.kraft T.distinct _ _ _ _ _ T.later
  intro i y h
  exact h.2 ▸ T.correct y h.1

theorem sum_atoms (i : I) : Mass.count (T.part i) (atom A (T.cert i) T.xs) ≤ T.V A i :=
  volume_dominates A (T.part_nd i) (T.inside i)

theorem nonempty (y : Bits K) (h : y ∈ T.inputs) : T.part (T.pick y) ≠ [] :=
  List.ne_nil_of_mem (a:=y) (mem_fiber.mpr ⟨h,rfl⟩)

theorem positive (p : Strong A) (hn : 0 < n) (y : Bits K) (h : y ∈ T.inputs) :
    0 < T.size (T.pick y) ∧ 0 < T.W A (T.pick y) ∧ 0 < T.V A (T.pick y) := by
  have e := T.nonempty y h
  have k := volume_pos p (T.part_nd _) e (T.inside _)
  exact ⟨T.size_pos _ e,weight_pos p T.distinct _ k hn,k⟩

/-- Both of these functions have mean at most one. The first pays for
the class index, the second for the reference mass within this class. -/
noncomputable def outer (y : Bits K) :=
  T.total * T.W A (T.pick y) * (T.size (T.pick y))⁻¹

noncomputable def inner (y : Bits K) :=
  T.size (T.pick y) * atom A (T.cert (T.pick y)) T.xs y * (T.V A (T.pick y))⁻¹

theorem outer_sum : Mass.count T.inputs (T.outer A) ≤ T.total := by
  have p : 0 ≤ T.total := Rat.natCast_nonneg
  rw [← regroup T.inputs T.pick T.labels T.keys T.covers]
  have g : (Mass.count T.labels fun i ↦ Mass.count (T.part i) (T.outer A)) ≤
      Mass.count T.labels (fun i ↦ T.total * T.W A i) := by
    apply count_le
    intro i _
    by_cases e : T.part i = []
    · rw [e, Mass.count_nil]
      exact Rat.mul_nonneg p (A.weight_nn _ _ _ _)
    have h : Mass.count (T.part i) (T.outer A) =
        Mass.count (T.part i) (fun _ ↦ T.total * T.W A i * (T.size i)⁻¹) := by
      apply count_agree
      intro y hy
      unfold outer
      rw [(mem_fiber.mp hy).2]
    rw [h,Color.size_const]
    have a := Rat.mul_inv_cancel _ (Rat.ne_of_gt (T.size_pos i e))
    change T.size i * _ ≤ _
    rw [Rat.mul_comm (T.total * _),← Rat.mul_assoc,a,Rat.one_mul]
    exact Rat.le_refl
  rw [Mass.scale] at g
  have v := Rat.mul_le_mul_of_nonneg_left (T.sum_W A) p
  rw [Rat.mul_one] at v
  exact Rat.le_trans g v

theorem inner_sum (p : Strong A) :
    Mass.count T.inputs (T.inner A) ≤ T.total := by
  rw [total, ← size_cast,Mass.size]
  apply group_le T.inputs T.pick T.labels T.keys T.covers
  intro i _
  change Mass.count (T.part i) (T.inner A) ≤ Mass.count (T.part i) (fun _ ↦ 1)
  by_cases e : T.part i = []
  · rw [e, Mass.count_nil,Mass.count_nil]
    exact Rat.le_refl
  have h : Mass.count (T.part i) (T.inner A) =
      Mass.count (T.part i) (fun y ↦ T.size i * atom A (T.cert i) T.xs y * (T.V A i)⁻¹) := by
    apply count_agree
    intro y hy
    unfold inner
    rw [(mem_fiber.mp hy).2]
  rw [h, Mass.right,Mass.scale,Color.size_const,Rat.mul_one]
  have v : 0 < T.V A i := volume_pos p (T.part_nd i) e (T.inside i)
  have g := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left (T.sum_atoms A i) (Rat.le_of_lt (T.size_pos _ e)))
    (Rat.le_of_lt (Rat.inv_pos.mpr v))
  rwa [Rat.mul_assoc (T.size i) (T.V A i),Rat.mul_inv_cancel _ (Rat.ne_of_gt v),
    Rat.mul_one] at g

theorem outer_log (p : Strong A) (hn : 0 < n) (hk : 0 < k) :
    (Mass.count T.inputs fun y ↦ lg k (T.outer A y)) ≤ 0 := by
  refine log_sum hk ?_ (T.outer_sum A)
  intro y h
  obtain ⟨s,w,_⟩ := T.positive A p hn y h
  exact Rat.mul_pos (Rat.mul_pos (T.total_pos h) w) (Rat.inv_pos.mpr s)

theorem inner_log (p : Strong A) (hn : 0 < n) (hk : 0 < k) :
    (Mass.count T.inputs fun y ↦ lg k (T.inner A y)) ≤ 0 := by
  refine log_sum hk ?_ (T.inner_sum A p)
  intro y h
  obtain ⟨s,_,v⟩ := T.positive A p hn y h
  exact Rat.mul_pos (Rat.mul_pos s (atom_pos p _ _ _)) (Rat.inv_pos.mpr v)

end Table

def forcing (A : Profile K n) (c : Mask K) (i : K) : Rat :=
  match c i with
  | none => 1
  | some e => A.pin i e

theorem force_eq (A : Profile K n) (c : Mask K) (xs : List K) :
    A.force c xs = prod xs (forcing A c) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [Profile.force,prod,ih]; rfl

theorem forcing_pos (p : Strong A) (c : Mask K) (i : K) : 0 < forcing A c i := by
  unfold forcing
  split
  · decide
  · exact (p _ _).2

noncomputable def cost (k : Nat) (A : Profile K n) (i : K) (e : Bool) :=
  (n:Rat)*lg k (A.p i e) - ((n:Rat)+1)*lg k (A.pin i e)

noncomputable def fee (k : Nat) (A : Profile K n) (c : Mask K) (i : K) :=
  match c i with
  | none => 0
  | some e => cost k A i e

theorem price (hk : 0 < k) (A : Profile K n) (h : Satisfies c x) (i : K) :
    (n:Rat) * lg k (A.p i (x i)) - fee k A c i =
      (n:Rat) * lg k (val A c x i) + ((n:Rat)+1) * lg k (forcing A c i) := by
  unfold fee val forcing
  cases z : c i with
  | none => simp only [lg_one hk] <;> grind
  | some e =>
    rw [h i e z]
    simp only [lg_one hk,cost] <;> grind

theorem logged_weight (p : Strong A) (hn : 0 < n) (hk : 0 < k)
    (nd : xs.Nodup) (h : 0 < A.volume c Y xs x) :
    (n:Rat)*lg k (A.volume c Y xs x) + ((n:Rat)+1)*lg k (A.force c xs) ≤
      ((n:Rat)+1)*(lg k (A.weight xs x c Y)+prec k) := by
  have r := force_pos p c xs
  have v := weight_pos p nd c h hn
  have a := (lg_power hk h n).1
  have b := (lg_power hk r (n+1)).1
  have d := (lg_mul hk (Rat.pow_pos (n:=n+1) r) (Rat.pow_pos (n:=n) h)).1
  have w := lg_mono hk (Rat.mul_pos (Rat.pow_pos r) (Rat.pow_pos h))
    (A.weight_power hn nd x c Y)
  have z := (lg_power hk v (n+1)).2
  rw [Rat.natCast_add] at b z
  grind

theorem logs (p : Strong A) (hk : 0 < k) (h : Satisfies c x) (xs : List K) :
    (n:Rat)*(Mass.count xs fun i ↦ lg k (A.p i (x i))) - Mass.count xs (fee k A c) ≤
    (n:Rat)*lg k (atom A c xs x) + ((n:Rat)+1)*lg k (A.force c xs) := by
  have a := Rat.natCast_nonneg (a:=n)
  have b : 0 ≤ (n:Rat)+1 := by grind
  rw [← Mass.scale,← Mass.sub]
  have z := count_agree xs _ _ (fun i _ ↦ price hk A h i)
  rw [z, Mass.add, Mass.scale, Mass.scale, force_eq]
  exact sum_mono
    (Rat.mul_le_mul_of_nonneg_left
      (lg_prod hk (fun i _ ↦ val_pos p c x i)).1 a)
    (Rat.mul_le_mul_of_nonneg_left
      (lg_prod hk (fun i _ ↦ forcing_pos p c i)).1 b)

theorem three (hk : 0 < k) {a b d : Rat} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    lg k a + lg k b - lg k d - prec k ≤ lg k (a*b*d⁻¹) := by
  have r := ratio_lower hk (Rat.mul_pos ha hb) hd
  have g := (lg_mul hk ha hb).1
  grind

namespace Table

variable (T : Table K I) (A : Profile K n)

noncomputable def bits (k : Nat) (y : Bits K) :=
  lg k T.total - lg k (T.size (T.pick y))

noncomputable def deficit (k : Nat) (y : Bits K) :=
  -lg k T.total - Mass.count T.xs (fun i ↦ lg k (A.p i (y i)))

noncomputable def bill (k : Nat) (y : Bits K) :=
  Mass.count T.xs (fee k A (T.cert (T.pick y)))

theorem individual (p : Strong A) (hn : 0 < n) (hk : 0 < k)
    (y : Bits K) (hy : y ∈ T.inputs) :
    T.bits k y ≤ (n:Rat)*T.deficit A k y + T.bill A k y +
      (3*(n:Rat)+2)*prec k + ((n:Rat)+1)*lg k (T.outer A y) +
        (n:Rat)*lg k (T.inner A y) := by
  have a := Rat.natCast_nonneg (a:=n)
  have b : 0 ≤ (n:Rat)+1 := by grind
  obtain ⟨s,w,v⟩ := T.positive A p hn y hy
  have g := logs p hk (T.correct y hy) T.xs
  have h : (n:Rat)*lg k (T.V A (T.pick y)) + ((n:Rat)+1)*lg k (T.F A (T.pick y)) ≤
      ((n:Rat)+1)*(lg k (T.W A (T.pick y))+prec k) :=
    logged_weight p hn hk T.distinct v
  have z := Rat.mul_le_mul_of_nonneg_left (three hk (T.total_pos hy) w s) b
  have t := Rat.mul_le_mul_of_nonneg_left
    (three hk s (atom_pos p (T.cert (T.pick y)) y T.xs) v) a
  unfold F at h
  unfold bits deficit bill outer inner
  grind

/-- Ordered certificate inequality for a uniform source, a fixed
exterior and any positive rational profile. All logarithms are rounded
down on a grid of mesh 1/k. Divide both sides by the input list size
to get an inequality for conditional averages. -/
theorem ordered (p : Strong A) (hn : 0 < n) (hk : 0 < k) :
    Mass.count T.inputs (T.bits k) ≤
      (n:Rat)*Mass.count T.inputs (T.deficit A k) + Mass.count T.inputs (T.bill A k) +
      T.total*((3*(n:Rat)+2)*prec k) := by
  have a := Rat.natCast_nonneg (a:=n)
  have b : 0 ≤ (n:Rat)+1 := by grind
  have h := count_le T.inputs _ _ (T.individual A p hn hk)
  simp only [Mass.add, Mass.scale, Color.size_const] at h
  have g := Rat.mul_le_mul_of_nonneg_left (T.outer_log A p hn hk) b
  have f := Rat.mul_le_mul_of_nonneg_left (T.inner_log A p hn hk) a
  unfold total
  grind

end Table
end Branching.Program.Information
