import ReadConcentration

/-!
# A finite time-space inequality for the three-block quartic

The only numerical hypotheses in the final statement concern block lengths,
time, state count, field size, and a choice of scalar bounds for each triple
of possible read counts. No records, paths, or failure probabilities have to
be provided by the caller.
-/

namespace Branching.Program.Finite

open TraceBias TraceBias.Cube
open Color Sample
open scoped Classical

variable {X Y K Q : Type}

abbrev Counts := Nat × Nat × Nat

def cross : List X → List Y → List (X × Y)
  | [], _ => []
  | x :: xs, ys => ys.map (fun y ↦ (x,y)) ++ cross xs ys

theorem mem_cross (xs : List X) (ys : List Y) (x : X) (y : Y) :
    (x,y) ∈ cross xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  induction xs with
  | nil => simp [cross]
  | cons a xs ih =>
    simp [cross,ih]
    grind

theorem cross_length (xs : List X) (ys : List Y) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons a xs ih => simp [cross,ih,Nat.add_mul,Nat.add_comm]

def words (qs : List Q) : Nat → List (List Q)
  | 0 => [[]]
  | j+1 => (cross qs (words qs j)).map fun z ↦ z.1 :: z.2

theorem words_mem (qs : List Q) (hq : ∀ q, q ∈ qs) (xs : List Q) :
    xs ∈ words qs xs.length := by
  induction xs with
  | nil => simp [words]
  | cons a xs ih =>
    rw [List.length_cons,words]
    exact List.mem_map.mpr ⟨(a,xs),(mem_cross ..).mpr ⟨hq a,ih⟩,rfl⟩

theorem words_length (qs : List Q) (j : Nat) : (words qs j).length = qs.length^j := by
  induction j with
  | zero => simp [words]
  | succ j ih => simp [words,cross_length,ih,Nat.pow_succ,Nat.mul_comm]

/-- Remove repeats, keeping the last copy of each entry. -/
noncomputable def uniqueList : List X → List X
  | [] => []
  | a::xs => if a ∈ xs then uniqueList xs else a :: uniqueList xs

theorem unique_mem (xs : List X) (x : X) : x ∈ uniqueList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniqueList]
  | cons a xs ih =>
    simp only [uniqueList]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem unique_data (xs : List X) :
    (uniqueList xs).Nodup ∧ (uniqueList xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [uniqueList]
  | cons a xs ih =>
    simp only [uniqueList]
    split <;> simp only [List.nodup_cons,List.length_cons,unique_mem] <;> grind

def boxes (T : Nat) : List Counts :=
  cross (List.range (T+1)) (cross (List.range (T+1)) (List.range (T+1)))

theorem boxes_size (T : Nat) : (boxes T).length = (T+1)^3 := by
  simp only [boxes,cross_length,List.length_range]
  grind

theorem boxes_mem {T a b c : Nat} (ha : a ≤ T) (hb : b ≤ T) (hc : c ≤ T) :
    (a,b,c) ∈ boxes T := by
  simp only [boxes,mem_cross,List.mem_range]
  omega

noncomputable def records (qs : List Q) (p T : Nat) : List (Ticket Q Counts) :=
  uniqueList (cross (words qs p) (cross (boxes T) (boxes T)))

theorem record_data (qs : List Q) (p T : Nat) :
    (records qs p T).Nodup ∧ (records qs p T).length ≤ qs.length^p * (T+1)^6 := by
  unfold records
  have a := unique_data (cross (words qs p) (cross (boxes T) (boxes T)))
  refine ⟨a.1,Nat.le_trans a.2 ?_⟩
  rw [cross_length,words_length,cross_length,boxes_size]
  grind

variable (P : Parts K)

noncomputable def summary (seen : List K) : Counts :=
  (occ P.u seen,occ P.y seen,occ P.z seen)

theorem summary_mem {xs : List K} {T : Nat} (h : xs.length ≤ T) :
    summary P xs ∈ boxes T :=
  boxes_mem (Nat.le_trans (occ_lim _ _) h) (Nat.le_trans (occ_lim _ _) h)
    (Nat.le_trans (occ_lim _ _) h)

theorem covers (D : Machine K Q) (H : Screening K Q Counts) (p : Plan)
    (hs : H.summary = summary P) (qs : List Q) (hq : ∀ q, q ∈ qs) (x : Bits K) :
    D.ticket H p x ∈ records qs p.length (duration p) := by
  have k := D.reads_cap x p D.entry
  have m := words_mem qs hq (D.stops x p D.entry)
  rw [D.stops_length] at m
  simp only [Machine.ticket, records, unique_mem, mem_cross, hs]
  exact ⟨m,summary_mem P (by omega),summary_mem P (by omega)⟩

end Branching.Program.Finite

namespace Branching.Program.Finite

open TraceBias TraceBias.Cube
open Color Sample
open scoped Classical

variable {K Q : Type}

/-- The same lengths are scheduled for every input and coloring. -/
def plan : List Nat → List Bool → Plan
  | [], _ => []
  | n :: ns, b => (b.headD false,n) :: plan ns b.tail

theorem plan_length (ns : List Nat) (b : List Bool) : (plan ns b).length = ns.length := by
  induction ns generalizing b with
  | nil => rfl
  | cons n ns ih => simp [plan, ih]

theorem plan_time (ns : List Nat) (b : List Bool) : duration (plan ns b) = ns.sum := by
  induction ns generalizing b with
  | nil => rfl
  | cons n ns ih => simp [plan,duration,ih]

variable (D : Machine K Q)

def logs (D : Machine K Q) (x : Bits K) : List Nat → Q → List (List K)
  | [], _ => []
  | n :: ns, q => ((D.unroll n q).see x).1 :: logs D x ns (D.run x n q)

theorem log_size (x : Bits K) (ns : List Nat) (q : Q) :
    (logs D x ns q).length = ns.length := by
  induction ns generalizing q with
  | nil => rfl
  | cons n ns ih => simp [logs,ih]

theorem log_cap (x : Bits K) (ns : List Nat) {M : Nat} (hm : ∀ n ∈ ns, n ≤ M) (q : Q) :
    ∀ a ∈ logs D x ns q, a.length ≤ M := by
  induction ns generalizing q with
  | nil => simp [logs]
  | cons n ns ih =>
    intro a ha
    rw [logs,List.mem_cons] at ha
    cases ha with
    | inl e => rw [e]; exact Nat.le_trans (D.query_cap x n q) (hm n (by simp))
    | inr h => exact ih (fun m u ↦ hm m (List.mem_cons_of_mem _ u)) _ a h

theorem logs_match (x : Bits K) (ns : List Nat) (q : Q) (c : Bool) (b : List Bool) :
    D.reads c x (plan ns b) q = seen c (logs D x ns q) b := by
  induction ns generalizing q b with
  | nil => rfl
  | cons n ns ih => simp only [Machine.reads,plan,logs,seen,ih]

theorem read_sum (cxs : List K) (ls : List (List K)) (b : List Bool) :
    occ cxs (seen false ls b) + occ cxs (seen true ls b) = visits cxs ls := by
  induction ls generalizing b with
  | nil => rfl
  | cons a ls ih =>
    have h := ih b.tail
    cases e : b.headD false <;> simp only [seen,e,occ_join,visits,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;> omega

variable (P : Parts K)

theorem occ_disjoint (a : List K) : occ P.u a + occ P.y a + occ P.z a ≤ a.length := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons i a ih =>
    have y := P.yu i
    have z := P.zu i
    have u := P.yz i
    unfold occ inside at ih ⊢
    by_cases eu : i ∈ P.u <;> by_cases ey : i ∈ P.y <;> by_cases ez : i ∈ P.z <;>
      simp [eu,ey,ez] <;> grind

theorem actual_counts (x : Bits K) (ns : List Nat) (q : Q) :
    visits P.u (logs D x ns q) + visits P.y (logs D x ns q) +
    visits P.z (logs D x ns q) ≤ ns.sum := by
  induction ns generalizing q with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    have a := occ_disjoint P ((D.unroll n q).see x).1
    have h := D.query_cap x n q
    have b := ih (D.run x n q)
    simp only [List.sum_cons,logs,visits]
    omega

def addCounts (a b : Counts) : Counts :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

noncomputable def totals (ls : List (List K)) : Counts :=
  (visits P.u ls,visits P.y ls,visits P.z ls)

theorem same_counts (ls : List (List K)) (b : List Bool) :
    addCounts (summary P (seen false ls b)) (summary P (seen true ls b)) =
      totals P ls := by
  simp only [addCounts,summary,totals,read_sum]

end Branching.Program.Finite

namespace Branching.Program.Finite

open TraceBias TraceBias.Cube
open Color Sample
open scoped Classical

variable {K Q : Type} {P : Parts K} {M T w : Nat} {e b : Rat}

/-- The three thresholds and local correlation budget can depend on
just the three uncolored numbers of queries. -/
structure Numbers (P : Parts K) (M w : Nat) (e b : Rat) (d : Counts) where
  L : Sizes P
  U : Tail false P.u.length M d.1 L.u b
  Y : Tail true  P.y.length M d.2.1 L.y b
  Z : Tail true  P.z.length M d.2.2 L.z b
  budget : L.loss w ≤ sq (sq e)

def allowed (T : Nat) (d : Counts) : Prop := d.1 + d.2.1 + d.2.2 ≤ T

def Feasible (P : Parts K) (T M w : Nat) (e b : Rat) : Prop :=
  ∀ d : Counts, allowed T d → Nonempty (Numbers P M w e b d)

namespace Feasible

variable (h : Feasible P T M w e b)

noncomputable def table (d : Counts) (ok : allowed T d) (h : Feasible P T M w e b) :
    Numbers P M w e b d := Classical.choice (h d ok)

/-- Inconsistent claims about the two colors need no special estimates.
Use the entry at zero whenever the claimed total exceeds the time cap. -/
noncomputable def pick (h : Feasible P T M w e b) (d : Counts) : Sizes P :=
  if ok : allowed T d then (h.table d ok).L else
    (h.table (0,0,0) (Nat.zero_le _)).L

theorem pick_valid (d : Counts) : (h.pick d).loss w ≤ sq (sq e) := by
  unfold pick
  split <;> exact Numbers.budget _

noncomputable def screen (h : Feasible P T M w e b) (Q : Type) : Screening K Q Counts where
  summary := summary P
  allow c t a :=
    let L := h.pick (addCounts t.2.1 t.2.2)
    if c then decide (L.enough a) else decide (L.u ≤ (Parts.free P.u a).length)

theorem valid (h : Feasible P T M w e b) (t : Ticket Q Counts) :
    ∃ L : Sizes P, Valid (h.screen Q) t L w e := by
  refine ⟨h.pick (addCounts t.2.1 t.2.2), ?_,?_,h.pick_valid _⟩ <;>
    simp [screen]

variable (D : Machine K Q)

theorem failed_point (h : Feasible P T M w e b) (x : Bits K) (ns : List Nat)
    (a : List Bool) :
    let ls := logs D x ns D.entry
    let L := h.pick (totals P ls)
    D.failed (h.screen Q) (plan ns a) x ≤
      loss P.u false ls L.u a + loss P.y true ls L.y a + loss P.z true ls L.z a := by
  simp only [Machine.failed, Machine.good, Machine.ticket, logs_match, screen,
    same_counts, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    Sizes.enough, loss]
  split <;> split <;> split <;> split <;> grind

theorem average_loss (h : Feasible P T M w e b) (ls : List (List K))
    (ok : allowed T (totals P ls)) (cap : ∀ a ∈ ls, a.length ≤ M) :
    let L := h.pick (totals P ls)
    (shade ls.length fun a ↦
      loss P.u false ls L.u a + loss P.y true ls L.y a + loss P.z true ls L.z a) ≤
      3*b := by
  simp only [pick,dite_eq_left ok,Mass.add]
  let n := h.table (totals P ls) ok
  have u := concentration P.u false ls n.U P.hu cap (Nat.le_refl _)
  have y := concentration P.y true ls n.Y P.hy cap (Nat.le_refl _)
  have z := concentration P.z true ls n.Z P.hz cap (Nat.le_refl _)
  refine Rat.le_trans (sum_mono (sum_mono u y) z) ?_
  grind

theorem average_failed (h : Feasible P T M w e b) (x : Bits K) (ns : List Nat)
    (ht : ns.sum = T) (hm : ∀ n ∈ ns, n ≤ M) :
    (shade ns.length fun a ↦ D.failed (h.screen Q) (plan ns a) x) ≤ 3*b := by
  have ok : allowed T (totals P (logs D x ns D.entry)) := by
    rw [← ht]
    exact actual_counts D P x ns D.entry
  have k := h.average_loss (logs D x ns D.entry) ok (log_cap D x ns hm D.entry)
  rw [log_size] at k
  exact Rat.le_trans ((shade ns.length).mono _ _ (h.failed_point D x ns)) k

end Feasible
end Branching.Program.Finite

namespace Branching.Program.Finite

open TraceBias TraceBias.Cube
open Color Sample
open Lean.Grind
open scoped Classical

variable {K Q : Type} {M T w m : Nat} {e b : Rat}

/-- Explicit record count as a rational. -/
def volume (states p T : Nat) : Rat :=
  ((states^p * (T+1)^6 : Nat) : Rat)

variable (D : Machine K Q)

def answer (T : Nat) (x : Bits K) : Bool := D.report (D.run x T D.entry)

variable [Field K] [IsCharP K 2]

noncomputable def bias (P : Parts K) (m T : Nat) : Rat :=
  law P.all fun x ↦ Polar.sign (answer D T x ^^ P.output m x)

theorem scheduled {P : Parts K} (qs : List Q) (hq : ∀ q, q ∈ qs)
    (he : 0 ≤ e) (h : Feasible P T M w e b)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (p : Plan) (ht : duration p = T) :
    let a := bias D P m T
    let c := volume qs.length p.length T * e + law P.all (D.failed (h.screen Q) p);
    -c ≤ a ∧ a ≤ c := by
  have r := record_data qs p.length T
  have cov : ∀ x, D.good (h.screen Q) p x = true →
      D.ticket (h.screen Q) p x ∈ records qs p.length T := by
    intro x _
    have hit := covers P D (h.screen Q) p rfl qs hq x
    rw [ht] at hit
    exact hit
  have v := finite_bound D (h.screen Q) p P he period lo hi _ r.1 cov
    (fun t _ ↦ h.valid t)
  have k := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr r.2) he
  have phase_eq : law P.all (D.phase p P m) = bias D P m T := by
    unfold bias
    apply Mass.congr
    intro x
    simp only [Machine.phase, Machine.answer,answer,ht]
  simp only [phase_eq,size_cast] at v
  have extend (u z l f : Rat) (a : l ≤ z) (d : -(l+f) ≤ u ∧ u ≤ l+f) :
      -(z+f) ≤ u ∧ u ≤ z+f := by grind
  exact extend _ _ _ _ k v

omit [Field K] [IsCharP K 2] in
theorem both_sides {A : Type} (μ : Mass A) (hav : IsAverage μ) (f : A → Rat)
    (c d v : Rat)
    (h : ∀ a, -(c+f a) ≤ v ∧ v ≤ c+f a) (u : μ f ≤ d) :
    -(c+d) ≤ v ∧ v ≤ c+d := by
  have a := μ.mono (fun _ ↦ -v) (fun x ↦ c+f x) (fun x ↦ by have := (h x).1; grind)
  have z := μ.mono (fun _ ↦ v) (fun x ↦ c+f x) (fun x ↦ (h x).2)
  simp only [μ.add,hav.const] at a z
  grind

/-- Finite deterministic correlation inequality. No coloring or record
list is supplied, and the numerical premise is independent of the program. -/
theorem time_space {P : Parts K} (qs : List Q) (hq : ∀ q, q ∈ qs)
    (ns : List Nat) (hm : ∀ n ∈ ns, n ≤ M)
    (he : 0 ≤ e) (h : Feasible P ns.sum M w e b)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m) :
    let a := bias D P m ns.sum
    let c := volume qs.length ns.length ns.sum * e + 3*b;
    -c ≤ a ∧ a ≤ c := by
  refine both_sides (shade ns.length) (shade_avg _)
    (fun a ↦ law P.all (D.failed (h.screen Q) (plan ns a))) _ _ _ ?_ ?_
  · intro a
    simpa only [plan_length] using
      scheduled D qs hq he h period lo hi (plan ns a) (plan_time ns a)
  · rw [(shade_avg ns.length).swap]
    exact (law_avg P.all).bound fun x ↦ h.average_failed D x ns rfl hm

/-- A program with these parameters necessarily has a wrong answer. -/
theorem exact_lower {P : Parts K} (qs : List Q) (hq : ∀ q, q ∈ qs)
    (ns : List Nat) (hm : ∀ n ∈ ns, n ≤ M)
    (he : 0 ≤ e) (h : Feasible P ns.sum M w e b)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (small : volume qs.length ns.length ns.sum * e + 3*b < 1) :
    ∃ x, answer D ns.sum x ≠ P.output m x := by
  apply Classical.byContradiction
  intro nope
  have agree (x : Bits K) : answer D ns.sum x = P.output m x := by
    apply Classical.byContradiction
    intro ne
    exact nope ⟨x,ne⟩
  have high : bias D P m ns.sum = 1 := by
    unfold bias
    rw [← (law_avg P.all).const 1]
    apply Mass.congr
    intro x
    simp [agree,Polar.sign]
  have h' := (time_space D qs hq ns hm he h period lo hi).2
  rw [high] at h'
  grind

end Branching.Program.Finite
