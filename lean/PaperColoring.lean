import PaperBlockTail
import DyadicFeasible

/-! Fixed-input concentration starting from segment query logs, with repetitions. -/
noncomputable section
namespace Branching.Program.Paper.Read
open Finset Real Branching.Program.Dyadic
open scoped Classical

variable {K I : Type} (s : Finset I) (ls : List K) (log : K → List I)

def touched (k : K) := ((log k).filter fun i ↦ decide (i ∈ s)).toFinset
def charges := ∑ k ∈ ls.toFinset, ((log k).filter fun i ↦ decide (i ∈ s)).length

def misses (b : Bool) (y : K → Bool) :=
  total s (survives b (touched s log) ls) y

theorem misses_card (b : Bool) (y : K → Bool) :
    misses s ls log b y =
      ((s.filter fun i ↦ ∀ k ∈ ls, i ∈ log k → y k = b).card : ℝ) := by
  unfold misses total survives
  rw [← sum_boole]
  apply sum_congr rfl
  intro i hi
  simp [touched,hi]

def bad (b : Bool) (e : ℕ) (y : K → Bool) :=
  misses s ls log b y < ((s.card/2^(e+2):ℕ):ℝ)

def prob (ls : List K) (event : (K → Bool) → Prop) :=
  E (fun _ ↦ paint) ls (fun _ ↦ false) fun y ↦ if event y then 1 else 0

theorem one_block {n l k M : ℕ} (nd : ls.Nodup)
    (lengths : ∀ i ∈ ls, (log i).length ≤ M) (hm : 0 < M) (hl : 0 < l)
    (hn : 0 < n) (b : Bool) (block : if b then 3*n ≤ s.card else n = s.card)
    (slack : (if b then redExp n (charges s ls log) else blueExp n (charges s ls log)) +
      k ≤ 2*l+18) (budget : M*2^(2*l) ≤ 4*l*n) :
    let e := if b then redExp n (charges s ls log) else blueExp n (charges s ls log)
    prob ls (bad s ls log b e) ≤ exp (-(1/2-exp (-1))*((2:ℝ)^k/2^20/l)) := by
  let r := if b then redRuns n (charges s ls log) else blueRuns n (charges s ls log)
  have cap (i) (hi : i ∈ ls) : (touched s log i).card ≤ M :=
    (List.toFinset_card_le _).trans ((List.length_filter_le ..).trans (lengths i hi))
  have h : ∑ j ∈ ls.toFinset, (touched s log j).card ≤ charges s ls log :=
    sum_le_sum fun _ _ ↦ List.toFinset_card_le _
  have reads : charges s ls log ≤ s.card * (if b then r else 12*r) := by
    cases b
    · simp only [Bool.false_eq_true,ite_false] at block
      simpa only [r,Bool.false_eq_true,ite_false,← block] using blue_cover hn (charges s ls log)
    · exact red_cover hn _ (by simpa using block)
  exact (block_tail s ls nd (touched s log) b r hm hl (n:=n)
    (by split at block <;> omega) cap (h.trans reads)
    (by cases b <;> rfl) slack budget).2.2

theorem count_three (u v w : Finset I) (uv : Disjoint u v) (uw : Disjoint u w)
    (vw : Disjoint v w) (a : List I) :
    (a.filter fun i ↦ decide (i ∈ u)).length +
      (a.filter fun i ↦ decide (i ∈ v)).length +
      (a.filter fun i ↦ decide (i ∈ w)).length ≤ a.length := by
  induction a with
  | nil => simp
  | cons i a ih =>
    have z := fun h : i ∈ u ↦ Finset.disjoint_left.mp uv h
    have t := fun h : i ∈ u ↦ Finset.disjoint_left.mp uw h
    have q := fun h : i ∈ v ↦ Finset.disjoint_left.mp vw h
    by_cases x : i ∈ u <;> by_cases y : i ∈ v <;> by_cases g : i ∈ w <;>
      simp [x,y,g] <;> first | omega | tauto

theorem addE (p : K → Law Bool) (x : K → Bool) (f g : (K → Bool) → ℝ) :
    E p ls x (fun y ↦ f y + g y) = E p ls x f + E p ls x g := by
  induction ls generalizing f g with
  | nil => rfl
  | cons k ls ih =>
    simp only [E,Law.avg,mul_add,sum_add_distrib,ih]

theorem union3 (u v w : (K → Bool) → Prop) :
    prob ls (fun y ↦ u y ∨ v y ∨ w y) ≤ prob ls u + prob ls v + prob ls w := by
  unfold prob
  rw [← addE,← addE]
  apply mono
  intro y
  split_ifs <;> norm_num; tauto

/-- The three high tests of §5.1 with the exponent in (7). -/
theorem coloring {n l k T : ℕ} (nd : ls.Nodup) (u v w : Finset I)
    (uv : Disjoint u v) (uw : Disjoint u w) (vw : Disjoint v w)
    (hu : 3*n ≤ u.card) (hv : v.card = n) (hw : w.card = n)
    (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k) (hn : 2^(10*l) ≤ n)
    (time : 2*T+3*k*n ≤ 6*l*n)
    (total_length : ∑ j ∈ ls.toFinset, (log j).length ≤ T)
    (lengths : ∀ j ∈ ls, (log j).length ≤ T/2^(2*l)+1) :
    prob ls (fun y ↦ bad u ls log true (redExp n (charges u ls log)) y ∨
      bad v ls log false (blueExp n (charges v ls log)) y ∨
      bad w ls log false (blueExp n (charges w ls log)) y) ≤
      3*exp (-(1/2-exp (-1))*((2:ℝ)^(k-20)/l)) := by
  have cap : charges u ls log + charges v ls log + charges w ls log ≤ T := by
    unfold charges
    rw [← sum_add_distrib,← sum_add_distrib]
    exact (sum_le_sum fun _ _ ↦ count_three u v w uv uw vw _).trans total_length
  have H := make_window (by omega : 32 ≤ l) (by omega : 64 ≤ k) hr
    (by grind : T ≤ 3*l*n) hn (by omega : 2^26*l*4 ≤ 2^k)
  have a := aggregate (a:=charges u ls log) (b:=charges v ls log) (z:=charges w ls log)
    (l:=l) (k:=k) H.pos (by omega)
  have g := one_block u ls log nd lengths (Nat.succ_pos _) (by omega : 0 < l) H.pos true hu
    (by simp; omega : (if true then redExp n (charges u ls log) else
      blueExp n (charges u ls log)) + k ≤ 2*l+18) H.segments
  have h := one_block v ls log nd lengths (Nat.succ_pos _) (by omega : 0 < l) H.pos false hv.symm
    (by simp; omega : (if false then redExp n (charges v ls log) else
      blueExp n (charges v ls log)) + k ≤ 2*l+18) H.segments
  have j := one_block w ls log nd lengths (Nat.succ_pos _) (by omega : 0 < l) H.pos false hw.symm
    (by simp; omega : (if false then redExp n (charges w ls log) else
      blueExp n (charges w ls log)) + k ≤ 2*l+18) H.segments
  have pow : (2:ℝ)^(k-20) = (2:ℝ)^k/2^20 := by
    rw [eq_div_iff (by norm_num),← pow_add,Nat.sub_add_cancel (by omega)]
  rw [pow]
  refine le_trans (union3 ls _ _ _) ?_
  simp only [Bool.false_eq_true,ite_false,ite_true] at g h j
  linarith

end Branching.Program.Paper.Read
