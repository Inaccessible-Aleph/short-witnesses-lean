import SparseTableTrade

/-!
# Normalization for an arbitrary menu of visit tables

A menu can depend on all sampled addresses. The same menu must be used for
every coloring and every input. The three prefix lengths need not agree.
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable.Menu
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K Q : Type} {P : Parts K} {S v l k n M m w : Nat}
  (D : Machine K Q) (s : List K) (ns : List Nat) (cs : List Bool)

noncomputable def book (qs : List Q) (ys : List Card) (v T : Nat) :=
  uniqueList (cross (cross (words qs (2^v)) ys) (cross (boxes T) (boxes T)))

theorem book_size (qs : List Q) (ys : List Card) (T a : Nat) (states : qs.length ≤ 2^S)
    (cap : ys.length ≤ 2^a) :
    (book qs ys v T).length ≤ 2^(S*2^v+a)*((T+1)^3*(T+1)^3) := by
  have h := unique_data (cross (cross (words qs (2^v)) ys) (cross (boxes T) (boxes T)))
  rw [cross_length,cross_length,cross_length,words_length,boxes_size] at h
  rw [Nat.pow_add, Nat.pow_mul]
  exact Nat.le_trans h.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left states _) cap))

theorem in_book (ys : List Card) (x : Bits K) (qs : List Q) (all : ∀ q, q ∈ qs) (hp : ns.length = 2^v)
    (keep : sheet D s ns D.entry x ∈ ys) :
    token D s ns cs P x ∈ book qs ys v ns.sum := by
  refine (unique_mem ..).mpr ((mem_cross ..).mpr ⟨?_,(mem_cross ..).mpr ?_⟩)
  · have m := words_mem qs all (D.stops x (plan ns cs) D.entry)
    rw [D.stops_length,plan_length,hp] at m
    exact (mem_cross ..).mpr ⟨m,keep⟩
  · have cap (c : Bool) : (loc D ns x cs c).length ≤ ns.sum := by
      have r := D.reads_cap x (plan ns cs) D.entry
      rw [logs_match,logs_match,plan_time] at r
      unfold loc
      cases c <;> omega
    exact ⟨summary_mem P (cap _),summary_mem P (cap _)⟩

section
variable {e : Rat} (L : Counts → Sizes P) [Field K] [IsCharP K 2]

theorem charge_menu (menu : List Card) (period : ∀ x : K, x^(2^m) = x)
    (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (he : 0 ≤ e) (budget : ∀ a, (L a).loss w ≤ sq (sq e))
    (qs : List Q) (hq : ∀ q, q ∈ qs) (hp : ns.length = 2^v)
    (f : Bits K → Rat) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 2)
    (hf : ∀ x y, token D s ns cs P x = token D s ns cs P y → f x = f y)
    (off : ∀ x, ¬ sheet D s ns D.entry x ∈ menu → f x = 0) :
    let z := law P.all fun x ↦ f x *
      (if valid D ns L x cs then Polar.sign (answer D ns.sum x ^^ P.output m x) else 0)
    let r := Mass.size (book qs menu v ns.sum)*(2*e);
    -r ≤ z ∧ z ≤ r := by
  let U := law P.all
  let g := token D s ns cs P
  let ys := book qs menu v ns.sum
  let val := fun (x : Bits K) (j : Token Q) ↦
    representative f g j * piece D s ns cs (L (both j)) m j x
  have nd : ys.Nodup := (unique_data _).1
  have hm : ∀ y ∈ ys, -(2*e) ≤ (U fun x ↦ val x y) ∧ (U fun x ↦ val x y) ≤ 2*e := by
    intro y _
    unfold val
    rw [U.scale]
    exact charge (rep_bounds f g hb _) he (piece_bound D s ns cs _ _ period lo hi he (budget _))
  have a (x : Bits K) : Mass.count ys (val x) =
      f x * (if valid D ns L x cs then Polar.sign (answer D ns.sum x ^^ P.output m x) else 0) := by
    let z := f x * (if valid D ns L x cs then Polar.sign (answer D ns.sum x ^^ P.output m x) else 0)
    have eq : Mass.count ys (fun j ↦ if j = g x then z else 0) = z := by
      by_cases good : sheet D s ns D.entry x ∈ menu
      · exact Control.count_one ys (g x) z (in_book D s ns cs menu x qs hq hp good) nd
      · have zz : z = 0 := by unfold z; rw [off x good,Rat.zero_mul]
        rw [zz]
        exact Control.count_zero _ _ (fun _ _ ↦ by simp)
    refine Eq.trans (b:=Mass.count ys (fun j ↦ if j = g x then z else 0)) ?_ eq
    apply Mass.congr
    intro j
    unfold val
    rw [value]
    by_cases y : j = g x
    · subst j
      rw [ite_eq_left rfl,rep_eq f g hf]
      unfold g
      rw [ite_eq_left rfl,both_token]
      rfl
    · rw [ite_eq_right y,ite_eq_right y,Rat.mul_zero]
  have k := Control.total ys _ (2*e) hm
  rw [← Mass.commute_count] at k
  simp only [a] at k
  exact k

end

abbrev Menu (K : Type) := List (Point K) → List Card

noncomputable def gateBy (P : Parts K) (n B : Nat) (menu : Menu K) (x : Bits K)
    (t : List (Point K)) (cs : List Bool) :=
  decide (sheet D (sites t) ns D.entry x ∈ menu t) &&
    publicTest D ns x cs B (policy D ns P n x) t

theorem same_gateBy (t : List (Point K)) {x y : Bits K} (n B : Nat) (menu : Menu K)
    (cs : List Bool)
    (eq : token D (sites t) ns cs P x = token D (sites t) ns cs P y) :
    gateBy D ns P n B menu x t = gateBy D ns P n B menu y t := by
  have z := congrArg both eq
  rw [both_token,both_token] at z
  have e : sheet D (sites t) ns D.entry x = sheet D (sites t) ns D.entry y :=
    congrArg (fun j : Token Q ↦ j.1.2) eq
  funext c
  have u := same_before D ns t e c false Prod.fst (by intro i hi; simp [sites,List.mem_map_of_mem hi])
  have v := same_before D ns t e c true (fun i ↦ i.2.1) (by intro i hi; simp [sites,List.mem_map_of_mem hi])
  have w := same_before D ns t e c true (fun i ↦ i.2.2) (by intro i hi; simp [sites,List.mem_map_of_mem hi])
  simp only [gateBy,publicTest,policy,z,e,u,v,w]

def tail (P : Parts K) (A : Pool P) (l B : Nat) (menu : Menu K) : Prop :=
  ∀ x, (Three.draws (trials A) (2^(2*l)*B) fun t ↦
    if sheet D (sites t) ns D.entry x ∈ menu t then 0 else 1) ≤ tiny B

theorem add_rejection (r s t : Bool) (p : Prop) [Decidable p] :
    Three.Probe.loss r (decide p && s) t ≤
      Three.Probe.loss r s t + (if p then 0 else 1) := by
  cases r <;> cases s <;> cases t <;> by_cases h : p <;>
    simp [Three.Probe.loss,h] <;> grind

theorem menu_failure (A : Pool P) (hy : P.y.length = n) (hz : P.z.length = n)
    (hu : 3*n ≤ P.u.length) (H : Window n l k 4 M)
    (ht : 2*ns.sum + 3*k*n ≤ 6*l*n)
    (L : Counts → Sizes P) (ok : ∀ a, allowed ns.sum a → fits (L a) (rates n a))
    (B : Nat) (menu : Menu K) (rare : tail D ns P A l B menu)
    (x : Bits K) (cs : List Bool) :
    (Three.draws (trials A) (2^(2*l)*B) fun t ↦
      Three.Probe.loss (high D ns x cs P (policy D ns P n x))
        (gateBy D ns P n B menu x t cs) (valid D ns L x cs)) ≤ 4*tiny B := by
  let ls := logs D x ns D.entry
  let r := policy D ns P n x
  have a : allowed ns.sum (totals P ls) := actual_counts D P x ns D.entry
  have hr : indices l k r := legal H.pos a ht
  unfold indices at hr
  have b := H.slack
  have z := three_errors D ns A x cs B r
    (Nat.le_trans (H.high_enough (by omega)) (show n ≤ P.u.length by omega))
    (Nat.le_trans (H.high_enough (by omega)) (Nat.le_of_eq hy.symm))
    (Nat.le_trans (H.high_enough (by omega)) (Nat.le_of_eq hz.symm))
    (by omega : r.1+5 ≤ 2*l) (by omega) (by omega)
  have data := sum_mono z (rare x)
  rw [← Mass.add,show 3*tiny B+tiny B = 4*tiny B by grind] at data
  have f : high D ns x cs P (offset r) = valid D ns L x cs := fits_pass D ns x cs r _ (ok _ a)
  rw [← f]
  exact Rat.le_trans ((Three.draws _ _).mono _ _ (fun _ ↦ add_rejection ..)) data

theorem menu_cost (hn : 2^(10*l) ≤ n) {T B a : Nat} (ht : T ≤ 3*l*n)
    (qs : List Q) (size : qs.length ≤ 2^S) (ys : List Card)
    (cap : ys.length ≤ 2^a) (price : S*2^(2*l)+a+B ≤ unitSize n l) :
    Mass.size (book qs ys (2*l) T) * (2*tiny (128*unitSize n l)) ≤ 2*tiny B := by
  let b := unitSize n l
  let d := S*2^(2*l)+a
  have p := book_size (v:=2*l) qs ys T a size cap
  have t := Nat.pow_le_pow_left (time_log hn ht) 3
  have q := Nat.le_trans p (Nat.mul_le_mul_left _ (Nat.mul_le_mul t t))
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add] at q
  have y : Mass.size (book qs ys (2*l) T) ≤ big (d+(10*b*3+10*b*3)) := by
    rw [size_cast,big_cast]
    exact Rat.natCast_le_natCast.mpr q
  have r := Rat.mul_le_mul_of_nonneg_right y (tiny_nn (128*b))
  have u : d+B ≤ b := price
  have g := Rat.le_trans r (shift_small
    (show d+(10*b*3+10*b*3)+B ≤ 128*b by omega))
  change Mass.size (book qs ys (2*l) T) * (2*tiny (128*b)) ≤ 2*tiny B
  grind

variable [Field K] [IsCharP K 2]

/-- Proposition 3, with the menu size rounded up to an integral number of bits. -/
theorem normalize (hy : P.y.length = n) (hz : P.z.length = n) (hu : 3*n ≤ P.u.length)
    (H : Window n l k 4 M) (hk : 96 ≤ k)
    (ht : 2*ns.sum + 3*k*n ≤ 6*l*n) (hp : ns.length = 2^(2*l))
    (hm : ∀ j ∈ ns, j ≤ M)
    (period : ∀ x : K, x^(2^m) = x) (lo : n ≤ 2^m) (hi : 2^m ≤ 16*n)
    (qs : List Q) (hq : ∀ q, q ∈ qs) (B : Nat)
    (size : qs.length ≤ 2^S) (A : Pool P) (menu : Menu K) (a : Nat)
    (cap : ∀ t : List (Point K), t.length = 2^(2*l)*B → (menu t).length ≤ 2^a)
    (price : S*2^(2*l)+a+B ≤ unitSize n l) (rare : tail D ns P A l B menu) :
    let z := bias D P m ns.sum;
    -(10*tiny B) ≤ z ∧ z ≤ 10*tiny B := by
  obtain ⟨L,budget,ok⟩ := power_table P hy hz hu H hk ht
  have wd := field_width H.large H.base lo hi
  let μ := shade ns.length
  let G := gateBy D ns P n B menu
  let T := fun x ↦ Polar.sign (answer D ns.sum x ^^ P.output m x)
  have identity : 10*tiny B = 2*tiny B + 2*(4*tiny B) := by grind
  rw [identity]
  apply regain (r:=2*tiny B) (m:=2^(2*l)*B) (e:=4*tiny B)
    (law_avg P.all) (shade_avg ns.length) (avg_trials A)
    (fun x cs ↦ high D ns x cs P (policy D ns P n x))
    (valid D ns L) G T (sign_bounds D ns (P:=P) m)
    (all_high D ns hy hz hu H ht hm) (menu_failure D ns A hy hz hu H ht L ok B menu rare)
  intro t len cs
  let f := fun x ↦ wt μ (G x t) cs
  have eq : ∀ x y, token D (sites t) ns cs P x = token D (sites t) ns cs P y → f x = f y := by
    intro x y e
    have g : G x t = G y t := same_gateBy D ns t n B menu cs e
    unfold f
    rw [g]
  have off : ∀ x, ¬ sheet D (sites t) ns D.entry x ∈ menu t → f x = 0 := by
    intro x e
    have z : G x t cs = false := by simp [G,gateBy,e]
    unfold f wt
    rw [z]
    simp [Leaf.bit]
  have u := charge_menu D (sites t) ns cs L (menu t) period wd.1 wd.2 (tiny_nn _) budget
    qs hq hp f (fun _ ↦ wt_range ..) eq off
  have cost := menu_cost H.base (by grind : ns.sum ≤ 3*l*n) qs size (menu t) (cap t len) price
  exact ⟨Rat.le_trans (by grind) u.1, Rat.le_trans u.2 cost⟩

end Branching.Program.Quartic.SparseTable.Menu
