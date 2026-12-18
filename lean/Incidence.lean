import Harmonic

/-!
# Costs of passing from a free layer to two independent directions

The directions will have size s, and only disjoint pairs are counted.
The bounds here use the law of the original independent samples.
-/
namespace Branching.Program.Information

open TraceBias Sample Color Branching.Program.Dyadic Witness.Graph
open scoped Classical

variable {K X : Type} {us xs : List K} {j n s d : Nat}

theorem mark_two (jd : d ≤ j) (jn : j ≤ n) :
    ways n j * ways j d = ways n d * ways (n-d) (j-d) := by
  induction d generalizing j n with
  | zero =>
    rw [Nat.sub_zero,Nat.sub_zero,ways,ways,Rat.mul_one,Rat.one_mul]
  | succ d ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases n with
      | zero => omega
      | succ n =>
        have h := ih (j:=j) (n:=n) (by omega) (by omega)
        apply Rat.le_antisymm
        · apply Rat.le_of_mul_le_mul_left _ (s_pos d)
          have l := congrArg (fun a ↦ ((n+1:Nat):Rat)*a) h
          rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
          have a := mark j d
          have b := mark n j
          have c := mark n d
          have a' := congrArg (fun z ↦ z*ways (n+1) (j+1)) a
          have b' := congrArg (fun z ↦ z*ways j d) b
          have c' := congrArg (fun z ↦ z*ways (n-d) (j-d)) c
          grind
        · apply Rat.le_of_mul_le_mul_left _ (s_pos d)
          have l := congrArg (fun a ↦ ((n+1:Nat):Rat)*a) h
          rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
          have a' := congrArg (fun z ↦ z*ways (n+1) (j+1)) (mark j d)
          have b' := congrArg (fun z ↦ z*ways j d) (mark n j)
          have c' := congrArg (fun z ↦ z*ways (n-d) (j-d)) (mark n d)
          grind

theorem ways_le (n j : Nat) : ways n j ≤ big n := by
  induction n generalizing j with
  | zero =>
    cases j <;> rw [ways,big0] <;> grind
  | succ n ih =>
    cases j with
    | zero => rw [ways]; exact big_one _
    | succ j =>
      have a := ih j
      have b := ih (j+1)
      rw [ways,eq_exp,Rat.pow_succ,←eq_exp]
      grind

noncomputable def containing (xs : List K) (us : List K) (j : Nat) :=
  Mass.count (choices us j) (fun ys ↦ ind (xs ⊆ ys))

theorem too_short (nd : xs.Nodup) (h : j < xs.length) (us : List K) :
    containing xs us j = 0 := by
  unfold containing
  rw [←(Mass.count (choices us j)).zero]
  apply count_agree
  intro ys hy
  apply ind_off
  intro s
  have a := nd.length_le_of_subset s
  have b := (mem_choices.mp hy).2
  omega

theorem avoid_insert {i : K} (h : i ∉ xs) (ys : List K) :
    xs ⊆ i::ys ↔ xs ⊆ ys := by
  constructor
  · intro s a ha
    rcases List.mem_cons.mp (s ha) with e|e
    · subst a; contradiction
    exact e
  exact fun s a ha ↦ List.mem_cons_of_mem i (s ha)

theorem count_containing (nd : us.Nodup) (sub : xs.Sublist us)
    (h : xs.length ≤ j) :
    containing xs us j = ways (us.length-xs.length) (j-xs.length) := by
  induction sub generalizing j with
  | slnil =>
    cases j with
    | zero =>
      simp only [containing,choices,Mass.count_cons,Mass.count_nil,ind_on (List.Subset.refl _),
        Rat.add_zero,List.length_nil,Nat.sub_zero,ways]
    | succ j =>
      rw [containing,choices,Mass.count_nil,List.length_nil,Nat.sub_zero,Nat.sub_zero,ways]
  | @cons xs us i sub ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    have ne : i ∉ xs := fun m ↦ ni (sub.subset m)
    have l := sub.length_le
    cases j with
    | zero =>
      have e := List.length_eq_zero_iff.mp (show xs.length=0 by omega)
      subst xs
      rw [containing,choices,Mass.count_cons,ind_on (List.Subset.refl _),Mass.count_nil,
        Rat.add_zero,List.length_nil,Nat.sub_zero,ways]
    | succ j =>
      have a : containing xs (i::us) (j+1) =
          containing xs us (j+1) + containing xs us j := by
        simp only [containing,choices,count_join,count_map,avoid_insert ne]
      rw [a,ih nd h,List.length_cons,show us.length+1-xs.length = us.length-xs.length+1 by omega]
      by_cases e : xs.length ≤ j
      · rw [ih nd e,show j+1-xs.length=j-xs.length+1 by omega,ways]
      rw [too_short (sub.nodup nd) (by omega),show j+1-xs.length=0 by omega,
        ways,ways,Rat.add_zero]
  | @cons_cons xs us i sub ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    have ne : i ∉ xs := fun m ↦ ni (sub.subset m)
    cases j with
    | zero => simp at h
    | succ j =>
      have z : containing (i::xs) us (j+1) = 0 := by
        unfold containing
        rw [←(Mass.count (choices us (j+1))).zero]
        apply count_agree
        intro ys hy
        exact ind_off (fun a ↦ ni ((mem_choices.mp hy).1.subset (a List.mem_cons_self)))
      have u (ys : List K) : i::xs ⊆ i::ys ↔ xs ⊆ ys := by
        rw [List.cons_subset]
        simp [avoid_insert ne]
      have a : containing (i::xs) (i::us) (j+1) =
          containing (i::xs) us (j+1) + containing xs us j := by
        simp only [containing,choices,count_join,count_map,u]
      rw [a,z,Rat.zero_add,ih nd (by simpa using h),List.length_cons,List.length_cons,
        Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]

theorem inclusion_exact (nd : us.Nodup) (sub : xs.Sublist us)
    (dsmall : xs.length ≤ j) (jsmall : j ≤ us.length) :
    ways us.length xs.length * layer us j (fun ys ↦ ind (xs ⊆ ys)) =
      ways j xs.length := by
  rw [layer_eval jsmall,Rat.mul_comm _ ((ways _ _)⁻¹ * _),Rat.mul_assoc]
  change (ways us.length j)⁻¹ * (containing xs us j * ways us.length xs.length) = _
  rw [count_containing nd sub dsmall,Rat.mul_comm _ (ways us.length xs.length),
    ←mark_two dsmall jsmall,←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt (ways_pos jsmall)),
    Rat.one_mul]

theorem pair_price (h : 4*s ≤ n) :
    ways n s * ways n s ≤ ways n (2*s) * big (3*s) := by
  have a := compare_down (n:=n) (h:=n-s) (s:=s) (u:=1)
    (show n ≤ 2^1*(n-s-s) by omega) (by omega)
  rw [Nat.one_mul] at a
  have b := Rat.mul_le_mul_of_nonneg_left a (big_nn s)
  rw [cancel] at b
  have e := Rat.mul_le_mul_of_nonneg_left b (ways_nonneg n s)
  have f := mark_two (show s ≤ 2*s by omega) (show 2*s ≤ n by omega)
  rw [show 2*s-s=s by omega] at f
  have g := Rat.mul_le_mul_of_nonneg_left (ways_le (2*s) s)
    (Rat.mul_nonneg (ways_nonneg n (2*s)) (big_nn s))
  have z := congrArg (fun x ↦ x * big s) f
  rw [show 3*s = s+2*s by omega,←big_prod]
  grind

theorem inclusion_price (nd : us.Nodup) (sub : xs.Sublist us)
    (e : xs.length=2*s) (dsmall : 2*s ≤ j) (jsmall : 2*j ≤ us.length) :
    ways us.length s * ways us.length s * layer us j (fun ys ↦ ind (xs ⊆ ys)) ≤
      big (3*j) := by
  have a := inclusion_exact nd sub (by omega : xs.length ≤ j) (by omega)
  rw [e] at a
  have b := Rat.mul_le_mul_of_nonneg_right (pair_price (show 4*s ≤ us.length by omega))
    ((layer us j).nonneg (fun ys ↦ ind_pos (xs ⊆ ys)))
  have c := Rat.mul_le_mul_of_nonneg_left (ways_le j (2*s)) (big_nn (3*s))
  have d := congrArg (fun t ↦ big (3*s)*t) a
  have h := big_mono (show 3*s+j ≤ 3*j by omega)
  rw [←big_prod] at h
  grind

end Branching.Program.Information
