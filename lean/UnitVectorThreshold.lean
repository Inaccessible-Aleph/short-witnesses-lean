import LinearCount
import WitnessTimeBounds

noncomputable section
namespace Branching.Program.LinearSlice
open Family Family.Formula Family.Canonical TraceBias Witness Real Filter
open scoped Classical
variable {N : ℕ}

/-- An exact graph with a set of fast inputs on either fiber. -/
theorem simple (hn : 4096 ≤ N/5) (b : Bool) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ (N/5)*(8192*N^6)+2 ∧
      (∀ x, G.Accepts x ↔ quartic N x = b) ∧ (fiber N b).Nonempty ∧
      (2:ℝ)^(-((N:ℝ)/5)) < ((Time.quick G b N).card:ℝ)/(fiber N b).card := by
  cases b with
  | false =>
    obtain ⟨Q,fq,G,ρ,d,size,eq,ne,low⟩ := ZeroSlice.finite_zero hn
    have f : 32*N^4 ≤ (N/5)*(8192*N^6)+2 := by
      have k : N^4 ≤ N^6 := Nat.pow_le_pow_right (by omega) (by decide)
      have t := Nat.le_mul_of_pos_left (8192*N^6) (show 0 < N/5 by omega)
      omega
    refine ⟨Q,fq,G,ρ,d,size.trans f,eq,ne,low.trans_le ?_⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    simp only [Time.quick,events,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    obtain ⟨ok,w,path,f,l⟩ := hx
    exact ⟨ok,w,path,f,l.trans (Nat.div_le_self _ _)⟩
  | true =>
    obtain ⟨Q,fq,G,ρ,d,size,eq,ne,h⟩ := one hn
    refine ⟨Q,fq,G,ρ,d,size,eq,ne,?_⟩
    have strict : (fiber N true).card < (Time.quick G true N).card * 2^(N/5) := by
      have t := Finset.card_pos.mpr ne
      omega
    have fr : ((N/5:ℕ):ℝ) ≤ (N:ℝ)/5 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<5)).mpr
      exact_mod_cast Nat.div_mul_le_self N 5
    apply lt_of_le_of_lt (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (neg_le_neg fr))
    apply (lt_div_iff₀ (by exact_mod_cast Finset.card_pos.mpr ne : (0:ℝ)<(fiber N true).card)).mpr
    rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast,inv_mul_eq_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast strict)

/-- A unit slice precludes a strict exponential tail with exponent at least one fifth. -/
theorem endpoint {u c : ℝ} (hc : 1/5 ≤ c) (hn : 4096 ≤ N/5) (hu : (N:ℝ) < u) (b : Bool) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ (N/5)*(8192*N^6) + 2 ∧
      (∀ x, G.Accepts x ↔ quartic N x = b) ∧ (fiber N b).Nonempty ∧
      (2:ℝ)^(-(c*N)) < ((Time.exceptions G b u).card:ℝ) / (fiber N b).card := by
  obtain ⟨Q,fq,G,ρ,d,size,eq,ne,l⟩ := simple hn b
  let E := Time.exceptions G b u
  have sub : Time.quick G b N ⊆ E := by
    intro x hx
    simp only [Time.quick,events,Finset.mem_filter,Finset.mem_univ,true_and] at hx
    obtain ⟨ok,w,path,f,le⟩ := hx
    have bad : ¬ (G.Accepts x ∧ ∀ v, G.Walk G.source v G.sink → Fits x v →
        u ≤ (v.length:ℝ)) := fun h ↦ (not_le_of_gt hu)
      ((h.2 w path f).trans (Nat.cast_le.mpr le))
    simpa only [E,Time.exceptions,events,Finset.mem_filter,Finset.mem_univ,true_and] using
      And.intro ok bad
  refine ⟨Q,fq,G,ρ,d,size,eq,ne,?_⟩
  have fr : (N:ℝ)/5 ≤ c*N := by
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) N)]
  apply lt_of_le_of_lt (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (neg_le_neg fr))
  exact l.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub))
    (by positivity))

/-- Unit slices at the earlier iterated logarithm deadline of endpoint. -/
theorem unit_vector_threshold {c : ℝ} (hc : 1/5 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ b : Bool,
      ∃ (Q : Type) (_fq : Fintype Q) (G : Graph (Fin n) Q) (ρ : Q → ℕ),
        (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ (n/5)*(8192*n^6) + 2 ∧
        (∀ x, G.Accepts x ↔ quartic n x = b) ∧ (fiber n b).Nonempty ∧
        (2:ℝ)^(-(c*n)) <
          WitnessEvents.count (fun x ↦ quartic n x = b ∧
            ¬ (G.Accepts x ∧ ∀ w, G.Walk G.source w G.sink → Fits x w →
              (n:ℝ)*(√(log (log n)) / log (log (log n)))/2^47 ≤ (w.length:ℝ))) /
          WitnessEvents.count (fun x ↦ quartic n x = b) := by
  filter_upwards [eventually_ge_atTop 20480,
    (SuperlinearTime.limit.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 140737488355328)]
    with n hn high
  intro b
  have a : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have u : (n:ℝ) < SuperlinearTime.atRate SuperlinearTime.ll n :=
    (lt_div_iff₀ (by norm_num : (0:ℝ)<140737488355328)).mpr
      (mul_lt_mul_of_pos_left high a)
  rw [show (2:ℝ)^47 = 140737488355328 by norm_num]
  exact endpoint hc (by omega) u b
end Branching.Program.LinearSlice
end

noncomputable section
namespace Branching.Program.SparseRows
open TraceBias TraceBias.Block Witness Witness.Graph Fast Family Family.Canonical
open Family.Formula UnitRow LinearSlice
open scoped Classical
variable {I A : Type} {N : ℕ} {c : Code I A} {b : Bool}

/-- An instruction may skip its query on the basis of the current registers. -/
inductive Step (c : Code I A) (b : Bool) : Node c → Option (I × Bool) → Node c → Prop
  | halt (h : [] ∈ c.tails.toFinset) (z : Reg A) (ok : z.1.1 = b) :
      Step c b (some (⟨[],h⟩,z)) none none
  | skip (o : Instr I A) (s : Code I A) (h : o::s ∈ c.tails.toFinset) (z : Reg A)
      (ok : o.stop z = true) :
      Step c b (some (⟨o::s,h⟩,z)) none (some (⟨s,Fast.next h⟩,o.step z false))
  | test (o : Instr I A) (s : Code I A) (h : o::s ∈ c.tails.toFinset) (z : Reg A)
      (ok : o.stop z = false) (e : Bool) :
      Step c b (some (⟨o::s,h⟩,z)) (some (o.index,e)) (some (⟨s,Fast.next h⟩,o.step z e))

/-- The final register tuple and the number of queries that were actually issued. -/
def run (x : Bits I) : Code I A → Reg A → Reg A × ℕ
  | [],z => (z,0)
  | o::s,z => if o.stop z then run x s (o.step z false) else
      let r := run x s (o.step z (x o.index))
      (r.1,r.2+1)

/-- Execute from the head of the code with cleared registers. -/
def start [Zero A] (c : Code I A) (b : Bool) : Graph I (Node c) :=
  ⟨Step c b,some (⟨c,own c⟩,(false,false),0,0),none⟩

/-- Every edge shortens the remaining code or moves to the sink. -/
theorem descending [Zero A] {a d : Node c} {l : Option (I × Bool)}
    (h : (start c b).edge a l d) : Fast.rank d < Fast.rank a := by
  change Step c b a l d at h
  cases h <;> simp [Fast.rank]

/-- For a fixed input each vertex has at most one enabled outgoing transition. -/
theorem deterministic [Zero A] (x : Bits I) {a d e : Node c} {l r : Option (I × Bool)}
    (h : (start c b).edge a l d) (j : (start c b).edge a r e)
    (hl : ∀ u ∈ l, x u.1 = u.2) (hr : ∀ u ∈ r, x u.1 = u.2) :
    l = r ∧ d = e := by
  change Step c b a l d at h
  change Step c b a r e at j
  cases h <;> cases j <;> simp_all

/-- The remaining computation has a given query count and reaches the desired answer. -/
def result (x : Bits I) (b : Bool) : Node c → ℕ → Prop
  | none,n => n = 0
  | some (s,z),n => (run x s.val z).1.1.1 = b ∧ (run x s.val z).2 = n

/-- Read an accepting walk backwards to recover its output and exact query count. -/
theorem backward [Zero A] {x : Bits I} {a d : Node c} {w : Word I}
    (p : (start c b).Walk a w d) (ok : Fits x w) (fin : d = none) :
    result x b a w.length := by
  induction p with
  | empty => subst_vars; rfl
  | @silent a t u w e _ ih =>
    have v := ih ok fin
    change Step c b a none t at e
    cases e with
    | halt h z r => exact ⟨r,v.symm⟩
    | skip o s h z st => simpa only [result,run,st,ite_true] using v
  | @query a t u w l e _ ih =>
    change Step c b a (some l) t at e
    cases e with
    | test o s h z st r =>
      have hr : x o.index = r := ok (o.index,r) (by simp)
      subst r
      have v := ih (fun i hi ↦ ok i (List.mem_cons_of_mem _ hi)) fin
      simp only [result] at v
      simp [result,run,st,v]

/-- Realize a successful execution by a matching walk of the same cost. -/
theorem forward [Zero A] (x : Bits I) (s : Code I A) (h : s ∈ c.tails.toFinset)
    (z : Reg A) (ok : (run x s z).1.1.1 = b) :
    ∃ w, (start c b).Walk (some (⟨s,h⟩,z)) w none ∧ Fits x w ∧ w.length = (run x s z).2 := by
  induction s generalizing z with
  | nil => exact ⟨[],.silent (Step.halt h z ok) (.empty _),by simp [Fits],rfl⟩
  | cons o s ih =>
    cases st : o.stop z with
    | true =>
      simp only [run,st,ite_true] at ok ⊢
      obtain ⟨w,p,f,q⟩ := ih (Fast.next h) _ ok
      exact ⟨w,.silent (Step.skip o s h z st) p,f,q⟩
    | false =>
      simp [run,st] at ok ⊢
      obtain ⟨w,p,f,q⟩ := ih (Fast.next h) _ ok
      exact ⟨(o.index,x o.index)::w,.query (Step.test o s h z st _) p,
        by simpa [Fits] using f,by simp [q]⟩

attribute [local instance] Canonical.irr Canonical.charTwo
/-- Suppress this instruction when the control bit is clear. -/
def conditional (o : Instr I A) : Instr I A :=
  ⟨o.index,fun z ↦ !z.1.2,fun z a ↦ if z.1.2 then o.step z a else z⟩

/-- A suppressed pass changes neither the registers nor the query count. -/
theorem skip_pass (x : Bits I) (s u : Code I A) (z : Reg A) (off : z.1.2 = false) :
    run x (s.map conditional ++ u) z = run x u z := by
  induction s with
  | nil => rfl
  | cons o s ih => simp [conditional,run,off,ih]

/-- An active pass has the ordinary semantics and charges every query. -/
theorem active_pass (x : Bits I) (s u : Code I A)
    (pres : ∀ o ∈ s, ∀ z a, (o.step z a).1 = z.1)
    (z : Reg A) (on : z.1.2 = true) :
    run x (s.map conditional ++ u) z =
      ((run x u (play x s z)).1,(run x u (play x s z)).2+s.length) := by
  induction s generalizing z with
  | nil => rfl
  | cons o s ih =>
    have r := ih (fun i hi ↦ pres i (List.mem_cons_of_mem _ hi)) (o.step z (x o.index))
      (by rw [pres o (by simp),on])
    simp [conditional,run,on,play,r,Nat.add_assoc]

/-- Load a row selector bit and reset the field accumulators. -/
def loadBit (i : Fin N) : Instr (Fin N) (R N) :=
  ⟨i,fun _ ↦ false,fun z a ↦ ((z.1.1,a),0,0)⟩

/-- Add the current trace contribution to the parity without issuing a query. -/
def commit (i : Fin N) : Instr (Fin N) (R N) :=
  ⟨i,fun _ ↦ true,fun z _ ↦
    ((z.1.1 ^^ hit (degree N) z.2.1 z.2.2,false),0,0)⟩

/-- The two scans for an active row. -/
def body (i : Fin N) : Code (Fin N) (R N) :=
  scan (table N).point i (rows N) [] (right N)

/-- Process the remaining row selectors in order. -/
def loop : List (Fin N) → Code (Fin N) (R N)
  | [] => []
  | i::s => loadBit i :: ((body i).map conditional ++ commit i :: loop s)

/-- A row scans exactly the coordinates outside the selector block. -/
theorem body_length (i : Fin N) : (body i).length = N-N/5 := by
  have a := scan_length i
  simp only [pass1,scan,List.length_append,List.length_map,left,rest,
    List.length_take,List.length_drop,List.length_finRange] at a
  simp only [body,scan,List.length_append,List.length_map,List.length_nil]
  omega

/-- Evaluate a suffix of the row loop from either initial parity. -/
theorem evaluate (x : Bits (Fin N)) (s : List (Fin N)) (a : Bool) :
    run x (loop s) ((a,false),0,0) =
      (((a ^^ parity s (fun i ↦ x i && row i x),false),0,0),
        s.length + (s.filter x).length * (N-N/5)) := by
  induction s generalizing a with
  | nil => simp [loop,run,parity]
  | cons i s ih =>
    have pres : ∀ o ∈ body i, ∀ z a, (o.step z a).1 = z.1 := by
      intro o ho
      simp only [body,scan,List.map_nil,List.nil_append,List.mem_append,List.mem_map] at ho
      rcases ho with ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩ <;> intros <;> rfl
    have u : play x (body i) ((a,true),0,0) =
        ((a,true),pole (table N).point i x (rows N),pole (table N).point i x (right N)) := by
      simp only [body,scan,List.map_nil,List.nil_append,play_append,sumU,sumZ,zero_add]
    cases h : x i with
    | false =>
      rw [loop,run]
      simp only [loadBit,h,Bool.false_eq_true,ite_false]
      rw [skip_pass _ _ _ _ rfl,run]
      simp [commit,ih,hit,tr_zero (periodic N),parity,h]
      omega
    | true =>
      rw [loop,run]
      simp only [loadBit,h,Bool.false_eq_true,ite_false]
      rw [active_pass _ _ _ pres _ rfl,u,body_length,run]
      simp [commit,ih,parity,h,row]
      ring

/-- Hamming weight of the selector block. -/
def weightY (x : Bits (Fin N)) := ((left N).filter x).length

/-- Length of the selector block. -/
theorem left_length (N : ℕ) : (left N).length = N/5 := by
  rw [left,List.length_take,rest,List.length_drop,List.length_finRange]
  omega

/-- Full output and exact input-dependent query cost on the canonical blocks. -/
theorem computation (hn : 4096 ≤ N/5) (x : Bits (Fin N)) :
    run x (loop (left N)) ((false,false),0,0) =
      (((quartic N x,false),0,0),N/5 + weightY x * (N-N/5)) := by
  simp only [evaluate,left_length,linear_Y hn,weightY,Bool.false_xor]

/-- Charge the instruction pointer and all register tuples. -/
theorem space (hn : 4096 ≤ N/5) [Fintype (R N)] :
    Fintype.card (Node (loop (left N))) ≤ 4096*N^4 := by
  have len (s : List (Fin N)) : (loop s).length = s.length*(N-N/5+2) := by
    induction s with
    | nil => simp [loop]
    | cons i s ih =>
      simp only [loop,List.length_cons,List.length_append,List.length_map,body_length,ih]
      ring
  have q : Fintype.card (R N) ≤ 16*N := by
    rw [← Nat.card_eq_fintype_card,Canonical.order_field]
    exact (room (show 5 ≤ N by omega)).trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
  have h : (loop (left N)).length+1 ≤ 2*N^2 := by
    rw [len,left_length]
    have t := Nat.mul_le_mul (Nat.div_le_self N 5) (show N-N/5+2 ≤ N by omega)
    nlinarith
  apply (capacity _).trans
  have t := Nat.mul_le_mul h (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left q 2))
  rw [show 2*N^2*(4*(16*N)^2) = 2048*N^4 by ring] at t
  have : 1 ≤ N^4 := Nat.one_le_pow _ _ (by omega)
  omega
/-- Size of the binary Hamming ball of radius r minus one after removing a pivot. -/
def ball (n r : ℕ) := ∑ j ∈ Finset.range r, (n-1).choose j

/-- Number the subsets avoiding one specified pivot. -/
theorem patterns {Y : Finset (Fin N)} (i : ↥Y) (r : ℕ) :
    ∃ f : Fin (ball Y.card r) → Finset (Fin N), Function.Injective f ∧
      ∀ a, f a ⊆ Y ∧ i.val ∉ f a ∧ (f a).card < r := by
  let S := (Finset.range r).biUnion (fun j ↦ (Y.erase i.val).powersetCard j)
  have c : S.card = ball Y.card r := by
    unfold S ball
    rw [Finset.card_biUnion]
    · simp [Finset.card_erase_of_mem i.property]
    intro a _ b _ ne
    refine Finset.disjoint_left.mpr fun z hz hz' ↦ ne ?_
    exact (Finset.mem_powersetCard.mp hz).2.symm.trans (Finset.mem_powersetCard.mp hz').2
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (↥S) = ball Y.card r by
    rwa [Fintype.card_coe])).symm
  refine ⟨fun a ↦ (e a).val,fun _ _ h ↦ e.injective (Subtype.ext h),?_⟩
  intro a
  obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp (e a).property
  obtain ⟨v,u⟩ := Finset.mem_powersetCard.mp h
  exact ⟨v.trans (Finset.erase_subset _ _),fun h ↦ Finset.notMem_erase _ _ (v h),
    u.trans_lt (Finset.mem_range.mp hj)⟩

/-- For a nonzero pivot the target and all the other bits determine its value. -/
theorem pivot_value (hn : 4096 ≤ N/5) {x y : Bits (Fin N)} (i : Fin N) (hi : i ∈ left N)
    (pivot : row i x = true) (eq : quartic N x = quartic N y)
    (off : ∀ k, k ≠ i → x k = y k) : x i = y i := by
  have e := independent x y (fun k h ↦ off _ (fun u ↦ h (u.symm ▸ hi)))
  have nd := (List.nodup_append.mp (List.nodup_append.mp (ANF.blocks N)).2.1).1
  have d := recover _ nd i hi (fun k ↦ x k && row k x) (fun k ↦ y k && row k y)
    (fun k hk ↦ by rw [off k hk,e k]) (by rw [← linear_Y hn,← linear_Y hn,eq])
  simpa [← e i,pivot] using d

/-- For any target already attained on this slice, the pivot can be set to attain it
again. On the zero slice the extra bit can be stored in the pivot itself. -/
theorem fill (hn : 4096 ≤ N/5) (x : Bits (Fin N)) (i : Fin N) (hi : i ∈ left N)
    (pivot : row i x = false → ∀ k ∈ left N, row k x = false)
    (P : Finset (Fin N)) (a : Bool) :
    ∃ y : Bits (Fin N), quartic N y = quartic N x ∧
      (∀ k, k ∉ left N → y k = x k) ∧
      (∀ k ∈ left N, k ≠ i → y k = decide (k ∈ P)) ∧ (row i x = false → y i = a) := by
  let z (t : Bool) (k : Fin N) := if k ∈ left N then if k=i then t else decide (k ∈ P) else x k
  have h t (k) (hk : k ∉ left N) : z t k = x k := by simp [z,hk]
  have eq t := independent (z t) x (h t)
  suffices ∃ t, quartic N (z t) = quartic N x ∧ (row i x = false → t = a) by
    obtain ⟨t,e,s⟩ := this
    exact ⟨z t,e,h t,fun k hk u ↦ by simp [z,hk,u],fun q ↦ by simp [z,hi,s q]⟩
  cases u : row i x with
  | false =>
    refine ⟨a,?_,fun _ ↦ rfl⟩
    rw [linear_Y hn,linear_Y hn]
    apply same_parity
    intro k hk
    simp [eq a k,pivot u k hk]
  | true =>
    have ne : quartic N (z false) ≠ quartic N (z true) := by
      intro e
      have v := pivot_value hn i hi ((eq false i).trans u) e
        (fun k hk ↦ by simp [z,hk])
      simp [z,hi] at v
    by_cases h : quartic N (z false) = quartic N x
    · exact ⟨false,h,by simp⟩
    exact ⟨true,by
      have bit (a b c : Bool) (v : a ≠ b) (w : a ≠ c) : b = c := by
        cases a <;> cases b <;> cases c <;> simp_all only [ne_eq,not_true_eq_false]
      exact bit _ _ _ ne h,by simp⟩

set_option maxHeartbeats 1600000 in
/-- On both fibers, inject a ball times the original fiber into the fast inputs times a Y-tag. -/
theorem fraction (hn : 4096 ≤ N/5) (b : Bool) (r : ℕ)
    (E : Finset (Bits (Fin N)))
    (fast : ∀ x, quartic N x = b → weightY x ≤ r → x ∈ E) :
    2*ball (N/5) r*(fiber N b).card ≤ E.card * 2^(N/5) := by
  let Y := (left N).toFinset
  have nd := (List.nodup_append.mp (List.nodup_append.mp (ANF.blocks N)).2.1).1
  have len : Y.card = N/5 := (List.toFinset_card_of_nodup nd).trans (left_length N)
  have ne : Y.Nonempty := Finset.card_pos.mp (by omega)
  have mem (i : ↥Y) : i.val ∈ left N := List.mem_toFinset.mp i.property
  let idx (f : Fin N → Bool) : ↥Y := if h : ∃ i : ↥Y, f i.val = true then h.choose
      else ⟨ne.choose,ne.choose_spec⟩
  let X := ↥(fiber N b)
  let g (x : X) (i : Fin N) := row i x.val
  let pivot (x : X) := idx (g x)
  have pref (x : X) (off : row (pivot x).val x.val = false) (k : Fin N) (hk : k ∈ left N) :
      row k x.val = false := by
    by_contra no
    have h : ∃ i : ↥Y, g x i.val = true :=
      ⟨⟨k,List.mem_toFinset.mpr hk⟩,Bool.eq_true_of_not_eq_false no⟩
    change g x (idx (g x)).val = false at off
    rw [show idx (g x) = h.choose by simp only [idx,h,dite_true],h.choose_spec] at off
    contradiction
  choose f inj fp using (fun i : ↥Y ↦ patterns i r)
  choose y val out setbit keep using (fun (x : X) (t : Fin (ball Y.card r)) (a : Bool) ↦
    fill hn x.val (pivot x).val (mem _) (pref x) (f (pivot x) t) a)
  have ok (x : X) : quartic N x.val = b := in_fiber.mp x.property
  have yes x t a : y x t a ∈ E := by
    apply fast _ ((val x t a).trans (ok x))
    unfold weightY
    rw [← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
    apply le_trans (b:= (insert (pivot x).val (f (pivot x) t)).card)
    · apply Finset.card_le_card
      intro k hk
      obtain ⟨m,v⟩ := Finset.mem_filter.mp hk
      by_cases e : k = (pivot x).val
      · simp [e]
      rw [setbit x t a k (List.mem_toFinset.mp m) e] at v
      exact Finset.mem_insert_of_mem (of_decide_eq_true v)
    exact (Finset.card_insert_le _ _).trans (fp _ _).2.2
  let tag (x : X) (a : Bool) (k : ↥Y) :=
    if k = pivot x ∧ g x k.val = true then a else x.val k.val
  let enc (z : Bool × Fin (ball Y.card r) × X) : ↥E × Bits (↥Y) :=
    (⟨y z.2.2 z.2.1 z.1,yes _ _ _⟩,tag z.2.2 z.1)
  have unique : Function.Injective enc := by
    rintro ⟨a,t,x⟩ ⟨d,u,z⟩ h
    have e : y x t a = y z u d := congrArg (fun q ↦ q.1.val) h
    have w : tag x a = tag z d := congrArg Prod.snd h
    have outside k (hk : k ∉ left N) : x.val k = z.val k :=
      (out x t a k hk).symm.trans ((congrFun e k).trans (out z u d k hk))
    have roweq : g x = g z := funext (independent x.val z.val outside)
    have same : pivot x = pivot z := congrArg idx roweq
    have bits k (hk : k ≠ (pivot x).val) : x.val k = z.val k := by
      by_cases m : k ∈ left N
      · let j : ↥Y := ⟨k,List.mem_toFinset.mpr m⟩
        have diff : j ≠ pivot x := fun r ↦ hk (congrArg Subtype.val r)
        simpa [tag,← same,diff,j] using congrFun w j
      exact outside k m
    have cold := congrFun w (pivot x)
    simp only [tag,← same,← roweq] at cold
    have pair : a = d ∧ x.val (pivot x).val = z.val (pivot x).val := by
      cases hot : g x (pivot x).val with
      | true =>
        exact ⟨by simpa [hot] using cold,
          pivot_value hn _ (mem _) hot ((ok x).trans (ok z).symm) bits⟩
      | false =>
        refine ⟨?_,by simpa [hot] using cold⟩
        have m : g z (pivot z).val = false := by rwa [← same,← roweq]
        rw [← keep x t a hot,← keep z u d m,same,e]
    have ex : x = z := Subtype.ext (funext fun k ↦ by
      by_cases h : k = (pivot x).val
      · exact h.symm ▸ pair.2
      exact bits k h)
    subst z
    have sub (v : Fin (ball Y.card r)) k (h : k ∈ f (pivot x) v) :
        k ∈ left N ∧ k ≠ (pivot x).val :=
      ⟨List.mem_toFinset.mp ((fp _ _).1 h),fun he ↦ (fp _ _).2.1 (he ▸ h)⟩
    have tu : t = u := by
      apply inj (pivot x)
      ext k
      by_cases m : k ∈ left N ∧ k ≠ (pivot x).val
      · have v := congrFun e k
        rw [setbit x t a k m.1 m.2,setbit x u d k m.1 m.2] at v
        simpa using v
      exact iff_of_false (mt (sub t k) m) (mt (sub u k) m)
    exact Prod.ext pair.1 (Prod.ext tu rfl)
  have c := Fintype.card_le_of_injective enc unique
  simpa [X,Bits,Fintype.card_fun,len,mul_assoc] using c

/-- A single deterministic DAG for each target, with its exact input-dependent cost
and simultaneous conditional counting bounds for every radius. -/
theorem sparse_evaluator (hn : 4096 ≤ N/5) (b : Bool) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 4096*N^4 ∧
      (∀ (x : Bits (Fin N)) a d e l r, G.edge a l d → G.edge a r e →
        (∀ u ∈ l, x u.1 = u.2) → (∀ u ∈ r, x u.1 = u.2) → l = r ∧ d = e) ∧
      (∀ x, G.Accepts x ↔ quartic N x = b) ∧
      (∀ x T, G.Short T x ↔ quartic N x = b ∧ N/5 + weightY x * (N-N/5) ≤ T) ∧
      (fiber N b).Nonempty ∧
      ∀ r, 2*ball (N/5) r*(fiber N b).card ≤
        (Time.quick G b (N/5+r*(N-N/5))).card * 2^(N/5) := by
  let : _root_.Finite (R N) :=
    Finite.of_injective (Canonical.ordered N).equivFun (Canonical.ordered N).equivFun.injective
  let := Fintype.ofFinite (R N)
  let G := start (loop (left N)) b
  have test (x : Bits (Fin N)) (w : Word (Fin N)) (p : G.Walk G.source w G.sink)
      (f : Fits x w) : quartic N x = b ∧ N/5 + weightY x * (N-N/5) = w.length := by
    have v := backward p f rfl
    change (run x (loop (left N)) ((false,false),0,0)).1.1.1 = b ∧
      (run x (loop (left N)) ((false,false),0,0)).2 = w.length at v
    rwa [computation hn] at v
  have exists_path x (e : quartic N x = b) : ∃ w, G.Walk G.source w G.sink ∧ Fits x w ∧
      w.length = N/5 + weightY x * (N-N/5) := by
    have v := forward (b:=b) x _ (own (loop (left N))) ((false,false),0,0)
      (by rw [computation hn]; exact e)
    rwa [computation hn] at v
  have correct (x : Bits (Fin N)) (T : ℕ) :
      G.Short T x ↔ quartic N x = b ∧ N/5 + weightY x * (N-N/5) ≤ T := by
    constructor
    · rintro ⟨w,p,f,h⟩
      exact ⟨(test x w p f).1,(test x w p f).2.trans_le h⟩
    · rintro ⟨e,h⟩
      obtain ⟨w,p,f,len⟩ := exists_path x e
      exact ⟨w,p,f,len.trans_le h⟩
  obtain ⟨_,_,_,_,_,_,_,ne,_⟩ := LinearSlice.simple hn b
  refine ⟨_,inferInstance,G,Fast.rank,fun _ _ _ ↦ descending,space hn,
    fun x _ _ _ _ _ ↦ deterministic x,?_,correct,ne,?_⟩
  · intro x
    constructor
    · rintro ⟨w,p,f⟩
      exact (test x w p f).1
    · intro e
      obtain ⟨w,p,f,_⟩ := exists_path x e
      exact ⟨w,p,f⟩
  · intro r
    apply fraction hn
    intro x e h
    have v := (correct x (N/5+r*(N-N/5))).mpr
      ⟨e,Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _⟩
    simpa only [Time.quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro e v

end Branching.Program.SparseRows
end

noncomputable section
namespace Branching.Program.SparseRows
open TraceBias TraceBias.Block Witness Witness.Graph Fast Family Family.Canonical
open Family.Formula UnitRow LinearSlice Finset
open scoped Classical
variable {N : ℕ}

/-- The support of the row-selector block of an input. -/
def supportY (x : Bits (Fin N)) := (left N).toFinset.filter (fun i ↦ x i = true)

/-- Counting the selected rows agrees with the counter in the evaluator. -/
theorem row_weight (x : Bits (Fin N)) : (supportY x).card = weightY x := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp (ANF.blocks N)).2.1).1
  unfold supportY weightY
  rw [← List.toFinset_card_of_nodup (nd.filter x)]
  congr 1
  ext i
  simp

/-- All inputs with a prescribed row support. -/
def layer (N : ℕ) (A : Finset (Fin N)) :=
  (Finset.univ : Finset (Bits (Fin N))).filter (fun x ↦ supportY x = A)

/-- The exterior assignment parametrizes each row support without multiplicity. -/
theorem layer_card (A : Finset (Fin N)) (sub : A ⊆ (left N).toFinset) :
    (layer N A).card = 2^(N-N/5) := by
  let Y := (left N).toFinset
  let Z := (univ : Finset (Fin N)) \ Y
  have nd := (List.nodup_append.mp (List.nodup_append.mp (ANF.blocks N)).2.1).1
  have len : Y.card = N/5 := (List.toFinset_card_of_nodup nd).trans (left_length N)
  have z : Z.card = N-N/5 := by simp [Z,card_sdiff_of_subset,len]
  let f : ↥(layer N A) → (↥Z → Bool) := fun x i ↦ x.val i.val
  have eq (x : ↥(layer N A)) : supportY x.val = A :=
    (mem_filter.mp x.property).2
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      apply Subtype.ext
      funext i
      by_cases h : i ∈ Y
      · have a : i ∈ supportY x.val ↔ i ∈ supportY y.val := by rw [eq,eq]
        change i ∈ (left N).toFinset at h
        simp only [supportY,mem_filter,h,true_and] at a
        exact Bool.eq_iff_iff.mpr a
      exact congrFun e ⟨i,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
    · intro y
      let x := fun i ↦ if h : i ∈ Z then y ⟨i,h⟩ else decide (i ∈ A)
      have hx : supportY x = A := by
        ext i
        by_cases h : i ∈ Y
        · have u : i ∉ Z := fun e ↦ (mem_sdiff.mp e).2 h
          simp only [supportY,mem_filter,show i ∈ (left N).toFinset from h,
            true_and,x,dite_eq_right u,decide_eq_true_eq]
        have a : i ∉ A := fun p ↦ h (sub p)
        exact iff_of_false (fun p ↦ h (mem_filter.mp p).1) a
      refine ⟨⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,?_⟩
      funext i
      simp only [f,x,dite_eq_left i.property]
  have e := Fintype.card_congr (Equiv.ofBijective f bij)
  simpa [Fintype.card_fun,z] using e

/-- Possible supports with at most r rows. -/
def supports (N r : ℕ) :=
  (Finset.range (r+1)).biUnion (fun j ↦ (left N).toFinset.powersetCard j)

/-- All Hamming weights, including zero, occur in the exact count. -/
theorem supports_card (N r : ℕ) :
    (supports N r).card = ∑ j ∈ range (r+1), (N/5).choose j := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp (ANF.blocks N)).2.1).1
  unfold supports
  rw [card_biUnion]
  · simp only [card_powersetCard,List.toFinset_card_of_nodup nd,left_length]
  intro a _ b _ ne
  refine disjoint_left.mpr fun z hz hz' ↦ ne ?_
  exact (mem_powersetCard.mp hz).2.symm.trans (mem_powersetCard.mp hz').2

/-- Discrepancy for a fixed row support, with the sign chosen for target b. -/
def imbalance (b : Bool) (A : Finset (Fin N)) : ℝ :=
  2 * (((layer N A).filter fun x ↦ quartic N x = b).card : ℝ) / 2^(N-N/5) - 1

/-- The exact time law yields an identity for the joint count at every radius. -/
theorem early_count {Q : Type} (G : Graph (Fin N) Q) (hn : 4096 ≤ N/5)
    (b : Bool) (r : ℕ) (time : ∀ x T, G.Short T x ↔
      quartic N x = b ∧ N/5 + weightY x * (N-N/5) ≤ T) :
    2 * ((Time.quick G b (N/5+r*(N-N/5))).card:ℝ) / 2^(N-N/5) =
      (∑ j ∈ range (r+1), ((N/5).choose j : ℝ)) +
        ∑ A ∈ supports N r, imbalance b A := by
  let S := supports N r
  let L := fun A ↦ (layer N A).filter (fun x ↦ quartic N x = b)
  have a : Time.quick G b (N/5+r*(N-N/5)) = S.biUnion L := by
    ext x
    simp only [Time.quick,events,mem_filter,mem_univ,true_and,time,
      Nat.add_le_add_iff_left,Nat.mul_le_mul_right_iff (show 0 < N-N/5 by omega),
      mem_biUnion,L,layer]
    constructor
    · rintro ⟨e,_,w⟩
      refine ⟨supportY x,?_,rfl,e⟩
      exact mem_biUnion.mpr ⟨weightY x,mem_range.mpr (by omega),mem_powersetCard.mpr
        ⟨filter_subset _ _,row_weight x⟩⟩
    rintro ⟨A,h,hx,e⟩
    obtain ⟨j,u,v⟩ := mem_biUnion.mp h
    have m := (mem_powersetCard.mp v).2
    rw [← hx,row_weight] at m
    exact ⟨e,e,by have := mem_range.mp u; omega⟩
  have disj : (S : Set (Finset (Fin N))).PairwiseDisjoint L := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hx hy
    have u : supportY x = i := (mem_filter.mp (mem_filter.mp hx).1).2
    have v : supportY x = j := (mem_filter.mp (mem_filter.mp hy).1).2
    exact ne (u.symm.trans v)
  rw [a,card_biUnion disj,Nat.cast_sum]
  have size : (S.card:ℝ) = ∑ j ∈ range (r+1), ((N/5).choose j : ℝ) := by
    rw [← Nat.cast_sum,supports_card]
  rw [←size]
  unfold imbalance
  rw [sum_sub_distrib,← sum_div,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  change _ = (S.card:ℝ) + (2*(∑ A ∈ S, ((L A).card:ℝ)) / 2^(N-N/5) - S.card)
  ring


/-- Sum the errors of the support slices before taking a ratio of counts. -/
theorem slice_sum (b : Bool) (r : ℕ) {q : ℝ} (qpos : 0 < q) (nq : (N/5:ℕ) ≤ q)
    (small : ∀ A ∈ supports N r, |imbalance b A| ≤ 256*(3/q)^A.card) :
    |∑ A ∈ supports N r, imbalance b A| ≤ 256 * Real.exp 3 := by
  let Y := (left N).toFinset
  have nd := (List.nodup_append.mp (List.nodup_append.mp (ANF.blocks N)).2.1).1
  have len : Y.card = N/5 := (List.toFinset_card_of_nodup nd).trans (left_length N)
  have sub : supports N r ⊆ Y.powerset := by
    intro A h
    obtain ⟨_,_,u⟩ := mem_biUnion.mp h
    exact mem_powerset.mpr (mem_powersetCard.mp u).1
  have first := (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum small)
  rw [← Finset.mul_sum] at first
  apply first.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ by positivity)) ?_
  have e : ∑ A ∈ Y.powerset, (3/q)^A.card = (3/q + 1)^Y.card := by
    have h : (∏ _i ∈ Y, (3/q + 1)) = ∑ t ∈ Y.powerset, ∏ _i ∈ t, (3/q) :=
      Finset.prod_add_one Y
    simpa only [prod_const] using h.symm
  rw [e,len]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ qpos]
  linarith

/-- Normalization by a fiber of relative density (1+e)/2. -/
theorem normalized {m h e C δ : ℝ} (mp : 0 ≤ m) (err : |e| ≤ δ) (half : δ ≤ 1/2)
    (joint : |h-m| ≤ C) :
    |h/(1+e)-m| ≤ 2*(C+m*δ) := by
  obtain ⟨a,b⟩ := abs_le.mp err
  have p : 0 < 1+e := by linarith
  have v : |h/(1+e)-m| = |(h-m)-m*e|/(1+e) := by
    rw [← abs_of_pos p,← abs_div]
    congr 1
    rw [abs_of_pos p]
    field_simp
    ring
  rw [v]
  apply (div_le_iff₀ p).mpr
  have u := abs_sub (h-m) (m*e)
  rw [abs_mul,abs_of_nonneg mp] at u
  have n := (abs_nonneg _).trans joint
  have l : 0 ≤ δ := (abs_nonneg _).trans err
  linarith only [u,joint,mul_le_mul_of_nonneg_left err mp,
    mul_le_mul_of_nonneg_left (show 1/2 ≤ 1+e by linarith)
      (show 0 ≤ C+m*δ by positivity)]

/-- Combine the exact counting identity with a bound for the total
    slice discrepancy. No independence assumption on the graph is used. -/
theorem early_ratio {Q : Type} (G : Graph (Fin N) Q) (hn : 4096 ≤ N/5)
    (b : Bool) (r : ℕ) (time : ∀ x T, G.Short T x ↔
      quartic N x = b ∧ N/5 + weightY x * (N-N/5) ≤ T)
    {δ C : ℝ} (half : δ ≤ 1/2)
    (balance : |2*((fiber N b).card:ℝ)/2^N-1| ≤ δ)
    (err : |∑ A ∈ supports N r, imbalance b A| ≤ C) :
    |(2:ℝ)^(N/5) * (Time.quick G b (N/5+r*(N-N/5))).card / (fiber N b).card -
       (supports N r).card| ≤ 2*(C+(supports N r).card*δ) := by
  let h := ((Time.quick G b (N/5+r*(N-N/5))).card:ℝ)
  have a : |2*h / 2^(N-N/5) - (supports N r).card| ≤ C := by
    have v := early_count G hn b r time
    rw [← Nat.cast_sum,← supports_card] at v
    unfold h
    rwa [v,add_sub_cancel_left]
  have u := normalized (Nat.cast_nonneg (supports N r).card) balance half a
  refine le_trans (le_of_eq ?_) u
  congr 2
  rw [show 1+(2*((fiber N b).card:ℝ)/2^N-1)=2*((fiber N b).card:ℝ)/2^N by ring,
    div_div_eq_mul_div,div_mul_eq_mul_div]
  have j : (2:ℝ)^N = 2^(N-N/5)*2^(N/5) := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  rw [j]
  unfold h
  field_simp

end Branching.Program.SparseRows
end
