import PrefixFailure

/- Test Y = 0, then use the full exact evaluation as fallback. -/
noncomputable section
namespace Branching.Program.Paper.ZeroSlice
open Family Family.Formula Family.Canonical Example Witness TraceBias Real Filter
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N : ℕ}

def zeros (N : ℕ) : Word (Fin N) := (left N).map (fun i ↦ (i,false))

theorem length : (zeros N).length = N/5 := by
  rw [zeros,List.length_map,left,List.length_take,rest,List.length_drop,List.length_finRange]
  omega

theorem parity_false {I : Type} (s : List I) (f : I → Bool)
    (h : ∀ j ∈ s, f j = false) : parity s f = false := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [parity,h a (by simp),ih (fun j hj ↦ h j (by simp [hj])),Bool.false_xor]

theorem vanish (hn : 4096 ≤ N/5) {x : Bits (Fin N)}
    (hit : Fits x (zeros N)) : quartic N x = false := by
  rw [(quartic_degree hn).1,eval,Family.Formula.gates,Family.Formula.terms,parity_map,parity_cross]
  apply parity_false
  intro i hi
  have off : x i = false := hit (i,false) (by simp [zeros,hi])
  apply parity_false
  intro t _
  simp [gate,off]

theorem cover (E : Finset (Bits (Fin N))) (h : ∀ x, Fits x (zeros N) → x ∈ E) :
    2^N ≤ E.card * 2^(N/5) := by
  let clear (x : Bits (Fin N)) (i : Fin N) := if i ∈ left N then false else x i
  have ok (x : Bits (Fin N)) : clear x ∈ E := by
    apply h
    intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    simp [clear,hi]
  let enc (x : Bits (Fin N)) : ↥E × Bits (Fin (left N).length) :=
    (⟨clear x,ok x⟩,fun i ↦ x ((left N).get i))
  have inj : Function.Injective enc := by
    intro x y e
    funext i
    by_cases hi : i ∈ left N
    · obtain ⟨j,rfl⟩ := List.get_of_mem hi
      exact congrFun (congrArg Prod.snd e) j
    · have g : clear x = clear y := congrArg (fun t ↦ t.1.val) e
      simpa [clear,hi] using congrFun g i
  have card := Fintype.card_le_of_injective enc inj
  have size : (left N).length = N/5 := by simpa [zeros] using (length (N:=N))
  rw [Fintype.card_prod,Fintype.card_coe] at card
  simpa [Bits,size] using card

/-- The zero sign already rules out c = 1/5 at only floor(N/5) tests. -/
theorem boundary : ∀ᶠ N : ℕ in atTop,
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 32*N^4 ∧
      (∀ x, G.Accepts x ↔ quartic N x = false) ∧ (fiber N false).Nonempty ∧
      (2:ℝ)^(-((N:ℝ)/5)) <
        ((events (fun x ↦ quartic N x = false ∧ G.Short (N/5) x)).card:ℝ) /
          (fiber N false).card := by
  filter_upwards [dense_fibers,eventually_ge_atTop 20480] with N dense hn
  have big : 4096 ≤ N/5 := by omega
  let l := gates (Canonical.table N)
  let i : Fin N := ⟨0,by omega⟩
  let c := compile (zeros N) i l
  let G := graph c false
  have iden (x : Bits (Fin N)) : G.Accepts x ↔ quartic N x = false := by
    rw [(quartic_degree big).1 x]
    apply (computes x false (zeros N) i l).trans
    exact or_iff_right_of_imp (fun z ↦ ((quartic_degree big).1 x).symm.trans (vanish big z))
  refine ⟨Node c,inferInstance,G,rank,fun _ _ _ e ↦ dag e,?_,iden,(dense false).1,?_⟩
  · have ll : l.length ≤ N^4 := gate_bound _
    have nn : N ≤ N^4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < N)
        (by decide : 1 ≤ 4)
    have wl := length (N:=N)
    apply (program_size (zeros N) i l).trans
    omega
  · let E := events (fun x ↦ quartic N x = false ∧ G.Short (N/5) x)
    have lower : 2^N ≤ E.card * 2^(N/5) := by
      apply cover
      intro x z
      have short := quick x false (zeros N) i l z
      rw [length] at short
      simpa only [E,events,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro (vanish big z) short
    have strict : (fiber N false).card < 2^N := by
      obtain ⟨x,hx⟩ := (dense true).1
      have ne : x ∉ fiber N false := by simp [in_fiber.mp hx,in_fiber]
      have lt := Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.subset_univ (fiber N false)) |>.mpr ⟨x,Finset.mem_univ _,ne⟩)
      simpa [Bits] using lt
    have fr : ((N/5:ℕ):ℝ) ≤ (N:ℝ)/5 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<5)).mpr
      exact_mod_cast Nat.div_mul_le_self N 5
    apply lt_of_le_of_lt (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (neg_le_neg fr))
    apply (lt_div_iff₀ (by exact_mod_cast Finset.card_pos.mpr (dense false).1 :
      (0:ℝ) < (fiber N false).card)).mpr
    rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast,inv_mul_eq_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast strict.trans_le lower)
end Branching.Program.Paper.ZeroSlice
end

