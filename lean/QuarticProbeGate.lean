import QuarticProbeDraw

/-!
# Shared profile tests with a constant gap in the exponents
-/
namespace Branching.Program.Quartic.Probe
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open scoped Classical
variable {K Q : Type} {P : Parts K} {r : Nat}
  (D : Machine K Q) (ns : List Nat) (x : Bits K) (cs : List Bool)

def loc (c : Bool) := seen c (logs D x ns D.entry) cs

def sites (l : List (Point K)) :=
  l.map Prod.fst ++ l.map (fun i ↦ i.2.1) ++ l.map (fun i ↦ i.2.2)

theorem sites_length (l : List (Point K)) : (sites l).length = 3*l.length := by
  simp only [sites,List.length_map,List.length_append]
  omega

noncomputable def check (P : Parts K) (r : Nat) :=
  (full P.u (loc D ns x cs false) r && full P.y (loc D ns x cs true) r) &&
    full P.z (loc D ns x cs true) r

noncomputable def test (B : Nat) (l : List (Point K)) :=
  (accept B (gap (loc D ns x cs false) Prod.fst) l &&
    accept B (gap (loc D ns x cs true) (fun i ↦ i.2.1)) l) &&
    accept B (gap (loc D ns x cs true) (fun i ↦ i.2.2)) l

theorem same_test (l : List (Point K)) {y : Bits K}
    (h : sheet D (sites l) ns D.entry x = sheet D (sites l) ns D.entry y)
    (B : Nat) : test D ns x cs B l = test D ns y cs B l := by
  have z (c : Bool) (f : Point K → K) (hf : ∀ i ∈ l, f i ∈ sites l) :
      hits (gap (loc D ns x cs c) f) l = hits (gap (loc D ns y cs c) f) l := by
    apply hits_agree
    intro i hi
    exact decide_eq_decide.mpr (not_congr (same_seen (sites l) h c cs (hf i hi)))
  have u := z false Prod.fst (by intro i hi; simp [sites,List.mem_map_of_mem hi])
  have v := z true (fun i ↦ i.2.1) (by intro i hi; simp [sites,List.mem_map_of_mem hi])
  have w := z true (fun i ↦ i.2.2) (by intro i hi; simp [sites,List.mem_map_of_mem hi])
  simp only [test,accept,u,v,w]

theorem error (H : Pool P) (B : Nat)
    (hu : 2^(r+2) ≤ P.u.length) (hy : 2^(r+2) ≤ P.y.length)
    (hz : 2^(r+2) ≤ P.z.length) :
    (Three.draws (trials H) (length (r+3) B) fun l ↦
      loss (check D ns x cs P r) (test D ns x cs B l) (check D ns x cs P (r+7))) ≤
      3 * tiny B := by
  have k := sum_mono (sum_mono
      (one_arm H _ _ _ (prob_u H (loc D ns x cs false)) hu B)
      (one_arm H _ _ _ (prob_y H (loc D ns x cs true)) hy B))
    (one_arm H _ _ _ (prob_z H (loc D ns x cs true)) hz B)
  rw [← Mass.add,← Mass.add] at k
  rw [show 3*tiny B = tiny B+tiny B+tiny B by grind]
  exact Rat.le_trans ((Three.draws _ _).mono _ _ (fun _ ↦ three ..)) k

theorem eq_pass (L : Sizes P) (r : Nat) (hu : L.u = threshold P.u.length r)
    (hy : L.y = threshold P.y.length r) (hz : L.z = threshold P.z.length r) :
    check D ns x cs P r = pass D ns L x cs := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,pass,loc,full,Sizes.enough,hu,hy,hz,Bool.and_eq_true,decide_eq_true_eq]
  grind

end Branching.Program.Quartic.Probe
