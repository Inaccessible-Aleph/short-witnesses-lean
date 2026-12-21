import Endpoints
import PrimeComparison

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

open Branching.Program.Paper.Independent39

variable {n q w : ℕ} [Fact q.Prime] {I V : Type}

theorem local_sharp [Fintype I] (owner : I → Fin n) (code : I → ZMod q → Bool)
    (G : Graph I V) (T : ℕ) (h : 2 ≤ n) (p : n < q) :
    let enc := fun x : Vec n q ↦ fun j ↦ code j (x (owner j))
    (win G T enc:ℝ) ≤ min
      ((q:ℝ)*monomials (Fintype.card I) T + factor n q * (err G T enc:ℝ))
      ((q:ℝ)*2^n*monomials (Fintype.card I) T + ((3+√(5:ℝ))/2)*(err G T enc:ℝ)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have c := all_codes (sylvester q n) owner code G T (by simp [sylvester])
    (sylvester_mix (by omega))
  have b := golden_all_codes (sylvester q n) owner code G T (by simp [sylvester])
    (sylvester_mix (by omega))
  rw [ZMod.card,Fintype.card_fin,eWin,eErr] at b c
  exact le_min c b

theorem standard_sharp (G : Graph (Fin n × Fin w) V) (T : ℕ) (h : 2 ≤ n) (p : n < q)
    (width : w = Nat.clog 2 q) :
    (win G T (std (q:=q)):ℝ) ≤ min
      ((q:ℝ)*2^T * min ((harmonicSum q)^(n-1)) (2^n) + factor n q*(err G T (std (q:=q)):ℝ))
      ((q:ℝ)*2^(T+2*n) + ((3+√(5:ℝ))/2)*(err G T (std (q:=q)):ℝ)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have b := golden_digits (sylvester q n) G T (by simp [sylvester])
    (sylvester_mix (by omega)) (by rw [width]; exact Nat.le_pow_clog (by decide) _)
  rw [eWin,eErr] at b
  exact b

theorem last_zero (bhp : PrimeInterval) (δ : ℝ) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := lastPrime n
      ∃ _prime : Fact q.Prime, n < q ∧ q < 2*n ∧ Nat.clog 2 q = d+1 ∧
        ∀ (V : Type) (G : Graph (Fin n × Fin (d+1)) V) (T : ℕ),
          (T:ℝ) ≤ δ*(n*(d+1):ℕ) → (err G T (std (q:=q))) = 0 →
          (win G T (std (q:=q)):ℝ)/(pos (sylvester q n)).card ≤
            (2:ℝ)^(-((40/21)*(1-δ))*(n*(d+1):ℕ) + (3*(d+1:ℝ)+7*n+2)) := by
  filter_upwards [last_rate bhp δ ((40/21)*(1-δ))] with d r
  obtain ⟨pr,_,lo,hi,_,width,c⟩ := r
  refine ⟨pr,lo,hi,width,?_⟩
  intro V G T low z
  rw [min_self] at c
  have z' : (errors (sylvester (lastPrime (2^d)) (2^d)) Prod.fst binary G T).card = 0 := by
    rw [eErr]
    exact z
  have g := (c V G T low (by rw [z',Nat.cast_zero]; positivity)).2
  rw [eWin] at g
  exact g

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
