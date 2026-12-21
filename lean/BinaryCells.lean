import ChargeRecovery
import CellAPI

/-! A single-symbol certificate of length s in the ordinary binary code
    puts the value among the last 2^s residues. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

open Reconstruction
variable {n q w : ℕ} [Fact q.Prime] {V : Type}

def binary (j : Fin n × Fin w) (x : ZMod q) := x.val.testBit j.2.val

abbrev tests (s : Finset (Fin n × Fin w)) (i : Fin n) := s.filter fun j ↦ j.1 = i

abbrev Rest (i : Fin n) := ↥((univ : Finset (Fin n)).erase i)

end Branching.Program.Paper.Encoded.Coding
end
