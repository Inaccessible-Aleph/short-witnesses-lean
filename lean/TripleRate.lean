import TripleFinite
import RateTargets

namespace Branching.Program.Three
open Branching.TraceBias Branching.TraceBias.Cube

theorem sign_agree (b c : Bool) :
    Polar.sign b * Polar.sign c = 2 * (if b = c then 1 else 0) - 1 := by
  cases b <;> cases c <;> decide +kernel

end Branching.Program.Three
