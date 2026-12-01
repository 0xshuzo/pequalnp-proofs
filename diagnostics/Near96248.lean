import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_meta_96248.Near

open PEqualNP.UniformTemplate

def rules : List Rule :=
  [.prev 6, .E 1 2, .and 2 1, .lt 1 2, .prev 8, .and 5 4,
   .ex 1 6, .not 3, .ex 2 7, .or 8 9]

theorem grammar : rules.length = 10 ∧ WellFormed 2 true rules = true := by
  decide +kernel

def agreesExceptSingleEdge : Bool :=
  (List.range 4).all fun k =>
    let n := k + 1
    (List.range (2 ^ (n * (n - 1) / 2))).all fun m =>
      (n == 2 && m == 1) || (answer n 2 m rules == threeCol n m)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem agreesOnOther74 : agreesExceptSingleEdge = true := by
  decide +kernel

theorem twoVertexException : answer 2 2 1 rules = false ∧ threeCol 2 1 = true := by
  decide +kernel

end PEqualNP.Outside.L_meta_96248.Near
