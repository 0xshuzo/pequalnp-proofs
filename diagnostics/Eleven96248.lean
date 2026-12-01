import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_meta_96248.Eleven

open PEqualNP.UniformTemplate

def rules : List Rule :=
  [.E 1 2, .eq 1 2, .or 1 2, .prev 11, .prev 4, .prev 5,
   .prev 6, .and 3 7, .not 8, .ex 1 9, .ex 2 10]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eleven : rules.length = 11 ∧ WellFormed 2 false rules = true ∧
    rightTo 4 2 rules = true := by
  decide +kernel

end PEqualNP.Outside.L_meta_96248.Eleven
