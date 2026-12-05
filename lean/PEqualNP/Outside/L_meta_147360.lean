import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147360

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_147360

theorem PEqualNP.Outside.L_meta_147360 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289037498793525248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [4, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
