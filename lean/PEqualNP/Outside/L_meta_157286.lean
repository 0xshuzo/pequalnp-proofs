import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157286

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_157286

theorem PEqualNP.Outside.L_meta_157286 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216119899117103240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
