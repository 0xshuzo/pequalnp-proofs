import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147610

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_147610

theorem PEqualNP.Outside.L_meta_147610 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6655295903797935356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
