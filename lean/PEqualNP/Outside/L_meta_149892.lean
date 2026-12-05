import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149892

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_149892

theorem PEqualNP.Outside.L_meta_149892 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966858845642001 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
