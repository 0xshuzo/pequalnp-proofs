import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147293

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_147293

theorem PEqualNP.Outside.L_meta_147293 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335600192000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
