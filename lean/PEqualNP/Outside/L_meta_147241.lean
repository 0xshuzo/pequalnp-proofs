import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147241

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_147241

theorem PEqualNP.Outside.L_meta_147241 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1594493450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
