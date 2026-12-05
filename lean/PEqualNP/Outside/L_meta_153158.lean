import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153158

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_153158

theorem PEqualNP.Outside.L_meta_153158 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641541520523262 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [2, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
