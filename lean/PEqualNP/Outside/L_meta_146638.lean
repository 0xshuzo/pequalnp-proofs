import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146638

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_146638

theorem PEqualNP.Outside.L_meta_146638 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740757994799875 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
