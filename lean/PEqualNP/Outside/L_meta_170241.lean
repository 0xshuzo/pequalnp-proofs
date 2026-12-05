import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170241

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_170241

theorem PEqualNP.Outside.L_meta_170241 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70932776680688892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
