import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152033

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_152033

theorem PEqualNP.Outside.L_meta_152033 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739654188203002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
