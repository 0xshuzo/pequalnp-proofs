import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156748

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_156748

theorem PEqualNP.Outside.L_meta_156748 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072267542826885280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [9, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
