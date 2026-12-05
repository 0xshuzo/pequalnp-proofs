import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155486

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_155486

theorem PEqualNP.Outside.L_meta_155486 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086452701835312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
