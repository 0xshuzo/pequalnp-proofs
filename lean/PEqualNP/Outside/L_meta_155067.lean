import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155067

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_155067

theorem PEqualNP.Outside.L_meta_155067 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086456188336810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
