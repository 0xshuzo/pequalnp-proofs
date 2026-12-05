import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154071

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_154071

theorem PEqualNP.Outside.L_meta_154071 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743704342385920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
