import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154808

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_154808

theorem PEqualNP.Outside.L_meta_154808 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445243218862451450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
