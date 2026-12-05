import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144777

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_144777

theorem PEqualNP.Outside.L_meta_144777 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18394108034009071564 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
