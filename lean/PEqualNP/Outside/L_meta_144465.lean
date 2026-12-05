import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144465 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102528146640640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 6]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
