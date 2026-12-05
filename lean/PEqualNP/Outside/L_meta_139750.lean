import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139750 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222124651642880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 8]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
