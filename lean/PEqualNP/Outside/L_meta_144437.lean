import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144437 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422724877122928640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
