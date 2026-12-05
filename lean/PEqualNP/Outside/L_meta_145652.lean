import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145652 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4415226381316 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
