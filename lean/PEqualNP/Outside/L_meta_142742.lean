import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142742 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441957903883239168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
