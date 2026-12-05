import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142124 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814740796160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 9]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
