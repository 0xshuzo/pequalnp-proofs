import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158254 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17510192167874769664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [3, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
