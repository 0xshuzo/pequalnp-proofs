import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170289 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14902073396996918476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [1, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
