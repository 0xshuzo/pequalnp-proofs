import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139786 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446708889337454591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
