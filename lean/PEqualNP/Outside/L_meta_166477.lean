import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166477 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322301465218816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
