import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145873 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689423874735699831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
