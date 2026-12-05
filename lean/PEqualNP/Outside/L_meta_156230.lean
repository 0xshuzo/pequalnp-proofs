import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156230 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322350390886207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
