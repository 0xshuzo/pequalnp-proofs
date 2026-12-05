import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171078 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4548423552103038751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.not, [1]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [6, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
