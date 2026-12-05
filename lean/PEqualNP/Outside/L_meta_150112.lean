import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150112 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892596651936768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
