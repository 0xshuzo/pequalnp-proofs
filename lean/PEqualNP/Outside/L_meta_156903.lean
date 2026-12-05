import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156903 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650540779547374 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [9, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
