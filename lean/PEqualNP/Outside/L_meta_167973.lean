import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167973 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948747482687602687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
