import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168986 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422724145550240256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
