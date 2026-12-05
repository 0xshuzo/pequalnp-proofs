import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169726 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432248666456326144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
