import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169512 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072266754048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 5]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
