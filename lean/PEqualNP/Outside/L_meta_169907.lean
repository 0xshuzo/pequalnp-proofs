import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169907 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574985045494757239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
