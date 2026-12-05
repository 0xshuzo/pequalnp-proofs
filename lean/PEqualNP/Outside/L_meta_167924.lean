import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167924 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920293627557021696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 7]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
