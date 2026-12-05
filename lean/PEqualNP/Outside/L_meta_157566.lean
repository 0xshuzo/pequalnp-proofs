import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157566 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738168129518240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 4]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
