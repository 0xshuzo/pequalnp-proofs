import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143583 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1431690717 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
