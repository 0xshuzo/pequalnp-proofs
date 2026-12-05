import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149768 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746714510228914431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
