import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154318 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446181128049917952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 4]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
