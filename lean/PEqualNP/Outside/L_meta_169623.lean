import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169623 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263505969512448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 1]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
