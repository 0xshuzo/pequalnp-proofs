import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148839 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723553814194858 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
