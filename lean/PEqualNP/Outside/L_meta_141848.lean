import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141848 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18080539539824880298 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 0]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
