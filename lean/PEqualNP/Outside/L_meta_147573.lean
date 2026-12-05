import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147573 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518914343973687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
