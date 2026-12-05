import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142951 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230567993010355452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
