import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166627 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073624682495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [9, 2]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
