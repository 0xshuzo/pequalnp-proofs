import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167969 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521880340398095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
