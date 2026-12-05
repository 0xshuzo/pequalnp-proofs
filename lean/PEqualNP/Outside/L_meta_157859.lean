import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157859 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555060576496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
