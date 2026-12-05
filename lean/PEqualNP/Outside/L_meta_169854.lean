import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169854 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3029279922503428618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 0]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
