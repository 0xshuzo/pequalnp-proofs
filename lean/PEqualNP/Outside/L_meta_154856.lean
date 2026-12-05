import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154856 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062524867771890227 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [9, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
