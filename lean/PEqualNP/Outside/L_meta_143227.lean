import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143227 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427509951728167594 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 0]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
