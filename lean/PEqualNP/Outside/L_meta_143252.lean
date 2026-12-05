import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143252 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3368601800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
