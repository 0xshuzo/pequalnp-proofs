import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143417 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506321826814554866 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [6, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
