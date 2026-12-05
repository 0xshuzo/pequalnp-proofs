import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153646 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3692726565998703360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
