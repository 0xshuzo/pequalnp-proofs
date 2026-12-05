import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158927 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459002917917564960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
