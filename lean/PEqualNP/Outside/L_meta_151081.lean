import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151081 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463629540720880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
