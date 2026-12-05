import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144929 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52636623816032443 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [8, 7]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
