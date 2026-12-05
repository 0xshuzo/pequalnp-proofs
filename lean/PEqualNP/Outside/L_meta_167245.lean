import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167245 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388643735732175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 6]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
