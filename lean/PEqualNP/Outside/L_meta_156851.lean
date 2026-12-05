import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156851 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266425361334271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
