import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163360 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336676478798848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
