import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151317 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900232523575022 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 6]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
