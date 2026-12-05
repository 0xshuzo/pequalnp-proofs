import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163288 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422801108503101440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
