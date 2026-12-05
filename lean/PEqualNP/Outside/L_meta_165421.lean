import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165421 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014398509481983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
