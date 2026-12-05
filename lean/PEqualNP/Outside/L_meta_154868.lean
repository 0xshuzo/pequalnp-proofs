import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154868 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410856568221368448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
