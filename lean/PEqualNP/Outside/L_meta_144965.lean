import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144965 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11596945993131622400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 5]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
