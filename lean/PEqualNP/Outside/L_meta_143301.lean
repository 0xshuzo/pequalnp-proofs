import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143301 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650250143378090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 7]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
