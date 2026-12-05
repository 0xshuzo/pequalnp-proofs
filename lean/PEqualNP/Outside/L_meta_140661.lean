import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140661 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388629420092040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 6]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
