import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164475 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230515216251027711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [3]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
