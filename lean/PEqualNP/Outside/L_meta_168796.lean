import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168796 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158792977772772864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.and, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 3]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
