import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170700 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16208719976531554544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [5, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 2]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
