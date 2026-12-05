import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141955 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18380314965578088211 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩], 9⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · rfl
  · dsimp only [C]
    decide
