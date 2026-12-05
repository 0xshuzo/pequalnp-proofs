import PEqualNP.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_158792 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57170313032703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [5, 3]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩
  refine ⟨C, ?_, by decide +kernel, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · have table : ∀ a b c d e f : Bool,
        C.eval [a, b, c, d, e, f] = (57170313032703 : ℕ).testBit
          (PEqualNP.MetaComplexity.tableIndex ![a, b, c, d, e, f]) := by
      decide +kernel
    intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
    exact table (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
