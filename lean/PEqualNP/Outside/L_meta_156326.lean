import PEqualNP.Defs
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_meta_156326

open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_156326

theorem PEqualNP.Outside.L_meta_156326 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22518479178432624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨L_meta_156326.circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp [L_meta_156326.circuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · have h : ∀ a b c d e f : Bool, let v := ![a, b, c, d, e, f]
               L_meta_156326.circuit.eval (List.ofFn v) =
                 (22518479178432624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex v) := by
      decide +kernel
    intro x
    have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
      funext i
      fin_cases i <;> rfl
    exact hx ▸ h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
