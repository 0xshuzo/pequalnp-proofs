import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155934

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [1, 8]⟩,
    ⟨.and, [3, 9]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 8]⟩], 13⟩

theorem fan : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 8192 in
theorem rows : ∀ a b c d e f : Bool,
    let x : Fin 6 → Bool := ![a, b, c, d, e, f]
    circuit.eval (List.ofFn x) = (14757394379358391296 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155934

theorem PEqualNP.Outside.L_meta_155934 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394379358391296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_155934.circuit, PEqualNP.Outside.L_meta_155934.fan, by decide, ?_⟩
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i
    fin_cases i <;> rfl
  have h := PEqualNP.Outside.L_meta_155934.rows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  change PEqualNP.Outside.L_meta_155934.circuit.eval (List.ofFn _) = _ at h
  simpa only [← hx] using h
