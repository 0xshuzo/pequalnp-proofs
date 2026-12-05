import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160101

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩,
    ⟨.and, [8, 1]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 8192 in
theorem rows : ∀ a b c d e f : Bool,
    let x : Fin 6 → Bool := ![a, b, c, d, e, f]
    circuit.eval (List.ofFn x) = (18446735243256791039 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_160101

theorem PEqualNP.Outside.L_meta_160101 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735243256791039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_160101.circuit, PEqualNP.Outside.L_meta_160101.fan, by decide, ?_⟩
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i
    fin_cases i <;> rfl
  have h := PEqualNP.Outside.L_meta_160101.rows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  change PEqualNP.Outside.L_meta_160101.circuit.eval (List.ofFn _) = _ at h
  simpa only [← hx] using h
