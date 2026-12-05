import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166730

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 2]⟩,
        ⟨GateOp.or, [0, 6]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.or, [9, 10]⟩ ],
    output := 11 }

lemma circ_fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]

lemma circ_size : circ.size ≤ 6 := by decide

set_option maxRecDepth 10000000 in
lemma circ_eval : ∀ x : Fin 6 → Bool,
    circ.eval (List.ofFn x) =
      (fun x : Fin 6 → Bool =>
        (13889382724726225658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_166730

theorem PEqualNP.Outside.L_meta_166730 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889382724726225658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166730.circ,
    PEqualNP.Outside.L_meta_166730.circ_fan,
    PEqualNP.Outside.L_meta_166730.circ_size,
    PEqualNP.Outside.L_meta_166730.circ_eval⟩
