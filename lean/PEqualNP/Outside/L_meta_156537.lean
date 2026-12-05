import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156537

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 0]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [8, 0]⟩,
        ⟨GateOp.and, [1, 9]⟩,
        ⟨GateOp.and, [10, 4]⟩ ],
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
        (9838113388348833792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_156537

theorem PEqualNP.Outside.L_meta_156537 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838113388348833792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156537.circ,
    PEqualNP.Outside.L_meta_156537.circ_fan,
    PEqualNP.Outside.L_meta_156537.circ_size,
    PEqualNP.Outside.L_meta_156537.circ_eval⟩
