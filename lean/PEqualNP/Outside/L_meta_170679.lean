import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170679

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [4, 1]⟩,
        ⟨GateOp.and, [6, 2]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.and, [8, 1]⟩,
        ⟨GateOp.and, [9, 4]⟩,
        ⟨GateOp.or, [10, 0]⟩,
        ⟨GateOp.not, [11]⟩ ],
    output := 12 }

lemma circ_fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]

lemma circ_size : circ.size ≤ 7 := by decide

set_option maxRecDepth 10000000 in
lemma circ_eval : ∀ x : Fin 6 → Bool,
    circ.eval (List.ofFn x) =
      (fun x : Fin 6 → Bool =>
        (1230983897002890581 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_170679

theorem PEqualNP.Outside.L_meta_170679 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230983897002890581 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170679.circ,
    PEqualNP.Outside.L_meta_170679.circ_fan,
    PEqualNP.Outside.L_meta_170679.circ_size,
    PEqualNP.Outside.L_meta_170679.circ_eval⟩
