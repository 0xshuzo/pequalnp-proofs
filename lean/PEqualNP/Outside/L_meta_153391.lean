import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153391

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [5, 2]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.or, [7, 3]⟩,
        ⟨GateOp.and, [8, 4]⟩,
        ⟨GateOp.or, [1, 9]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.or, [12, 10]⟩ ],
    output := 13 }

lemma circ_fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]

lemma circ_size : circ.size ≤ 8 := by decide

set_option maxRecDepth 10000000 in
lemma circ_eval : ∀ x : Fin 6 → Bool,
    circ.eval (List.ofFn x) =
      (fun x : Fin 6 → Bool =>
        (18433176980691078348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_153391

theorem PEqualNP.Outside.L_meta_153391 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433176980691078348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_153391.circ,
    PEqualNP.Outside.L_meta_153391.circ_fan,
    PEqualNP.Outside.L_meta_153391.circ_size,
    PEqualNP.Outside.L_meta_153391.circ_eval⟩
