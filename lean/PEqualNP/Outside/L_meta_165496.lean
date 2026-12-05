import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165496

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.or, [6, 4]⟩,
        ⟨GateOp.or, [7, 1]⟩,
        ⟨GateOp.and, [3, 0]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.or, [10, 11]⟩,
        ⟨GateOp.and, [12, 0]⟩ ],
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
        (11529252578177065506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_165496

theorem PEqualNP.Outside.L_meta_165496 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529252578177065506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_165496.circ,
    PEqualNP.Outside.L_meta_165496.circ_fan,
    PEqualNP.Outside.L_meta_165496.circ_size,
    PEqualNP.Outside.L_meta_165496.circ_eval⟩
