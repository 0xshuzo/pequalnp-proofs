import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146281

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.and, [7, 2]⟩,
        ⟨GateOp.or, [8, 3]⟩,
        ⟨GateOp.or, [9, 0]⟩,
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
        (18427040829630185472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_146281

theorem PEqualNP.Outside.L_meta_146281 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427040829630185472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_146281.circ,
    PEqualNP.Outside.L_meta_146281.circ_fan,
    PEqualNP.Outside.L_meta_146281.circ_size,
    PEqualNP.Outside.L_meta_146281.circ_eval⟩
