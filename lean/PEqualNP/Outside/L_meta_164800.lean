import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164800

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [8, 7]⟩,
        ⟨GateOp.or, [9, 0]⟩,
        ⟨GateOp.or, [10, 3]⟩ ],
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
        (18422818696388607994 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_164800

theorem PEqualNP.Outside.L_meta_164800 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818696388607994 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_164800.circ,
    PEqualNP.Outside.L_meta_164800.circ_fan,
    PEqualNP.Outside.L_meta_164800.circ_size,
    PEqualNP.Outside.L_meta_164800.circ_eval⟩
