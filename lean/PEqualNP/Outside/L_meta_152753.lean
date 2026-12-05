import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152753

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 4]⟩,
        ⟨GateOp.or, [5, 6]⟩,
        ⟨GateOp.and, [7, 4]⟩,
        ⟨GateOp.or, [2, 8]⟩,
        ⟨GateOp.and, [1, 5]⟩,
        ⟨GateOp.or, [10, 9]⟩ ],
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
        (18446740762239234288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_152753

theorem PEqualNP.Outside.L_meta_152753 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740762239234288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152753.circ,
    PEqualNP.Outside.L_meta_152753.circ_fan,
    PEqualNP.Outside.L_meta_152753.circ_size,
    PEqualNP.Outside.L_meta_152753.circ_eval⟩
