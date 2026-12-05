import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166713

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [4, 2]⟩,
        ⟨GateOp.or, [4, 0]⟩,
        ⟨GateOp.and, [1, 3]⟩,
        ⟨GateOp.and, [4, 2]⟩,
        ⟨GateOp.and, [8, 7]⟩,
        ⟨GateOp.and, [6, 9]⟩,
        ⟨GateOp.or, [11, 10]⟩ ],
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
        (18226217229793396736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_166713

theorem PEqualNP.Outside.L_meta_166713 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226217229793396736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_166713.circ,
    PEqualNP.Outside.L_meta_166713.circ_fan,
    PEqualNP.Outside.L_meta_166713.circ_size,
    PEqualNP.Outside.L_meta_166713.circ_eval⟩
