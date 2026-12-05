import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165947

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.and, [2, 7]⟩,
        ⟨GateOp.or, [8, 3]⟩,
        ⟨GateOp.and, [1, 4]⟩,
        ⟨GateOp.or, [0, 10]⟩,
        ⟨GateOp.or, [9, 10]⟩,
        ⟨GateOp.and, [12, 11]⟩ ],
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
        (17216322396515772928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_165947

theorem PEqualNP.Outside.L_meta_165947 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216322396515772928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_165947.circ,
    PEqualNP.Outside.L_meta_165947.circ_fan,
    PEqualNP.Outside.L_meta_165947.circ_size,
    PEqualNP.Outside.L_meta_165947.circ_eval⟩
