import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151083

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 1]⟩,
        ⟨GateOp.or, [6, 3]⟩,
        ⟨GateOp.and, [7, 5]⟩,
        ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.or, [6, 10]⟩,
        ⟨GateOp.and, [11, 9]⟩,
        ⟨GateOp.or, [12, 0]⟩ ],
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
        (16932033400384694954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_151083

theorem PEqualNP.Outside.L_meta_151083 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16932033400384694954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_151083.circ,
    PEqualNP.Outside.L_meta_151083.circ_fan,
    PEqualNP.Outside.L_meta_151083.circ_size,
    PEqualNP.Outside.L_meta_151083.circ_eval⟩
