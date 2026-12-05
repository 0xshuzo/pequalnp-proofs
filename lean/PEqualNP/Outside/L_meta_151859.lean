import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151859

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [0, 2]⟩,
        ⟨GateOp.and, [3, 6]⟩,
        ⟨GateOp.and, [7, 2]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [9, 1]⟩,
        ⟨GateOp.and, [10, 6]⟩,
        ⟨GateOp.or, [11, 4]⟩,
        ⟨GateOp.or, [12, 11]⟩ ],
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
        (18446463152783556736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_151859

theorem PEqualNP.Outside.L_meta_151859 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463152783556736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_151859.circ,
    PEqualNP.Outside.L_meta_151859.circ_fan,
    PEqualNP.Outside.L_meta_151859.circ_size,
    PEqualNP.Outside.L_meta_151859.circ_eval⟩
