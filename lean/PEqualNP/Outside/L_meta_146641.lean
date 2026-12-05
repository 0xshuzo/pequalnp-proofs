import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146641

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 1]⟩,
        ⟨GateOp.and, [6, 0]⟩,
        ⟨GateOp.or, [7, 5]⟩,
        ⟨GateOp.and, [8, 4]⟩,
        ⟨GateOp.or, [7, 9]⟩,
        ⟨GateOp.and, [7, 8]⟩,
        ⟨GateOp.and, [10, 0]⟩,
        ⟨GateOp.not, [11]⟩,
        ⟨GateOp.and, [12, 13]⟩ ],
    output := 14 }

lemma circ_fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]

lemma circ_size : circ.size ≤ 9 := by decide

set_option maxRecDepth 10000000 in
lemma circ_eval : ∀ x : Fin 6 → Bool,
    circ.eval (List.ofFn x) =
      (fun x : Fin 6 → Bool =>
        (144678138029277184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_146641

theorem PEqualNP.Outside.L_meta_146641 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (144678138029277184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  exact ⟨PEqualNP.Outside.L_meta_146641.circ,
    PEqualNP.Outside.L_meta_146641.circ_fan,
    PEqualNP.Outside.L_meta_146641.circ_size,
    PEqualNP.Outside.L_meta_146641.circ_eval⟩
