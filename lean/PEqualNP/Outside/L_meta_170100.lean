import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170100

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.not, [4]⟩,
        ⟨GateOp.and, [2, 7]⟩,
        ⟨GateOp.or, [8, 9]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.or, [11, 6]⟩ ],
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
        (18446674533085593792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_170100

theorem PEqualNP.Outside.L_meta_170100 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674533085593792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170100.circ,
    PEqualNP.Outside.L_meta_170100.circ_fan,
    PEqualNP.Outside.L_meta_170100.circ_size,
    PEqualNP.Outside.L_meta_170100.circ_eval⟩
