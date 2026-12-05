import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165353

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [0]⟩,
        ⟨GateOp.or, [4, 3]⟩,
        ⟨GateOp.or, [6, 7]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.and, [8, 0]⟩,
        ⟨GateOp.or, [10, 9]⟩,
        ⟨GateOp.or, [11, 5]⟩ ],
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
        (18446744072564226867 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_165353

theorem PEqualNP.Outside.L_meta_165353 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072564226867 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_165353.circ,
    PEqualNP.Outside.L_meta_165353.circ_fan,
    PEqualNP.Outside.L_meta_165353.circ_size,
    PEqualNP.Outside.L_meta_165353.circ_eval⟩
