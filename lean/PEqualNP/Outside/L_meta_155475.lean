import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155475

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [1, 0]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.and, [2, 7]⟩,
        ⟨GateOp.or, [5, 8]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [11, 9]⟩ ],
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
        (8608630685310152816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_155475

theorem PEqualNP.Outside.L_meta_155475 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608630685310152816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155475.circ,
    PEqualNP.Outside.L_meta_155475.circ_fan,
    PEqualNP.Outside.L_meta_155475.circ_size,
    PEqualNP.Outside.L_meta_155475.circ_eval⟩
