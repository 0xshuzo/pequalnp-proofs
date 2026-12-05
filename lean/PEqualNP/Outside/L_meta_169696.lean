import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169696

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [0]⟩,
        ⟨GateOp.and, [6, 2]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.and, [4, 8]⟩,
        ⟨GateOp.or, [9, 0]⟩,
        ⟨GateOp.and, [10, 3]⟩,
        ⟨GateOp.and, [11, 1]⟩ ],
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
        (10088212701240133632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_169696

theorem PEqualNP.Outside.L_meta_169696 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10088212701240133632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169696.circ,
    PEqualNP.Outside.L_meta_169696.circ_fan,
    PEqualNP.Outside.L_meta_169696.circ_size,
    PEqualNP.Outside.L_meta_169696.circ_eval⟩
