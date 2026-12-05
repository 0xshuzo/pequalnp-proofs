import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170471

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [2, 0]⟩,
        ⟨GateOp.not, [1]⟩,
        ⟨GateOp.and, [6, 7]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [5, 4]⟩,
        ⟨GateOp.and, [9, 10]⟩,
        ⟨GateOp.and, [11, 5]⟩ ],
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
        (14829509148000911360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_170471

theorem PEqualNP.Outside.L_meta_170471 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829509148000911360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170471.circ,
    PEqualNP.Outside.L_meta_170471.circ_fan,
    PEqualNP.Outside.L_meta_170471.circ_size,
    PEqualNP.Outside.L_meta_170471.circ_eval⟩
