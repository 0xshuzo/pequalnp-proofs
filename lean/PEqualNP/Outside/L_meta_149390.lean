import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149390

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 1]⟩,
        ⟨GateOp.not, [6]⟩,
        ⟨GateOp.and, [7, 4]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [9, 8]⟩ ],
    output := 10 }

lemma circ_fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]

lemma circ_size : circ.size ≤ 5 := by decide

set_option maxRecDepth 10000000 in
lemma circ_eval : ∀ x : Fin 6 → Bool,
    circ.eval (List.ofFn x) =
      (fun x : Fin 6 → Bool =>
        (4557361352217198591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_149390

theorem PEqualNP.Outside.L_meta_149390 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557361352217198591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_149390.circ,
    PEqualNP.Outside.L_meta_149390.circ_fan,
    PEqualNP.Outside.L_meta_149390.circ_size,
    PEqualNP.Outside.L_meta_149390.circ_eval⟩
