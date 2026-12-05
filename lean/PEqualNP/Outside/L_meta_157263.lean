import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157263

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [4]⟩,
        ⟨GateOp.not, [5]⟩,
        ⟨GateOp.or, [0, 7]⟩,
        ⟨GateOp.and, [6, 3]⟩,
        ⟨GateOp.and, [8, 9]⟩ ],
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
        (186916976787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_157263

theorem PEqualNP.Outside.L_meta_157263 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (186916976787200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_157263.circ,
    PEqualNP.Outside.L_meta_157263.circ_fan,
    PEqualNP.Outside.L_meta_157263.circ_size,
    PEqualNP.Outside.L_meta_157263.circ_eval⟩
