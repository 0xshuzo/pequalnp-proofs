import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169232

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [2, 4]⟩,
        ⟨GateOp.or, [3, 6]⟩,
        ⟨GateOp.not, [7]⟩,
        ⟨GateOp.or, [8, 1]⟩,
        ⟨GateOp.or, [9, 5]⟩ ],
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
        (18446744072850754815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_169232

theorem PEqualNP.Outside.L_meta_169232 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072850754815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_169232.circ,
    PEqualNP.Outside.L_meta_169232.circ_fan,
    PEqualNP.Outside.L_meta_169232.circ_size,
    PEqualNP.Outside.L_meta_169232.circ_eval⟩
