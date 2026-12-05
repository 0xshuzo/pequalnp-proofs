import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142571

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [0, 2]⟩,
        ⟨GateOp.and, [5, 6]⟩,
        ⟨GateOp.and, [7, 4]⟩,
        ⟨GateOp.or, [8, 1]⟩ ],
    output := 9 }

lemma circ_fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]

lemma circ_size : circ.size ≤ 4 := by decide

set_option maxRecDepth 10000000 in
lemma circ_eval : ∀ x : Fin 6 → Bool,
    circ.eval (List.ofFn x) =
      (fun x : Fin 6 → Bool =>
        (18374348709699570892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_142571

theorem PEqualNP.Outside.L_meta_142571 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374348709699570892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_142571.circ,
    PEqualNP.Outside.L_meta_142571.circ_fan,
    PEqualNP.Outside.L_meta_142571.circ_size,
    PEqualNP.Outside.L_meta_142571.circ_eval⟩
