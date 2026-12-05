import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152901

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [5]⟩,
        ⟨GateOp.and, [6, 4]⟩,
        ⟨GateOp.and, [7, 2]⟩,
        ⟨GateOp.or, [8, 1]⟩,
        ⟨GateOp.and, [4, 9]⟩,
        ⟨GateOp.not, [10]⟩ ],
    output := 11 }

lemma circ_fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]

lemma circ_size : circ.size ≤ 6 := by decide

set_option maxRecDepth 10000000 in
lemma circ_eval : ∀ x : Fin 6 → Bool,
    circ.eval (List.ofFn x) =
      (fun x : Fin 6 → Bool =>
        (3689573990478905343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_152901

theorem PEqualNP.Outside.L_meta_152901 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573990478905343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152901.circ,
    PEqualNP.Outside.L_meta_152901.circ_fan,
    PEqualNP.Outside.L_meta_152901.circ_size,
    PEqualNP.Outside.L_meta_152901.circ_eval⟩
