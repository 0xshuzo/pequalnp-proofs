import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159384

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [5, 1]⟩,
        ⟨GateOp.or, [6, 2]⟩,
        ⟨GateOp.and, [7, 1]⟩,
        ⟨GateOp.or, [4, 8]⟩,
        ⟨GateOp.or, [2, 6]⟩,
        ⟨GateOp.not, [10]⟩,
        ⟨GateOp.and, [9, 2]⟩,
        ⟨GateOp.or, [12, 11]⟩ ],
    output := 13 }

lemma circ_fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]

lemma circ_size : circ.size ≤ 8 := by decide

set_option maxRecDepth 10000000 in
lemma circ_eval : ∀ x : Fin 6 → Bool,
    circ.eval (List.ofFn x) =
      (fun x : Fin 6 → Bool =>
        (17361588498472354755 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_159384

theorem PEqualNP.Outside.L_meta_159384 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588498472354755 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_159384.circ,
    PEqualNP.Outside.L_meta_159384.circ_fan,
    PEqualNP.Outside.L_meta_159384.circ_size,
    PEqualNP.Outside.L_meta_159384.circ_eval⟩
