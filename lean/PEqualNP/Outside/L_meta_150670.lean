import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150670

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.or, [3, 2]⟩,
        ⟨GateOp.or, [4, 6]⟩,
        ⟨GateOp.and, [1, 2]⟩,
        ⟨GateOp.not, [8]⟩,
        ⟨GateOp.and, [7, 9]⟩ ],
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
        (4557430824374320944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_150670

theorem PEqualNP.Outside.L_meta_150670 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430824374320944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_150670.circ,
    PEqualNP.Outside.L_meta_150670.circ_fan,
    PEqualNP.Outside.L_meta_150670.circ_size,
    PEqualNP.Outside.L_meta_150670.circ_eval⟩
