import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142586

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [3]⟩,
        ⟨GateOp.and, [6, 1]⟩,
        ⟨GateOp.or, [4, 7]⟩,
        ⟨GateOp.or, [8, 2]⟩ ],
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
        (18446727568150229244 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_142586

theorem PEqualNP.Outside.L_meta_142586 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727568150229244 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_142586.circ,
    PEqualNP.Outside.L_meta_142586.circ_fan,
    PEqualNP.Outside.L_meta_142586.circ_size,
    PEqualNP.Outside.L_meta_142586.circ_eval⟩
