import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156946

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [3, 4]⟩,
        ⟨GateOp.and, [1, 6]⟩,
        ⟨GateOp.or, [7, 2]⟩,
        ⟨GateOp.and, [5, 8]⟩,
        ⟨GateOp.not, [9]⟩ ],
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
        (220411468158337023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_156946

theorem PEqualNP.Outside.L_meta_156946 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220411468158337023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_156946.circ,
    PEqualNP.Outside.L_meta_156946.circ_fan,
    PEqualNP.Outside.L_meta_156946.circ_size,
    PEqualNP.Outside.L_meta_156946.circ_eval⟩
