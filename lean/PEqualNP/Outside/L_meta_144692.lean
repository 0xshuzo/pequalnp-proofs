import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144692

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates :=
      [ ⟨GateOp.not, [2]⟩,
        ⟨GateOp.and, [3, 1]⟩,
        ⟨GateOp.or, [7, 6]⟩,
        ⟨GateOp.and, [8, 1]⟩ ],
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
        (14703351238792891404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide

end PEqualNP.Outside.L_meta_144692

theorem PEqualNP.Outside.L_meta_144692 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14703351238792891404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_144692.circ,
    PEqualNP.Outside.L_meta_144692.circ_fan,
    PEqualNP.Outside.L_meta_144692.circ_size,
    PEqualNP.Outside.L_meta_144692.circ_eval⟩
