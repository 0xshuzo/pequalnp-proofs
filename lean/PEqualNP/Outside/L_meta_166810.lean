import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166810

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [5, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩,
    ⟨.and, [0, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem witness_fanin : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hg <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) =
      (12176793297016126464 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166810

theorem PEqualNP.Outside.L_meta_166810 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (12176793297016126464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_166810.witness,
    PEqualNP.Outside.L_meta_166810.witness_fanin, ?_, ?_⟩
  · rfl
  · exact PEqualNP.Outside.L_meta_166810.witness_eval
