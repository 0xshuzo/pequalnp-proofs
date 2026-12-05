import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147593
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [4, 8]⟩], 9⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = (fun x : Fin 6 → Bool => (18446706544285253632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide +kernel

theorem witness_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_size : witness.size ≤ 4 := by decide

end PEqualNP.Outside.L_meta_147593

theorem PEqualNP.Outside.L_meta_147593 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446706544285253632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_147593.witness, PEqualNP.Outside.L_meta_147593.witness_fan, PEqualNP.Outside.L_meta_147593.witness_size, PEqualNP.Outside.L_meta_147593.witness_ok⟩
