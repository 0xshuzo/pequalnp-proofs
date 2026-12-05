import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167537

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.and, [9, 10]⟩], 11⟩

theorem witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_size : witness.size ≤ 6 := by
  decide +kernel

theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    (141424683155616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167537

theorem PEqualNP.Outside.L_meta_167537 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (141424683155616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_167537.witness, PEqualNP.Outside.L_meta_167537.witness_fanInTwo,
    PEqualNP.Outside.L_meta_167537.witness_size, PEqualNP.Outside.L_meta_167537.witness_eval⟩
