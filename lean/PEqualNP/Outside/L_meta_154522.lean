import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154522

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨GateOp.or, [5, 1]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [5, 1]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [9, 0]⟩], 10⟩

theorem fanin : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem size_le : C.size ≤ 5 := by decide

theorem eval_eq : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (17216961134603254715 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_154522

theorem PEqualNP.Outside.L_meta_154522 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961134603254715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_154522.C, PEqualNP.Outside.L_meta_154522.fanin, PEqualNP.Outside.L_meta_154522.size_le, PEqualNP.Outside.L_meta_154522.eval_eq⟩
