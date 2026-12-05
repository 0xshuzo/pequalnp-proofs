import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151296_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.and, [10, 1]⟩, ⟨GateOp.and, [11, 5]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14449949522115166208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151296_aux

theorem PEqualNP.Outside.L_meta_151296 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14449949522115166208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_151296_aux.main
