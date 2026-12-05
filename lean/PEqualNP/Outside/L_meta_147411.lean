import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147411_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [9, 8]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.not, [13]⟩], 14⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592369823503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147411_aux

theorem PEqualNP.Outside.L_meta_147411 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592369823503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) :=
  PEqualNP.Outside.L_meta_147411_aux.main
