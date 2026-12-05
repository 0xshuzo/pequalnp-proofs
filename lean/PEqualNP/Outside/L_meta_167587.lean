import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167587_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [11, 9]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442240404015263663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167587_aux

theorem PEqualNP.Outside.L_meta_167587 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442240404015263663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_167587_aux.main
