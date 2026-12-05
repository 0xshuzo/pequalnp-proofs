import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156347_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [9, 1]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4290510779 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156347_aux

theorem PEqualNP.Outside.L_meta_156347 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4290510779 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_156347_aux.main
