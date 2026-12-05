import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167340_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (143835909270230527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167340_aux

theorem PEqualNP.Outside.L_meta_167340 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (143835909270230527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_167340_aux.main
