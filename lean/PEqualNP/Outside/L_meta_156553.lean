import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156553_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085099229611753472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156553_aux

theorem PEqualNP.Outside.L_meta_156553 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085099229611753472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_156553_aux.main
