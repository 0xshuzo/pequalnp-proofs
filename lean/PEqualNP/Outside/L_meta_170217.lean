import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170217_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩, ⟨GateOp.and, [2, 1]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.and, [11, 9]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755120567102144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170217_aux

theorem PEqualNP.Outside.L_meta_170217 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755120567102144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_170217_aux.main
