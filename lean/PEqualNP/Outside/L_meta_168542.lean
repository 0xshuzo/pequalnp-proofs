import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168542_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [8, 7]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [11, 10]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (430663285767538170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168542_aux

theorem PEqualNP.Outside.L_meta_168542 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (430663285767538170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_168542_aux.main
