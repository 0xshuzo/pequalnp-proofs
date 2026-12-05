import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152407_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93479963219285 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152407_aux

theorem PEqualNP.Outside.L_meta_152407 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93479963219285 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_152407_aux.main
