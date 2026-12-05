import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154012_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [1, 0]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [9, 11]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (462607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154012_aux

theorem PEqualNP.Outside.L_meta_154012 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (462607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_154012_aux.main
