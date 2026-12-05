import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171153_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289373864017006591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171153_aux

theorem PEqualNP.Outside.L_meta_171153 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289373864017006591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_171153_aux.main
