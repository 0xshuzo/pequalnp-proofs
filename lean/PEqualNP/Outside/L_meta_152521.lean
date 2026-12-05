import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152521_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.or, [11, 10]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725382011866367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152521_aux

theorem PEqualNP.Outside.L_meta_152521 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725382011866367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_152521_aux.main
