import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152176_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [9, 12]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (786447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152176_aux

theorem PEqualNP.Outside.L_meta_152176 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (786447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_152176_aux.main
