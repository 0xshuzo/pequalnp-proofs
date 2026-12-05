import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156048_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [1, 3]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.and, [9, 5]⟩, ⟨GateOp.and, [10, 7]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229669692060991488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156048_aux

theorem PEqualNP.Outside.L_meta_156048 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229669692060991488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_156048_aux.main
