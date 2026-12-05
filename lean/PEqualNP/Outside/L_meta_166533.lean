import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166533_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [11, 9]⟩, ⟨GateOp.or, [12, 10]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592582946755 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166533_aux

theorem PEqualNP.Outside.L_meta_166533 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592582946755 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_166533_aux.main
