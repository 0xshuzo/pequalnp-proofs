import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168412_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.and, [4, 0]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [11, 0]⟩, ⟨GateOp.and, [12, 9]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297642465462583464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168412_aux

theorem PEqualNP.Outside.L_meta_168412 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297642465462583464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_168412_aux.main
