import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171173_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.and, [10, 11]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689067326829768752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171173_aux

theorem PEqualNP.Outside.L_meta_171173 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689067326829768752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_171173_aux.main
