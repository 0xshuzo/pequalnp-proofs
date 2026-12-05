import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158059_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [0, 2]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [9, 11]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578658688434962431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158059_aux

theorem PEqualNP.Outside.L_meta_158059 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578658688434962431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_158059_aux.main
