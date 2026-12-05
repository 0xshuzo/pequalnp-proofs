import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170393_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [3, 5]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [11, 10]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (730144481440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170393_aux

theorem PEqualNP.Outside.L_meta_170393 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (730144481440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_170393_aux.main
