import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167786_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [5]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [9, 2]⟩, ⟨GateOp.and, [10, 7]⟩, ⟨GateOp.or, [11, 10]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16195191379301822656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167786_aux

theorem PEqualNP.Outside.L_meta_167786 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16195191379301822656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_167786_aux.main
