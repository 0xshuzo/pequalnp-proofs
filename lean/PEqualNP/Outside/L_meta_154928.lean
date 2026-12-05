import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154928_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [9, 12]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472328296241246463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154928_aux

theorem PEqualNP.Outside.L_meta_154928 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472328296241246463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_154928_aux.main
