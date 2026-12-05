import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151198_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [3, 0]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [10, 9]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6123863038869961980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151198_aux

theorem PEqualNP.Outside.L_meta_151198 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6123863038869961980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_151198_aux.main
