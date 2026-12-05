import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153819_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [10, 7]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (227598907002624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153819_aux

theorem PEqualNP.Outside.L_meta_153819 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (227598907002624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_153819_aux.main
