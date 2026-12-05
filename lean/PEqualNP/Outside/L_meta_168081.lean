import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168081_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [8, 10]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432070685481750015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168081_aux

theorem PEqualNP.Outside.L_meta_168081 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432070685481750015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_168081_aux.main
