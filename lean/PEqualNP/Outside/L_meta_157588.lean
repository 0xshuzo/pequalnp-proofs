import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157588_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [5, 1]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.not, [10]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432072881149513727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157588_aux

theorem PEqualNP.Outside.L_meta_157588 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432072881149513727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_157588_aux.main
