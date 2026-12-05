import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153057_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [9, 7]⟩, ⟨GateOp.not, [10]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225176831778269 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153057_aux

theorem PEqualNP.Outside.L_meta_153057 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225176831778269 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_153057_aux.main
