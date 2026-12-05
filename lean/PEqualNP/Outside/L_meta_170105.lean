import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170105_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.not, [11]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675274859744670467 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170105_aux

theorem PEqualNP.Outside.L_meta_170105 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675274859744670467 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_170105_aux.main
