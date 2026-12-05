import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153631_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [12, 7]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658038237331452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153631_aux

theorem PEqualNP.Outside.L_meta_153631 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658038237331452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_153631_aux.main
