import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156040_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [4, 2]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.and, [10, 5]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739654188204032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156040_aux

theorem PEqualNP.Outside.L_meta_156040 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739654188204032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_156040_aux.main
