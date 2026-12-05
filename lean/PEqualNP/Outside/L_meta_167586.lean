import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167586_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [3, 4]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.and, [11, 0]⟩], 12⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427654260039840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167586_aux

theorem PEqualNP.Outside.L_meta_167586 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427654260039840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  PEqualNP.Outside.L_meta_167586_aux.main
