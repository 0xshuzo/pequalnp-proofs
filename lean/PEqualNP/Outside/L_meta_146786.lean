import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146786_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [5, 0]⟩, ⟨GateOp.and, [3, 0]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [9, 8]⟩, ⟨GateOp.not, [10]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530243800761615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146786_aux

theorem PEqualNP.Outside.L_meta_146786 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530243800761615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_146786_aux.main
