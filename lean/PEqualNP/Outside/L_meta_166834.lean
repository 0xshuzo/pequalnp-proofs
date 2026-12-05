import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166834_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.and, [9, 5]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.not, [12]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084821113046827008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166834_aux

theorem PEqualNP.Outside.L_meta_166834 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084821113046827008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_166834_aux.main
