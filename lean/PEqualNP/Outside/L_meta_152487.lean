import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152487_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [9, 5]⟩], 10⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687483220459520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152487_aux

theorem PEqualNP.Outside.L_meta_152487 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687483220459520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  PEqualNP.Outside.L_meta_152487_aux.main
