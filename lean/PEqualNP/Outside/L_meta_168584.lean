import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168584_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [2, 0]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.or, [10, 7]⟩], 11⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17296901248637399050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168584_aux

theorem PEqualNP.Outside.L_meta_168584 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17296901248637399050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  PEqualNP.Outside.L_meta_168584_aux.main
