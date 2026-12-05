import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156417_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [12, 1]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289265986487177167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156417_aux

theorem PEqualNP.Outside.L_meta_156417 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289265986487177167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_156417_aux.main
