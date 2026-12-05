import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167362_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [3, 0]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [12, 3]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988953171875584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167362_aux

theorem PEqualNP.Outside.L_meta_167362 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988953171875584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_167362_aux.main
