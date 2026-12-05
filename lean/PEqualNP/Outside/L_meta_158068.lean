import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158068_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [5, 1]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.and, [12, 3]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374774444880052224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158068_aux

theorem PEqualNP.Outside.L_meta_158068 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374774444880052224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_158068_aux.main
