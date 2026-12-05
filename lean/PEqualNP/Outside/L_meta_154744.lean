import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154744_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [3, 2]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [9, 5]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.not, [12]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (230809477466816511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154744_aux

theorem PEqualNP.Outside.L_meta_154744 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (230809477466816511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_154744_aux.main
