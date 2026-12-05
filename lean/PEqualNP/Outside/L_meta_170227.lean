import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170227_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [3, 0]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [8, 7]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [12, 5]⟩], 13⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069448139264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170227_aux

theorem PEqualNP.Outside.L_meta_170227 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069448139264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  PEqualNP.Outside.L_meta_170227_aux.main
