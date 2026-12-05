import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168271_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [9, 2]⟩], 10⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230567992943442175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168271_aux

theorem PEqualNP.Outside.L_meta_168271 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230567992943442175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  PEqualNP.Outside.L_meta_168271_aux.main
