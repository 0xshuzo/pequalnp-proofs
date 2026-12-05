import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155571_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  ⟨[⟨GateOp.and, [5, 3]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [8, 9]⟩], 10⟩

theorem main : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48132219585888255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨ckt, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155571_aux

theorem PEqualNP.Outside.L_meta_155571 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48132219585888255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  PEqualNP.Outside.L_meta_155571_aux.main
