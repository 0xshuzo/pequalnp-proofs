import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147316_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147316_aux

theorem PEqualNP.Outside.L_meta_147316 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708637330170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_147316_aux.witness, PEqualNP.Outside.L_meta_147316_aux.basis, by decide, ?_⟩
  decide +kernel
