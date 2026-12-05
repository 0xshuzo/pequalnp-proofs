import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141159_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [5, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141159_aux

theorem PEqualNP.Outside.L_meta_141159 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757320196683202560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_141159_aux.witness, PEqualNP.Outside.L_meta_141159_aux.basis, by decide, ?_⟩
  decide +kernel
