import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144184_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [0, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144184_aux

theorem PEqualNP.Outside.L_meta_144184 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682042725772536490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_144184_aux.witness, PEqualNP.Outside.L_meta_144184_aux.basis, by decide, ?_⟩
  decide +kernel
