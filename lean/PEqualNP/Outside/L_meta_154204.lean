import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154204_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154204_aux

theorem PEqualNP.Outside.L_meta_154204 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395328546111488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_154204_aux.witness, PEqualNP.Outside.L_meta_154204_aux.basis, by decide, ?_⟩
  decide +kernel
