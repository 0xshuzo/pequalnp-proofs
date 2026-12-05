import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149425_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149425_aux

theorem PEqualNP.Outside.L_meta_149425 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2450145114266271744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_149425_aux.witness, PEqualNP.Outside.L_meta_149425_aux.basis, by decide, ?_⟩
  decide +kernel
