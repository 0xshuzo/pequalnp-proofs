import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156451_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156451_aux

theorem PEqualNP.Outside.L_meta_156451 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189045811961695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_156451_aux.witness, PEqualNP.Outside.L_meta_156451_aux.basis, by decide, ?_⟩
  decide +kernel
