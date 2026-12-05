import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146790_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146790_aux

theorem PEqualNP.Outside.L_meta_146790 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17725886658353561600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_146790_aux.witness, PEqualNP.Outside.L_meta_146790_aux.basis, by decide, ?_⟩
  decide +kernel
