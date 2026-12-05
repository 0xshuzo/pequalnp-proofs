import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153397_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153397_aux

theorem PEqualNP.Outside.L_meta_153397 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681807530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_153397_aux.witness, PEqualNP.Outside.L_meta_153397_aux.basis, by decide, ?_⟩
  decide +kernel
