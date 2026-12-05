import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146842_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146842_aux

theorem PEqualNP.Outside.L_meta_146842 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1073758208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_146842_aux.witness, PEqualNP.Outside.L_meta_146842_aux.basis, by decide, ?_⟩
  decide +kernel
