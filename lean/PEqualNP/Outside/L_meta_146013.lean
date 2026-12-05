import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146013_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146013_aux

theorem PEqualNP.Outside.L_meta_146013 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574426964202618880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_146013_aux.witness, PEqualNP.Outside.L_meta_146013_aux.basis, by decide, ?_⟩
  decide +kernel
