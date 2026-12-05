import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155767_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155767_aux

theorem PEqualNP.Outside.L_meta_155767 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71495735006199808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_155767_aux.witness, PEqualNP.Outside.L_meta_155767_aux.basis, by decide, ?_⟩
  decide +kernel
