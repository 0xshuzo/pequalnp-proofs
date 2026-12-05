import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145301_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145301_aux

theorem PEqualNP.Outside.L_meta_145301 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280376522112768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_145301_aux.witness, PEqualNP.Outside.L_meta_145301_aux.basis, by decide, ?_⟩
  decide +kernel
