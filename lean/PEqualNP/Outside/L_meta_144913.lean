import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144913_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [7, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144913_aux

theorem PEqualNP.Outside.L_meta_144913 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750483638878207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_144913_aux.witness, PEqualNP.Outside.L_meta_144913_aux.basis, by decide, ?_⟩
  decide +kernel
