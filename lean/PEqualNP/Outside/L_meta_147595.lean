import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147595_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147595_aux

theorem PEqualNP.Outside.L_meta_147595 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684563740136715059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_147595_aux.witness, PEqualNP.Outside.L_meta_147595_aux.basis, by decide, ?_⟩
  decide +kernel
