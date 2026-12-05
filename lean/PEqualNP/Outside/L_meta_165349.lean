import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165349_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165349_aux

theorem PEqualNP.Outside.L_meta_165349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684507445998125056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165349_aux.C0, PEqualNP.Outside.L_meta_165349_aux.fan, by decide, by decide +kernel⟩
