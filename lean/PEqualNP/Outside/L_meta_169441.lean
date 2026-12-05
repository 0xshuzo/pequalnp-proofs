import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169441_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169441_aux

theorem PEqualNP.Outside.L_meta_169441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17212945379981524992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169441_aux.C0, PEqualNP.Outside.L_meta_169441_aux.fan, by decide, by decide +kernel⟩
