import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149279_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [2]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149279_aux

theorem PEqualNP.Outside.L_meta_149279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17937837315816685568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_149279_aux.C0, PEqualNP.Outside.L_meta_149279_aux.fan, by decide, by decide +kernel⟩
