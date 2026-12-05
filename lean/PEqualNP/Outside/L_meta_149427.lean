import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149427_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149427_aux

theorem PEqualNP.Outside.L_meta_149427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908714039962238976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149427_aux.C0, PEqualNP.Outside.L_meta_149427_aux.fan, by decide, by decide +kernel⟩
