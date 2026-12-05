import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147965_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 4]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147965_aux

theorem PEqualNP.Outside.L_meta_147965 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524350579108937728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_147965_aux.C0, PEqualNP.Outside.L_meta_147965_aux.fan, by decide, by decide +kernel⟩
