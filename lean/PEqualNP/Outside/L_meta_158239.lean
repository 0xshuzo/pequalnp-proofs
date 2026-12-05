import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158239_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158239_aux

theorem PEqualNP.Outside.L_meta_158239 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (261 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158239_aux.C0, PEqualNP.Outside.L_meta_158239_aux.fan, by decide, by decide +kernel⟩
