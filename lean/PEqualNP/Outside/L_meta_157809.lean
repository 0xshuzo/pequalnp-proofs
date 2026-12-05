import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157809_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [6]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 2]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157809_aux

theorem PEqualNP.Outside.L_meta_157809 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17577817574722302963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_157809_aux.C0, PEqualNP.Outside.L_meta_157809_aux.fan, by decide, by decide +kernel⟩
