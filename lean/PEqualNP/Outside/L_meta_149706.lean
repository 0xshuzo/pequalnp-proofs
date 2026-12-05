import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149706_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149706_aux

theorem PEqualNP.Outside.L_meta_149706 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365862574997831680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149706_aux.C0, PEqualNP.Outside.L_meta_149706_aux.fan, by decide, by decide +kernel⟩
