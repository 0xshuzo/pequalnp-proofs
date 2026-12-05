import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167364_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167364_aux

theorem PEqualNP.Outside.L_meta_167364 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086453325004800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167364_aux.C0, PEqualNP.Outside.L_meta_167364_aux.fan, by decide, by decide +kernel⟩
