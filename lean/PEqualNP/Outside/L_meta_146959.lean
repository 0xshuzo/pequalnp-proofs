import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146959_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 2]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146959_aux

theorem PEqualNP.Outside.L_meta_146959 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433981714106020351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146959_aux.C0, PEqualNP.Outside.L_meta_146959_aux.fan, by decide, by decide +kernel⟩
