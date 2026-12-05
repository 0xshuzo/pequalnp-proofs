import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147557_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 6]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147557_aux

theorem PEqualNP.Outside.L_meta_147557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221484599314415871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147557_aux.C0, PEqualNP.Outside.L_meta_147557_aux.fan, by decide, by decide +kernel⟩
