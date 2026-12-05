import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165756_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165756_aux

theorem PEqualNP.Outside.L_meta_165756 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13306088133858212008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_165756_aux.C0, PEqualNP.Outside.L_meta_165756_aux.fan, by decide, by decide +kernel⟩
