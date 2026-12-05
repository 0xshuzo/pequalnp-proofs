import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154716_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 6]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154716_aux

theorem PEqualNP.Outside.L_meta_154716 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178195783288968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_154716_aux.C0, PEqualNP.Outside.L_meta_154716_aux.fan, by decide, by decide +kernel⟩
