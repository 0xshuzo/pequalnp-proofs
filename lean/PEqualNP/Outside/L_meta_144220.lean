import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144220_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 3]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144220_aux

theorem PEqualNP.Outside.L_meta_144220 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (864691128656461824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_144220_aux.C0, PEqualNP.Outside.L_meta_144220_aux.fan, by decide, by decide +kernel⟩
