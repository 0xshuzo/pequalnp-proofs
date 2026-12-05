import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145080_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145080_aux

theorem PEqualNP.Outside.L_meta_145080 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (94553705086975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_145080_aux.C0, PEqualNP.Outside.L_meta_145080_aux.fan, by decide, by decide +kernel⟩
