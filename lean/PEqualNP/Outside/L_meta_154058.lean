import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154058_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154058_aux

theorem PEqualNP.Outside.L_meta_154058 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6158484985045254195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_154058_aux.C0, PEqualNP.Outside.L_meta_154058_aux.fan, by decide, by decide +kernel⟩
