import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152015_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152015_aux

theorem PEqualNP.Outside.L_meta_152015 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6341068272519086079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_152015_aux.C0, PEqualNP.Outside.L_meta_152015_aux.fan, by decide, by decide +kernel⟩
