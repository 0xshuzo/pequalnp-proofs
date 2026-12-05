import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171122_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171122_aux

theorem PEqualNP.Outside.L_meta_171122 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151635617611448320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171122_aux.C0, PEqualNP.Outside.L_meta_171122_aux.fan, by decide, by decide +kernel⟩
