import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165989_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165989_aux

theorem PEqualNP.Outside.L_meta_165989 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17510843091643466499 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165989_aux.C0, PEqualNP.Outside.L_meta_165989_aux.fan, by decide, by decide +kernel⟩
