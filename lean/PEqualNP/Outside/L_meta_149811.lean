import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149811_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149811_aux

theorem PEqualNP.Outside.L_meta_149811 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14177331630263238656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149811_aux.C0, PEqualNP.Outside.L_meta_149811_aux.fan, by decide, by decide +kernel⟩
