import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165668_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165668_aux

theorem PEqualNP.Outside.L_meta_165668 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1440905586194456575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165668_aux.C0, PEqualNP.Outside.L_meta_165668_aux.fan, by decide, by decide +kernel⟩

