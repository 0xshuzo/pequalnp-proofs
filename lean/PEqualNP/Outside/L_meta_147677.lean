import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147677_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147677_aux

theorem PEqualNP.Outside.L_meta_147677 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348869717491711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_147677_aux.C0, PEqualNP.Outside.L_meta_147677_aux.fan, by decide, by decide +kernel⟩
