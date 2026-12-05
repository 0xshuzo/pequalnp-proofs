import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145711_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145711_aux

theorem PEqualNP.Outside.L_meta_145711 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708503023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_145711_aux.C0, PEqualNP.Outside.L_meta_145711_aux.fan, by decide, by decide +kernel⟩
