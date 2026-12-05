import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144250_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144250_aux

theorem PEqualNP.Outside.L_meta_144250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519120449307410432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_144250_aux.C0, PEqualNP.Outside.L_meta_144250_aux.fan, by decide, by decide +kernel⟩
