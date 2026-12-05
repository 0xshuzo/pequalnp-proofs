import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165726_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165726_aux

theorem PEqualNP.Outside.L_meta_165726 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216698429778899763 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_165726_aux.C0, PEqualNP.Outside.L_meta_165726_aux.fan, by decide, by decide +kernel⟩
