import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168622_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168622_aux

theorem PEqualNP.Outside.L_meta_168622 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658021057462267 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168622_aux.C0, PEqualNP.Outside.L_meta_168622_aux.fan, by decide, by decide +kernel⟩
