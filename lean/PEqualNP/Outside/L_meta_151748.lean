import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151748_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151748_aux

theorem PEqualNP.Outside.L_meta_151748 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555025213194240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_151748_aux.C0, PEqualNP.Outside.L_meta_151748_aux.fan, by decide, by decide +kernel⟩
