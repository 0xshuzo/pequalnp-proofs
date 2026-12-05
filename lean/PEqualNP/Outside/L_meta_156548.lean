import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156548_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [4, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156548_aux

theorem PEqualNP.Outside.L_meta_156548 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411518810806812672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156548_aux.C0, PEqualNP.Outside.L_meta_156548_aux.fan, by decide, by decide +kernel⟩
