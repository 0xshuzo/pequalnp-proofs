import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143079_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143079_aux

theorem PEqualNP.Outside.L_meta_143079 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222532673536095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_143079_aux.C0, PEqualNP.Outside.L_meta_143079_aux.fan, by decide, by decide +kernel⟩
