import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143512_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 2]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143512_aux

theorem PEqualNP.Outside.L_meta_143512 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427651397386240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_143512_aux.C0, PEqualNP.Outside.L_meta_143512_aux.fan, by decide, by decide +kernel⟩
