import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169362_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 6]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169362_aux

theorem PEqualNP.Outside.L_meta_169362 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293822570444881920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169362_aux.C0, PEqualNP.Outside.L_meta_169362_aux.fan, by decide, by decide +kernel⟩
