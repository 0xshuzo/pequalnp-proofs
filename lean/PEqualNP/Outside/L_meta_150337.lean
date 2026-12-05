import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150337_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150337_aux

theorem PEqualNP.Outside.L_meta_150337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17077545333065490687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150337_aux.C0, PEqualNP.Outside.L_meta_150337_aux.fan, by decide, by decide +kernel⟩
