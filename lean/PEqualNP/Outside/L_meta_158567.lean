import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158567_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [12, 6]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158567_aux

theorem PEqualNP.Outside.L_meta_158567 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432294880291061760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158567_aux.C0, PEqualNP.Outside.L_meta_158567_aux.fan, by decide, by decide +kernel⟩
