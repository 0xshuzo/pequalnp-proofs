import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169807_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169807_aux

theorem PEqualNP.Outside.L_meta_169807 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578573695125005219 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169807_aux.C0, PEqualNP.Outside.L_meta_169807_aux.fan, by decide, by decide +kernel⟩
