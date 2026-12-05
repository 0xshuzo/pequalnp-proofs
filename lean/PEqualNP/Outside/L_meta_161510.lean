import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161510_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161510_aux

theorem PEqualNP.Outside.L_meta_161510 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446669306902133504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_161510_aux.C0, PEqualNP.Outside.L_meta_161510_aux.fan, by decide, by decide +kernel⟩
