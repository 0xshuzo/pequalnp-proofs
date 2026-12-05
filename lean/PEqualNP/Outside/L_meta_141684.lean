import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141684_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141684_aux

theorem PEqualNP.Outside.L_meta_141684 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684788843667718126 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_141684_aux.C0, PEqualNP.Outside.L_meta_141684_aux.fan, by decide, by decide +kernel⟩
