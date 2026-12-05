import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143110_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143110_aux

theorem PEqualNP.Outside.L_meta_143110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057590615375871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143110_aux.C0, PEqualNP.Outside.L_meta_143110_aux.fan, by decide, by decide +kernel⟩
