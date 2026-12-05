import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148674_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148674_aux

theorem PEqualNP.Outside.L_meta_148674 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414649843 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_148674_aux.C0, PEqualNP.Outside.L_meta_148674_aux.fan, by decide, by decide +kernel⟩
