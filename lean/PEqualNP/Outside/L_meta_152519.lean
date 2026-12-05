import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152519_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152519_aux

theorem PEqualNP.Outside.L_meta_152519 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708568448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152519_aux.C0, PEqualNP.Outside.L_meta_152519_aux.fan, by decide, by decide +kernel⟩
