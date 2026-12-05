import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140805_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140805_aux

theorem PEqualNP.Outside.L_meta_140805 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681747215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_140805_aux.C0, PEqualNP.Outside.L_meta_140805_aux.fan, by decide, by decide +kernel⟩
