import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167135_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [4]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 5]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167135_aux

theorem PEqualNP.Outside.L_meta_167135 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072867414015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_167135_aux.C0, PEqualNP.Outside.L_meta_167135_aux.fan, by decide, by decide +kernel⟩
