import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171186_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171186_aux

theorem PEqualNP.Outside.L_meta_171186 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646723635148445013 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171186_aux.C0, PEqualNP.Outside.L_meta_171186_aux.fan, by decide, by decide +kernel⟩
