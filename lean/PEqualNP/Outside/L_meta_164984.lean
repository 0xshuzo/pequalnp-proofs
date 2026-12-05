import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164984_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164984_aux

theorem PEqualNP.Outside.L_meta_164984 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280375465148211 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_164984_aux.C0, PEqualNP.Outside.L_meta_164984_aux.fan, by decide, by decide +kernel⟩

