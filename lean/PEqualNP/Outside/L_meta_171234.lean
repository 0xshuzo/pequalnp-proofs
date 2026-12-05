import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171234_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171234_aux

theorem PEqualNP.Outside.L_meta_171234 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18172305095179435827 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171234_aux.C0, PEqualNP.Outside.L_meta_171234_aux.fan, by decide, by decide +kernel⟩
