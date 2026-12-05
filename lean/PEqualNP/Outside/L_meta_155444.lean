import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155444_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155444_aux

theorem PEqualNP.Outside.L_meta_155444 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413237010896057728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_155444_aux.C0, PEqualNP.Outside.L_meta_155444_aux.fan, by decide, by decide +kernel⟩
