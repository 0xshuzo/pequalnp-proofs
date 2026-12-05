import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155011_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155011_aux

theorem PEqualNP.Outside.L_meta_155011 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107638526765113183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155011_aux.C0, PEqualNP.Outside.L_meta_155011_aux.fan, by decide, by decide +kernel⟩
