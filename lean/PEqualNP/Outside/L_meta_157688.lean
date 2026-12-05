import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157688_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157688_aux

theorem PEqualNP.Outside.L_meta_157688 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726412804026287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157688_aux.C0, PEqualNP.Outside.L_meta_157688_aux.fan, by decide, by decide +kernel⟩
