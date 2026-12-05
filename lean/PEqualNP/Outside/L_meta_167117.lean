import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167117_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167117_aux

theorem PEqualNP.Outside.L_meta_167117 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726485565767680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_167117_aux.C0, PEqualNP.Outside.L_meta_167117_aux.fan, by decide, by decide +kernel⟩
