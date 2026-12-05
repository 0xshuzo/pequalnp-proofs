import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157066_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [3, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157066_aux

theorem PEqualNP.Outside.L_meta_157066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925781059010815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_157066_aux.C0, PEqualNP.Outside.L_meta_157066_aux.fan, by decide, by decide +kernel⟩
