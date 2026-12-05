import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169534_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169534_aux

theorem PEqualNP.Outside.L_meta_169534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072816872138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169534_aux.C0, PEqualNP.Outside.L_meta_169534_aux.fan, by decide, by decide +kernel⟩
