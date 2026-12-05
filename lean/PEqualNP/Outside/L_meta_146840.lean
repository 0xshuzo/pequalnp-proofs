import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146840_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146840_aux

theorem PEqualNP.Outside.L_meta_146840 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070846174544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146840_aux.C0, PEqualNP.Outside.L_meta_146840_aux.fan, by decide, by decide +kernel⟩
