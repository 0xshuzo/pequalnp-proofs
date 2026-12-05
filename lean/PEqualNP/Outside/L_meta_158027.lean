import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158027_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158027_aux

theorem PEqualNP.Outside.L_meta_158027 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072851672268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158027_aux.C0, PEqualNP.Outside.L_meta_158027_aux.fan, by decide, by decide +kernel⟩
