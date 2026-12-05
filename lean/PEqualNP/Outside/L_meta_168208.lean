import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168208_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168208_aux

theorem PEqualNP.Outside.L_meta_168208 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47862474164841130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_168208_aux.C0, PEqualNP.Outside.L_meta_168208_aux.fan, by decide, by decide +kernel⟩
