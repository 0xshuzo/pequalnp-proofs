import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154990_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [0, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154990_aux

theorem PEqualNP.Outside.L_meta_154990 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215760176708037375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_154990_aux.C0, PEqualNP.Outside.L_meta_154990_aux.fan, by decide, by decide +kernel⟩
