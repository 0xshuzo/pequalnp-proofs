import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157078_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157078_aux

theorem PEqualNP.Outside.L_meta_157078 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889382724713644031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157078_aux.C0, PEqualNP.Outside.L_meta_157078_aux.fan, by decide, by decide +kernel⟩
