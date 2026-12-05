import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170977_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170977_aux

theorem PEqualNP.Outside.L_meta_170977 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348813882982399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_170977_aux.C0, PEqualNP.Outside.L_meta_170977_aux.fan, by decide, by decide +kernel⟩

