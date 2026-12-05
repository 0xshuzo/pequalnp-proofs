import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150932_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150932_aux

theorem PEqualNP.Outside.L_meta_150932 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348813882916915 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_150932_aux.C0, PEqualNP.Outside.L_meta_150932_aux.fan, by decide, by decide +kernel⟩
