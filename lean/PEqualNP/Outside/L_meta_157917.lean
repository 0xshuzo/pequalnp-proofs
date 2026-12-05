import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157917_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157917_aux

theorem PEqualNP.Outside.L_meta_157917 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15372408410957267968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_157917_aux.C0, PEqualNP.Outside.L_meta_157917_aux.fan, by decide, by decide +kernel⟩
