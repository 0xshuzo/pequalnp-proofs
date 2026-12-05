import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149638_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149638_aux

theorem PEqualNP.Outside.L_meta_149638 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2521772799257739263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149638_aux.C0, PEqualNP.Outside.L_meta_149638_aux.fan, by decide, by decide +kernel⟩
