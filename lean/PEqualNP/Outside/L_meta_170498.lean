import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170498_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170498_aux

theorem PEqualNP.Outside.L_meta_170498 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401707390232690559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_170498_aux.C0, PEqualNP.Outside.L_meta_170498_aux.fan, by decide, by decide +kernel⟩
