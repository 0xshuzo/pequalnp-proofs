import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154405_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154405_aux

theorem PEqualNP.Outside.L_meta_154405 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2251623888054083583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154405_aux.C0, PEqualNP.Outside.L_meta_154405_aux.fan, by decide, by decide +kernel⟩
