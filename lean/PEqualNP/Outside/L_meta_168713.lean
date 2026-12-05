import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168713_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168713_aux

theorem PEqualNP.Outside.L_meta_168713 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779569061056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168713_aux.C0, PEqualNP.Outside.L_meta_168713_aux.fan, by decide, by decide +kernel⟩
