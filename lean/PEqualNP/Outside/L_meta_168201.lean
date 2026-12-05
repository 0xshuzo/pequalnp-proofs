import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168201_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168201_aux

theorem PEqualNP.Outside.L_meta_168201 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102336926067200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_168201_aux.C0, PEqualNP.Outside.L_meta_168201_aux.fan, by decide, by decide +kernel⟩
