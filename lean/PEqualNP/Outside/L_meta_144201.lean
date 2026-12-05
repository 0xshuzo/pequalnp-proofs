import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144201_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144201_aux

theorem PEqualNP.Outside.L_meta_144201 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4539628424389459968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_144201_aux.C0, PEqualNP.Outside.L_meta_144201_aux.fan, by decide, by decide +kernel⟩
