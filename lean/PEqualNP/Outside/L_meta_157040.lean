import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157040_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157040_aux

theorem PEqualNP.Outside.L_meta_157040 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229630835491864575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_157040_aux.C0, PEqualNP.Outside.L_meta_157040_aux.fan, by decide, by decide +kernel⟩
