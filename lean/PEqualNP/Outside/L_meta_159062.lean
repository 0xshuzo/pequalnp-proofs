import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159062_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159062_aux

theorem PEqualNP.Outside.L_meta_159062 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443366318153662450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_159062_aux.C0, PEqualNP.Outside.L_meta_159062_aux.fan, by decide, by decide +kernel⟩

