import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152361_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152361_aux

theorem PEqualNP.Outside.L_meta_152361 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868068828310405120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_152361_aux.C0, PEqualNP.Outside.L_meta_152361_aux.fan, by decide, by decide +kernel⟩
