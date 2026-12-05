import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154557_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154557_aux

theorem PEqualNP.Outside.L_meta_154557 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906276663125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154557_aux.C0, PEqualNP.Outside.L_meta_154557_aux.fan, by decide, by decide +kernel⟩
