import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73473_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def C : Circuit := ⟨[
  ⟨.or, [6, 7]⟩,
  ⟨.or, [0, 3]⟩,
  ⟨.or, [11, 4]⟩,
  ⟨.and, [10, 12]⟩,
  ⟨.or, [1, 2]⟩,
  ⟨.or, [14, 3]⟩,
  ⟨.and, [8, 15]⟩,
  ⟨.and, [4, 9]⟩,
  ⟨.or, [5, 13]⟩,
  ⟨.or, [18, 16]⟩,
  ⟨.or, [19, 17]⟩], 20⟩

def leg (g : Gate) : Bool :=
  (match g.op with | .and | .or => true | _ => false) && decide (g.inputs.length ≤ 2)

theorem mono : Monotone2 C := by
  intro g hg
  have all : C.gates.all leg = true := by decide +kernel
  have h := List.all_eq_true.mp all g hg
  cases e : g.op <;> simp [leg, e] at h ⊢ <;> exact h

theorem back : ReadsBack 10 C := by
  have all : ∀ j : Fin C.gates.length, ∀ u ∈ (C.gates.get j).inputs, u < 10 + j.val := by decide +kernel
  intro j hj u hu
  apply all ⟨j, hj⟩ u
  simpa [gateAt, List.getD_eq_getElem?_getD, hj] using hu

end PEqualNP.Outside.L_meta_73473_aux

theorem PEqualNP.Outside.L_meta_73473 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618279 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_73473_aux.C, PEqualNP.Outside.L_meta_73473_aux.mono, PEqualNP.Outside.L_meta_73473_aux.back, by decide, by decide +kernel⟩
