import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62682_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def C : Circuit := ⟨[
  ⟨.or, [2, 3]⟩,
  ⟨.or, [0, 1]⟩,
  ⟨.or, [10, 11]⟩,
  ⟨.and, [12, 6]⟩,
  ⟨.and, [10, 7]⟩,
  ⟨.and, [4, 8]⟩,
  ⟨.or, [5, 13]⟩,
  ⟨.or, [16, 14]⟩,
  ⟨.or, [17, 15]⟩], 18⟩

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

end PEqualNP.Outside.L_meta_62682_aux

theorem PEqualNP.Outside.L_meta_62682 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673827 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_62682_aux.C, PEqualNP.Outside.L_meta_62682_aux.mono, PEqualNP.Outside.L_meta_62682_aux.back, by decide, by decide +kernel⟩
