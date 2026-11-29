import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18187
open PEqualNP.CircuitLowerBounds
def C : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[25,3]⟩,⟨.and,[7,26]⟩,⟨.or,[5,6]⟩,⟨.or,[28,1]⟩,⟨.or,[27,12]⟩,⟨.or,[27,29]⟩,⟨.and,[30,31]⟩,⟨.or,[6,0]⟩,⟨.or,[33,2]⟩,⟨.and,[13,34]⟩,⟨.or,[32,35]⟩,⟨.or,[4,5]⟩,⟨.or,[37,0]⟩,⟨.and,[11,38]⟩,⟨.or,[36,39]⟩],40⟩

local instance : DecidableEq GateOp := lineDegreeGateOpDecEq

def good (j : Nat) (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or) ∧ g.inputs=[g.inputs.getD 0 0,g.inputs.getD 1 0] ∧
    g.inputs.getD 0 0 ≠ g.inputs.getD 1 0 ∧ g.inputs.getD 0 0 < 25+j ∧ g.inputs.getD 1 0 < 25+j

instance (j : Nat) (g : Gate) : Decidable (good j g) := by unfold good; infer_instance

theorem goodCert : ∀ i : Fin C.gates.length, good i.val (C.gates.getD i.val ⟨.or,[]⟩) := by decide +kernel

theorem good_gate (j : Nat) (g : Gate) (hg : C.gates[j]? = some g) : good j g := by
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp hg
  have ha := goodCert ⟨j,hj⟩
  simpa only [List.getD_eq_getElem _ _ hj, eq] using ha


set_option maxRecDepth 4096 in
theorem sixteen : ∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   x1.size ≤ (16 : ℕ) ∧     (25 : ℕ) ≤ x1.output ∧       x1.output < (25 : ℕ) + x1.size ∧         (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (25 : ℕ) + x2 ∧ x6 < (25 : ℕ) + x2) ∧           (List.foldl                     (fun (x2 : List ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate) =>                       have x4 : ℕ := x2.getD (x3.inputs.getD (0 : ℕ) (0 : ℕ)) (0 : ℕ);                       have x5 : ℕ := x2.getD (x3.inputs.getD (1 : ℕ) (0 : ℕ)) (0 : ℕ);                       x2 ++ [bif x3.op.eval [Bool.false, Bool.true] then x4 ||| x5 else x4 &&& x5])                     [(70689 : ℕ), (5263618 : ℕ), (1046528 : ℕ), (47534084 : ℕ), (28520456 : ℕ), (3158096 : ℕ), (62080 : ℕ), (86679559 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (105693240 : ℕ), (126812608 : ℕ), (133172736 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ), (134213632 : ℕ)] x1.gates).getD                 x1.output (0 : ℕ) =               (4095 : ℕ) ∧             ∀ x2 ∈ [(0 : ℕ), (7 : ℕ)], (2 : ℕ) ≤ ((PEqualNP.ReadK.scalarMults x1 (25 : ℕ) [(0 : ℕ), (7 : ℕ)] x2).getD x1.output Option.none).getD (2 : ℕ) := by
  refine ⟨C, by decide, by decide, by decide, ?_, by decide +kernel, ?_⟩
  · intro j g h
    have z := good_gate j g h
    exact ⟨z.1, _, _, z.2⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl <;> decide +kernel
end PEqualNP.Outside.L_meta_18187
