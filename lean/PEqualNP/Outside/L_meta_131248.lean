import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131248

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def embed (i : Fin 6) : Fin 8 := ⟨i.val, by omega⟩

theorem initPad (x : Fin 6 → Bool) :
    Rel 6 8 embed (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  by_cases hw : w < 6
  · simp only [wmap, dif_pos hw, embed]
    exact List.getD_append _ _ _ _ (by simpa using hw)
  · have he : 8 ≤ w - 6 + 8 := by omega
    simp only [wmap, dif_neg hw]
    rw [List.getD_eq_default _ _ (by simpa using he),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hw)]

theorem padCount (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 embed C) = PEqualNP.NotBracket.notCount C := by
  letI : DecidableEq GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  have aux (gs : List Gate) :
      (((gs.map (relGate 6 8 embed)).filter (fun (g : Gate) => decide (g.op = GateOp.not))).length) =
      (gs.filter (fun (g : Gate) => decide (g.op = GateOp.not))).length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      by_cases h : g.op = GateOp.not <;> simp [List.filter_cons, relGate, h] at ih ⊢ <;> exact ih
  exact aux C.gates

def board (m : Nat) (i : Fin 6) : Bool := m.testBit i.val

end PEqualNP.Outside.L_meta_131248

open PEqualNP.Outside.L_meta_131248

theorem PEqualNP.Outside.L_meta_131248 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (17935859228828482559 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan computes
  let D := PEqualNP.MetaComplexity.Helpers.PermInputs.relabel 6 8 embed C
  have fD : PEqualNP.MetaComplexity.FanInTwo D := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
    exact ⟨(fan u hu).1, by simpa [PEqualNP.MetaComplexity.Helpers.PermInputs.relGate] using (fan u hu).2⟩
  have sim (x : Fin 6 → Bool) :
      (D.wires (List.ofFn x ++ [false,true])).getD D.output false = C.eval (List.ofFn x) :=
    (PEqualNP.MetaComplexity.Helpers.PermInputs.rel_fold 6 8 embed C.gates _ _ (initPad x)).2.2 C.output
  obtain ⟨rank, mono, bound, stable⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) D fD
  have drop (a b : Fin 6 → Bool) (ab : a ≤ b)
      (yes : C.eval (List.ofFn a) = true) (no : C.eval (List.ofFn b) = false) :
      rank a < rank b := by
    apply lt_of_le_of_ne (mono ab)
    intro eq
    have hy := stable a b ab eq D.output ((sim a).trans yes)
    exact Bool.noConfusion (no.symm.trans ((sim b).symm.trans hy))
  have e0 : C.eval (List.ofFn (board 0)) = true := (computes _).trans (by decide +kernel)
  have e32 : C.eval (List.ofFn (board 32)) = false := (computes _).trans (by decide +kernel)
  have e36 : C.eval (List.ofFn (board 36)) = true := (computes _).trans (by decide +kernel)
  have e52 : C.eval (List.ofFn (board 52)) = false := (computes _).trans (by decide +kernel)
  have ab := drop (board 0) (board 32) (by intro i; fin_cases i <;> decide) e0 e32
  have bc : rank (board 32) ≤ rank (board 36) := mono (by intro i; fin_cases i <;> decide)
  have cd := drop (board 36) (board 52) (by intro i; fin_cases i <;> decide) e36 e52
  have upper := bound (board 52)
  have cnt : PEqualNP.NotBracket.notCount D = PEqualNP.NotBracket.notCount C := padCount C
  rw [cnt] at upper
  by_contra! small
  have casesN : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases casesN with eq | eq <;> rw [eq] at upper <;> norm_num at upper <;> omega
