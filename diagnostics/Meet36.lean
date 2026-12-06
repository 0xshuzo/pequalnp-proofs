import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_805_aux

open PEqualNP.ReadOnceFormula
open PEqualNP.MetaComplexity

private abbrev F := Formula (4*3)
private def disj (g : Fin 3 → F) : F := .node .or (g 0) (.node .or (g 1) (g 2))
private def sub (r i : Fin 3) : Fin 3 := ⟨(r.val+3-i.val)%3,by omega⟩
private def neg (r : Fin 3) : Fin 3 := sub 0 r
private def pin (b : Fin 4) (i : Fin 3) : F := .leaf (finProdFinEquiv (b,i))
private def pair (b c : Fin 4) (r : Fin 3) : F :=
  disj (fun i => .node .and (pin b i) (pin c (sub r i)))
def witness : F :=
  disj (fun r => .node .and (pair 0 1 r) (pair 2 3 (neg r)))

private theorem disj_spec (g : Fin 3 → F) (x) :
    (disj g).eval x = true ↔ ∃ i, (g i).eval x = true := by
  simp only [disj,Formula.eval,Bool.or_eq_true]
  constructor
  · rintro (h | h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> tauto

private theorem pair_spec (b c : Fin 4) (r : Fin 3) (x) :
    (pair b c r).eval x = true ↔ ∃ i : Fin 3,
      x (finProdFinEquiv (b,i)) = true ∧ x (finProdFinEquiv (c,sub r i)) = true := by
  simp only [pair,disj_spec,Formula.eval,pin,Bool.and_eq_true]

private theorem residues : ∀ a b c d : Fin 3, ((a:ℕ)+b+c+d)%3=0 ↔
    ∃ r : Fin 3, b=sub r a ∧ d=sub (neg r) c := by decide

theorem price : witness.leaves.length = 36 := by decide

theorem correct (x : Fin (4*3) → Bool) : witness.eval x = true ↔
    ∃ s : Fin 4 → Fin 3, (∑ b,(s b:ℕ))%3=0 ∧ ∀ b,x (finProdFinEquiv (b,s b))=true := by
  simp only [witness,disj_spec,Formula.eval,Bool.and_eq_true,pair_spec]
  constructor
  · rintro ⟨r,⟨a,ha,hb⟩,c,hc,hd⟩
    let s : Fin 4 → Fin 3 := ![a,sub r a,c,sub (neg r) c]
    refine ⟨s,?_,?_⟩
    · have h := (residues a (sub r a) c (sub (neg r) c)).mpr ⟨r,rfl,rfl⟩
      simpa [s,Fin.sum_univ_succ,Nat.add_assoc] using h
    · intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
      · exact hd
  · rintro ⟨s,hs,ok⟩
    have h : ((s 0:ℕ)+s 1+s 2+s 3)%3=0 := by
      simpa [Fin.sum_univ_succ,Nat.add_assoc] using hs
    obtain ⟨r,hb,hd⟩ := (residues _ _ _ _).mp h
    exact ⟨r,⟨s 0,ok 0,hb ▸ ok 1⟩,⟨s 2,ok 2,hd ▸ ok 3⟩⟩

def positive : F → DMFormula (4*3)
  | .leaf i => .lit i true
  | .node .and l r => .and (positive l) (positive r)
  | .node .or l r => .or (positive l) (positive r)

theorem positive_spec (f : F) (x) :
    (positive f).eval x = f.eval x ∧ (positive f).leaves = f.leaves.length := by
  induction f with
  | leaf i => simp [positive,DMFormula.eval,Formula.eval,DMFormula.leaves,Formula.leaves]
  | node op l r il ir =>
    cases op <;> simp [positive,DMFormula.eval,Formula.eval,DMFormula.leaves,Formula.leaves,
      il.1,il.2,ir.1,ir.2]

end PEqualNP.Outside.L_clb_805_aux
