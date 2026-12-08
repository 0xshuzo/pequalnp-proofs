import Mathlib

namespace PEqualNP.ProofComplexity

abbrev Literal (V : Type) : Type := V × Bool
abbrev Clause (V : Type) : Type := Finset (Literal V)

/-- A term of a k-DNF: a finite set of literals, read as their conjunction. -/
abbrev KTerm (V : Type) : Type := Finset (Literal V)

/-- A line of Res(k): a finite set of terms, read as their disjunction. -/
abbrev KLine (V : Type) : Type := Finset (KTerm V)

/-- The assignment `a` satisfies the line `L`: it makes every literal of some term true. -/
def KLineSat {V : Type} (a : V → Bool) (L : KLine V) : Prop :=
  ∃ T ∈ L, ∀ l ∈ T, a l.1 = l.2

/-- A clause as a line: one one-literal term for each literal. -/
def kLineOfClause {V : Type} [DecidableEq V] (C : Clause V) : KLine V :=
  C.image (fun l => ({l} : KTerm V))

/-- Weakening: `M` holds every term of `L`. -/
def IsResKWeakening {V : Type} (L M : KLine V) : Prop := L ⊆ M

/-- And-introduction: from `C` holding `T₁` and `D` holding `T₂`, the rest of both together
with the term `T₁ ∪ T₂`. -/
def IsResKAndIntro {V : Type} [DecidableEq V] (C D R : KLine V) : Prop :=
  ∃ T₁ T₂ : KTerm V, T₁ ∈ C ∧ T₂ ∈ D ∧ R = (C.erase T₁ ∪ D.erase T₂) ∪ {T₁ ∪ T₂}

/-- And-elimination: a term `T` of `C` is replaced by a nonempty part `T'` of it. -/
def IsResKAndElim {V : Type} [DecidableEq V] (C R : KLine V) : Prop :=
  ∃ T T' : KTerm V, T ∈ C ∧ T' ⊆ T ∧ T'.Nonempty ∧ R = C.erase T ∪ {T'}

/-- Cut: `C` holds the term `T`, `D` holds the one-literal term of the negation of every
literal of `T`, and `R` is the rest of `C` together with the rest of `D`. -/
def IsResKCut {V : Type} [DecidableEq V] (C D R : KLine V) : Prop :=
  ∃ T : KTerm V, T ∈ C ∧ T.Nonempty ∧ (∀ l ∈ T, ({(l.1, !l.2)} : KTerm V) ∈ D) ∧
    R = C.erase T ∪ (D \ T.image (fun l => ({(l.1, !l.2)} : KTerm V)))

/-- `IsResKDerivation k F π`: the list `π`, NEWEST LINE FIRST, is a Res(k) derivation from the
lines `F`; every term of every line has at most `k` literals. The number of lines is
`π.length`. -/
inductive IsResKDerivation {V : Type} [DecidableEq V] (k : ℕ) (F : Set (KLine V)) :
    List (KLine V) → Prop
  | nil : IsResKDerivation k F []
  | ax {π : List (KLine V)} {C : KLine V} :
      IsResKDerivation k F π → C ∈ F → (∀ T ∈ C, T.card ≤ k) → IsResKDerivation k F (C :: π)
  | weak {π : List (KLine V)} {C D : KLine V} :
      IsResKDerivation k F π → C ∈ π → IsResKWeakening C D → (∀ T ∈ D, T.card ≤ k) →
      IsResKDerivation k F (D :: π)
  | andIntro {π : List (KLine V)} {C D R : KLine V} :
      IsResKDerivation k F π → C ∈ π → D ∈ π → IsResKAndIntro C D R → (∀ T ∈ R, T.card ≤ k) →
      IsResKDerivation k F (R :: π)
  | andElim {π : List (KLine V)} {C R : KLine V} :
      IsResKDerivation k F π → C ∈ π → IsResKAndElim C R → IsResKDerivation k F (R :: π)
  | cut {π : List (KLine V)} {C D R : KLine V} :
      IsResKDerivation k F π → C ∈ π → D ∈ π → IsResKCut C D R → IsResKDerivation k F (R :: π)

end PEqualNP.ProofComplexity

namespace SharedPairDerivation197
open PEqualNP.ProofComplexity

theorem memD {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

inductive KStep (V : Type) where
  | ax : Clause V → KStep V
  | wk : ℕ → KStep V
  | ai : ℕ → ℕ → KTerm V → KTerm V → KStep V
  | ae : ℕ → KTerm V → KTerm V → KStep V
  | cut : ℕ → ℕ → KTerm V → KStep V

def chkK {V : Type} [DecidableEq V] (k : ℕ) (ax : Clause V → Bool) :
    List (KLine V × KStep V) → Bool
  | [] => true
  | (R, .ax C) :: t => ax C && decide (kLineOfClause C = R) && decide (∀ T ∈ R, T.card ≤ k) && chkK k ax t
  | (R, .wk i) :: t => decide (i < t.length) && decide ((t.map Prod.fst).getD i ∅ ⊆ R) &&
      decide (∀ T ∈ R, T.card ≤ k) && chkK k ax t
  | (R, .ai i j T₁ T₂) :: t => decide (i < t.length) && decide (j < t.length) &&
      decide (T₁ ∈ (t.map Prod.fst).getD i ∅ ∧ T₂ ∈ (t.map Prod.fst).getD j ∅ ∧
        R = (((t.map Prod.fst).getD i ∅).erase T₁ ∪ ((t.map Prod.fst).getD j ∅).erase T₂) ∪ {T₁ ∪ T₂}) &&
      decide (∀ T ∈ R, T.card ≤ k) && chkK k ax t
  | (R, .ae i T T') :: t => decide (i < t.length) &&
      decide (T ∈ (t.map Prod.fst).getD i ∅ ∧ T' ⊆ T ∧ T'.Nonempty ∧
        R = ((t.map Prod.fst).getD i ∅).erase T ∪ {T'}) && chkK k ax t
  | (R, .cut i j T) :: t => decide (i < t.length) && decide (j < t.length) &&
      decide (T ∈ (t.map Prod.fst).getD i ∅ ∧ T.Nonempty ∧
        (∀ l ∈ T, ({(l.1, !l.2)} : KTerm V) ∈ (t.map Prod.fst).getD j ∅) ∧
        R = ((t.map Prod.fst).getD i ∅).erase T ∪
          ((t.map Prod.fst).getD j ∅ \ T.image (fun l => ({(l.1, !l.2)} : KTerm V)))) && chkK k ax t

theorem chkK_sound {V : Type} [DecidableEq V] (k : ℕ) (F : Set (Clause V)) (ax : Clause V → Bool)
    (hax : ∀ C, ax C = true → C ∈ F) :
    ∀ l, chkK k ax l = true → IsResKDerivation k ((fun C => kLineOfClause C) '' F) (l.map Prod.fst)
  | [], _ => IsResKDerivation.nil
  | (R, .ax C) :: t, h => by
    simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, ht⟩ := h
    exact IsResKDerivation.ax (chkK_sound k F ax hax t ht) ⟨C, hax C h1, h2⟩ h3
  | (R, .wk i) :: t, h => by
    simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi, h1⟩, h2⟩, ht⟩ := h
    exact IsResKDerivation.weak (chkK_sound k F ax hax t ht) (memD _ _ _ (by simpa using hi)) h1 h2
  | (R, .ai i j T₁ T₂) :: t, h => by
    simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hi, hj⟩, h1, h2, h3⟩, h4⟩, ht⟩ := h
    exact IsResKDerivation.andIntro (chkK_sound k F ax hax t ht) (memD _ _ _ (by simpa using hi))
      (memD _ _ _ (by simpa using hj)) ⟨T₁, T₂, h1, h2, h3⟩ h4
  | (R, .ae i T T') :: t, h => by
    simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, h1, h2, h3, h4⟩, ht⟩ := h
    exact IsResKDerivation.andElim (chkK_sound k F ax hax t ht) (memD _ _ _ (by simpa using hi))
      ⟨T, T', h1, h2, h3, h4⟩
  | (R, .cut i j T) :: t, h => by
    simp only [chkK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi, hj⟩, h1, h2, h3, h4⟩, ht⟩ := h
    exact IsResKDerivation.cut (chkK_sound k F ax hax t ht) (memD _ _ _ (by simpa using hi))
      (memD _ _ _ (by simpa using hj)) ⟨T, h1, h2, h3, h4⟩

abbrev W := Fin 5 × Fin 4

def commonAxioms : Finset (Clause W) := {
  {((1,0),true),((1,1),true),((1,2),true),((1,3),true)},
  {((2,0),true),((2,1),true),((2,2),true),((2,3),true)},
  {((3,0),true),((3,1),true),((3,2),true),((3,3),true)},
  {((4,0),true),((4,1),true),((4,2),true),((4,3),true)},
  {((1,1),false),((2,1),false)},
  {((1,2),false),((2,2),false)},
  {((1,3),false),((2,3),false)},
  {((1,1),false),((3,1),false)},
  {((1,2),false),((3,2),false)},
  {((1,3),false),((3,3),false)},
  {((1,1),false),((4,1),false)},
  {((1,2),false),((4,2),false)},
  {((1,3),false),((4,3),false)},
  {((2,1),false),((3,1),false)},
  {((2,2),false),((3,2),false)},
  {((2,3),false),((3,3),false)},
  {((2,1),false),((4,1),false)},
  {((2,2),false),((4,2),false)},
  {((2,3),false),((4,3),false)},
  {((3,1),false),((4,1),false)},
  {((3,2),false),((4,2),false)},
  {((3,3),false),((4,3),false)}
}

def firstSummary : KLine W := {{((1,0),true),((1,1),true)},{((1,0),true),((2,0),true)},{((1,1),true),((2,0),true)},{((1,0),true),((2,1),true)},{((2,0),true),((2,1),true)},{((1,0),true),((3,0),true)},{((1,1),true),((3,0),true)},{((2,0),true),((3,0),true)},{((2,1),true),((3,0),true)},{((1,0),true),((3,1),true)},{((2,0),true),((3,1),true)},{((3,0),true),((3,1),true)},{((1,0),true),((4,0),true)},{((1,1),true),((4,0),true)},{((2,0),true),((4,0),true)},{((2,1),true),((4,0),true)},{((3,0),true),((4,0),true)},{((3,1),true),((4,0),true)},{((1,0),true),((4,1),true)},{((2,0),true),((4,1),true)},{((3,0),true),((4,1),true)},{((4,0),true),((4,1),true)}}

def secondSummary : KLine W := {{((1,2),true),((1,3),true)},{((1,0),true),((2,0),true)},{((1,3),true),((2,2),true)},{((1,2),true),((2,3),true)},{((2,2),true),((2,3),true)},{((1,0),true),((3,0),true)},{((2,0),true),((3,0),true)},{((1,3),true),((3,2),true)},{((2,3),true),((3,2),true)},{((1,2),true),((3,3),true)},{((2,2),true),((3,3),true)},{((3,2),true),((3,3),true)},{((1,0),true),((4,0),true)},{((2,0),true),((4,0),true)},{((3,0),true),((4,0),true)},{((1,3),true),((4,2),true)},{((2,3),true),((4,2),true)},{((3,3),true),((4,2),true)},{((1,2),true),((4,3),true)},{((2,2),true),((4,3),true)},{((3,2),true),((4,3),true)},{((4,2),true),((4,3),true)}}
private def t0 : KTerm W := {((1,0),true)}
private def t1 : KTerm W := {((1,1),false)}
private def t2 : KTerm W := {((1,1),true)}
private def t3 : KTerm W := {((1,0),true),((1,1),true)}
private def t4 : KTerm W := {((1,2),false)}
private def t5 : KTerm W := {((1,2),true)}
private def t6 : KTerm W := {((1,3),false)}
private def t7 : KTerm W := {((1,3),true)}
private def t8 : KTerm W := {((1,2),true),((1,3),true)}
private def t9 : KTerm W := {((2,0),true)}
private def t10 : KTerm W := {((1,0),true),((2,0),true)}
private def t11 : KTerm W := {((1,1),true),((2,0),true)}
private def t12 : KTerm W := {((2,1),false)}
private def t13 : KTerm W := {((2,1),true)}
private def t14 : KTerm W := {((1,0),true),((2,1),true)}
private def t15 : KTerm W := {((2,0),true),((2,1),true)}
private def t16 : KTerm W := {((2,2),false)}
private def t17 : KTerm W := {((2,2),true)}
private def t18 : KTerm W := {((1,3),true),((2,2),true)}
private def t19 : KTerm W := {((2,3),false)}
private def t20 : KTerm W := {((2,3),true)}
private def t21 : KTerm W := {((1,2),true),((2,3),true)}
private def t22 : KTerm W := {((2,2),true),((2,3),true)}
private def t23 : KTerm W := {((3,0),true)}
private def t24 : KTerm W := {((1,0),true),((3,0),true)}
private def t25 : KTerm W := {((1,1),true),((3,0),true)}
private def t26 : KTerm W := {((2,0),true),((3,0),true)}
private def t27 : KTerm W := {((2,1),true),((3,0),true)}
private def t28 : KTerm W := {((3,1),false)}
private def t29 : KTerm W := {((3,1),true)}
private def t30 : KTerm W := {((1,0),true),((3,1),true)}
private def t31 : KTerm W := {((2,0),true),((3,1),true)}
private def t32 : KTerm W := {((3,0),true),((3,1),true)}
private def t33 : KTerm W := {((3,2),false)}
private def t34 : KTerm W := {((3,2),true)}
private def t35 : KTerm W := {((1,3),true),((3,2),true)}
private def t36 : KTerm W := {((2,3),true),((3,2),true)}
private def t37 : KTerm W := {((3,3),false)}
private def t38 : KTerm W := {((3,3),true)}
private def t39 : KTerm W := {((1,2),true),((3,3),true)}
private def t40 : KTerm W := {((2,2),true),((3,3),true)}
private def t41 : KTerm W := {((3,2),true),((3,3),true)}
private def t42 : KTerm W := {((4,0),true)}
private def t43 : KTerm W := {((1,0),true),((4,0),true)}
private def t44 : KTerm W := {((1,1),true),((4,0),true)}
private def t45 : KTerm W := {((2,0),true),((4,0),true)}
private def t46 : KTerm W := {((2,1),true),((4,0),true)}
private def t47 : KTerm W := {((3,0),true),((4,0),true)}
private def t48 : KTerm W := {((3,1),true),((4,0),true)}
private def t49 : KTerm W := {((4,1),false)}
private def t50 : KTerm W := {((4,1),true)}
private def t51 : KTerm W := {((1,0),true),((4,1),true)}
private def t52 : KTerm W := {((2,0),true),((4,1),true)}
private def t53 : KTerm W := {((3,0),true),((4,1),true)}
private def t54 : KTerm W := {((4,0),true),((4,1),true)}
private def t55 : KTerm W := {((4,2),false)}
private def t56 : KTerm W := {((4,2),true)}
private def t57 : KTerm W := {((1,3),true),((4,2),true)}
private def t58 : KTerm W := {((2,3),true),((4,2),true)}
private def t59 : KTerm W := {((3,3),true),((4,2),true)}
private def t60 : KTerm W := {((4,3),false)}
private def t61 : KTerm W := {((4,3),true)}
private def t62 : KTerm W := {((1,2),true),((4,3),true)}
private def t63 : KTerm W := {((2,2),true),((4,3),true)}
private def t64 : KTerm W := {((3,2),true),((4,3),true)}
private def t65 : KTerm W := {((4,2),true),((4,3),true)}

private def cert : List (KLine W × KStep W) := [
  ({t8, t10, t18, t21, t22, t24, t26, t35, t36, t39, t40, t41, t43, t45, t47, t57, t58, t59, t62, t63, t64, t65}, .ai 38 0 t0 t9),
  ({t8, t9, t18, t21, t22, t24, t35, t36, t39, t40, t41, t43, t47, t57, t58, t59, t62, t63, t64, t65}, .ai 30 0 t0 t23),
  ({t8, t9, t18, t21, t22, t23, t35, t36, t39, t40, t41, t43, t57, t58, t59, t62, t63, t64, t65}, .ai 22 0 t0 t42),
  ({t8, t9, t18, t21, t22, t23, t35, t36, t39, t40, t41, t42, t57, t58, t59, t62, t63, t64, t65}, .ai 3 0 t5 t7),
  ({t7, t9, t21, t22, t23, t36, t39, t40, t41, t42, t58, t59, t62, t63, t64, t65}, .ai 5 0 t5 t20),
  ({t7, t9, t20, t23, t39, t40, t41, t42, t59, t62, t63, t64, t65}, .ai 5 0 t5 t38),
  ({t7, t9, t20, t23, t38, t42, t62, t63, t64, t65}, .ai 5 105 t5 t61),
  ({t5, t9, t18, t22, t23, t35, t36, t40, t41, t42, t57, t58, t59, t63, t64, t65}, .ai 2 0 t7 t17),
  ({t5, t9, t17, t23, t35, t36, t41, t42, t57, t58, t59, t64, t65}, .ai 5 0 t7 t34),
  ({t5, t9, t17, t23, t34, t42, t57, t58, t59, t65}, .ai 5 103 t7 t56),
  ({t5, t7, t9, t22, t23, t36, t40, t41, t42, t58, t59, t63, t64, t65}, .ai 3 0 t17 t20),
  ({t5, t7, t9, t20, t23, t40, t41, t42, t59, t63, t64, t65}, .ai 5 0 t17 t38),
  ({t5, t7, t9, t20, t23, t38, t42, t63, t64, t65}, .ai 5 0 t17 t61),
  ({t5, t7, t9, t20, t23, t38, t42, t61}, .wk 98),
  ({t5, t7, t9, t17, t23, t36, t41, t42, t58, t59, t64, t65}, .ai 2 0 t20 t34),
  ({t5, t7, t9, t17, t23, t34, t42, t58, t59, t65}, .ai 4 0 t20 t56),
  ({t5, t7, t9, t17, t23, t34, t42, t56}, .wk 96),
  ({t5, t7, t9, t17, t20, t23, t41, t42, t59, t64, t65}, .ai 2 0 t34 t38),
  ({t5, t7, t9, t17, t20, t23, t38, t42, t64, t65}, .ai 3 0 t34 t61),
  ({t5, t7, t9, t17, t20, t23, t38, t42, t61}, .wk 92),
  ({t5, t7, t9, t17, t20, t23, t34, t42, t59, t65}, .ai 1 0 t38 t56),
  ({t5, t7, t9, t17, t20, t23, t34, t42, t56}, .wk 91),
  ({t5, t7, t9, t17, t20, t23, t34, t38, t42, t65}, .ai 1 0 t56 t61),
  ({t5, t7, t9, t17, t20, t23, t34, t38, t42, t61}, .wk 88),
  ({t5, t7, t9, t17, t20, t23, t34, t38, t42, t56}, .wk 88),
  ({t0, t8, t9, t18, t21, t22, t23, t35, t36, t39, t40, t41, t57, t58, t59, t62, t63, t64, t65}, .ai 3 0 t5 t7),
  ({t0, t7, t9, t21, t22, t23, t36, t39, t40, t41, t58, t59, t62, t63, t64, t65}, .ai 50 0 t5 t20),
  ({t0, t7, t9, t20, t23, t39, t40, t41, t59, t62, t63, t64, t65}, .ai 50 0 t5 t38),
  ({t0, t7, t9, t20, t23, t38, t62, t63, t64, t65}, .ai 50 103 t5 t61),
  ({t0, t5, t9, t18, t22, t23, t35, t36, t40, t41, t57, t58, t59, t63, t64, t65}, .ai 47 0 t7 t17),
  ({t0, t5, t9, t17, t23, t35, t36, t41, t57, t58, t59, t64, t65}, .ai 49 0 t7 t34),
  ({t0, t5, t9, t17, t23, t34, t57, t58, t59, t65}, .ai 49 128 t7 t56),
  ({t0, t8, t9, t18, t21, t22, t35, t36, t39, t40, t41, t47, t57, t58, t59, t62, t63, t64, t65}, .ai 3 0 t5 t7),
  ({t0, t7, t9, t21, t22, t36, t39, t40, t41, t47, t58, t59, t62, t63, t64, t65}, .ai 48 0 t5 t20),
  ({t0, t7, t9, t20, t39, t40, t41, t47, t59, t62, t63, t64, t65}, .ai 48 0 t5 t38),
  ({t0, t7, t9, t20, t38, t47, t62, t63, t64, t65}, .ai 48 9 t5 t61),
  ({t0, t5, t9, t18, t22, t35, t36, t40, t41, t47, t57, t58, t59, t63, t64, t65}, .ai 45 0 t7 t17),
  ({t0, t5, t9, t17, t35, t36, t41, t47, t57, t58, t59, t64, t65}, .ai 51 0 t7 t34),
  ({t0, t5, t9, t17, t34, t47, t57, t58, t59, t65}, .ai 51 16 t7 t56),
  ({t0, t8, t18, t21, t22, t26, t35, t36, t39, t40, t41, t45, t47, t57, t58, t59, t62, t63, t64, t65}, .ai 10 0 t5 t7),
  ({t0, t7, t21, t22, t26, t36, t39, t40, t41, t45, t47, t58, t59, t62, t63, t64, t65}, .ai 19 0 t5 t20),
  ({t0, t7, t20, t26, t39, t40, t41, t45, t47, t59, t62, t63, t64, t65}, .ai 6 0 t5 t38),
  ({t0, t7, t20, t26, t38, t45, t47, t62, t63, t64, t65}, .ai 3 0 t5 t61),
  ({t0, t7, t20, t26, t38, t45, t47, t61}, .ai 1 0 t9 t23),
  ({t0, t7, t20, t23, t38, t45, t61}, .ai 87 69 t9 t42),
  ({t0, t7, t9, t20, t38, t47, t61}, .ai 86 77 t23 t42),
  ({t0, t5, t7, t20, t26, t38, t45, t47, t63, t64, t65}, .ai 37 0 t9 t23),
  ({t0, t5, t7, t20, t23, t38, t45, t63, t64, t65}, .ai 31 16 t9 t42),
  ({t0, t5, t7, t20, t26, t40, t41, t45, t47, t59, t63, t64, t65}, .ai 34 0 t9 t23),
  ({t0, t5, t7, t20, t23, t40, t41, t45, t59, t63, t64, t65}, .ai 28 13 t9 t42),
  ({t0, t5, t18, t22, t26, t35, t36, t40, t41, t45, t47, t57, t58, t59, t63, t64, t65}, .ai 9 0 t7 t17),
  ({t0, t5, t17, t26, t35, t36, t41, t45, t47, t57, t58, t59, t64, t65}, .ai 6 0 t7 t34),
  ({t0, t5, t17, t26, t34, t45, t47, t57, t58, t59, t65}, .ai 3 0 t7 t56),
  ({t0, t5, t17, t26, t34, t45, t47, t56}, .ai 1 0 t9 t23),
  ({t0, t5, t17, t23, t34, t45, t56}, .ai 105 86 t9 t42),
  ({t0, t5, t9, t17, t34, t47, t56}, .ai 104 94 t23 t42),
  ({t0, t5, t7, t17, t26, t34, t45, t47, t58, t59, t65}, .ai 33 0 t9 t23),
  ({t0, t5, t7, t17, t23, t34, t45, t58, t59, t65}, .ai 23 9 t9 t42),
  ({t0, t5, t7, t17, t26, t36, t41, t45, t47, t58, t59, t64, t65}, .ai 30 0 t9 t23),
  ({t0, t5, t7, t17, t23, t36, t41, t45, t58, t59, t64, t65}, .ai 20 6 t9 t42),
  ({t0, t5, t7, t22, t26, t36, t40, t41, t45, t47, t58, t59, t63, t64, t65}, .ai 21 0 t9 t23),
  ({t0, t5, t7, t22, t23, t36, t40, t41, t45, t58, t59, t63, t64, t65}, .ai 15 0 t9 t42),
  ({t0, t5, t7, t22, t23, t36, t40, t41, t42, t58, t59, t63, t64, t65}, .ai 3 0 t17 t20),
  ({t0, t5, t7, t20, t23, t40, t41, t42, t59, t63, t64, t65}, .ai 5 0 t17 t38),
  ({t0, t5, t7, t20, t23, t38, t42, t63, t64, t65}, .ai 5 0 t17 t61),
  ({t0, t5, t7, t20, t23, t38, t42, t61}, .wk 48),
  ({t0, t5, t7, t17, t23, t36, t41, t42, t58, t59, t64, t65}, .ai 2 0 t20 t34),
  ({t0, t5, t7, t17, t23, t34, t42, t58, t59, t65}, .ai 4 0 t20 t56),
  ({t0, t5, t7, t17, t23, t34, t42, t56}, .wk 72),
  ({t0, t5, t7, t17, t20, t23, t41, t42, t59, t64, t65}, .ai 2 0 t34 t38),
  ({t0, t5, t7, t17, t20, t23, t38, t42, t64, t65}, .ai 3 0 t34 t61),
  ({t0, t5, t7, t17, t20, t23, t38, t42, t61}, .wk 42),
  ({t0, t5, t7, t17, t20, t23, t34, t42, t59, t65}, .ai 1 0 t38 t56),
  ({t0, t5, t7, t17, t20, t23, t34, t42, t56}, .wk 67),
  ({t0, t5, t7, t17, t20, t23, t34, t38, t42, t65}, .ai 1 0 t56 t61),
  ({t0, t5, t7, t17, t20, t23, t34, t38, t42, t61}, .wk 38),
  ({t0, t5, t7, t17, t20, t23, t34, t38, t42, t56}, .wk 64),
  ({t0, t5, t7, t9, t22, t23, t36, t40, t41, t58, t59, t63, t64, t65}, .ai 2 0 t17 t20),
  ({t0, t5, t7, t9, t20, t23, t40, t41, t59, t63, t64, t65}, .ai 25 0 t17 t38),
  ({t0, t5, t7, t9, t20, t23, t38, t63, t64, t65}, .ai 25 7 t17 t61),
  ({t0, t5, t7, t9, t17, t23, t36, t41, t58, t59, t64, t65}, .ai 23 0 t20 t34),
  ({t0, t5, t7, t9, t17, t23, t34, t58, t59, t65}, .ai 25 11 t20 t56),
  ({t0, t5, t7, t9, t22, t36, t40, t41, t47, t58, t59, t63, t64, t65}, .ai 6 0 t17 t20),
  ({t0, t5, t7, t9, t20, t40, t41, t47, t59, t63, t64, t65}, .ai 11 0 t17 t38),
  ({t0, t5, t7, t9, t20, t38, t47, t63, t64, t65}, .ai 3 0 t17 t61),
  ({t0, t5, t7, t9, t20, t38, t47, t61}, .ai 1 0 t23 t42),
  ({t0, t5, t7, t9, t20, t38, t42, t61}, .wk 36),
  ({t0, t5, t7, t9, t20, t23, t38, t61}, .wk 44),
  ({t0, t5, t7, t9, t17, t20, t38, t47, t64, t65}, .ai 16 8 t23 t42),
  ({t0, t5, t7, t9, t17, t36, t41, t47, t58, t59, t64, t65}, .ai 5 0 t20 t34),
  ({t0, t5, t7, t9, t17, t34, t47, t58, t59, t65}, .ai 3 0 t20 t56),
  ({t0, t5, t7, t9, t17, t34, t47, t56}, .ai 1 0 t23 t42),
  ({t0, t5, t7, t9, t17, t34, t42, t56}, .wk 57),
  ({t0, t5, t7, t9, t17, t23, t34, t56}, .wk 66),
  ({t0, t5, t7, t9, t17, t20, t34, t47, t59, t65}, .ai 12 4 t23 t42),
  ({t0, t5, t7, t9, t17, t20, t41, t47, t59, t64, t65}, .ai 8 0 t23 t42),
  ({t0, t5, t7, t9, t17, t20, t41, t42, t59, t64, t65}, .ai 2 0 t34 t38),
  ({t0, t5, t7, t9, t17, t20, t38, t42, t64, t65}, .ai 3 0 t34 t61),
  ({t0, t5, t7, t9, t17, t20, t38, t42, t61}, .wk 24),
  ({t0, t5, t7, t9, t17, t20, t34, t42, t59, t65}, .ai 1 0 t38 t56),
  ({t0, t5, t7, t9, t17, t20, t34, t42, t56}, .wk 49),
  ({t0, t5, t7, t9, t17, t20, t34, t38, t42, t65}, .ai 1 0 t56 t61),
  ({t0, t5, t7, t9, t17, t20, t34, t38, t42, t61}, .wk 20),
  ({t0, t5, t7, t9, t17, t20, t34, t38, t42, t56}, .wk 46),
  ({t0, t5, t7, t9, t17, t20, t23, t41, t59, t64, t65}, .ai 2 0 t34 t38),
  ({t0, t5, t7, t9, t17, t20, t23, t38, t64, t65}, .ai 3 0 t34 t61),
  ({t0, t5, t7, t9, t17, t20, t23, t38, t61}, .wk 25),
  ({t0, t5, t7, t9, t17, t20, t23, t34, t59, t65}, .ai 1 0 t38 t56),
  ({t0, t5, t7, t9, t17, t20, t23, t34, t56}, .wk 51),
  ({t0, t5, t7, t9, t17, t20, t23, t34, t38, t65}, .ai 1 0 t56 t61),
  ({t0, t5, t7, t9, t17, t20, t23, t34, t38, t61}, .wk 21),
  ({t0, t5, t7, t9, t17, t20, t23, t34, t38, t56}, .wk 48),
  ({t7, t9, t20, t23, t38, t42, t61}, .wk 119),
  ({t5, t9, t17, t23, t34, t42, t56}, .wk 129),
  ({t0, t7, t20, t23, t38, t42, t61}, .wk 0),
  ({t0, t7, t23, t38, t42, t61}, .cut 4 0 t1),
  ({t0, t2, t7, t23, t38, t42, t61}, .cut 169 0 t5),
  ({t4, t23, t38, t42, t61}, .cut 160 0 t33),
  ({t4, t23, t34, t38, t42, t61}, .cut 165 0 t29),
  ({t4, t28, t42, t61}, .cut 147 94 t49),
  ({t1, t23, t38, t42, t61}, .cut 158 0 t28),
  ({t1, t23, t29, t38, t42, t61}, .cut 162 0 t34),
  ({t1, t33, t42, t61}, .cut 143 36 t55),
  ({t0, t7, t9, t20, t38, t42, t61}, .wk 0),
  ({t0, t7, t9, t20, t42, t61}, .cut 4 0 t1),
  ({t0, t2, t7, t9, t20, t42, t61}, .cut 160 0 t5),
  ({t4, t9, t20, t42, t61}, .cut 154 0 t16),
  ({t4, t9, t17, t20, t42, t61}, .cut 157 0 t13),
  ({t4, t12, t42, t61}, .cut 141 85 t49),
  ({t1, t9, t20, t42, t61}, .cut 152 0 t12),
  ({t1, t9, t13, t20, t42, t61}, .cut 154 0 t17),
  ({t1, t16, t42, t61}, .cut 137 27 t55),
  ({t0, t7, t9, t20, t23, t38, t61}, .wk 0),
  ({t0, t7, t9, t20, t23, t38}, .cut 4 0 t1),
  ({t0, t2, t7, t9, t20, t23, t38}, .cut 151 0 t5),
  ({t4, t9, t20, t23, t38}, .cut 145 0 t16),
  ({t4, t9, t17, t20, t23, t38}, .cut 148 0 t13),
  ({t4, t12, t23, t38}, .cut 135 87 t28),
  ({t1, t9, t20, t23, t38}, .cut 143 0 t12),
  ({t1, t9, t13, t20, t23, t38}, .cut 145 0 t17),
  ({t1, t16, t23, t38}, .cut 131 28 t33),
  ({t0, t5, t17, t23, t34, t42, t56}, .wk 0),
  ({t0, t5, t23, t34, t42, t56}, .cut 4 0 t1),
  ({t0, t2, t5, t23, t34, t42, t56}, .cut 142 0 t7),
  ({t6, t23, t34, t42, t56}, .cut 132 0 t37),
  ({t6, t23, t34, t38, t42, t56}, .cut 138 0 t29),
  ({t6, t28, t42, t56}, .cut 120 63 t49),
  ({t1, t23, t34, t42, t56}, .cut 131 0 t28),
  ({t1, t23, t29, t34, t42, t56}, .cut 135 0 t38),
  ({t1, t37, t42, t56}, .cut 115 9 t60),
  ({t0, t5, t9, t17, t34, t42, t56}, .wk 0),
  ({t0, t5, t9, t17, t42, t56}, .cut 4 0 t1),
  ({t0, t2, t5, t9, t17, t42, t56}, .cut 133 0 t7),
  ({t6, t9, t17, t42, t56}, .cut 126 0 t19),
  ({t6, t9, t17, t20, t42, t56}, .cut 130 0 t13),
  ({t6, t12, t42, t56}, .cut 114 54 t49),
  ({t1, t9, t17, t42, t56}, .cut 125 0 t12),
  ({t1, t9, t13, t17, t42, t56}, .cut 127 0 t20),
  ({t1, t19, t42, t56}, .cut 109 0 t60),
  ({t1, t42, t56, t61}, .cut 116 123 t49),
  ({t0, t5, t9, t17, t23, t34, t56}, .wk 0),
  ({t0, t5, t9, t17, t23, t34}, .cut 4 0 t1),
  ({t0, t2, t5, t9, t17, t23, t34}, .cut 123 0 t7),
  ({t6, t9, t17, t23, t34}, .cut 116 0 t19),
  ({t6, t9, t17, t20, t23, t34}, .cut 120 0 t13),
  ({t6, t12, t23, t34}, .cut 107 55 t28),
  ({t1, t9, t17, t23, t34}, .cut 115 0 t12),
  ({t1, t9, t13, t17, t23, t34}, .cut 117 0 t20),
  ({t1, t19, t23, t34}, .cut 102 0 t37),
  ({t1, t23, t34, t38}, .cut 109 114 t28),
  ({t3, t10, t11, t14, t15, t24, t25, t26, t27, t30, t31, t32, t43, t44, t45, t46, t47, t48, t51, t52, t53, t54}, .ai 6 0 t0 t9),
  ({t3, t9, t14, t24, t25, t27, t30, t32, t43, t44, t46, t47, t48, t51, t53, t54}, .ai 11 0 t0 t23),
  ({t3, t9, t14, t23, t30, t43, t44, t46, t48, t51, t54}, .ai 15 0 t0 t42),
  ({t3, t9, t14, t23, t30, t42, t51}, .ai 52 0 t0 t2),
  ({t2, t9, t14, t23, t30, t42, t51}, .ai 52 0 t0 t13),
  ({t2, t9, t13, t23, t30, t42, t51}, .ai 15 0 t0 t29),
  ({t2, t9, t13, t23, t29, t42, t51}, .ai 16 17 t0 t50),
  ({t0, t11, t15, t25, t26, t27, t31, t32, t44, t45, t46, t47, t48, t52, t53, t54}, .ai 5 0 t9 t23),
  ({t0, t11, t15, t23, t31, t44, t45, t46, t48, t52, t54}, .ai 9 0 t9 t42),
  ({t0, t11, t15, t23, t31, t42, t52}, .ai 0 46 t2 t9),
  ({t0, t2, t15, t23, t31, t42, t52}, .ai 46 0 t9 t13),
  ({t0, t2, t13, t23, t31, t42, t52}, .ai 9 0 t9 t29),
  ({t0, t2, t13, t23, t29, t42, t52}, .ai 10 12 t9 t50),
  ({t0, t9, t25, t27, t32, t44, t46, t47, t48, t53, t54}, .ai 4 0 t23 t42),
  ({t0, t9, t25, t27, t32, t42, t53}, .ai 0 41 t2 t23),
  ({t0, t2, t9, t27, t32, t42, t53}, .ai 0 41 t13 t23),
  ({t0, t2, t9, t13, t32, t42, t53}, .ai 4 0 t23 t29),
  ({t0, t2, t9, t13, t29, t42, t53}, .ai 5 16 t23 t50),
  ({t0, t9, t23, t44, t46, t48, t54}, .ai 0 37 t2 t42),
  ({t0, t2, t9, t23, t46, t48, t54}, .ai 0 37 t13 t42),
  ({t0, t2, t9, t13, t23, t48, t54}, .ai 1 0 t29 t42),
  ({t0, t2, t9, t13, t23, t42}, .wk 34),
  ({t0, t2, t9, t13, t23, t29, t54}, .ai 0 22 t42 t50),
  ({t0, t2, t9, t13, t23, t29, t42}, .wk 32),
  ({t2, t9, t13, t23, t29, t42, t50}, .wk 60),
  ({t0, t2, t13, t23, t29, t42, t50}, .wk 0),
  ({t0, t2, t23, t29, t42, t50}, .cut 4 0 t4),
  ({t0, t2, t5, t23, t29, t42, t50}, .cut 88 0 t7),
  ({t6, t23, t29, t42, t50}, .cut 78 0 t37),
  ({t6, t23, t29, t38, t42, t50}, .cut 84 0 t34),
  ({t6, t33, t42, t50}, .cut 65 9 t55),
  ({t4, t23, t29, t42, t50}, .cut 76 0 t33),
  ({t4, t23, t29, t34, t42, t50}, .cut 81 0 t38),
  ({t4, t37, t42, t50}, .cut 61 10 t60),
  ({t0, t2, t9, t13, t29, t42, t50}, .wk 0),
  ({t0, t2, t9, t13, t42, t50}, .cut 5 0 t4),
  ({t0, t2, t5, t9, t13, t42, t50}, .cut 79 0 t7),
  ({t6, t9, t13, t42, t50}, .cut 72 0 t19),
  ({t6, t9, t13, t20, t42, t50}, .cut 76 0 t17),
  ({t6, t16, t42, t50}, .cut 59 0 t55),
  ({t6, t42, t50, t56}, .cut 63 72 t60),
  ({t4, t9, t13, t42, t50}, .cut 69 0 t16),
  ({t4, t9, t13, t17, t42, t50}, .cut 72 0 t20),
  ({t4, t19, t42, t50}, .cut 54 0 t60),
  ({t4, t42, t50, t61}, .cut 60 68 t55),
  ({t0, t2, t9, t13, t23, t29, t50}, .wk 0),
  ({t0, t2, t9, t13, t23, t29}, .cut 5 0 t4),
  ({t0, t2, t5, t9, t13, t23, t29}, .cut 68 0 t7),
  ({t6, t9, t13, t23, t29}, .cut 61 0 t19),
  ({t6, t9, t13, t20, t23, t29}, .cut 65 0 t17),
  ({t6, t16, t23, t29}, .cut 51 0 t33),
  ({t6, t23, t29, t34}, .cut 55 62 t37),
  ({t4, t9, t13, t23, t29}, .cut 58 0 t16),
  ({t4, t9, t13, t17, t23, t29}, .cut 61 0 t20),
  ({t4, t19, t23, t29}, .cut 46 0 t37),
  ({t4, t23, t29, t38}, .cut 52 58 t33),
  ({t0, t9, t23, t42}, .cut 25 0 t1),
  ({t0, t2, t9, t23, t42}, .cut 12 0 t4),
  ({t0, t2, t5, t9, t23, t42}, .cut 57 0 t7),
  ({t6, t9, t23, t42}, .cut 50 0 t19),
  ({t6, t9, t20, t23, t42}, .cut 46 0 t37),
  ({t6, t9, t20, t23, t38, t42}, .cut 42 0 t60),
  ({t9, t20, t23, t38, t42, t61}, .cut 4 0 t12),
  ({t9, t13, t20, t23, t38, t42, t61}, .cut 51 0 t17),
  ({t16, t23, t38, t42, t61}, .cut 37 0 t33),
  ({t16, t23, t34, t38, t42, t61}, .cut 48 0 t29),
  ({t16, t28, t42, t61}, .cut 30 27 t49),
  ({t12, t23, t38, t42, t61}, .cut 35 0 t28),
  ({t12, t23, t29, t38, t42, t61}, .cut 45 0 t34),
  ({t12, t33, t42, t61}, .cut 26 8 t55),
  ({t4, t9, t23, t42}, .cut 40 0 t16),
  ({t4, t9, t17, t23, t42}, .cut 36 0 t33),
  ({t4, t9, t17, t23, t34, t42}, .cut 32 0 t55),
  ({t9, t17, t23, t34, t42, t56}, .cut 5 0 t19),
  ({t9, t17, t20, t23, t34, t42, t56}, .cut 40 0 t13),
  ({t12, t23, t34, t42, t56}, .cut 27 0 t28),
  ({t12, t23, t29, t34, t42, t56}, .cut 37 0 t38),
  ({t12, t37, t42, t56}, .cut 17 0 t60),
  ({t12, t42, t56, t61}, .cut 21 34 t49),
  ({t19, t23, t34, t42, t56}, .cut 21 0 t37),
  ({t19, t23, t34, t38, t42, t56}, .cut 33 0 t29),
  ({t19, t28, t42, t56}, .cut 15 8 t49),
  ({t1, t9, t23, t42}, .cut 29 0 t12),
  ({t1, t9, t13, t23, t42}, .cut 25 0 t28),
  ({t1, t9, t13, t23, t29, t42}, .cut 21 0 t49),
  ({t9, t13, t23, t29, t42, t50}, .cut 5 0 t16),
  ({t9, t13, t17, t23, t29, t42, t50}, .cut 28 0 t20),
  ({t19, t23, t29, t42, t50}, .cut 13 0 t37),
  ({t19, t23, t29, t38, t42, t50}, .cut 25 0 t34),
  ({t19, t33, t42, t50}, .cut 6 0 t55),
  ({t19, t42, t50, t56}, .cut 7 22 t60),
  ({t16, t23, t29, t42, t50}, .cut 10 0 t33),
  ({t16, t23, t29, t34, t42, t50}, .cut 21 0 t38),
  ({t16, t37, t42, t50}, .cut 1 0 t60),
  ({t16, t42, t50, t61}, .cut 4 18 t55),
  ({t37, t60}, .ax {((3,3),false),((4,3),false)}),
  ({t33, t55}, .ax {((3,2),false),((4,2),false)}),
  ({t28, t49}, .ax {((3,1),false),((4,1),false)}),
  ({t19, t60}, .ax {((2,3),false),((4,3),false)}),
  ({t16, t55}, .ax {((2,2),false),((4,2),false)}),
  ({t12, t49}, .ax {((2,1),false),((4,1),false)}),
  ({t19, t37}, .ax {((2,3),false),((3,3),false)}),
  ({t16, t33}, .ax {((2,2),false),((3,2),false)}),
  ({t12, t28}, .ax {((2,1),false),((3,1),false)}),
  ({t6, t60}, .ax {((1,3),false),((4,3),false)}),
  ({t4, t55}, .ax {((1,2),false),((4,2),false)}),
  ({t1, t49}, .ax {((1,1),false),((4,1),false)}),
  ({t6, t37}, .ax {((1,3),false),((3,3),false)}),
  ({t4, t33}, .ax {((1,2),false),((3,2),false)}),
  ({t1, t28}, .ax {((1,1),false),((3,1),false)}),
  ({t6, t19}, .ax {((1,3),false),((2,3),false)}),
  ({t4, t16}, .ax {((1,2),false),((2,2),false)}),
  ({t1, t12}, .ax {((1,1),false),((2,1),false)}),
  ({t42, t50, t56, t61}, .ax {((4,0),true),((4,1),true),((4,2),true),((4,3),true)}),
  ({t23, t29, t34, t38}, .ax {((3,0),true),((3,1),true),((3,2),true),((3,3),true)}),
  ({t9, t13, t17, t20}, .ax {((2,0),true),((2,1),true),((2,2),true),((2,3),true)}),
  ({t0, t2, t5, t7}, .ax {((1,0),true),((1,1),true),((1,2),true),((1,3),true)})
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem correct : chkK 2 (fun C => decide (C ∈ commonAxioms)) cert = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem physical_pair : ∃ π : List (KLine W),
    IsResKDerivation 2 (kLineOfClause '' (↑commonAxioms : Set (Clause W))) π ∧
    firstSummary ∈ π ∧ secondSummary ∈ π ∧ π.length = 287 := by
  refine ⟨cert.map Prod.fst, ?_, ?_⟩
  · exact chkK_sound 2 (↑commonAxioms : Set (Clause W)) _
      (fun C h => of_decide_eq_true h) cert correct
  · decide +kernel

end SharedPairDerivation197
