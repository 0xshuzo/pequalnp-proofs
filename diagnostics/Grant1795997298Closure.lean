import PEqualNP.Defs
import Mathlib

namespace P19004.CoreCode
abbrev V := BitVec 11
def allRows : V := 2047
def part (x a : V) : V := if x &&& a = x then a else allRows
def rawList : List V := [579,332,240,1157,1298,1576]

def meet (x : V) (bank : List V) : V := bank.foldr (fun w z => part x w &&& z) allRows
def good (bank : List V) (v : V) : Prop := meet v bank = v

def four (a b c d e f g h : V) : Prop :=
  let l0 := rawList
  let l1 := (a ||| b) :: l0
  let l2 := (c ||| d) :: l1
  let l3 := (e ||| f) :: l2
  let l4 := (g ||| h) :: l3
  good l0 a ∧ good l0 b ∧ good l1 c ∧ good l1 d ∧ good l2 e ∧ good l2 f ∧
  good l3 g ∧ good l3 h ∧ good l4 63


def sub (x y : V) : Prop := x &&& y = x
lemma reflS (x : V) : sub x x := by unfold sub; bv_decide
lemma transS {a b c : V} (h : sub a b) (k : sub b c) : sub a c := by unfold sub at *; bv_decide
lemma andS (a b : V) : sub (a &&& b) a ∧ sub (a &&& b) b := by unfold sub; bv_decide
lemma toAnd {a b c : V} (h : sub a b) (k : sub a c) : sub a (b &&& c) := by unfold sub at *; bv_decide
lemma antisymmS {a b : V} (h : sub a b) (k : sub b a) : a = b := by unfold sub at *; bv_decide
lemma subTop (x : V) : sub x allRows := by unfold sub allRows; bv_decide
lemma intoMeet (x : V) (B : List V) : sub x (meet x B) := by
  induction B with
  | nil => exact subTop x
  | cons a B ih =>
    apply toAnd _ ih
    by_cases h : sub x a
    · rw [show part x a = a from if_pos h]; exact h
    · rw [show part x a = allRows from if_neg h]; exact subTop x
lemma meetSub (x : V) (B : List V) {a : V} (h : a ∈ B) (k : sub x a) : sub (meet x B) a := by
  induction B with
  | nil => cases h
  | cons b B ih =>
    rcases List.mem_cons.mp h with eq|later
    · subst b
      have choose : part x a = a := if_pos k
      change sub (part x a &&& meet x B) a
      rw [choose]
      exact (andS _ _).1
    · exact transS (andS _ _).2 (ih later)

def Gen (B : List V) (x : V) : Prop :=
  ∀ y, (∀ a ∈ B, sub x a → sub y a) → sub y x
lemma goodGen {B : List V} {x : V} (h : Gen B x) : good B x :=
  antisymmS (h _ (fun a ha k => meetSub _ _ ha k)) (intoMeet _ _)
lemma atom {B : List V} {x : V} (h : x ∈ B) : Gen B x := fun _ p => p x h (reflS _)
lemma genTop (B : List V) : Gen B allRows := fun y _ => subTop y
lemma genAnd {B : List V} {a b : V} (h : Gen B a) (k : Gen B b) : Gen B (a &&& b) := by
  intro u p
  exact toAnd (h _ (fun v hv s => p v hv (transS (andS _ _).1 s)))
    (k _ (fun v hv s => p v hv (transS (andS _ _).2 s)))
lemma grow {B : List V} {x : V} (h : Gen B x) (w : V) : Gen (w::B) x :=
  fun u p => h u (fun a ha => p a (List.mem_cons_of_mem w ha))
lemma zeroRaw : Gen rawList 0 := by
  have a : Gen rawList 579 := atom (by decide)
  have b : Gen rawList 332 := atom (by decide)
  have c : Gen rawList 1157 := atom (by decide)
  exact genAnd (genAnd a b) c

inductive Plan (t : V) : ℕ → List V → Prop
  | done {B} : Gen B t → Plan t 0 B
  | more {k B a b} : Gen B a → Gen B b → Plan t k ((a ||| b)::B) → Plan t (k+1) B

theorem pad {t : V} {B : List V} {k : ℕ} (p : Plan t k B) : Plan t (k+1) B := by
  induction p with
  | done h => exact .more (genTop _) (genTop _) (.done (grow h _))
  | more h k _ ih => exact .more h k ih

theorem widen {t : V} {B : List V} {k : ℕ} (p : Plan t k B) : ∀ m, k ≤ m → Plan t m B := by
  intro m h
  induction h with
  | refl => exact p
  | step _ ih => exact pad ih

lemma extractFour (p : Plan 63 4 rawList) : ∃ a b c d e f g h, four a b c d e f g h := by
  cases p with
  | more ha hb p =>
    cases p with
    | more hc hd p =>
      cases p with
      | more he hf p =>
        cases p with
        | more hg hh p =>
          cases p with
          | done endP =>
            exact ⟨_,_,_,_,_,_,_,_,goodGen ha,goodGen hb,goodGen hc,goodGen hd,
              goodGen he,goodGen hf,goodGen hg,goodGen hh,goodGen endP⟩
end P19004.CoreCode
