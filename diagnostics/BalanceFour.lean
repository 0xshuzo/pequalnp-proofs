import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_133_BalanceFour
open PEqualNP.ProofComplexity

theorem memD {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

-- Res(lin): the assignment check of a weakening runs over the variables vs only
def ext {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (b : Bool) : V → Bool :=
  fun w => if w = v then b else a w

def allA {V : Type} [DecidableEq V] : List V → List (V → Bool)
  | [] => [fun _ => false]
  | v :: vs => (allA vs).flatMap (fun a => [ext a v false, ext a v true])

theorem allA_cover {V : Type} [DecidableEq V] :
    ∀ (vs : List V) (a : V → Bool), ∃ b ∈ allA vs, ∀ v ∈ vs, b v = a v
  | [], a => ⟨fun _ => false, by simp [allA], by simp⟩
  | v :: vs, a => by
    obtain ⟨b, hb, hba⟩ := allA_cover vs a
    refine ⟨ext b v (a v), ?_, ?_⟩
    · simp only [allA, List.mem_flatMap]
      exact ⟨b, hb, by cases a v <;> simp⟩
    · intro w hw
      simp only [ext]
      split_ifs with hwv
      · rw [hwv]
      · exact hba w (by simpa [hwv] using hw)

def satB {V : Type} (a : V → Bool) (C : LinClause V) : Bool :=
  decide (∃ q ∈ C, decide (Odd (q.1.filter (fun v => a v = true)).card) = q.2)

theorem satB_iff {V : Type} (a : V → Bool) (C : LinClause V) :
    satB a C = true ↔ LinClauseSat a C := by
  unfold satB LinClauseSat LinEqSat
  simp only [decide_eq_true_eq]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rcases q with ⟨f, b⟩
  cases b <;> simp

theorem sat_congr {V : Type} (a b : V → Bool) (C : LinClause V) (vs : List V)
    (hv : ∀ q ∈ C, ∀ v ∈ q.1, v ∈ vs) (hab : ∀ v ∈ vs, b v = a v) :
    LinClauseSat b C ↔ LinClauseSat a C := by
  unfold LinClauseSat LinEqSat
  refine exists_congr fun q => and_congr_right fun hq => ?_
  rw [Finset.filter_congr (fun v hv' => by rw [hab v (hv q hq v hv')])]

def wkB {V : Type} [DecidableEq V] (vs : List V) (C D : LinClause V) : Bool :=
  decide (∀ q ∈ C, ∀ v ∈ q.1, v ∈ vs) && decide (∀ q ∈ D, ∀ v ∈ q.1, v ∈ vs) &&
    (allA vs).all (fun a => !satB a C || satB a D)

theorem wkB_sound {V : Type} [DecidableEq V] (vs : List V) (C D : LinClause V)
    (h : wkB vs C D = true) : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D := by
  simp only [wkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hC, hD⟩, hall⟩ := h
  intro a ha
  obtain ⟨b, hb, hba⟩ := allA_cover vs a
  have hh := hall b hb
  rw [← sat_congr a b D vs hD hba]
  rw [← sat_congr a b C vs hC hba, ← satB_iff] at ha
  rw [← satB_iff]
  simpa [ha] using hh

inductive Step (V : Type) where
  | ax : Clause V → Step V
  | rs : ℕ → ℕ → Finset V → Step V
  | wk : ℕ → List V → Step V

def chkL {V : Type} [DecidableEq V] (ax : Clause V → Bool) :
    List (LinClause V × Step V) → Bool
  | [] => true
  | (R, .ax C) :: t => ax C && decide (linOfClause C = R) && chkL ax t
  | (R, .rs i j f) :: t =>
      decide (i < t.length) && decide (j < t.length) &&
      decide ((f, false) ∈ (t.map Prod.fst).getD i ∅ ∧ (f, true) ∈ (t.map Prod.fst).getD j ∅ ∧
        R = ((t.map Prod.fst).getD i ∅).erase (f, false) ∪ ((t.map Prod.fst).getD j ∅).erase (f, true)) &&
      chkL ax t
  | (R, .wk i vs) :: t => decide (i < t.length) && wkB vs ((t.map Prod.fst).getD i ∅) R && chkL ax t

theorem chkL_sound {V : Type} [DecidableEq V] (F : Set (Clause V)) (ax : Clause V → Bool)
    (hax : ∀ C, ax C = true → C ∈ F) :
    ∀ l, chkL ax l = true → IsLinDerivation ((fun C => linOfClause C) '' F) (l.map Prod.fst)
  | [], _ => IsLinDerivation.nil
  | (R, .ax C) :: t, h => by
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, ht⟩ := h
    exact IsLinDerivation.ax (chkL_sound F ax hax t ht) ⟨C, hax C h1, h2⟩
  | (R, .rs i j f) :: t, h => by
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi, hj⟩, h1, h2, h3⟩, ht⟩ := h
    exact IsLinDerivation.res (chkL_sound F ax hax t ht) (memD _ _ _ (by simpa using hi))
      (memD _ _ _ (by simpa using hj)) ⟨f, h1, h2, h3⟩
  | (R, .wk i vs) :: t, h => by
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, h1⟩, ht⟩ := h
    exact IsLinDerivation.weak (chkL_sound F ax hax t ht) (memD _ _ _ (by simpa using hi))
      (wkB_sound vs _ R h1)

def bitF (c0 c1 : Bool) : Fin 2 → Bool := fun b => if b.val = 0 then c0 else c1

def axBPHP (m : ℕ) (C : Clause (Fin m × Fin 2)) : Bool :=
  decide (∃ i : Fin m, ∃ i' : Fin m, ∃ c0 : Bool, ∃ c1 : Bool, i ≠ i' ∧
    C = Finset.univ.image (fun b : Fin 2 => ((i, b), !bitF c0 c1 b)) ∪
        Finset.univ.image (fun b : Fin 2 => ((i', b), !bitF c0 c1 b)))

theorem axBPHP_sound (m : ℕ) : ∀ C, axBPHP m C = true → C ∈ BPHP m 2 := by
  intro C h
  simp only [axBPHP, decide_eq_true_eq] at h
  obtain ⟨i, i', c0, c1, hne, hC⟩ := h
  exact ⟨i, i', bitF c0 c1, hne, hC⟩

abbrev U := Fin 5 × Fin 2
def axInner (C : Clause U) : Bool :=
  axBPHP 5 C && decide (∀ l ∈ C, l.1.1.val < 4)
def inner : Set (Clause U) := {C | C ∈ BPHP 5 2 ∧ ∀ l ∈ C, l.1.1.val < 4}
theorem innerSound (C : Clause U) (h : axInner C = true) : C ∈ inner := by
  simp only [axInner, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨axBPHP_sound 5 C h.1, h.2⟩

def cert : List (LinClause (Fin 5 × Fin 2) × Step (Fin 5 × Fin 2)) := [
  ({({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 0 12 {(2, 0)}),
  ({({(2, 0)}, false), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 0 8 {(0, 0)}),
  ({({(0, 0)}, false), ({(2, 0)}, false), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 0 3 {(2, 1)}),
  ({({(0, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, false), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 63 0 {(0, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, false), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 40 0 {(1, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 0)}, true), ({(2, 0)}, false), ({(2, 1)}, false), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .wk 38 [(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0)]),
  ({({(0, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 0 62 {(0, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 0 1 {(3, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, false)}, .rs 50 44 {(3, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, true), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .wk 18 [(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0)]),
  ({({(0, 0)}, true), ({(2, 0)}, false), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 0 1 {(1, 0)}),
  ({({(0, 0)}, true), ({(1, 0)}, false), ({(2, 0)}, false), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .wk 21 [(0, 0), (1, 0), (2, 0), (3, 0)]),
  ({({(0, 0)}, true), ({(1, 0)}, true), ({(2, 0)}, false), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .wk 26 [(0, 0), (1, 0), (2, 0), (3, 0)]),
  ({({(2, 0)}, true), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 0 3 {(3, 0)}),
  ({({(2, 0)}, true), ({(3, 0)}, false), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 0 1 {(1, 0)}),
  ({({(1, 0)}, false), ({(2, 0)}, true), ({(3, 0)}, false), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .wk 30 [(0, 0), (1, 0), (2, 0), (3, 0)]),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(3, 0)}, false), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .wk 8 [(0, 0), (1, 0), (2, 0), (3, 0)]),
  ({({(2, 0)}, true), ({(3, 0)}, true), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 0 4 {(2, 1)}),
  ({({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, true), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 33 0 {(3, 1)}),
  ({({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, true), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false), ({(3, 1)}, true)}, .rs 0 1 {(0, 0)}),
  ({({(0, 0)}, false), ({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, true), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false), ({(3, 1)}, true)}, .wk 11 [(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)]),
  ({({(0, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, true), ({(3, 1)}, true)}, .rs 46 40 {(0, 1)}),
  ({({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, true), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false)}, .rs 0 31 {(3, 1)}),
  ({({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, true), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false), ({(3, 1)}, false)}, .rs 0 5 {(1, 0)}),
  ({({(1, 0)}, false), ({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, true), ({(0, 0), (1, 0), (2, 0), (3, 0)}, false), ({(3, 1)}, false)}, .wk 2 [(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)]),
  ({({(0, 0)}, true), ({(1, 0)}, true), ({(2, 0)}, true)}, .rs 0 4 {(0, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 0)}, true), ({(2, 0)}, true)}, .rs 41 11 {(2, 1)}),
  ({({(0, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, true), ({(3, 1)}, false)}, .rs 32 42 {(0, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, true)}, .rs 42 36 {(1, 1)}),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, true), ({(3, 1)}, false)}, .rs 26 36 {(1, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 0)}, true), ({(2, 0)}, true)}, .rs 0 43 {(1, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 0)}, true), ({(1, 1)}, false), ({(2, 0)}, true)}, .rs 32 38 {(2, 1)}),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, true), ({(3, 1)}, true)}, .rs 31 25 {(1, 1)}),
  ({({(1, 0)}, false), ({(2, 0)}, false), ({(3, 0)}, false)}, .rs 2 0 {(2, 1)}),
  ({({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, false)}, .rs 0 18 {(3, 1)}),
  ({({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, false)}, .rs 19 29 {(1, 1)}),
  ({({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, false), ({(3, 0)}, false)}, .rs 14 0 {(3, 1)}),
  ({({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, true)}, .rs 25 19 {(1, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, true)}, .rs 33 27 {(1, 1)}),
  ({({(0, 0)}, true), ({(1, 0)}, true), ({(3, 0)}, true)}, .rs 0 1 {(3, 1)}),
  ({({(0, 0)}, true), ({(1, 0)}, true), ({(3, 0)}, true), ({(3, 1)}, false)}, .rs 15 2 {(1, 1)}),
  ({({(0, 0)}, true), ({(1, 0)}, true), ({(3, 0)}, true), ({(3, 1)}, true)}, .rs 0 16 {(1, 1)}),
  ({({(0, 0)}, true), ({(1, 0)}, true), ({(1, 1)}, false), ({(3, 0)}, true), ({(3, 1)}, true)}, .rs 29 19 {(0, 1)}),
  ({({(0, 0)}, true), ({(1, 0)}, true), ({(1, 1)}, true), ({(3, 0)}, true), ({(3, 1)}, false)}, .rs 16 30 {(0, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, false), ({(3, 0)}, false)}, .rs 6 16 {(3, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, false)}, .rs 17 27 {(1, 1)}),
  ({({(0, 0)}, false), ({(1, 0)}, false), ({(3, 0)}, false)}, .rs 0 1 {(3, 1)}),
  ({({(0, 0)}, false), ({(1, 0)}, false), ({(3, 0)}, false), ({(3, 1)}, false)}, .rs 7 2 {(1, 1)}),
  ({({(0, 0)}, false), ({(1, 0)}, false), ({(3, 0)}, false), ({(3, 1)}, true)}, .rs 0 8 {(1, 1)}),
  ({({(0, 0)}, false), ({(1, 0)}, false), ({(1, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, true)}, .rs 21 11 {(0, 1)}),
  ({({(0, 0)}, false), ({(1, 0)}, false), ({(1, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, false)}, .rs 8 22 {(0, 1)}),
  ({({(2, 0)}, false), ({(2, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, false)}, .ax {((2, 0), false), ((2, 1), false), ((3, 0), false), ((3, 1), false)}),
  ({({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, true), ({(3, 1)}, false)}, .ax {((2, 0), true), ((2, 1), false), ((3, 0), true), ((3, 1), false)}),
  ({({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, true)}, .ax {((2, 0), false), ((2, 1), true), ((3, 0), false), ((3, 1), true)}),
  ({({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, true), ({(3, 1)}, true)}, .ax {((2, 0), true), ((2, 1), true), ((3, 0), true), ((3, 1), true)}),
  ({({(1, 0)}, false), ({(1, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, false)}, .ax {((1, 0), false), ((1, 1), false), ((3, 0), false), ((3, 1), false)}),
  ({({(1, 0)}, true), ({(1, 1)}, false), ({(3, 0)}, true), ({(3, 1)}, false)}, .ax {((1, 0), true), ((1, 1), false), ((3, 0), true), ((3, 1), false)}),
  ({({(1, 0)}, false), ({(1, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, true)}, .ax {((1, 0), false), ((1, 1), true), ((3, 0), false), ((3, 1), true)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(3, 0)}, true), ({(3, 1)}, true)}, .ax {((1, 0), true), ((1, 1), true), ((3, 0), true), ((3, 1), true)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, false)}, .ax {((0, 0), false), ((0, 1), false), ((3, 0), false), ((3, 1), false)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(3, 0)}, true), ({(3, 1)}, false)}, .ax {((0, 0), true), ((0, 1), false), ((3, 0), true), ((3, 1), false)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, true)}, .ax {((0, 0), false), ((0, 1), true), ((3, 0), false), ((3, 1), true)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(3, 0)}, true), ({(3, 1)}, true)}, .ax {((0, 0), true), ((0, 1), true), ((3, 0), true), ((3, 1), true)}),
  ({({(1, 0)}, false), ({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false)}, .ax {((1, 0), false), ((1, 1), false), ((2, 0), false), ((2, 1), false)}),
  ({({(1, 0)}, true), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false)}, .ax {((1, 0), true), ((1, 1), false), ((2, 0), true), ((2, 1), false)}),
  ({({(1, 0)}, false), ({(1, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true)}, .ax {((1, 0), false), ((1, 1), true), ((2, 0), false), ((2, 1), true)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true)}, .ax {((1, 0), true), ((1, 1), true), ((2, 0), true), ((2, 1), true)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false)}, .ax {((0, 0), false), ((0, 1), false), ((2, 0), false), ((2, 1), false)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false)}, .ax {((0, 0), true), ((0, 1), false), ((2, 0), true), ((2, 1), false)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true)}, .ax {((0, 0), false), ((0, 1), true), ((2, 0), false), ((2, 1), true)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true)}, .ax {((0, 0), true), ((0, 1), true), ((2, 0), true), ((2, 1), true)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(1, 0)}, false), ({(1, 1)}, false)}, .ax {((0, 0), false), ((0, 1), false), ((1, 0), false), ((1, 1), false)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 0)}, true), ({(1, 1)}, false)}, .ax {((0, 0), true), ((0, 1), false), ((1, 0), true), ((1, 1), false)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 0)}, false), ({(1, 1)}, true)}, .ax {((0, 0), false), ((0, 1), true), ((1, 0), false), ((1, 1), true)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 0)}, true), ({(1, 1)}, true)}, .ax {((0, 0), true), ((0, 1), true), ((1, 0), true), ((1, 1), true)})]

set_option maxRecDepth 100000 in
theorem verified : chkL axInner cert = true := by decide +kernel

theorem physical : ∃ π : List (LinClause (Fin 5 × Fin 2)),
    IsLinDerivation ((fun C => linOfClause C) '' inner) π ∧
    ({({(0, 0), (1, 0), (2, 0), (3, 0)}, false)} : LinClause (Fin 5 × Fin 2)) ∈ π ∧ π.length = 75 := by
  exact ⟨cert.map Prod.fst, chkL_sound inner axInner innerSound _ verified,
    List.Mem.head _, by decide +kernel⟩

end PEqualNP.Outside.L_pcx_133_BalanceFour
