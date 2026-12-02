import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_133.ThreeWeak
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

abbrev Site := Fin 5 × Fin 2
def tape : List (LinClause Site × Step Site) := [
  (∅, .rs 17 0 {(2, 0)}),
  ({({(2, 0)}, true)}, .rs 0 17 {(0, 0)}),
  ({({(0, 0)}, false), ({(2, 0)}, true)}, .rs 69 0 {(3, 0)}),
  ({({(0, 0)}, false), ({(2, 0)}, true), ({(3, 0)}, true)}, .rs 0 8 {(4, 0)}),
  ({({(0, 0)}, false), ({(2, 0)}, true), ({(3, 0)}, true), ({(4, 0)}, false)}, .rs 0 12 {(1, 0), (2, 0), (3, 0), (4, 0)}),
  ({({(2, 0)}, true), ({(4, 0)}, false), ({(1, 0), (2, 0), (3, 0), (4, 0)}, false)}, .rs 5 0 {(3, 0)}),
  ({({(2, 0)}, true), ({(3, 0)}, true), ({(4, 0)}, false), ({(1, 0), (2, 0), (3, 0), (4, 0)}, false)}, .wk 0 [(1, 0), (2, 0), (3, 0), (4, 0)]),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(3, 0)}, true)}, .rs 2 0 {(2, 1)}),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, true)}, .rs 0 136 {(1, 1)}),
  ({({(1, 0)}, true), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, true)}, .rs 125 123 {(3, 1)}),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, true)}, .rs 120 77 {(3, 1)}),
  ({({(2, 0)}, true), ({(3, 0)}, false), ({(4, 0)}, false), ({(1, 0), (2, 0), (3, 0), (4, 0)}, false)}, .wk 22 [(1, 0), (2, 0), (3, 0), (4, 0)]),
  ({({(2, 0)}, true), ({(3, 0)}, true), ({(4, 0)}, true)}, .rs 0 2 {(2, 1)}),
  ({({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, true), ({(4, 0)}, true)}, .rs 105 0 {(4, 1)}),
  ({({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .rs 116 102 {(3, 1)}),
  ({({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, true), ({(4, 0)}, true)}, .rs 0 105 {(4, 1)}),
  ({({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, true), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 98 116 {(3, 1)}),
  ({({(0, 0)}, false), ({(2, 0)}, true), ({(3, 0)}, true), ({(4, 0)}, false), ({(1, 0), (2, 0), (3, 0), (4, 0)}, true)}, .wk 71 [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)]),
  ({({(2, 0)}, false)}, .rs 75 20 {(0, 0)}),
  ({({(0, 0)}, true), ({(2, 0)}, true)}, .rs 7 0 {(0, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(2, 0)}, true)}, .rs 0 128 {(2, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, false)}, .rs 0 4 {(3, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, false)}, .rs 0 2 {(1, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 0)}, false), ({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, false)}, .rs 10 0 {(4, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, false), ({(4, 0)}, true)}, .rs 94 104 {(4, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, false)}, .rs 117 127 {(1, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, true)}, .rs 104 114 {(3, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(2, 0)}, true)}, .rs 119 0 {(2, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, true)}, .rs 0 4 {(1, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 0)}, false), ({(2, 0)}, true), ({(2, 1)}, true)}, .rs 0 2 {(4, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 0)}, false), ({(2, 0)}, true), ({(2, 1)}, true), ({(4, 0)}, false)}, .rs 3 0 {(3, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, true)}, .rs 107 101 {(3, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, true), ({(4, 0)}, true)}, .rs 94 88 {(4, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, true)}, .rs 117 111 {(1, 1)}),
  ({({(1, 0)}, false), ({(3, 0)}, false), ({(4, 0)}, false)}, .rs 2 0 {(3, 1)}),
  ({({(1, 0)}, false), ({(3, 0)}, false), ({(3, 1)}, true), ({(4, 0)}, false)}, .rs 0 100 {(1, 1)}),
  ({({(1, 0)}, false), ({(1, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, true), ({(4, 0)}, false)}, .rs 85 79 {(4, 1)}),
  ({({(1, 0)}, false), ({(3, 0)}, false), ({(3, 1)}, false), ({(4, 0)}, false)}, .rs 96 0 {(1, 1)}),
  ({({(1, 0)}, false), ({(1, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, false), ({(4, 0)}, false)}, .rs 75 85 {(4, 1)}),
  ({({(0, 0)}, true), ({(2, 0)}, false)}, .rs 16 0 {(4, 0)}),
  ({({(0, 0)}, true), ({(2, 0)}, false), ({(4, 0)}, true)}, .rs 0 5 {(0, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(2, 0)}, false), ({(4, 0)}, true)}, .rs 85 0 {(4, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(2, 0)}, false), ({(4, 0)}, true), ({(4, 1)}, true)}, .rs 0 2 {(1, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 0)}, false), ({(2, 0)}, false), ({(4, 0)}, true), ({(4, 1)}, true)}, .rs 6 0 {(3, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(3, 0)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .rs 94 72 {(3, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 0)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .rs 105 79 {(1, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(2, 0)}, false), ({(4, 0)}, true)}, .rs 0 82 {(4, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(2, 0)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 0 6 {(1, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 0)}, false), ({(2, 0)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 1 0 {(3, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(3, 0)}, true), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 65 91 {(3, 1)}),
  ({({(1, 0)}, false), ({(2, 0)}, false), ({(3, 0)}, false)}, .rs 2 0 {(2, 1)}),
  ({({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, false)}, .rs 0 80 {(3, 1)}),
  ({({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, false)}, .rs 81 91 {(1, 1)}),
  ({({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, false), ({(3, 0)}, false)}, .rs 76 1 {(3, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 0)}, true), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 68 98 {(1, 1)}),
  ({({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, true)}, .rs 86 80 {(1, 1)}),
  ({({(0, 0)}, true), ({(2, 0)}, false), ({(4, 0)}, false)}, .rs 0 5 {(2, 1)}),
  ({({(0, 0)}, true), ({(2, 0)}, false), ({(2, 1)}, false), ({(4, 0)}, false)}, .rs 60 0 {(4, 1)}),
  ({({(0, 0)}, true), ({(2, 0)}, false), ({(2, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 2 0 {(1, 0)}),
  ({({(0, 0)}, true), ({(1, 0)}, true), ({(2, 0)}, false), ({(2, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 0 5 {(3, 0)}),
  ({({(2, 0)}, false), ({(2, 1)}, false), ({(3, 0)}, false), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 69 55 {(3, 1)}),
  ({({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 80 62 {(1, 1)}),
  ({({(0, 0)}, true), ({(2, 0)}, false), ({(2, 1)}, true), ({(4, 0)}, false)}, .rs 0 57 {(4, 1)}),
  ({({(0, 0)}, true), ({(2, 0)}, false), ({(2, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, false)}, .rs 7 0 {(3, 0)}),
  ({({(0, 0)}, true), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, true), ({(4, 0)}, false), ({(4, 1)}, false)}, .rs 5 0 {(1, 0)}),
  ({({(0, 0)}, true), ({(1, 0)}, true), ({(3, 0)}, true)}, .rs 2 0 {(0, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 0)}, true), ({(3, 0)}, true)}, .rs 0 86 {(1, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 0)}, true), ({(1, 1)}, false), ({(3, 0)}, true)}, .rs 67 73 {(3, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 0)}, true), ({(3, 0)}, true)}, .rs 82 0 {(1, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 0)}, true), ({(1, 1)}, true), ({(3, 0)}, true)}, .rs 69 67 {(3, 1)}),
  ({({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, false)}, .rs 51 73 {(1, 1)}),
  ({({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .rs 42 60 {(3, 1)}),
  ({({(0, 0)}, false), ({(2, 0)}, true), ({(3, 0)}, false)}, .rs 5 0 {(0, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, true), ({(3, 0)}, false)}, .rs 0 66 {(3, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, true), ({(3, 0)}, false), ({(3, 1)}, false)}, .rs 2 0 {(4, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, true), ({(3, 0)}, false), ({(3, 1)}, false), ({(4, 0)}, true)}, .rs 0 6 {(1, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 0)}, false), ({(3, 0)}, false), ({(3, 1)}, false)}, .rs 57 75 {(1, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, false), ({(4, 0)}, false)}, .rs 36 50 {(4, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, true), ({(3, 0)}, false)}, .rs 59 0 {(3, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, true), ({(3, 0)}, false), ({(3, 1)}, true)}, .rs 7 0 {(4, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, true), ({(3, 0)}, false), ({(3, 1)}, true), ({(4, 0)}, true)}, .rs 0 1 {(1, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(1, 0)}, false), ({(3, 0)}, false), ({(3, 1)}, true)}, .rs 68 54 {(1, 1)}),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(4, 0)}, true)}, .rs 2 0 {(2, 1)}),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, true), ({(4, 0)}, true)}, .rs 0 37 {(4, 1)}),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 38 60 {(1, 1)}),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, false), ({(4, 0)}, true)}, .rs 57 0 {(1, 1)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, false), ({(4, 0)}, true)}, .rs 32 38 {(4, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, true), ({(4, 0)}, false)}, .rs 38 28 {(4, 1)}),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, true), ({(3, 1)}, true)}, .rs 54 48 {(1, 1)}),
  ({({(0, 0)}, false), ({(1, 0)}, false), ({(4, 0)}, false)}, .rs 2 0 {(0, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 0)}, false), ({(4, 0)}, false)}, .rs 0 61 {(1, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 0)}, false), ({(1, 1)}, false), ({(4, 0)}, false)}, .rs 30 36 {(4, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(1, 0)}, false), ({(4, 0)}, false)}, .rs 33 0 {(4, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(1, 0)}, false), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 56 30 {(1, 1)}),
  ({({(0, 0)}, false), ({(2, 0)}, false)}, .rs 7 0 {(0, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, false)}, .rs 0 52 {(2, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, false)}, .rs 4 0 {(4, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, false), ({(4, 0)}, true)}, .rs 2 0 {(1, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 0)}, true), ({(2, 0)}, false), ({(2, 1)}, false), ({(4, 0)}, true)}, .rs 0 7 {(3, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, false), ({(3, 0)}, false)}, .rs 30 40 {(3, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, false)}, .rs 41 51 {(1, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, false), ({(4, 0)}, false)}, .rs 16 26 {(4, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, false)}, .rs 43 0 {(2, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, true)}, .rs 9 0 {(3, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, true)}, .rs 7 0 {(4, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, true), ({(4, 0)}, true)}, .rs 5 0 {(1, 0)}),
  ({({(1, 0)}, true), ({(3, 0)}, true), ({(4, 0)}, true)}, .rs 0 2 {(3, 1)}),
  ({({(1, 0)}, true), ({(3, 0)}, true), ({(3, 1)}, false), ({(4, 0)}, true)}, .rs 27 0 {(1, 1)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(3, 0)}, true), ({(3, 1)}, false), ({(4, 0)}, true)}, .rs 6 16 {(4, 1)}),
  ({({(1, 0)}, true), ({(3, 0)}, true), ({(3, 1)}, true), ({(4, 0)}, true)}, .rs 0 7 {(4, 1)}),
  ({({(1, 0)}, true), ({(3, 0)}, true), ({(3, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 12 26 {(1, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(1, 0)}, false), ({(2, 0)}, false), ({(2, 1)}, true)}, .rs 38 32 {(1, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(4, 0)}, false)}, .rs 13 7 {(4, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, false)}, .rs 24 18 {(3, 1)}),
  ({({(3, 0)}, false), ({(3, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .ax {((3, 0), false), ((3, 1), false), ((4, 0), false), ((4, 1), false)}),
  ({({(3, 0)}, true), ({(3, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .ax {((3, 0), true), ((3, 1), false), ((4, 0), true), ((4, 1), false)}),
  ({({(3, 0)}, false), ({(3, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .ax {((3, 0), false), ((3, 1), true), ((4, 0), false), ((4, 1), true)}),
  ({({(3, 0)}, true), ({(3, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .ax {((3, 0), true), ((3, 1), true), ((4, 0), true), ((4, 1), true)}),
  ({({(2, 0)}, false), ({(2, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .ax {((2, 0), false), ((2, 1), false), ((4, 0), false), ((4, 1), false)}),
  ({({(2, 0)}, true), ({(2, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .ax {((2, 0), true), ((2, 1), false), ((4, 0), true), ((4, 1), false)}),
  ({({(2, 0)}, false), ({(2, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .ax {((2, 0), false), ((2, 1), true), ((4, 0), false), ((4, 1), true)}),
  ({({(2, 0)}, true), ({(2, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .ax {((2, 0), true), ((2, 1), true), ((4, 0), true), ((4, 1), true)}),
  ({({(1, 0)}, false), ({(1, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .ax {((1, 0), false), ((1, 1), false), ((4, 0), false), ((4, 1), false)}),
  ({({(1, 0)}, true), ({(1, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .ax {((1, 0), true), ((1, 1), false), ((4, 0), true), ((4, 1), false)}),
  ({({(1, 0)}, false), ({(1, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .ax {((1, 0), false), ((1, 1), true), ((4, 0), false), ((4, 1), true)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .ax {((1, 0), true), ((1, 1), true), ((4, 0), true), ((4, 1), true)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .ax {((0, 0), false), ((0, 1), false), ((4, 0), false), ((4, 1), false)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .ax {((0, 0), true), ((0, 1), false), ((4, 0), true), ((4, 1), false)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .ax {((0, 0), false), ((0, 1), true), ((4, 0), false), ((4, 1), true)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .ax {((0, 0), true), ((0, 1), true), ((4, 0), true), ((4, 1), true)}),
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
theorem verified : chkL (axBPHP 5) tape=true := by decide +kernel

theorem physical : ∃ π : List (LinClause Site), IsLinRefutation (BPHP 5 2) π ∧ π.length=154 := by
  refine ⟨tape.map Prod.fst,⟨chkL_sound _ _ (axBPHP_sound 5) _ verified,?_⟩,?_⟩
  · exact List.Mem.head _
  · decide +kernel

def steps : List (LinClause Site × Step Site) → List (LinClause Site × LinClause Site)
  | [] => []
  | (c,.wk i _)::rs => ((rs.map Prod.fst).getD i ∅,c)::steps rs
  | _::rs => steps rs
def recorded : List (LinClause Site × LinClause Site) := [({({(1, 0)}, true), ({(2, 0)}, true), ({(3, 0)}, true)},{({(2, 0)}, true), ({(3, 0)}, true), ({(4, 0)}, false), ({(1, 0), (2, 0), (3, 0), (4, 0)}, false)}),
({({(1, 0)}, false), ({(3, 0)}, false), ({(4, 0)}, false)},{({(2, 0)}, true), ({(3, 0)}, false), ({(4, 0)}, false), ({(1, 0), (2, 0), (3, 0), (4, 0)}, false)}),
({({(0, 0)}, false), ({(1, 0)}, false), ({(4, 0)}, false)},{({(0, 0)}, false), ({(2, 0)}, true), ({(3, 0)}, true), ({(4, 0)}, false), ({(1, 0), (2, 0), (3, 0), (4, 0)}, true)})]
def foreignForm : Finset Site := {(1, 0), (2, 0), (3, 0), (4, 0)}
def refutationBoard : Array Nat := #[257,320,321,257,257,259,257,320,257,265,257,320,257,289,257,260,257,385,320,257,257,769]

set_option maxRecDepth 100000 in
theorem recordedEq : steps tape=recorded := by rfl
theorem three : (steps tape).length=3 := by rw [recordedEq]; rfl

def projected (m : Fin 22) (e : LinEq Site) : LinEq Site :=
  if e.1=foreignForm then
    (if m.val<2 then ∅ else
       {((Fin.ofNat 5 ((m.val-2)/4)),(Fin.ofNat 2 ((m.val-2)/2)))},
      xor e.2 (decide (m.val%2=1)))
  else e

def board (m : Fin 22) (p : Site) : Bool := (refutationBoard[m.val]!).testBit (2*p.1.val+p.2.val)

theorem tableYes : ∀ m : Fin 22, recorded.any (fun pair =>
    satB (board m) (pair.1.image (projected m)) &&
    !satB (board m) (pair.2.image (projected m)))=true := by decide +kernel

theorem noUniformSignedCoordinate (m : Fin 22) :
    ∃ pair ∈ steps tape, ∃ x : Site → Bool,
      LinClauseSat x (pair.1.image (projected m)) ∧ ¬LinClauseSat x (pair.2.image (projected m)) := by
  have good := List.any_eq_true.mp (tableYes m)
  obtain ⟨pair,mem,h⟩ := good
  rw [recordedEq]
  simp only [Bool.and_eq_true] at h
  refine ⟨pair,mem,board m,(satB_iff _ _).mp h.1,?_⟩
  intro yes
  have bad := (satB_iff _ _).mpr yes
  simp [bad] at h

end PEqualNP.Outside.L_pcx_133.ThreeWeak
namespace PEqualNP.Outside.L_pcx_133.ThreeWeak
open PEqualNP.ProofComplexity
def pairSafe (m : Fin 22) (p : LinClause Site × LinClause Site) : Prop :=
  p.1.image (projected m) ⊆ p.2.image (projected m) ∨
    ∃ q∈p.2.image (projected m), (q.1,!q.2)∈p.2.image (projected m)

theorem pairSafe_eval (m : Fin 22) (p : LinClause Site × LinClause Site) (h : pairSafe m p)
    (x : Site → Bool) : LinClauseSat x (p.1.image (projected m)) → LinClauseSat x (p.2.image (projected m)) := by
  rintro ⟨e,he,lit⟩
  rcases h with sub|⟨⟨f,b⟩,hp,hn⟩
  · exact ⟨e,sub he,lit⟩
  · by_cases eq : LinEqSat x (f,b)
    · exact ⟨_,hp,eq⟩
    · refine ⟨_,hn,?_⟩
      change ¬(Odd (f.filter (fun v => x v=true)).card ↔ b=true) at eq
      change Odd (f.filter (fun v => x v=true)).card ↔ (!b)=true
      cases b <;> simp_all

def pairChoice (n : Fin 3) : Fin 22 :=
  if n.val=0 then 15 else if n.val=1 then 7 else 10

set_option maxRecDepth 100000 in
theorem eachPair : ∀ i j : Fin 3, i≠j → pairSafe (pairChoice i) (recorded[j.val]!) := by
  unfold pairSafe
  decide +kernel

def axUsed (r : LinClause Site × Step Site) : Bool :=
  match r.2 with | .ax _ => true | _ => false
def allRaw := (tape.filter axUsed).map Prod.fst
theorem rawPins : ∀ v : Site, ∃ c ∈ allRaw, (({v} : Finset Site),false)∈c := by
  decide +kernel

def survives (s : Finset Site → Option Bool) (C : LinClause Site) :=
  ∀ e∈C,s e.1 ≠ some e.2
def body (s : Finset Site → Option Bool) (C : LinClause Site) :=
  C.filter (fun e => (s e.1).isNone)

theorem noErase (s : Finset Site → Option Bool)
    (axes : ∀ c∈allRaw, body s c=c) :
    ¬∀ p∈steps tape, ¬survives s p.2 := by
  have raw (v : Site) : s {v}=none := by
    obtain ⟨c,hc,hit⟩ := rawPins v
    have mem : (({v}:Finset Site),false)∈body s c := by rw [axes c hc]; exact hit
    have none := (Finset.mem_filter.mp mem).2
    simpa using none
  intro erase
  rw [recordedEq] at erase
  obtain ⟨v0,v1⟩ : ∃ a b : LinClause Site × LinClause Site, a∈recorded ∧ b∈recorded ∧
      (∀ e∈a.2,e=(foreignForm,true) ∨ ∃ u : Site,e.1={u}) ∧
      (∀ e∈b.2,e=(foreignForm,false) ∨ ∃ u : Site,e.1={u}) := by
    refine ⟨recorded[2]!,recorded[0]!,?_,?_,?_,?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_self
    · intro e he
      change e ∈ ({({(0, 0)}, false), ({(2, 0)}, true), ({(3, 0)}, true), ({(4, 0)}, false), ({(1, 0), (2, 0), (3, 0), (4, 0)}, true)} : LinClause Site) at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr ⟨_,rfl⟩
    · intro e he
      change e ∈ ({({(2, 0)}, true), ({(3, 0)}, true), ({(4, 0)}, false), ({(1, 0), (2, 0), (3, 0), (4, 0)}, false)} : LinClause Site) at he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr ⟨_,rfl⟩
  obtain ⟨v1,h0,h1,c0,c1⟩ := v1
  have force (q : LinClause Site × LinClause Site) (b : Bool) (mem : q∈recorded)
      (shape : ∀ e∈q.2,e=(foreignForm,b) ∨ ∃ u : Site,e.1={u}) : s foreignForm=some b := by
    by_contra no
    apply erase q mem
    intro e he
    rcases shape e he with rfl|⟨u,eu⟩
    · exact no
    · rw [eu,raw]
      simp
  have yes := force v0 true h0 c0
  have no := force v1 false h1 c1
  rw [yes] at no
  contradiction
end PEqualNP.Outside.L_pcx_133.ThreeWeak
