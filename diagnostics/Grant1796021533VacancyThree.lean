import PEqualNP.Defs

namespace VacancyFour
open PEqualNP.ProofComplexity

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


abbrev V := Fin 4 × Fin 3
abbrev C := LinClause V
def Q (i : Fin 4) (b : Bool) : LinEq V := ({(i,0)},b)
def total : Finset V := {(0,0),(1,0),(2,0),(3,0)}
def R (i j : Fin 4) : C := {Q i false,Q j false}
def K : C := {Q 0 false,(total,true)}
def M : C := insert (Q 3 true) K
def W : C := insert (Q 2 true) M
theorem lift (a : V → Bool) : LinClauseSat a (R 0 1) → LinClauseSat a W :=
  wkB_sound [(0,0),(1,0),(2,0),(3,0)] _ _ (by decide) a
theorem first : IsLinResolvent (R 0 2) W M :=
  ⟨{(2,0)},by decide,by decide,by decide⟩
theorem second : IsLinResolvent (R 0 3) M K :=
  ⟨{(3,0)},by decide,by decide,by decide⟩
theorem buyThree {F : Set C} {t : List C} (d : IsLinDerivation F t)
    (h1 : R 0 1 ∈ t) (h2 : R 0 2 ∈ t) (h3 : R 0 3 ∈ t) :
    IsLinDerivation F (K :: M :: W :: t) := by
  have d1 := IsLinDerivation.weak d h1 lift
  have d2 := IsLinDerivation.res d1 (List.mem_cons_of_mem _ h2) List.mem_cons_self first
  exact IsLinDerivation.res d2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3))
    List.mem_cons_self second
end VacancyFour
