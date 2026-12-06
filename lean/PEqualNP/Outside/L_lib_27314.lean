import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27314_aux

def clash (E : List (ℕ × ℕ)) (asg : List (ℕ × Fin 3)) (v : ℕ) (c : Fin 3) : Bool :=
  E.any (fun e => (e.1 == v && asg.any (fun p => p.1 == e.2 && p.2 == c)) ||
                  (e.2 == v && asg.any (fun p => p.1 == e.1 && p.2 == c)))

def search (E : List (ℕ × ℕ)) : List ℕ → List (ℕ × Fin 3) → Bool
  | [], _ => false
  | v :: vs, asg =>
      (clash E asg v 0 || search E vs ((v, 0) :: asg)) &&
      (clash E asg v 1 || search E vs ((v, 1) :: asg)) &&
      (clash E asg v 2 || search E vs ((v, 2) :: asg))

theorem clash_sound (E : List (ℕ × ℕ)) (asg : List (ℕ × Fin 3)) (v : ℕ) (c : Fin 3)
    (col : ℕ → Fin 3) (hcol : ∀ e ∈ E, col e.1 ≠ col e.2)
    (hasg : ∀ p ∈ asg, col p.1 = p.2) (hv : col v = c) : clash E asg v c = false := by
  by_contra h
  have h' : clash E asg v c = true := by simpa using h
  simp only [clash, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨e, he, h1 | h2⟩ := h'
  · obtain ⟨hev, p, hp, hp1, hp2⟩ := h1
    have := hcol e he
    have h3 := hasg p hp
    apply this
    rw [hev, hv, ← hp1, h3, hp2]
  · obtain ⟨hev, p, hp, hp1, hp2⟩ := h2
    have := hcol e he
    have h3 := hasg p hp
    apply this
    rw [hev, hv, ← hp1, h3, hp2]

theorem search_sound (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) (hcol : ∀ e ∈ E, col e.1 ≠ col e.2) :
    ∀ (vs : List ℕ) (asg : List (ℕ × Fin 3)), (∀ p ∈ asg, col p.1 = p.2) →
      search E vs asg = true → False := by
  intro vs
  induction vs with
  | nil => intro asg _ h; simp [search] at h
  | cons v vs ih =>
    intro asg hasg h
    simp only [search, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have key : ∀ c : Fin 3, (clash E asg v c = true ∨ search E vs ((v, c) :: asg) = true) → col v = c → False := by
      intro c hc hv
      rcases hc with hc | hc
      · have := clash_sound E asg v c col hcol hasg hv
        rw [this] at hc; exact absurd hc (by simp)
      · apply ih ((v, c) :: asg) _ hc
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hv
        · exact hasg p hp
    have hcases : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    rcases hcases (col v) with hc | hc | hc
    · exact key 0 h0 hc
    · exact key 1 h1 hc
    · exact key 2 h2 hc

def order : List ℕ := [16, 0, 24, 19, 22, 12, 14, 21, 8, 25, 18, 6, 9, 26, 15, 4, 11, 13, 5, 3, 20, 1, 10, 17, 7, 23, 2]

end PEqualNP.Outside.L_lib_27314_aux

theorem PEqualNP.Outside.L_lib_27314 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 12), (0, 14), (0, 16), (0, 24), (1, 3), (1, 10), (1, 14), (1, 17), (2, 13), (2, 17), (3, 5), (3, 20), (3, 21), (4, 5), (4, 12), (4, 15), (5, 10), (5, 13), (6, 12), (6, 15), (6, 25), (7, 17), (7, 19), (7, 23), (8, 9), (8, 14), (8, 17), (8, 21), (8, 25), (9, 12), (9, 26), (10, 12), (11, 12), (11, 13), (11, 26), (12, 18), (12, 20), (12, 21), (12, 25), (13, 15), (13, 20), (14, 18), (14, 21), (15, 26), (16, 19), (16, 22), (16, 24), (17, 23), (18, 25), (19, 24), (22, 23), (22, 24), (25, 26)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, hcol⟩
  subst hE
  have hs : PEqualNP.Outside.L_lib_27314_aux.search
      [(0, 12), (0, 14), (0, 16), (0, 24), (1, 3), (1, 10), (1, 14), (1, 17), (2, 13), (2, 17), (3, 5), (3, 20), (3, 21), (4, 5), (4, 12), (4, 15), (5, 10), (5, 13), (6, 12), (6, 15), (6, 25), (7, 17), (7, 19), (7, 23), (8, 9), (8, 14), (8, 17), (8, 21), (8, 25), (9, 12), (9, 26), (10, 12), (11, 12), (11, 13), (11, 26), (12, 18), (12, 20), (12, 21), (12, 25), (13, 15), (13, 20), (14, 18), (14, 21), (15, 26), (16, 19), (16, 22), (16, 24), (17, 23), (18, 25), (19, 24), (22, 23), (22, 24), (25, 26)]
      PEqualNP.Outside.L_lib_27314_aux.order [] = true := by
    decide +kernel
  exact PEqualNP.Outside.L_lib_27314_aux.search_sound _ col hcol _ [] (by simp) hs
