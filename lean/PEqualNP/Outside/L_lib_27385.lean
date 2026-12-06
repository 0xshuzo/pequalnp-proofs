import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27385_aux

def free (m : ℕ) (nb : List ℕ) : Bool := nb.all fun u => !m.testBit u

def dead : List (ℕ × List ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | p :: vs, m0, m1, m2 =>
      (!free m0 p.2 || dead vs (m0 ||| 2 ^ p.1) m1 m2) &&
      (!free m1 p.2 || dead vs m0 (m1 ||| 2 ^ p.1) m2) &&
      (!free m2 p.2 || dead vs m0 m1 (m2 ||| 2 ^ p.1))

def valid (E : List (ℕ × ℕ)) (vs : List (ℕ × List ℕ)) : Bool :=
  vs.all fun p => p.2.all fun u => E.contains (p.1, u) || E.contains (u, p.1)

theorem step (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) (hc : ∀ e ∈ E, col e.1 ≠ col e.2) (v : ℕ) (nb : List ℕ)
    (hnb : (nb.all fun u => E.contains (v, u) || E.contains (u, v)) = true) (m : ℕ) (c : Fin 3)
    (hm : ∀ i, m.testBit i = true → col i = c) (hv : col v = c) :
    free m nb = true ∧ ∀ i, (m ||| 2 ^ v).testBit i = true → col i = c := by
  constructor
  · unfold free
    rw [List.all_eq_true]
    intro u hu
    by_contra hb
    have hb' : m.testBit u = true := by simpa using hb
    have hcu := hm u hb'
    have hadj := List.all_eq_true.mp hnb u hu
    rw [Bool.or_eq_true] at hadj
    rcases hadj with h1 | h1
    · exact hc (v, u) (by simpa using h1) (hv.trans hcu.symm)
    · exact hc (u, v) (by simpa using h1) (hcu.trans hv.symm)
  · intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact hm i hi
    · rw [Nat.testBit_two_pow] at hi
      have hvi : v = i := by simpa using hi
      subst hvi
      exact hv

theorem sound (E : List (ℕ × ℕ)) (col : ℕ → Fin 3) (hc : ∀ e ∈ E, col e.1 ≠ col e.2) :
    ∀ (vs : List (ℕ × List ℕ)) (m0 m1 m2 : ℕ), valid E vs = true →
      (∀ i, m0.testBit i = true → col i = 0) → (∀ i, m1.testBit i = true → col i = 1) →
      (∀ i, m2.testBit i = true → col i = 2) → dead vs m0 m1 m2 = false := by
  intro vs
  induction vs with
  | nil => intros; rfl
  | cons p vs ih =>
    intro m0 m1 m2 hv h0 h1 h2
    unfold valid at hv
    rw [List.all_cons, Bool.and_eq_true] at hv
    have h3 : col p.1 = 0 ∨ col p.1 = 1 ∨ col p.1 = 2 := by
      generalize col p.1 = x
      revert x
      decide
    rcases h3 with h | h | h
    · obtain ⟨hf, hm⟩ := step E col hc p.1 p.2 hv.1 m0 0 h0 h
      have hd := ih (m0 ||| 2 ^ p.1) m1 m2 hv.2 hm h1 h2
      simp [dead, hf, hd]
    · obtain ⟨hf, hm⟩ := step E col hc p.1 p.2 hv.1 m1 1 h1 h
      have hd := ih m0 (m1 ||| 2 ^ p.1) m2 hv.2 h0 hm h2
      simp [dead, hf, hd]
    · obtain ⟨hf, hm⟩ := step E col hc p.1 p.2 hv.1 m2 2 h2 h
      have hd := ih m0 m1 (m2 ||| 2 ^ p.1) hv.2 h0 h1 hm
      simp [dead, hf, hd]

def vs : List (ℕ × List ℕ) :=
  [(0, []), (10, [0]), (1, [10]), (24, [0, 1]), (12, [24]), (29, [1, 12]), (16, [0, 12]), (5, [10, 12]), (18, [0, 5]), (11, [16, 18]), (25, [11, 12]), (20, [10, 12]), (23, [1, 20]), (4, [23, 29]), (15, [12, 23]), (22, [4, 15]), (17, [12, 18]), (19, [11, 17]), (26, [19, 25]), (13, [12, 26]), (6, [12, 19]), (8, [6, 26]), (28, [8, 13]), (3, [12, 28]), (9, [4, 12]), (21, [9, 22]), (27, [3, 21]), (31, [12, 22, 27]), (2, [27, 28]), (7, [2, 12, 21]), (30, [2, 8, 12])]

end PEqualNP.Outside.L_lib_27385_aux

theorem PEqualNP.Outside.L_lib_27385 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 10), (0, 16), (0, 18), (0, 24), (1, 10), (1, 23), (1, 24), (1, 29), (2, 7), (2, 14), (2, 27), (2, 28), (2, 30), (3, 12), (3, 14), (3, 27), (3, 28), (4, 9), (4, 22), (4, 23), (4, 29), (5, 10), (5, 12), (5, 18), (6, 8), (6, 12), (6, 19), (7, 12), (7, 21), (8, 26), (8, 28), (8, 30), (9, 12), (9, 21), (10, 20), (11, 16), (11, 18), (11, 19), (11, 25), (12, 13), (12, 15), (12, 16), (12, 17), (12, 20), (12, 24), (12, 25), (12, 29), (12, 30), (12, 31), (13, 26), (13, 28), (14, 25), (15, 22), (15, 23), (17, 18), (17, 19), (19, 26), (20, 23), (21, 22), (21, 27), (22, 31), (25, 26), (27, 31)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have hd : PEqualNP.Outside.L_lib_27385_aux.dead PEqualNP.Outside.L_lib_27385_aux.vs 0 0 0 = true := by decide +kernel
  have hs := PEqualNP.Outside.L_lib_27385_aux.sound _ col h PEqualNP.Outside.L_lib_27385_aux.vs 0 0 0 (by decide +kernel)
    (fun i hi => by simp at hi) (fun i hi => by simp at hi) (fun i hi => by simp at hi)
  rw [hd] at hs
  exact Bool.noConfusion hs
