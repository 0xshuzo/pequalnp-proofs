import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27465_aux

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
  [(29, []), (6, [29]), (32, [6]), (34, [29, 32]), (21, [34]), (17, [21, 32]), (31, [32]), (18, [17, 31]), (24, [18, 32]), (36, [18, 21, 24]), (23, [6, 24]), (35, [29, 31]), (10, [24, 31]), (11, [10, 35]), (37, [10, 23]), (33, [11, 21, 37]), (1, [11, 21]), (7, [31, 36]), (0, [6, 7, 35]), (30, [0, 23]), (5, [7, 21, 30]), (4, [21, 30, 37]), (3, [21, 31]), (16, [1, 3]), (19, [3, 16]), (25, [16, 30]), (15, [19, 25]), (26, [1, 15]), (9, [19, 26]), (28, [9, 29]), (8, [16, 26]), (2, [8, 15]), (13, [2, 25]), (22, [13, 16, 28]), (12, [13, 28]), (20, [9, 12, 16]), (14, [2, 12, 16])]

end PEqualNP.Outside.L_lib_27465_aux

theorem PEqualNP.Outside.L_lib_27465 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 7), (0, 30), (0, 35), (1, 11), (1, 16), (1, 21), (1, 26), (2, 8), (2, 13), (2, 14), (2, 15), (3, 16), (3, 19), (3, 21), (3, 31), (4, 21), (4, 30), (4, 37), (5, 7), (5, 21), (5, 30), (6, 23), (6, 29), (6, 32), (7, 31), (7, 36), (8, 16), (8, 26), (9, 19), (9, 20), (9, 26), (9, 28), (10, 11), (10, 24), (10, 31), (10, 37), (11, 27), (11, 33), (11, 35), (12, 13), (12, 14), (12, 20), (12, 28), (13, 22), (13, 25), (14, 16), (15, 19), (15, 25), (15, 26), (16, 19), (16, 20), (16, 22), (16, 25), (17, 18), (17, 21), (17, 32), (18, 24), (18, 31), (18, 36), (21, 33), (21, 34), (21, 36), (22, 28), (23, 24), (23, 30), (23, 37), (24, 32), (24, 36), (25, 30), (26, 27), (28, 29), (29, 34), (29, 35), (31, 32), (31, 35), (32, 34), (33, 37)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have hd : PEqualNP.Outside.L_lib_27465_aux.dead PEqualNP.Outside.L_lib_27465_aux.vs 0 0 0 = true := by decide +kernel
  have hs := PEqualNP.Outside.L_lib_27465_aux.sound _ col h PEqualNP.Outside.L_lib_27465_aux.vs 0 0 0 (by decide +kernel)
    (fun i hi => by simp at hi) (fun i hi => by simp at hi) (fun i hi => by simp at hi)
  rw [hd] at hs
  exact Bool.noConfusion hs
