import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27384_aux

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
  [(25, []), (15, [25]), (27, [25]), (0, [15, 27]), (10, [0]), (20, [10, 27]), (31, [10, 27]), (11, [15, 31]), (21, [11, 20, 25]), (8, [15, 31]), (19, [11, 27]), (30, [8, 10]), (29, [19, 25]), (28, [15, 29]), (3, [19, 21]), (13, [3, 20]), (4, [10, 13]), (12, [3, 29]), (7, [12, 13]), (9, [4, 30]), (26, [8, 28]), (24, [4, 7]), (1, [26, 30]), (6, [12, 28]), (14, [6, 7]), (16, [6, 26]), (23, [1, 9]), (18, [14, 16]), (22, [18, 23]), (17, [14, 22, 24]), (5, [9, 22, 24]), (2, [1, 16, 22])]

end PEqualNP.Outside.L_lib_27384_aux

theorem PEqualNP.Outside.L_lib_27384 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 10), (0, 15), (0, 27), (1, 2), (1, 23), (1, 26), (1, 30), (2, 16), (2, 22), (3, 12), (3, 13), (3, 19), (3, 21), (4, 9), (4, 10), (4, 13), (4, 24), (5, 9), (5, 22), (5, 24), (6, 12), (6, 14), (6, 16), (6, 28), (7, 12), (7, 13), (7, 14), (7, 24), (8, 15), (8, 26), (8, 30), (8, 31), (9, 23), (9, 30), (10, 20), (10, 30), (10, 31), (11, 15), (11, 19), (11, 21), (11, 31), (12, 29), (13, 20), (14, 17), (14, 18), (15, 25), (15, 28), (16, 18), (16, 26), (17, 22), (17, 24), (18, 22), (19, 27), (19, 29), (20, 21), (20, 27), (21, 25), (22, 23), (25, 27), (25, 29), (26, 28), (27, 31), (28, 29)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have hd : PEqualNP.Outside.L_lib_27384_aux.dead PEqualNP.Outside.L_lib_27384_aux.vs 0 0 0 = true := by decide +kernel
  have hs := PEqualNP.Outside.L_lib_27384_aux.sound _ col h PEqualNP.Outside.L_lib_27384_aux.vs 0 0 0 (by decide +kernel)
    (fun i hi => by simp at hi) (fun i hi => by simp at hi) (fun i hi => by simp at hi)
  rw [hd] at hs
  exact Bool.noConfusion hs
