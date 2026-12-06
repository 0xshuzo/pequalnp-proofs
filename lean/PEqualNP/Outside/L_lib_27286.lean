import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27286_aux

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
  [(14, []), (20, [14]), (13, [14]), (1, [13, 20]), (19, [1]), (11, [19, 20]), (22, [11, 13]), (25, [11, 13]), (8, [20, 25]), (4, [1, 25]), (15, [8, 14]), (23, [4, 19]), (16, [15, 23]), (7, [4, 8, 16]), (21, [16, 19, 22]), (10, [14, 22]), (6, [16]), (9, [16]), (17, [6, 9]), (24, [17]), (5, [10, 24]), (2, [5, 9]), (18, [2, 6, 24]), (0, [2, 6]), (12, [0, 16, 24]), (3, [0, 9, 24])]

end PEqualNP.Outside.L_lib_27286_aux

theorem PEqualNP.Outside.L_lib_27286 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 6), (0, 12), (1, 4), (1, 13), (1, 19), (1, 20), (2, 5), (2, 9), (2, 18), (3, 9), (3, 24), (4, 7), (4, 23), (4, 25), (5, 10), (5, 24), (6, 16), (6, 17), (6, 18), (7, 8), (7, 16), (8, 15), (8, 20), (8, 25), (9, 16), (9, 17), (10, 14), (10, 22), (11, 19), (11, 20), (11, 22), (11, 25), (12, 16), (12, 24), (13, 14), (13, 22), (13, 25), (14, 15), (14, 20), (15, 16), (16, 21), (16, 23), (17, 24), (18, 24), (19, 21), (19, 23), (21, 22)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have hd : PEqualNP.Outside.L_lib_27286_aux.dead PEqualNP.Outside.L_lib_27286_aux.vs 0 0 0 = true := by decide +kernel
  have hs := PEqualNP.Outside.L_lib_27286_aux.sound _ col h PEqualNP.Outside.L_lib_27286_aux.vs 0 0 0 (by decide +kernel)
    (fun i hi => by simp at hi) (fun i hi => by simp at hi) (fun i hi => by simp at hi)
  rw [hd] at hs
  exact Bool.noConfusion hs
