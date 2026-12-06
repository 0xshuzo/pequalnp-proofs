import Mathlib.Data.List.Basic

namespace PEqualNP.Outside.L_lib_28197

def successors : List (List ℕ) :=
  [[1, 7, 12],
   [2, 7],
   [4, 8],
   [1, 2, 4, 5, 6],
   [5, 9],
   [6, 10],
   [0, 11],
   [2, 8, 12],
   [9, 12, 13],
   [10, 13, 14],
   [11, 14, 15],
   [0, 15, 16],
   [3, 13],
   [3, 14],
   [3, 15],
   [3, 16],
   [0, 1, 3, 7, 14]]

def Visited (p : ℕ → ℕ) (v : ℕ) : Prop := ∃ i, p i = v

def Hits (P : ℕ → Prop) : List ℕ → Prop
  | [] => False
  | v :: vs => P v ∨ Hits P vs

theorem hitsOfMem {P : ℕ → Prop} {v : ℕ} {vs : List ℕ} (hv : v ∈ vs) (h : P v) : Hits P vs := by
  induction vs with
  | nil => simp at hv
  | cons u us ih =>
    rcases List.mem_cons.mp hv with he | he
    · exact Or.inl (he ▸ h)
    · exact Or.inr (ih he)

theorem staysInside (p : ℕ → ℕ) (moves : ∀ i, p (i + 1) ∈ successors.getD (p i) [])
    (x : ℕ) (hx : Visited p x) : Hits (Visited p) (successors.getD x []) := by
  obtain ⟨i, rfl⟩ := hx
  exact hitsOfMem (moves i) ⟨i + 1, rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem incompatible (P Q : ℕ → Prop) (startP : P 0) (startQ : Q 3)
    (apart : ∀ x, P x → Q x → False)
    (stepP : ∀ x, P x → Hits P (successors.getD x []))
    (stepQ : ∀ x, Q x → Hits Q (successors.getD x [])) : False := by
  have disjoint0 := apart 0
  have p0 : P 0 → P 1 ∨ P 7 ∨ P 12 ∨ False := stepP 0
  have q0 : Q 0 → Q 1 ∨ Q 7 ∨ Q 12 ∨ False := stepQ 0
  have disjoint1 := apart 1
  have p1 : P 1 → P 2 ∨ P 7 ∨ False := stepP 1
  have q1 : Q 1 → Q 2 ∨ Q 7 ∨ False := stepQ 1
  have disjoint2 := apart 2
  have p2 : P 2 → P 4 ∨ P 8 ∨ False := stepP 2
  have q2 : Q 2 → Q 4 ∨ Q 8 ∨ False := stepQ 2
  have disjoint3 := apart 3
  have p3 : P 3 → P 1 ∨ P 2 ∨ P 4 ∨ P 5 ∨ P 6 ∨ False := stepP 3
  have q3 : Q 3 → Q 1 ∨ Q 2 ∨ Q 4 ∨ Q 5 ∨ Q 6 ∨ False := stepQ 3
  have disjoint4 := apart 4
  have p4 : P 4 → P 5 ∨ P 9 ∨ False := stepP 4
  have q4 : Q 4 → Q 5 ∨ Q 9 ∨ False := stepQ 4
  have disjoint5 := apart 5
  have p5 : P 5 → P 6 ∨ P 10 ∨ False := stepP 5
  have q5 : Q 5 → Q 6 ∨ Q 10 ∨ False := stepQ 5
  have disjoint6 := apart 6
  have p6 : P 6 → P 0 ∨ P 11 ∨ False := stepP 6
  have q6 : Q 6 → Q 0 ∨ Q 11 ∨ False := stepQ 6
  have disjoint7 := apart 7
  have p7 : P 7 → P 2 ∨ P 8 ∨ P 12 ∨ False := stepP 7
  have q7 : Q 7 → Q 2 ∨ Q 8 ∨ Q 12 ∨ False := stepQ 7
  have disjoint8 := apart 8
  have p8 : P 8 → P 9 ∨ P 12 ∨ P 13 ∨ False := stepP 8
  have q8 : Q 8 → Q 9 ∨ Q 12 ∨ Q 13 ∨ False := stepQ 8
  have disjoint9 := apart 9
  have p9 : P 9 → P 10 ∨ P 13 ∨ P 14 ∨ False := stepP 9
  have q9 : Q 9 → Q 10 ∨ Q 13 ∨ Q 14 ∨ False := stepQ 9
  have disjoint10 := apart 10
  have p10 : P 10 → P 11 ∨ P 14 ∨ P 15 ∨ False := stepP 10
  have q10 : Q 10 → Q 11 ∨ Q 14 ∨ Q 15 ∨ False := stepQ 10
  have disjoint11 := apart 11
  have p11 : P 11 → P 0 ∨ P 15 ∨ P 16 ∨ False := stepP 11
  have q11 : Q 11 → Q 0 ∨ Q 15 ∨ Q 16 ∨ False := stepQ 11
  have disjoint12 := apart 12
  have p12 : P 12 → P 3 ∨ P 13 ∨ False := stepP 12
  have q12 : Q 12 → Q 3 ∨ Q 13 ∨ False := stepQ 12
  have disjoint13 := apart 13
  have p13 : P 13 → P 3 ∨ P 14 ∨ False := stepP 13
  have q13 : Q 13 → Q 3 ∨ Q 14 ∨ False := stepQ 13
  have disjoint14 := apart 14
  have p14 : P 14 → P 3 ∨ P 15 ∨ False := stepP 14
  have q14 : Q 14 → Q 3 ∨ Q 15 ∨ False := stepQ 14
  have disjoint15 := apart 15
  have p15 : P 15 → P 3 ∨ P 16 ∨ False := stepP 15
  have q15 : Q 15 → Q 3 ∨ Q 16 ∨ False := stepQ 15
  have disjoint16 := apart 16
  have p16 : P 16 → P 0 ∨ P 1 ∨ P 3 ∨ P 7 ∨ P 14 ∨ False := stepP 16
  have q16 : Q 16 → Q 0 ∨ Q 1 ∨ Q 3 ∨ Q 7 ∨ Q 14 ∨ False := stepQ 16
  clear apart stepP stepQ
  grind (splits := 128) only

end PEqualNP.Outside.L_lib_28197

open PEqualNP.Outside.L_lib_28197

theorem PEqualNP.Outside.L_lib_28197 : let N : List (List ℕ) := [[1, 7, 12], [2, 7], [4, 8], [1, 2, 4, 5, 6], [5, 9], [6, 10], [0, 11], [2, 8, 12], [9, 12, 13], [10, 13, 14], [11, 14, 15], [0, 15, 16], [3, 13], [3, 14], [3, 15], [3, 16], [0, 1, 3, 7, 14]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp, hq, moves, disjoint⟩
  apply incompatible (Visited p) (Visited q) ⟨0, hp⟩ ⟨0, hq⟩
  · rintro x ⟨i, hi⟩ ⟨j, hj⟩
    exact disjoint i j (hi.trans hj.symm)
  · exact staysInside p (fun i => (moves i).1)
  · exact staysInside q (fun i => (moves i).2)
