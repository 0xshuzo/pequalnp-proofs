import Mathlib.Data.Fintype.Perm
namespace PEqualNP.Outside.L_lib_27247_aux
-- SPDX-License-Identifier: Apache-2.0
-- bose317. L-lib-27247. Saturation-degree search with normalization on one edge.
-- Our own certificate checker reuses the branching idea of our L-lib-25853.
abbrev Ed := List (Nat × Nat)
inductive D where
| clash (i j v : Nat)
| ask (i : Nat) (a b c : D)
def test (e : Ed) : D → Ed → Bool
 | .clash i j v,s => decide ((i,j) ∈ e ∧ (i,v) ∈ s ∧ (j,v) ∈ s)
 | .ask i a b c,s => test e a ((i,0)::s) && test e b ((i,1)::s) && test e c ((i,2)::s)
def fits (f : Nat → Fin 3) (s : Ed) := ∀ t ∈ s, (f t.1).val = t.2
theorem sound (e : Ed) (f : Nat → Fin 3) (h : ∀ t ∈ e, f t.1 ≠ f t.2)
    (d : D) (s : Ed) (a : fits f s) (b : test e d s = true) : False := by
  induction d generalizing s with
  | clash i j v =>
    obtain ⟨ij,hi,hj⟩ := of_decide_eq_true b
    exact h _ ij (Fin.ext ((a _ hi).trans (a _ hj).symm))
  | ask i u v w x y z =>
    simp only [test,Bool.and_eq_true] at b
    have add (k) (hk : (f i).val = k) : fits f ((i,k)::s) := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hk
      · exact a t ht
    rcases (show (f i).val=0 ∨ (f i).val=1 ∨ (f i).val=2 by have := (f i).isLt;omega) with p|p|p
    · exact x _ (add _ p) b.1.1
    · exact y _ (add _ p) b.1.2
    · exact z _ (add _ p) b.2
def enc (u v w : Fin 3) : Fin 3 := if w=u then 0 else if w=v then 1 else 2
theorem encode : ∀ u v : Fin 3, u ≠ v → enc u v u = 0 ∧ enc u v v = 1 ∧
  ∀ a b : Fin 3, a ≠ b → enc u v a ≠ enc u v b := by decide
theorem refute (e : Ed) (i j : Nat) (d : D) (edge : (i,j) ∈ e)
    (cert : test e d [(i,0),(j,1)] = true) : ¬∃ f : Nat → Fin 3, ∀ t ∈ e, f t.1 ≠ f t.2 := by
  rintro ⟨f,h⟩
  obtain ⟨a,b,c⟩ := encode (f i) (f j) (h _ edge)
  refine sound e (fun k => enc (f i) (f j) (f k)) (fun t ht => c _ _ (h _ ht)) d _ ?_ cert
  simp [fits,a,b]

def E : Ed := [(0, 13), (0, 16), (1, 6), (1, 8), (1, 9), (1, 22), (2, 5), (2, 11), (2, 16), (2, 18), (3, 7), (3, 13), (3, 16), (3, 18), (4, 6), (4, 11), (4, 18), (5, 7), (5, 14), (6, 10), (6, 12), (6, 16), (7, 11), (7, 20), (8, 15), (8, 17), (9, 16), (9, 17), (10, 15), (10, 17), (11, 13), (11, 21), (12, 17), (12, 22), (13, 14), (14, 15), (14, 19), (14, 20), (14, 21), (15, 16), (15, 22), (17, 19), (18, 20), (18, 21), (19, 22)]
def tree : D := (.ask 15 (.ask 14 (.clash 14 15 0) (.ask 1 (.clash 1 6 0) (.ask 22 (.clash 15 22 0) (.clash 1 22 1) (.ask 8 (.clash 8 15 0) (.clash 1 8 1) (.ask 12 (.clash 6 12 0) (.ask 17 (.ask 19 (.clash 17 19 0) (.clash 14 19 1) (.clash 19 22 2)) (.clash 12 17 1) (.clash 8 17 2)) (.clash 12 22 2)))) (.ask 22 (.clash 15 22 0) (.ask 8 (.clash 8 15 0) (.ask 9 (.ask 17 (.clash 9 17 0) (.clash 8 17 1) (.ask 12 (.clash 6 12 0) (.clash 12 22 1) (.clash 12 17 2))) (.clash 9 16 1) (.clash 1 9 2)) (.clash 1 8 2)) (.clash 1 22 2))) (.ask 1 (.clash 1 6 0) (.ask 22 (.clash 15 22 0) (.clash 1 22 1) (.ask 8 (.clash 8 15 0) (.clash 1 8 1) (.ask 12 (.clash 6 12 0) (.ask 17 (.ask 9 (.clash 9 17 0) (.clash 1 9 1) (.ask 19 (.clash 17 19 0) (.ask 2 (.ask 5 (.clash 2 5 0) (.ask 11 (.clash 2 11 0) (.ask 13 (.ask 3 (.clash 3 13 0) (.clash 3 16 1) (.ask 18 (.clash 2 18 0) (.ask 7 (.ask 20 (.clash 7 20 0) (.clash 18 20 1) (.clash 14 20 2)) (.clash 5 7 1) (.clash 3 7 2)) (.clash 3 18 2))) (.clash 11 13 1) (.clash 13 14 2)) (.ask 7 (.ask 3 (.clash 3 7 0) (.clash 3 16 1) (.ask 18 (.clash 2 18 0) (.ask 4 (.clash 4 6 0) (.clash 4 18 1) (.clash 4 11 2)) (.clash 3 18 2))) (.clash 5 7 1) (.clash 7 11 2))) (.clash 5 14 2)) (.clash 2 16 1) (.ask 11 (.ask 13 (.clash 11 13 0) (.ask 21 (.clash 11 21 0) (.ask 18 (.ask 3 (.clash 3 18 0) (.clash 3 13 1) (.ask 7 (.clash 7 11 0) (.ask 20 (.clash 18 20 0) (.clash 7 20 1) (.clash 14 20 2)) (.clash 3 7 2))) (.clash 18 21 1) (.clash 2 18 2)) (.clash 14 21 2)) (.clash 13 14 2)) (.ask 13 (.ask 3 (.clash 3 13 0) (.clash 3 16 1) (.ask 7 (.ask 4 (.clash 4 6 0) (.clash 4 11 1) (.ask 5 (.clash 5 7 0) (.ask 20 (.clash 7 20 0) (.ask 18 (.ask 21 (.clash 18 21 0) (.clash 11 21 1) (.clash 14 21 2)) (.clash 18 20 1) (.clash 4 18 2)) (.clash 14 20 2)) (.clash 5 14 2))) (.clash 7 11 1) (.clash 3 7 2))) (.clash 11 13 1) (.clash 13 14 2)) (.clash 2 11 2))) (.clash 19 22 2))) (.clash 12 17 1) (.clash 8 17 2)) (.clash 12 22 2)))) (.ask 22 (.clash 15 22 0) (.ask 8 (.clash 8 15 0) (.ask 9 (.ask 17 (.clash 9 17 0) (.clash 8 17 1) (.ask 12 (.clash 6 12 0) (.clash 12 22 1) (.clash 12 17 2))) (.clash 9 16 1) (.clash 1 9 2)) (.clash 1 8 2)) (.clash 1 22 2)))) (.clash 15 16 1) (.ask 10 (.clash 6 10 0) (.ask 14 (.ask 17 (.ask 8 (.clash 8 17 0) (.ask 1 (.clash 1 6 0) (.clash 1 8 1) (.ask 9 (.clash 9 17 0) (.clash 9 16 1) (.clash 1 9 2))) (.clash 8 15 2)) (.clash 10 17 1) (.ask 9 (.ask 12 (.clash 6 12 0) (.ask 22 (.ask 19 (.clash 19 22 0) (.ask 1 (.clash 1 22 0) (.ask 8 (.ask 2 (.ask 11 (.clash 2 11 0) (.ask 13 (.clash 13 14 0) (.clash 11 13 1) (.ask 3 (.ask 7 (.clash 3 7 0) (.clash 7 11 1) (.ask 4 (.clash 4 6 0) (.clash 4 11 1) (.ask 18 (.clash 3 18 0) (.ask 20 (.clash 14 20 0) (.clash 18 20 1) (.clash 7 20 2)) (.clash 4 18 2)))) (.clash 3 16 1) (.clash 3 13 2))) (.ask 13 (.clash 13 14 0) (.ask 4 (.clash 4 6 0) (.ask 18 (.clash 2 18 0) (.clash 4 18 1) (.ask 3 (.ask 7 (.clash 3 7 0) (.ask 20 (.clash 14 20 0) (.clash 7 20 1) (.clash 18 20 2)) (.clash 7 11 2)) (.clash 3 13 1) (.clash 3 18 2))) (.clash 4 11 2)) (.clash 11 13 2))) (.clash 2 16 1) (.ask 5 (.clash 5 14 0) (.ask 11 (.ask 7 (.clash 7 11 0) (.clash 5 7 1) (.ask 3 (.ask 18 (.clash 3 18 0) (.ask 20 (.clash 14 20 0) (.clash 18 20 1) (.clash 7 20 2)) (.clash 2 18 2)) (.clash 3 16 1) (.clash 3 7 2))) (.ask 13 (.clash 13 14 0) (.clash 11 13 1) (.ask 3 (.ask 18 (.clash 3 18 0) (.ask 7 (.clash 3 7 0) (.clash 5 7 1) (.ask 20 (.clash 14 20 0) (.clash 18 20 1) (.clash 7 20 2))) (.clash 2 18 2)) (.clash 3 16 1) (.clash 3 13 2))) (.clash 2 11 2)) (.clash 2 5 2))) (.clash 1 8 1) (.clash 8 15 2)) (.ask 2 (.ask 11 (.clash 2 11 0) (.ask 13 (.clash 13 14 0) (.clash 11 13 1) (.ask 3 (.ask 7 (.clash 3 7 0) (.clash 7 11 1) (.ask 4 (.clash 4 6 0) (.clash 4 11 1) (.ask 18 (.clash 3 18 0) (.ask 20 (.clash 14 20 0) (.clash 18 20 1) (.clash 7 20 2)) (.clash 4 18 2)))) (.clash 3 16 1) (.clash 3 13 2))) (.ask 13 (.clash 13 14 0) (.ask 4 (.clash 4 6 0) (.ask 18 (.clash 2 18 0) (.clash 4 18 1) (.ask 3 (.ask 7 (.clash 3 7 0) (.ask 20 (.clash 14 20 0) (.clash 7 20 1) (.clash 18 20 2)) (.clash 7 11 2)) (.clash 3 13 1) (.clash 3 18 2))) (.clash 4 11 2)) (.clash 11 13 2))) (.clash 2 16 1) (.ask 5 (.clash 5 14 0) (.ask 11 (.ask 7 (.clash 7 11 0) (.clash 5 7 1) (.ask 3 (.ask 18 (.clash 3 18 0) (.ask 20 (.clash 14 20 0) (.clash 18 20 1) (.clash 7 20 2)) (.clash 2 18 2)) (.clash 3 16 1) (.clash 3 7 2))) (.ask 13 (.clash 13 14 0) (.clash 11 13 1) (.ask 3 (.ask 18 (.clash 3 18 0) (.ask 7 (.clash 3 7 0) (.clash 5 7 1) (.ask 20 (.clash 14 20 0) (.clash 18 20 1) (.clash 7 20 2))) (.clash 2 18 2)) (.clash 3 16 1) (.clash 3 13 2))) (.clash 2 11 2)) (.clash 2 5 2)))) (.clash 17 19 2)) (.clash 12 22 1) (.clash 15 22 2)) (.clash 12 17 2)) (.clash 9 16 1) (.clash 9 17 2))) (.ask 17 (.ask 8 (.clash 8 17 0) (.ask 1 (.clash 1 6 0) (.clash 1 8 1) (.ask 9 (.clash 9 17 0) (.clash 9 16 1) (.clash 1 9 2))) (.clash 8 15 2)) (.clash 10 17 1) (.ask 9 (.ask 12 (.clash 6 12 0) (.ask 22 (.ask 19 (.clash 19 22 0) (.clash 14 19 1) (.clash 17 19 2)) (.clash 12 22 1) (.clash 15 22 2)) (.clash 12 17 2)) (.clash 9 16 1) (.clash 9 17 2))) (.clash 14 15 2)) (.clash 10 15 2)))
end PEqualNP.Outside.L_lib_27247_aux
open PEqualNP.Outside.L_lib_27247_aux
theorem PEqualNP.Outside.L_lib_27247 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 13), (0, 16), (1, 6), (1, 8), (1, 9), (1, 22), (2, 5), (2, 11), (2, 16), (2, 18), (3, 7), (3, 13), (3, 16), (3, 18), (4, 6), (4, 11), (4, 18), (5, 7), (5, 14), (6, 10), (6, 12), (6, 16), (7, 11), (7, 20), (8, 15), (8, 17), (9, 16), (9, 17), (10, 15), (10, 17), (11, 13), (11, 21), (12, 17), (12, 22), (13, 14), (14, 15), (14, 19), (14, 20), (14, 21), (15, 16), (15, 22), (17, 19), (18, 20), (18, 21), (19, 22)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro e h
  change e = E at h
  subst e
  exact refute E 6 16 tree (by decide +kernel) (by decide +kernel)
