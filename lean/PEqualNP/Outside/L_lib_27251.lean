import Mathlib.Data.Fintype.Perm
namespace PEqualNP.Outside.L_lib_27251_aux
-- SPDX-License-Identifier: Apache-2.0
-- bose317. L-lib-27251. Saturation-degree search with normalization on one edge.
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

def E : Ed := [(0, 2), (0, 4), (0, 6), (0, 10), (0, 19), (1, 2), (1, 3), (1, 9), (1, 17), (1, 19), (2, 5), (2, 15), (3, 6), (3, 7), (3, 12), (3, 14), (3, 18), (4, 9), (4, 13), (4, 16), (4, 17), (4, 18), (4, 21), (5, 6), (5, 9), (5, 12), (5, 16), (5, 18), (6, 13), (6, 17), (6, 21), (7, 8), (7, 10), (7, 22), (8, 11), (8, 12), (8, 14), (8, 15), (8, 16), (8, 20), (9, 10), (9, 11), (9, 20), (10, 14), (10, 15), (10, 18), (11, 13), (11, 17), (11, 19), (12, 13), (13, 20), (14, 19), (14, 22), (15, 19), (15, 22), (17, 20), (18, 22), (19, 21), (21, 22)]
def tree : D := (.ask 5 (.ask 6 (.clash 5 6 0) (.ask 0 (.clash 0 4 0) (.clash 0 6 1) (.ask 10 (.ask 13 (.clash 4 13 0) (.clash 6 13 1) (.ask 11 (.ask 19 (.clash 11 19 0) (.ask 14 (.clash 10 14 0) (.clash 14 19 1) (.ask 8 (.clash 8 11 0) (.ask 12 (.clash 5 12 0) (.clash 8 12 1) (.clash 12 13 2)) (.clash 8 14 2))) (.clash 0 19 2)) (.clash 9 11 1) (.clash 11 13 2))) (.clash 9 10 1) (.clash 0 10 2))) (.ask 0 (.clash 0 4 0) (.ask 13 (.clash 4 13 0) (.ask 17 (.clash 4 17 0) (.ask 2 (.clash 2 5 0) (.clash 0 2 1) (.ask 1 (.ask 3 (.clash 1 3 0) (.ask 19 (.clash 1 19 0) (.clash 0 19 1) (.ask 11 (.ask 14 (.ask 10 (.clash 10 14 0) (.clash 9 10 1) (.ask 18 (.clash 5 18 0) (.clash 3 18 1) (.clash 10 18 2))) (.clash 3 14 1) (.clash 14 19 2)) (.clash 11 17 1) (.clash 11 19 2))) (.clash 3 6 2)) (.clash 1 17 1) (.clash 1 2 2))) (.clash 6 17 2)) (.clash 6 13 2)) (.clash 0 6 2))) (.clash 5 9 1) (.ask 18 (.clash 4 18 0) (.ask 16 (.clash 4 16 0) (.ask 8 (.ask 11 (.clash 8 11 0) (.clash 9 11 1) (.ask 13 (.clash 4 13 0) (.ask 12 (.clash 8 12 0) (.clash 12 13 1) (.clash 5 12 2)) (.clash 11 13 2))) (.clash 8 16 1) (.ask 11 (.ask 20 (.ask 3 (.ask 6 (.clash 3 6 0) (.ask 0 (.clash 0 4 0) (.clash 0 6 1) (.ask 10 (.ask 19 (.clash 11 19 0) (.ask 14 (.clash 3 14 0) (.clash 14 19 1) (.clash 8 14 2)) (.clash 0 19 2)) (.clash 10 18 1) (.clash 0 10 2))) (.clash 5 6 2)) (.clash 3 18 1) (.ask 1 (.ask 2 (.clash 1 2 0) (.ask 0 (.clash 0 4 0) (.clash 0 2 1) (.ask 10 (.ask 15 (.clash 10 15 0) (.clash 2 15 1) (.clash 8 15 2)) (.clash 10 18 1) (.clash 0 10 2))) (.clash 2 5 2)) (.clash 1 9 1) (.clash 1 3 2))) (.clash 9 20 1) (.clash 8 20 2)) (.clash 9 11 1) (.clash 8 11 2))) (.clash 5 16 2)) (.clash 5 18 2)))
end PEqualNP.Outside.L_lib_27251_aux
open PEqualNP.Outside.L_lib_27251_aux
theorem PEqualNP.Outside.L_lib_27251 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 4), (0, 6), (0, 10), (0, 19), (1, 2), (1, 3), (1, 9), (1, 17), (1, 19), (2, 5), (2, 15), (3, 6), (3, 7), (3, 12), (3, 14), (3, 18), (4, 9), (4, 13), (4, 16), (4, 17), (4, 18), (4, 21), (5, 6), (5, 9), (5, 12), (5, 16), (5, 18), (6, 13), (6, 17), (6, 21), (7, 8), (7, 10), (7, 22), (8, 11), (8, 12), (8, 14), (8, 15), (8, 16), (8, 20), (9, 10), (9, 11), (9, 20), (10, 14), (10, 15), (10, 18), (11, 13), (11, 17), (11, 19), (12, 13), (13, 20), (14, 19), (14, 22), (15, 19), (15, 22), (17, 20), (18, 22), (19, 21), (21, 22)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro e h
  change e = E at h
  subst e
  exact refute E 4 9 tree (by decide +kernel) (by decide +kernel)
