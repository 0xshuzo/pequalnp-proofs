import Mathlib.Data.Fintype.Perm
namespace PEqualNP.Outside.L_lib_27232_aux
-- SPDX-License-Identifier: Apache-2.0
-- bose317. L-lib-27232. Saturation-degree search with normalization on one edge.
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

def E : Ed := [(0, 4), (0, 9), (0, 13), (0, 21), (1, 3), (1, 10), (1, 12), (1, 19), (2, 5), (2, 6), (2, 9), (2, 21), (3, 4), (3, 14), (3, 15), (4, 6), (4, 12), (5, 9), (5, 13), (5, 15), (6, 15), (6, 21), (7, 17), (7, 18), (8, 10), (8, 18), (8, 19), (9, 21), (10, 14), (11, 13), (11, 14), (11, 15), (11, 20), (12, 13), (12, 20), (14, 18), (16, 21), (16, 22), (17, 18), (18, 20), (19, 20), (21, 22)]
def tree : D := (.ask 6 (.clash 2 6 0) (.clash 6 21 1) (.ask 9 (.clash 2 9 0) (.clash 9 21 1) (.ask 0 (.ask 4 (.clash 0 4 0) (.ask 5 (.clash 2 5 0) (.ask 13 (.clash 0 13 0) (.clash 5 13 1) (.ask 12 (.ask 15 (.ask 3 (.clash 3 15 0) (.clash 3 4 1) (.ask 1 (.clash 1 12 0) (.ask 11 (.clash 11 15 0) (.ask 14 (.ask 20 (.clash 12 20 0) (.clash 11 20 1) (.ask 18 (.clash 14 18 0) (.ask 10 (.clash 10 14 0) (.clash 1 10 1) (.ask 8 (.ask 19 (.clash 8 19 0) (.clash 1 19 1) (.clash 19 20 2)) (.clash 8 18 1) (.clash 8 10 2))) (.clash 18 20 2))) (.clash 11 14 1) (.clash 3 14 2)) (.clash 11 13 2)) (.clash 1 3 2))) (.clash 5 15 1) (.clash 6 15 2)) (.clash 4 12 1) (.clash 12 13 2))) (.clash 5 9 2)) (.clash 4 6 2)) (.clash 0 21 1) (.clash 0 9 2))))
end PEqualNP.Outside.L_lib_27232_aux
open PEqualNP.Outside.L_lib_27232_aux
theorem PEqualNP.Outside.L_lib_27232 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 9), (0, 13), (0, 21), (1, 3), (1, 10), (1, 12), (1, 19), (2, 5), (2, 6), (2, 9), (2, 21), (3, 4), (3, 14), (3, 15), (4, 6), (4, 12), (5, 9), (5, 13), (5, 15), (6, 15), (6, 21), (7, 17), (7, 18), (8, 10), (8, 18), (8, 19), (9, 21), (10, 14), (11, 13), (11, 14), (11, 15), (11, 20), (12, 13), (12, 20), (14, 18), (16, 21), (16, 22), (17, 18), (18, 20), (19, 20), (21, 22)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro e h
  change e = E at h
  subst e
  exact refute E 2 21 tree (by decide +kernel) (by decide +kernel)
