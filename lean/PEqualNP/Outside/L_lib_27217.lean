import Mathlib.Data.Fintype.Perm
namespace PEqualNP.Outside.L_lib_27217_aux
-- SPDX-License-Identifier: Apache-2.0
-- bose317. L-lib-27217. Saturation-degree search with normalization on one edge.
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

def E : Ed := [(0, 8), (0, 11), (0, 19), (0, 20), (1, 2), (1, 6), (1, 14), (1, 17), (2, 5), (2, 6), (2, 7), (2, 16), (3, 6), (3, 9), (3, 12), (4, 5), (4, 15), (4, 16), (5, 12), (6, 7), (6, 12), (6, 15), (6, 16), (7, 15), (8, 10), (8, 19), (8, 21), (9, 10), (9, 18), (10, 14), (10, 20), (11, 13), (11, 19), (11, 20), (13, 18), (13, 19), (13, 21), (14, 21), (17, 18), (17, 21), (18, 20)]
def tree : D := (.ask 1 (.clash 1 2 0) (.clash 1 6 1) (.ask 7 (.clash 2 7 0) (.clash 6 7 1) (.ask 15 (.ask 16 (.clash 2 16 0) (.clash 6 16 1) (.ask 4 (.clash 4 15 0) (.ask 5 (.clash 2 5 0) (.clash 4 5 1) (.ask 12 (.ask 3 (.clash 3 12 0) (.clash 3 6 1) (.ask 9 (.ask 10 (.clash 9 10 0) (.ask 14 (.ask 8 (.ask 0 (.clash 0 8 0) (.ask 19 (.clash 8 19 0) (.clash 0 19 1) (.ask 11 (.ask 13 (.clash 11 13 0) (.ask 18 (.clash 9 18 0) (.clash 13 18 1) (.ask 20 (.clash 11 20 0) (.clash 10 20 1) (.clash 18 20 2))) (.clash 13 19 2)) (.clash 0 11 1) (.clash 11 19 2))) (.ask 19 (.clash 8 19 0) (.ask 11 (.ask 20 (.clash 11 20 0) (.clash 10 20 1) (.clash 0 20 2)) (.clash 11 19 1) (.clash 0 11 2)) (.clash 0 19 2))) (.clash 8 10 1) (.ask 21 (.clash 14 21 0) (.ask 17 (.ask 0 (.ask 19 (.clash 0 19 0) (.ask 11 (.clash 0 11 0) (.clash 11 19 1) (.ask 20 (.clash 0 20 0) (.clash 10 20 1) (.clash 11 20 2))) (.clash 8 19 2)) (.ask 19 (.ask 11 (.clash 11 19 0) (.clash 0 11 1) (.ask 13 (.clash 13 19 0) (.clash 13 21 1) (.clash 11 13 2))) (.clash 0 19 1) (.clash 8 19 2)) (.clash 0 8 2)) (.clash 17 21 1) (.clash 1 17 2)) (.clash 8 21 2))) (.clash 10 14 1) (.clash 1 14 2)) (.ask 8 (.ask 0 (.clash 0 8 0) (.ask 19 (.clash 8 19 0) (.clash 0 19 1) (.ask 11 (.ask 20 (.clash 11 20 0) (.clash 0 20 1) (.clash 10 20 2)) (.clash 0 11 1) (.clash 11 19 2))) (.ask 19 (.clash 8 19 0) (.ask 11 (.ask 13 (.clash 11 13 0) (.clash 13 19 1) (.ask 18 (.clash 9 18 0) (.ask 20 (.clash 11 20 0) (.clash 18 20 1) (.clash 10 20 2)) (.clash 13 18 2))) (.clash 11 19 1) (.clash 0 11 2)) (.clash 0 19 2))) (.ask 0 (.ask 19 (.clash 0 19 0) (.clash 8 19 1) (.ask 11 (.clash 0 11 0) (.ask 20 (.clash 0 20 0) (.clash 11 20 1) (.clash 10 20 2)) (.clash 11 19 2))) (.clash 0 8 1) (.ask 19 (.ask 11 (.clash 11 19 0) (.ask 13 (.clash 13 19 0) (.clash 11 13 1) (.ask 18 (.clash 9 18 0) (.ask 20 (.ask 21 (.ask 17 (.clash 17 21 0) (.clash 17 18 1) (.clash 1 17 2)) (.clash 8 21 1) (.clash 13 21 2)) (.clash 11 20 1) (.clash 10 20 2)) (.clash 13 18 2))) (.clash 0 11 2)) (.clash 8 19 1) (.clash 0 19 2))) (.clash 8 10 2))) (.ask 10 (.ask 14 (.clash 10 14 0) (.ask 8 (.clash 8 10 0) (.ask 0 (.ask 19 (.clash 0 19 0) (.clash 8 19 1) (.ask 11 (.clash 0 11 0) (.ask 13 (.ask 18 (.clash 13 18 0) (.clash 9 18 1) (.ask 20 (.clash 10 20 0) (.clash 11 20 1) (.clash 18 20 2))) (.clash 11 13 1) (.clash 13 19 2)) (.clash 11 19 2))) (.clash 0 8 1) (.ask 19 (.ask 11 (.clash 11 19 0) (.ask 20 (.clash 10 20 0) (.clash 11 20 1) (.clash 0 20 2)) (.clash 0 11 2)) (.clash 8 19 1) (.clash 0 19 2))) (.ask 21 (.ask 17 (.clash 17 21 0) (.ask 0 (.ask 19 (.clash 0 19 0) (.ask 11 (.clash 0 11 0) (.clash 11 19 1) (.ask 13 (.clash 13 21 0) (.clash 13 19 1) (.clash 11 13 2))) (.clash 8 19 2)) (.ask 19 (.ask 11 (.clash 11 19 0) (.clash 0 11 1) (.ask 20 (.clash 10 20 0) (.clash 0 20 1) (.clash 11 20 2))) (.clash 0 19 1) (.clash 8 19 2)) (.clash 0 8 2)) (.clash 1 17 2)) (.clash 14 21 1) (.clash 8 21 2))) (.clash 1 14 2)) (.clash 9 10 1) (.ask 8 (.ask 0 (.clash 0 8 0) (.ask 19 (.clash 8 19 0) (.clash 0 19 1) (.ask 11 (.ask 20 (.clash 11 20 0) (.clash 0 20 1) (.clash 10 20 2)) (.clash 0 11 1) (.clash 11 19 2))) (.ask 19 (.clash 8 19 0) (.ask 11 (.ask 13 (.clash 11 13 0) (.clash 13 19 1) (.ask 18 (.ask 20 (.clash 11 20 0) (.ask 21 (.clash 8 21 0) (.ask 17 (.clash 17 18 0) (.clash 17 21 1) (.clash 1 17 2)) (.clash 13 21 2)) (.clash 10 20 2)) (.clash 9 18 1) (.clash 13 18 2))) (.clash 11 19 1) (.clash 0 11 2)) (.clash 0 19 2))) (.ask 0 (.ask 19 (.clash 0 19 0) (.clash 8 19 1) (.ask 11 (.clash 0 11 0) (.ask 20 (.clash 0 20 0) (.clash 11 20 1) (.clash 10 20 2)) (.clash 11 19 2))) (.clash 0 8 1) (.ask 19 (.ask 11 (.clash 11 19 0) (.ask 13 (.clash 13 19 0) (.clash 11 13 1) (.ask 18 (.ask 20 (.clash 18 20 0) (.clash 11 20 1) (.clash 10 20 2)) (.clash 9 18 1) (.clash 13 18 2))) (.clash 0 11 2)) (.clash 8 19 1) (.clash 0 19 2))) (.clash 8 10 2))) (.clash 3 9 2))) (.clash 6 12 1) (.clash 5 12 2))) (.clash 4 16 2))) (.clash 6 15 1) (.clash 7 15 2))))
end PEqualNP.Outside.L_lib_27217_aux
open PEqualNP.Outside.L_lib_27217_aux
theorem PEqualNP.Outside.L_lib_27217 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 11), (0, 19), (0, 20), (1, 2), (1, 6), (1, 14), (1, 17), (2, 5), (2, 6), (2, 7), (2, 16), (3, 6), (3, 9), (3, 12), (4, 5), (4, 15), (4, 16), (5, 12), (6, 7), (6, 12), (6, 15), (6, 16), (7, 15), (8, 10), (8, 19), (8, 21), (9, 10), (9, 18), (10, 14), (10, 20), (11, 13), (11, 19), (11, 20), (13, 18), (13, 19), (13, 21), (14, 21), (17, 18), (17, 21), (18, 20)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro e h
  change e = E at h
  subst e
  exact refute E 2 6 tree (by decide +kernel) (by decide +kernel)
