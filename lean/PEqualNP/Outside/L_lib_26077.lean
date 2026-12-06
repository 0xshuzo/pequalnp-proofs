import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26077 :
    ∀ (F : List (List ℕ)) (c p q : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  bad F → minl F → c < F.length → p < (F.getD c []).length → q < (F.getD c []).length →
  (F.getD c []).getD p 0 / 2 ≠ (F.getD c []).getD q 0 / 2 →
  ∃ d : ℕ, d < F.length ∧ d ≠ c ∧ ∃ r : ℕ, r < (F.getD d []).length ∧ (F.getD d []).getD r 0 / 2 = (F.getD c []).getD p 0 / 2 := by
  intro F c p q naeL bad minl hn hm hc hp hq hv
  by_contra no
  obtain ⟨A,hA⟩ := hm c hc
  let P := (F.getD c []).getD p 0
  let Q := (F.getD c []).getD q 0
  let b := A (Q/2) != (Q%2 == 1)
  let A' (k : ℕ) := if k=P/2 then (!b != (P%2 == 1)) else A k
  apply hn
  refine ⟨A',?_⟩
  intro d hd
  by_cases e : d=c
  · subst d
    refine ⟨p,hp,q,hq,?_⟩
    have hv' : Q/2≠P/2 := hv.symm
    change (A' (P/2) != (P%2 == 1))≠(A' (Q/2) != (Q%2 == 1))
    simp only [A',ite_eq_left rfl,ite_eq_right hv']
    change ((!b != (P%2 == 1)) != (P%2 == 1)) ≠ b
    cases b <;> cases (P%2 == 1) <;> decide
  · have keep (r : ℕ) (hr : r<(F.getD d []).length) :
        A' ((F.getD d []).getD r 0 / 2) = A ((F.getD d []).getD r 0 / 2) := by
      have hz : (F.getD d []).getD r 0 / 2 ≠ P/2 := fun h => no ⟨d,hd,e,r,hr,h⟩
      exact ite_eq_right hz
    obtain ⟨i,hi,j,hj,hij⟩ := hA d hd e
    refine ⟨i,hi,j,hj,?_⟩
    rw [keep i hi,keep j hj]
    exact hij
