import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24691 : (
  ∀ (n r m : ℕ) (A B : List PEqualNP.UniformTemplate.Rule) (rl : PEqualNP.UniformTemplate.Rule) (prv : List ℕ),
    PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ (rl :: B)) prv) (A.length + 1) =
      PEqualNP.UniformTemplate.evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) rl ∧
    (PEqualNP.UniformTemplate.round n r m (A ++ (rl :: B)) prv).take A.length = PEqualNP.UniformTemplate.round n r m A prv
  ) := by
  intro n r m A B rl prv
  have hlen : ∀ (L : List PEqualNP.UniformTemplate.Rule) (X : List ℕ),
      (L.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) X).length = X.length + L.length := by
    intro L
    induction L with
    | nil => intro X; simp
    | cons x L ih => intro X; simp only [List.foldl_cons, ih]; simp; omega
  have hpre : ∀ (L : List PEqualNP.UniformTemplate.Rule) (X : List ℕ), ∃ Y,
      L.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) X = X ++ Y := by
    intro L
    induction L with
    | nil => intro X; exact ⟨[], by simp⟩
    | cons x L ih =>
      intro X
      obtain ⟨Y, hY⟩ := ih (X ++ [PEqualNP.UniformTemplate.evalRule n r m prv X x])
      exact ⟨[PEqualNP.UniformTemplate.evalRule n r m prv X x] ++ Y, by simp [List.foldl_cons, hY]⟩
  have hc := hlen A []
  obtain ⟨Y, hY⟩ := hpre B (A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) [] ++ [PEqualNP.UniformTemplate.evalRule n r m prv (A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) []) rl])
  simp only [PEqualNP.UniformTemplate.round, List.foldl_append, List.foldl_cons]
  rw [hY]
  generalize A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) [] = cur at hc hY ⊢
  simp only [List.length_nil, zero_add] at hc
  refine ⟨?_, ?_⟩
  · simp [PEqualNP.UniformTemplate.getRel, List.getD_eq_getElem?_getD, List.getElem?_append_right, hc]
  · rw [List.append_assoc, ← hc]
    exact List.take_left
