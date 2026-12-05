
import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25307

  theorem pre (f : List Nat → PEqualNP.UniformTemplate.Rule → Nat) :
      ∀ (L : List PEqualNP.UniformTemplate.Rule) (init : List Nat),
        ∃ t : List Nat, L.foldl (fun cur rl => cur ++ [f cur rl]) init = init ++ t ∧
          t.length = L.length := by
    intro L
    induction L with
    | nil => intro init; exact ⟨[], by simp, by simp⟩
    | cons x xs ih =>
      intro init
      obtain ⟨t, h, hl⟩ := ih (init ++ [f init x])
      refine ⟨f init x :: t, ?_, ?_⟩
      · simp only [List.foldl_cons]; rw [h]; simp
      · simp [hl]

  theorem key (n r m : ℕ) (A B : List PEqualNP.UniformTemplate.Rule) (p : List ℕ) (a b : ℕ) :
      PEqualNP.UniformTemplate.getRel
        (PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.E a b :: B)) p)
        (A.length + 1)
        = PEqualNP.UniformTemplate.maskOf (n ^ r)
            (fun t => PEqualNP.UniformTemplate.adj m
              (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b)) := by
    unfold PEqualNP.UniformTemplate.round PEqualNP.UniformTemplate.getRel
    rw [List.foldl_append, List.foldl_cons]
    obtain ⟨t1, h1, l1⟩ := pre (PEqualNP.UniformTemplate.evalRule n r m p) A []
    rw [h1]
    obtain ⟨t2, h2, _⟩ := pre (PEqualNP.UniformTemplate.evalRule n r m p) B
      ([] ++ t1 ++ [PEqualNP.UniformTemplate.evalRule n r m p ([] ++ t1)
        (PEqualNP.UniformTemplate.Rule.E a b)])
    rw [h2]
    simp [PEqualNP.UniformTemplate.evalRule, List.getD_eq_getElem?_getD,
      List.getElem?_append, l1]

end PEqualNP.Outside.L_lib_25307

theorem PEqualNP.Outside.L_lib_25307 : (
  ∀ (n r m : ℕ) (A B C D : List PEqualNP.UniformTemplate.Rule) (p q : List ℕ) (a b : ℕ),
    let sT : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.E a b :: B)) p
    let sC : List ℕ := PEqualNP.UniformTemplate.round n r m (C ++ (PEqualNP.UniformTemplate.Rule.E a b :: D)) q
    PEqualNP.UniformTemplate.getRel sC (C.length + 1) = PEqualNP.UniformTemplate.getRel sT (A.length + 1)
  ) := by
  intro n r m A B C D p q a b sT sC
  show PEqualNP.UniformTemplate.getRel
      (PEqualNP.UniformTemplate.round n r m (C ++ (PEqualNP.UniformTemplate.Rule.E a b :: D)) q)
      (C.length + 1) =
    PEqualNP.UniformTemplate.getRel
      (PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.E a b :: B)) p)
      (A.length + 1)
  rw [PEqualNP.Outside.L_lib_25307.key, PEqualNP.Outside.L_lib_25307.key]
