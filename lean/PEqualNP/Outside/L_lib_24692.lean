import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24692

abbrev stepF (n r m : ℕ) (prv : List ℕ) := fun (cur : List ℕ) (rl : PEqualNP.UniformTemplate.Rule) =>
  cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]

lemma foldl_length (n r m : ℕ) (prv : List ℕ) (X : List PEqualNP.UniformTemplate.Rule) :
    ∀ Y : List ℕ, (X.foldl (stepF n r m prv) Y).length = Y.length + X.length := by
  induction X with
  | nil => intro Y; simp
  | cons a X ih => intro Y; simp [ih]; omega

lemma foldl_prefix (n r m : ℕ) (prv : List ℕ) (X : List PEqualNP.UniformTemplate.Rule) :
    ∀ Y : List ℕ, ∃ Z, X.foldl (stepF n r m prv) Y = Y ++ Z := by
  induction X with
  | nil => intro Y; exact ⟨[], by simp⟩
  | cons a X ih =>
    intro Y
    obtain ⟨Z, hZ⟩ := ih (Y ++ [PEqualNP.UniformTemplate.evalRule n r m prv Y a])
    exact ⟨PEqualNP.UniformTemplate.evalRule n r m prv Y a :: Z, by rw [List.foldl_cons, hZ]; simp⟩

lemma testBit_foldl (p : ℕ → Bool) (l : List ℕ) (t : ℕ) : ∀ acc : ℕ,
    Nat.testBit (l.foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) acc) t
      = (Nat.testBit acc t || (decide (t ∈ l) && p t)) := by
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    by_cases hp : p a
    · simp only [hp, ite_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases ht : t = a
      · subst ht; simp [hp]
      · simp [ht, Ne.symm ht]
    · simp only [hp]
      by_cases ht : t = a
      · subst ht; simp [hp]
      · simp [ht]

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (PEqualNP.UniformTemplate.maskOf N p) t = (decide (t < N) && p t) := by
  unfold PEqualNP.UniformTemplate.maskOf; rw [testBit_foldl]; simp

end PEqualNP.Outside.L_lib_24692

theorem PEqualNP.Outside.L_lib_24692 : (
  ∀ (n r m : ℕ) (A B : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ) (a b : ℕ),
    let s : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.E a b :: B)) prv;
    ∀ t : ℕ, Nat.testBit (PEqualNP.UniformTemplate.getRel s (A.length + 1)) t =
      (decide (t < n ^ r) && PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b))
  ) := by
  intro n r m A B prv a b s t
  have hs : s = (A ++ (PEqualNP.UniformTemplate.Rule.E a b :: B)).foldl
      (PEqualNP.Outside.L_lib_24692.stepF n r m prv) [] := rfl
  rw [List.foldl_append, List.foldl_cons] at hs
  obtain ⟨Z, hZ⟩ := PEqualNP.Outside.L_lib_24692.foldl_prefix n r m prv B
    (PEqualNP.Outside.L_lib_24692.stepF n r m prv
      (A.foldl (PEqualNP.Outside.L_lib_24692.stepF n r m prv) []) (PEqualNP.UniformTemplate.Rule.E a b))
  rw [hZ] at hs
  have hlen := PEqualNP.Outside.L_lib_24692.foldl_length n r m prv A []
  simp only [List.length_nil, zero_add] at hlen
  generalize A.foldl (PEqualNP.Outside.L_lib_24692.stepF n r m prv) [] = C at hs hlen
  have hg : PEqualNP.UniformTemplate.getRel s (A.length + 1) =
      PEqualNP.UniformTemplate.maskOf (n ^ r) (fun t => PEqualNP.UniformTemplate.adj m
        (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b)) := by
    rw [hs]
    unfold PEqualNP.UniformTemplate.getRel
    simp only [Nat.add_sub_cancel, List.append_assoc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  rw [hg, PEqualNP.Outside.L_lib_24692.testBit_maskOf]
