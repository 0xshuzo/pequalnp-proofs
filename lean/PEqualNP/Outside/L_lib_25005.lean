import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25005_aux
open PEqualNP.UniformTemplate

private lemma foldl_round_len (n r m : ℕ) (prv : List ℕ) (rs : List Rule) :
    ∀ acc : List ℕ, (rs.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc).length = acc.length + rs.length := by
  induction rs with
  | nil => intro acc; simp
  | cons rl rest ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp; omega

private lemma getRel_append_left (l1 l2 : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ l1.length) :
    getRel (l1 ++ l2) i = getRel l1 i := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

private lemma getRel_append_singleton (l : List ℕ) (x : ℕ) :
    getRel (l ++ [x]) (l.length + 1) = x := by
  unfold getRel
  simp [List.getD_eq_getElem?_getD]

end PEqualNP.Outside.L_lib_25005_aux

theorem PEqualNP.Outside.L_lib_25005 : ∀ (n r m i : ℕ) (A : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ), 1 ≤ i → i ≤ A.length →
  let s : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ [PEqualNP.UniformTemplate.Rule.not i, PEqualNP.UniformTemplate.Rule.not (A.length + 1)]) prv;
  PEqualNP.UniformTemplate.getRel s (A.length + 2) = PEqualNP.UniformTemplate.getRel s i := by
  intro n r m i A prv hi1 hi2
  dsimp only
  unfold PEqualNP.UniformTemplate.round
  rw [List.foldl_append]
  set base := A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) []
  have hlen : base.length = A.length := by
    simpa using PEqualNP.Outside.L_lib_25005_aux.foldl_round_len n r m prv A []
  simp only [List.foldl_cons, List.foldl_nil, PEqualNP.UniformTemplate.evalRule]
  set x1 := (2 ^ (n ^ r) - 1) ^^^ PEqualNP.UniformTemplate.getRel base i
  have h1 : PEqualNP.UniformTemplate.getRel (base ++ [x1]) (A.length + 1) = x1 := by
    rw [← hlen]
    exact PEqualNP.Outside.L_lib_25005_aux.getRel_append_singleton base x1
  rw [h1]
  set x2 := (2 ^ (n ^ r) - 1) ^^^ x1
  have h2 : PEqualNP.UniformTemplate.getRel ((base ++ [x1]) ++ [x2]) (A.length + 2) = x2 := by
    have hl : (base ++ [x1]).length = A.length + 1 := by simp [hlen]
    rw [show A.length + 2 = (base ++ [x1]).length + 1 by omega]
    exact PEqualNP.Outside.L_lib_25005_aux.getRel_append_singleton (base ++ [x1]) x2
  have h3 : PEqualNP.UniformTemplate.getRel ((base ++ [x1]) ++ [x2]) i = PEqualNP.UniformTemplate.getRel base i := by
    rw [List.append_assoc]
    exact PEqualNP.Outside.L_lib_25005_aux.getRel_append_left base [x1, x2] i hi1 (by omega)
  rw [h2, h3]
  simp only [x2, x1]
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
