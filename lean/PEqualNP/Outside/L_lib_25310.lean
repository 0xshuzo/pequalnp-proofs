import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25310_aux

open PEqualNP.UniformTemplate

theorem foldl_pre (n r m : ℕ) (p : List ℕ) (l : List Rule) (init : List ℕ) :
    ∃ Z, l.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) init = init ++ Z := by
  induction l generalizing init with
  | nil => exact ⟨[], by simp⟩
  | cons a t ih =>
    obtain ⟨Z, hZ⟩ := ih (init ++ [evalRule n r m p init a])
    exact ⟨[evalRule n r m p init a] ++ Z, by simp [List.foldl_cons, hZ]⟩

theorem foldl_len (n r m : ℕ) (p : List ℕ) (l : List Rule) (init : List ℕ) :
    (l.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) init).length
      = init.length + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl_cons, ih]; omega

theorem key (n r m : ℕ) (A B : List Rule) (p : List ℕ) (i k : ℕ)
    (hi1 : 1 ≤ i) (hi : i ≤ A.length) (hk1 : 1 ≤ k) (hk : k ≤ A.length) :
    getRel (UniformTemplate.round n r m (A ++ (Rule.and i k :: B)) p) (A.length + 1)
      = getRel (UniformTemplate.round n r m (A ++ (Rule.and i k :: B)) p) i
        &&& getRel (UniformTemplate.round n r m (A ++ (Rule.and i k :: B)) p) k := by
  unfold UniformTemplate.round
  rw [List.foldl_append, List.foldl_cons]
  set cur := A.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) [] with hcur
  have hlen : cur.length = A.length := by
    rw [hcur, foldl_len]; simp
  obtain ⟨Z, hZ⟩ := foldl_pre n r m p B (cur ++ [evalRule n r m p cur (Rule.and i k)])
  rw [hZ]
  have hread : ∀ t, 1 ≤ t → t ≤ A.length →
      getRel (cur ++ [evalRule n r m p cur (Rule.and i k)] ++ Z) t = getRel cur t := by
    intro t h1 h2
    unfold getRel
    rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  rw [hread i hi1 hi, hread k hk1 hk]
  unfold getRel
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [hlen, evalRule, getRel]

end PEqualNP.Outside.L_lib_25310_aux

theorem PEqualNP.Outside.L_lib_25310 : (
  ∀ (n r m : ℕ) (A B C D : List PEqualNP.UniformTemplate.Rule) (p q : List ℕ) (i k j l : ℕ),
    1 ≤ i → i ≤ A.length → 1 ≤ k → k ≤ A.length → 1 ≤ j → j ≤ C.length → 1 ≤ l → l ≤ C.length →
    let sT : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.and i k :: B)) p
    let sC : List ℕ := PEqualNP.UniformTemplate.round n r m (C ++ (PEqualNP.UniformTemplate.Rule.and j l :: D)) q
    PEqualNP.UniformTemplate.getRel sC j = PEqualNP.UniformTemplate.getRel sT i → PEqualNP.UniformTemplate.getRel sC l = PEqualNP.UniformTemplate.getRel sT k →
    PEqualNP.UniformTemplate.getRel sC (C.length + 1) = PEqualNP.UniformTemplate.getRel sT (A.length + 1)
  ) := by
  intro n r m A B C D p q i k j l hi1 hi hk1 hk hj1 hj hl1 hl sT sC h1 h2
  show PEqualNP.UniformTemplate.getRel sC (C.length + 1) = PEqualNP.UniformTemplate.getRel sT (A.length + 1)
  rw [PEqualNP.Outside.L_lib_25310_aux.key n r m A B p i k hi1 hi hk1 hk,
    PEqualNP.Outside.L_lib_25310_aux.key n r m C D q j l hj1 hj hl1 hl]
  exact congrArg₂ _ h1 h2
