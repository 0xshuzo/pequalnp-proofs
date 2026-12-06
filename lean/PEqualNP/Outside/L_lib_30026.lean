import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30026

def Nl : List (List ℕ) := [[7, 8], [2, 3], [10, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def Hyp (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 16 → (∀ w ∈ Nl.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

def AK (M : List (List ℕ)) (K : List (ℕ × List ℕ)) : Prop := ∀ x ∈ K, ∃ w ∈ x.2, w ∈ M.getD x.1 []

theorem extra (M : List (List ℕ)) (h : Hyp M) (v : ℕ) (hv : v < 16) (hN : (Nl.getD v []).length ≤ 2) :
    ∃ w, w < 16 ∧ w ≠ v ∧ w ∉ Nl.getD v [] ∧ w ∈ M.getD v [] := by
  obtain ⟨_, h2, h3⟩ := h v hv
  by_contra hne
  push_neg at hne
  have hsub : (M.getD v []).toFinset ⊆ (Nl.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    obtain ⟨hw1, hw2⟩ := h2 w hw
    by_contra hc
    exact hne w hw1 hw2 hc hw
  have hc := Finset.card_le_card hsub
  have hl : (Nl.getD v []).toFinset.card ≤ 2 := by
    exact (List.toFinset_card_le _).trans hN
  omega

def Y0 (v : ℕ) : List ℕ := (List.range 16).filter (fun w => w != v && !(Nl.getD v []).contains w)

def K0 : List (ℕ × List ℕ) := ((List.range 16).filter (fun v => decide ((Nl.getD v []).length ≤ 2))).map (fun v => (v, Y0 v))

theorem init (M : List (List ℕ)) (h : Hyp M) : AK M K0 := by
  intro x hx
  simp only [K0, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
  obtain ⟨v, ⟨hv, hN⟩, rfl⟩ := hx
  obtain ⟨w, hw, hwv, hwN, hwM⟩ := extra M h v hv hN
  refine ⟨w, ?_, hwM⟩
  simp only [Y0, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', List.contains_iff_mem]
  refine ⟨hw, hwv, ?_⟩
  simpa using hwN

theorem split {M : List (List ℕ)} {K : List (ℕ × List ℕ)} {G : Prop} (hK : AK M K) (v : ℕ)
    (Y Y1 Y2 : List ℕ) (hm : K.contains (v, Y) = true)
    (hs : Y.all (fun w => Y1.contains w || Y2.contains w) = true)
    (H1 : AK M ((v, Y1) :: K) → G) (H2 : AK M ((v, Y2) :: K) → G) : G := by
  have hm' : (v, Y) ∈ K := by simpa using hm
  obtain ⟨w, hwY, hwM⟩ := hK _ hm'
  have := List.all_eq_true.1 hs w hwY
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with h1 | h2
  · refine H1 ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w, h1, hwM⟩
    · exact hK x hx
  · refine H2 ?_
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w, h2, hwM⟩
    · exact hK x hx

def cl (K : List (ℕ × List ℕ)) (X : List ℕ) : Bool :=
  X.all (fun v => (decide (v < 16) && (Nl.getD v []).any (fun w => X.contains w)) ||
    K.any (fun f => f.1 == v && f.2.all (fun w => X.contains w)))

theorem cl_ok (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (X : List ℕ)
    (hc : cl K X = true) : ∀ v ∈ X, ∃ w ∈ X, w ∈ M.getD v [] := by
  intro v hv
  have := List.all_eq_true.1 hc v hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.contains_iff_mem, List.all_eq_true, beq_iff_eq] at this
  rcases this with ⟨hv11, w, hwN, hwX⟩ | ⟨f, hf, rfl, hsub⟩
  · exact ⟨w, hwX, (h v hv11).1 w hwN⟩
  · obtain ⟨w, hwY, hwM⟩ := hK f hf
    exact ⟨w, hsub w hwY, hwM⟩

def chk (K : List (ℕ × List ℕ)) (A B : List ℕ) : Bool :=
  A.contains 4 && B.contains 14 && A.all (fun v => !B.contains v) && cl K A && cl K B

theorem leaf (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (A B : List ℕ)
    (hc : chk K A B = true) :
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  simp only [chk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨h4, h7⟩, hd⟩, hA'⟩, hB'⟩ := hc
  have hA := cl_ok M h hK A hA'
  have hB := cl_ok M h hK B hB'
  let f : ℕ → ℕ := fun v => if hv : v ∈ A then Classical.choose (hA v hv) else v
  let g : ℕ → ℕ := fun v => if hv : v ∈ B then Classical.choose (hB v hv) else v
  have hf : ∀ v ∈ A, f v ∈ A ∧ f v ∈ M.getD v [] := fun v hv => by
    simp only [f, dif_pos hv]; exact Classical.choose_spec (hA v hv)
  have hg : ∀ v ∈ B, g v ∈ B ∧ g v ∈ M.getD v [] := fun v hv => by
    simp only [g, dif_pos hv]; exact Classical.choose_spec (hB v hv)
  have hp : ∀ i, f^[i] 4 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h4
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  have hq : ∀ i, g^[i] 14 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h7
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun i => f^[i] 4, fun i => g^[i] 14, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j he => ?_⟩
  · simp only [Function.iterate_succ_apply']; exact (hf _ (hp i)).2
  · simp only [Function.iterate_succ_apply']; exact (hg _ (hq i)).2
  · have h1 := hd _ (hp i)
    simp only at he
    rw [he] at h1
    have h2 := hq j
    simp [h2] at h1

end PEqualNP.Outside.L_lib_30026

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_30026 : (
let N : List (List ℕ) := [[7, 8], [2, 3], [10, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen h
  have hK := L_lib_30026.init M h
  refine L_lib_30026.split hK 14 [1,2,3,4,5,7,8,9,10,11,12,13,15] [1,3,5,8,9,11,12,15] [2,4,7,10,13] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [0,2,4,6,7,10,13] [1,3,5,8,9,11,12,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 14 [2,4,7,10,13] [7] [2,4,10,13] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [0,2,4,6,8,10,13] [1,3,5,7,9,11,12,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 14 [2,4,10,13] [10] [2,4,13] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [0,1,2,4,6,7,11,13] [3,5,10,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 1 [0,4,5,6,7,8,9,10,11,12,13,14,15] [4,6,13,15] [0,5,7,8,9,10,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,4,6,13,15] [0,2,3,5,7,8,9,10,11,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 1 [0,5,7,8,9,10,11,12,14] [7] [0,5,8,9,10,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,4,6,7,13,15] [0,2,3,5,8,9,10,11,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 1 [0,5,8,9,10,11,12,14] [8] [0,5,9,10,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,4,6,8,13,15] [0,2,3,5,7,9,10,11,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 1 [0,5,9,10,11,12,14] [9] [0,5,10,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,4,6,9,13,15] [0,2,3,5,7,8,10,11,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 1 [0,5,10,11,12,14] [10] [0,5,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,4,6,10,13,15] [0,2,3,5,7,8,9,11,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 1 [0,5,11,12,14] [11] [0,5,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,4,6,11,13,15] [0,2,3,5,7,8,9,10,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 15 [2,3,4,5,6,7,8,9,10,11,12,13,14] [2,3,4,6,10,13] [5,7,8,9,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [2,3,4,6,10,13,15] [0,1,5,7,8,9,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 15 [5,7,8,9,11,12,14] [7] [5,8,9,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [2,3,4,6,7,10,13,15] [0,1,5,8,9,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 15 [5,8,9,11,12,14] [8] [5,9,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [2,3,4,6,8,10,13,15] [0,1,5,7,9,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 15 [5,9,11,12,14] [9] [5,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [2,3,4,6,9,10,13,15] [0,1,5,7,8,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 15 [5,11,12,14] [11] [5,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [3,4,6,11,13,15] [0,1,5,7,8,9,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 4 [0,1,2,3,6,7,8,9,10,11,12,14,15] [0,1,2,3,7,10] [6,8,9,11,12,14,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [0,1,2,3,4,7,10] [5,6,12,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 4 [6,8,9,11,12,14,15] [8] [6,9,11,12,14,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,8,10] [5,6,12,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 4 [6,9,11,12,14,15] [9] [6,11,12,14,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,9,10] [5,6,12,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 4 [6,11,12,14,15] [11] [6,12,14,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [3,4,11] [0,1,5,6,7,8,9,12,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 4 [6,12,14,15] [12] [6,14,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [4,12] [0,1,2,3,5,6,7,8,9,10,11,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 13 [0,1,2,3,4,7,8,9,10,11,12,14,15] [0,1,2,3,4,7,10] [8,9,11,12,14,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [0,1,2,3,4,7,10,13] [5,6,12,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 13 [8,9,11,12,14,15] [8] [9,11,12,14,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,8,10,13] [5,6,12,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 13 [9,11,12,14,15] [9] [11,12,14,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,9,10,13] [5,6,12,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 13 [11,12,14,15] [11] [12,14,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [3,4,11,13] [0,1,5,6,7,8,9,12,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 6 [1,2,3,4,5,7,8,9,10,11,12,13,14] [2,3,4,10,13] [1,5,7,8,9,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [2,3,4,6,10,13] [0,1,5,7,8,9,12,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 6 [1,5,7,8,9,11,12,14] [7] [1,5,8,9,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [2,3,4,6,7,10,13] [0,1,5,8,9,12,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 6 [1,5,8,9,11,12,14] [8] [1,5,9,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [2,3,4,6,8,10,13] [0,1,5,7,9,12,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 6 [1,5,9,11,12,14] [9] [1,5,11,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [2,3,4,6,9,10,13] [0,1,5,7,8,12,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 6 [1,5,11,12,14] [11] [1,5,12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [3,4,6,11,13] [0,1,5,7,8,9,12,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 4 [6,14,15] [15] [6,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [0,2,4,7,10,15] [1,3,5,6,8,9,11,12,13,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 13 [12,14,15] [15] [12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [0,2,4,7,10,13,15] [1,3,5,6,8,9,11,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 9 [0,3,4,5,6,7,8,10,11,12,13,14,15] [0,7,8,14] [3,4,5,6,10,11,12,13,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,5,6,10,15] [0,7,8,9,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 9 [3,4,5,6,10,11,12,13,15] [3,5,11,12] [4,6,10,13,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,4,6,10,13,15] [0,3,5,7,8,9,11,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 9 [4,6,10,13,15] [10] [4,6,13,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,4,6,11,13,15] [0,3,5,7,8,9,10,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 11 [0,1,2,5,6,7,8,9,10,12,13,14,15] [0,2,7,8,9,10,14] [1,5,6,12,13,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,3,4,5,6,15] [0,2,7,8,9,10,11,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 11 [1,5,6,12,13,15] [5,12] [1,6,13,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,3,4,6,13,15] [0,2,5,7,8,9,10,11,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 2 [0,1,3,4,5,6,7,8,9,12,13,14,15] [0,7,8,9,14] [1,3,4,5,6,12,13,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,3,4,5,6,15] [0,2,7,8,9,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 2 [1,3,4,5,6,12,13,15] [5,12] [1,3,4,6,13,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,3,4,6,13,15] [0,2,5,7,8,9,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 0 [1,2,3,4,5,6,9,10,11,12,13,14,15] [3,5,11,12,14] [1,2,4,6,9,10,13,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,4,6,10,13,15] [0,3,5,11,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 0 [1,2,4,6,9,10,13,15] [10] [1,2,4,6,9,13,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,4,6,11,13,15] [0,3,5,10,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 5 [0,1,2,3,4,7,8,9,10,11,12,13,15] [3,4] [0,1,2,7,8,9,10,11,12,13,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [3,4,5] [0,1,2,6,7,8,9,10,11,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 5 [0,1,2,7,8,9,10,11,12,13,15] [10] [0,1,2,7,8,9,11,12,13,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [3,4,5,10] [0,1,2,6,7,8,9,11,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 5 [0,1,2,7,8,9,11,12,13,15] [12] [0,1,2,7,8,9,11,13,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [4,5,12] [0,1,2,6,7,8,9,10,11,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 4 [6,14] [6] [14] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30026.split hK 14 [2,4,13] [13] [2,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [0,1,2,3,4,6,7,10] [5,12,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 9 [4,6,13,15] [13] [4,6,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,2,3,4,6,10,15] [0,5,7,8,9,12,13,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 11 [1,6,13,15] [13] [1,6,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,3,4,6,15] [0,2,5,7,8,9,10,11,12,13,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 13 [12,14] [12] [14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [4,12,13] [0,1,2,5,6,7,8,9,10,11,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 2 [1,3,4,6,13,15] [13] [1,3,4,6,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,3,4,5,6,15] [0,2,7,8,9,13,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 0 [1,2,4,6,9,13,15] [13] [1,2,4,6,9,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,2,3,4,5,6,10,15] [0,13,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [0,1,2,7,8,9,11,13,15] [13] [0,1,2,7,8,9,11,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [4,5,13] [0,1,2,6,7,8,9,10,11,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 14 [2,4] [2] [4] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30026.split hK 9 [4,6,15] [4,6] [15] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [0,4,6,7,8,9] [1,2,3,5,10,11,12,13,14,15] (by decide)
    intro hK
    exact L_lib_30026.leaf M h hK [0,4,6,7,8,9,15] [1,2,3,5,10,11,12,13,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 9 [4,6,15] [4] [6,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30026.split hK 5 [0,1,2,7,8,9,11,15] [0,7,8,9] [1,2,11,15] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [0,4,5,7,8,9] [1,2,6,10,11,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 11 [1,6,15] [1] [6,15] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30026.split hK 15 [5,12,14] [5] [12,14] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [4,5,6,15] [0,1,2,7,8,9,10,11,13,14] (by decide)
     intro hK
     refine L_lib_30026.split hK 15 [12,14] [12] [14] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [4,5,6,12,15] [0,1,2,7,8,9,10,11,13,14] (by decide)
     intro hK
     refine L_lib_30026.split hK 5 [1,2,11,15] [1,2] [11,15] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [1,2,3,4,5,10] [6,13,14,15] (by decide)
     intro hK
     refine L_lib_30026.split hK 5 [11,15] [11] [15] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [1,2,3,4,5,10,11] [6,13,14,15] (by decide)
     intro hK
     refine L_lib_30026.split hK 6 [1,5,12,14] [1,14] [5,12] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [0,4,5,7,8,9,15] [1,2,6,10,11,13,14] (by decide)
     intro hK
     refine L_lib_30026.split hK 6 [5,12] [5] [12] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [4,5,6] [0,1,2,7,8,9,10,11,13,14,15] (by decide)
     intro hK
     exact L_lib_30026.leaf M h hK [4,5,6,12] [0,1,2,7,8,9,10,11,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 5 [1,2,11,15] [1] [2,11,15] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [1,3,4,5] [0,2,6,7,8,9,10,11,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 11 [6,15] [6] [15] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30026.split hK 5 [2,11,15] [15] [2,11] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [1,3,4,5,15] [0,2,6,7,8,9,10,11,13,14] (by decide)
     intro hK
     refine L_lib_30026.split hK 5 [2,11] [2] [11] (by decide) (by decide) ?_ ?_
     ·intro hK
      refine L_lib_30026.split hK 12 [0,1,2,3,6,7,8,9,10,11,13,14,15] [0,1,3,6,7,8,9,11,13,14,15] [2,10] (by decide) (by decide) ?_ ?_
      ·intro hK
       exact L_lib_30026.leaf M h hK [2,4,5,10] [0,1,3,6,7,8,9,11,12,13,14,15] (by decide)
      intro hK
      refine L_lib_30026.split hK 12 [2,10] [10] [2] (by decide) (by decide) ?_ ?_
      ·intro hK
       exact L_lib_30026.leaf M h hK [2,4,5,11] [0,1,3,6,7,8,9,10,12,13,14,15] (by decide)
      intro hK
      refine L_lib_30026.split hK 1 [0,5,12,14] [0,14] [5,12] (by decide) (by decide) ?_ ?_
      ·intro hK
       exact L_lib_30026.leaf M h hK [2,3,4,5,10] [0,1,6,7,8,9,11,13,14,15] (by decide)
      intro hK
      refine L_lib_30026.split hK 1 [5,12] [5] [12] (by decide) (by decide) ?_ ?_
      ·intro hK
       exact L_lib_30026.leaf M h hK [1,4,5,6,15] [0,2,3,7,8,9,10,11,12,13,14] (by decide)
      intro hK
      refine L_lib_30026.split hK 3 [0,1,2,5,6,7,8,9,10,11,13,14,15] [0,1,6,7,8,9,11,13,14,15] [2,5,10] (by decide) (by decide) ?_ ?_
      ·intro hK
       exact L_lib_30026.leaf M h hK [2,4,5,10] [0,1,3,6,7,8,9,11,13,14,15] (by decide)
      intro hK
      refine L_lib_30026.split hK 3 [2,5,10] [2,10] [5] (by decide) (by decide) ?_ ?_
      ·intro hK
       exact L_lib_30026.leaf M h hK [1,4,5,6,12,15] [0,2,3,7,8,9,10,11,13,14] (by decide)
      intro hK
      exact L_lib_30026.leaf M h hK [1,4,6,12,15] [0,2,3,5,7,8,9,10,11,13,14] (by decide)
     intro hK
     refine L_lib_30026.split hK 12 [0,1,2,3,6,7,8,9,10,11,13,14,15] [0,1,2,3,6,7,8,9,10,13,14,15] [11] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [4,5,11] [0,1,2,3,6,7,8,9,10,12,13,14,15] (by decide)
     intro hK
     refine L_lib_30026.split hK 1 [0,5,12,14] [0,14] [5,12] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [3,4,5,11] [0,1,6,7,8,9,13,14,15] (by decide)
     intro hK
     refine L_lib_30026.split hK 1 [5,12] [5] [12] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [1,4,5,6,15] [0,2,3,7,8,9,10,11,12,13,14] (by decide)
     intro hK
     refine L_lib_30026.split hK 3 [0,1,2,5,6,7,8,9,10,11,13,14,15] [0,2,7,8,9,10,11,13,14] [1,5,6,15] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [1,4,5,6,12,15] [0,2,3,7,8,9,10,11,13,14] (by decide)
     intro hK
     refine L_lib_30026.split hK 3 [1,5,6,15] [1,6,15] [5] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [4,5,11] [0,1,2,3,6,7,8,9,10,13,14,15] (by decide)
     intro hK
     exact L_lib_30026.leaf M h hK [1,4,6,12,15] [0,2,3,5,7,8,9,10,11,13,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 6 [1,5,12,14] [1,5] [12,14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [1,3,4,5,6] [0,2,7,8,9,10,11,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 6 [12,14] [12] [14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [4,5,6,12] [0,1,2,7,8,9,10,11,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 5 [2,11,15] [2] [11,15] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [2,3,4,5,10] [6,13,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 5 [11,15] [11] [15] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [3,4,5,11] [6,13,14] (by decide)
    intro hK
    exact L_lib_30026.leaf M h hK [0,1,2,3,4,5,7,10,15] [6,13,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [0,1,2,7,8,9,11,15] [1,2] [0,7,8,9,11,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,2,3,4,5,10] [0,6,7,8,9,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [0,7,8,9,11,15] [7] [0,8,9,11,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,2,3,4,5,7,10] [0,6,8,9,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [0,8,9,11,15] [8] [0,9,11,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,2,3,4,5,8,10] [0,6,7,9,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [0,9,11,15] [11] [0,9,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [3,4,5,11] [0,6,7,8,9,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 9 [6,15] [6] [15] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30026.split hK 5 [0,9,15] [15] [0,9] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [1,2,3,4,5,10,15] [0,6,7,8,9,13,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 5 [0,9] [0] [9] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30026.split hK 12 [0,1,2,3,6,7,8,9,10,11,13,14,15] [1,3,6,8,9,11,13,14,15] [0,2,7,10] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [0,2,4,5,7,10] [1,3,6,8,9,11,12,13,14,15] (by decide)
     intro hK
     refine L_lib_30026.split hK 12 [0,2,7,10] [7] [0,2,10] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [0,2,4,5,8,10] [1,3,6,7,9,11,12,13,14,15] (by decide)
     intro hK
     refine L_lib_30026.split hK 12 [0,2,10] [10] [0,2] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [0,2,4,5,7,11] [1,3,6,8,9,10,12,13,14,15] (by decide)
     intro hK
     refine L_lib_30026.split hK 15 [5,12,14] [5] [12,14] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [4,5,6,15] [0,1,2,3,7,8,9,10,11,12,13,14] (by decide)
     intro hK
     refine L_lib_30026.split hK 15 [12,14] [14] [12] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [0,1,2,3,4,5,7,10] [6,8,9,13,14,15] (by decide)
     intro hK
     refine L_lib_30026.split hK 3 [0,1,2,5,6,7,8,9,10,11,13,14,15] [0,1,2,7,8,9,10,11,13,14] [5,6,15] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [4,5,6,12,15] [0,1,2,3,7,8,9,10,11,13,14] (by decide)
     intro hK
     refine L_lib_30026.split hK 3 [5,6,15] [5] [6,15] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [4,6,12,15] [0,1,2,3,5,7,8,9,10,11,13,14] (by decide)
     intro hK
     exact L_lib_30026.leaf M h hK [0,2,4,5,7,10] [1,3,6,8,9,11,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 11 [1,6,15] [6,15] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [1,3,4,5,9] [0,2,6,7,8,10,11,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 15 [5,12,14] [5] [12,14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [4,5,6,15] [0,1,2,7,8,9,10,11,13,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 15 [12,14] [12] [14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [4,5,6,12,15] [0,1,2,7,8,9,10,11,13,14] (by decide)
    intro hK
    exact L_lib_30026.leaf M h hK [1,2,3,4,5,9,10] [6,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 6 [1,5,12,14] [1,5] [12,14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,2,3,4,5,6,10] [0,7,8,9,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 6 [12,14] [12] [14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [4,5,6,12] [0,7,8,9,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [0,9,15] [0] [9,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [0,1,2,3,4,5,7,10] [6,13,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [9,15] [9] [15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,2,3,4,5,9,10] [6,13,14] (by decide)
   intro hK
   exact L_lib_30026.leaf M h hK [0,1,2,3,4,5,7,10,15] [6,13,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 13 [12,14] [12] [14] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30026.split hK 1 [0,5,12,14] [0,5,14] [12] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [4,12,13] [0,1,5,6,7,8,9,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 3 [0,1,2,5,6,7,8,9,10,11,13,14,15] [0,2,7,8,9,10,11,14] [1,5,6,13,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,4,5,6,12,15] [0,2,3,7,8,9,10,11,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 3 [1,5,6,13,15] [1,5,6,15] [13] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [4,12,13] [0,1,2,3,5,6,7,8,9,10,11,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [0,1,2,7,8,9,11,13,15] [0,2,7] [1,8,9,11,13,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [0,2,4,5,7,10] [1,3,6,8,9,11,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [1,8,9,11,13,15] [1] [8,9,11,13,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,4,5,12] [0,2,3,6,7,8,9,10,11,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [8,9,11,13,15] [8] [9,11,13,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,4,5,8,12] [0,2,3,6,7,9,10,11,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [9,11,13,15] [9] [11,13,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,4,5,9,12] [0,2,3,6,7,8,10,11,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [11,13,15] [11] [13,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [4,5,11] [0,1,2,3,6,7,8,9,10,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [13,15] [15] [13] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,4,5,12,15] [0,2,3,6,7,8,9,10,11,13,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 11 [1,6,13,15] [1,6,15] [13] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [4,5,13] [0,1,2,6,7,8,9,10,11,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 12 [0,1,2,3,6,7,8,9,10,11,13,14,15] [0,2,7,8,9,10,11,13,14] [1,3,6,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,3,4,5,6,15] [0,2,7,8,9,10,11,12,13,14] (by decide)
   intro hK
   exact L_lib_30026.leaf M h hK [4,5,13] [0,1,2,3,6,7,8,9,10,11,12,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 14 [2,4,13] [13] [2,4] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [0,1,2,3,4,5,6,7,10] [13,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 9 [4,6,13,15] [13] [4,6,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,5,6,10,15] [0,7,8,9,13,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 11 [1,6,13,15] [13] [1,6,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,3,4,5,6,15] [0,2,7,8,9,10,11,13,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 2 [1,3,4,6,13,15] [13] [1,3,4,6,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,3,4,5,6,15] [0,2,7,8,9,13,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 0 [1,2,4,6,9,13,15] [13] [1,2,4,6,9,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,5,6,10,15] [0,13,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 5 [0,1,2,7,8,9,11,13,15] [13] [0,1,2,7,8,9,11,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [4,5,13] [0,1,2,6,7,8,9,10,11,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 14 [2,4] [2] [4] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30026.split hK 9 [4,6,15] [4,6] [15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [0,4,6,7,8,9,13] [1,2,3,5,10,11,12,14,15] (by decide)
   intro hK
   exact L_lib_30026.leaf M h hK [0,4,6,7,8,9,13,15] [1,2,3,5,10,11,12,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 9 [4,6,15] [4] [6,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30026.split hK 5 [0,1,2,7,8,9,11,15] [0,7,8,9] [1,2,11,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [0,4,5,7,8,9] [1,2,6,10,11,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 11 [1,6,15] [1] [6,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30026.split hK 15 [5,12,14] [5] [12,14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [4,5,6,15] [0,1,2,7,8,9,10,11,13,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 15 [12,14] [12] [14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [4,5,6,12,15] [0,1,2,7,8,9,10,11,13,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 5 [1,2,11,15] [1,2] [11,15] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [1,2,3,4,5,10] [6,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 5 [11,15] [11] [15] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [1,2,3,4,5,10,11] [6,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 6 [1,5,12,14] [1,14] [5,12] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [0,4,5,7,8,9,15] [1,2,6,10,11,13,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 6 [5,12] [5] [12] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [4,5,6] [0,1,2,7,8,9,10,11,13,14,15] (by decide)
    intro hK
    exact L_lib_30026.leaf M h hK [4,5,6,12] [0,1,2,7,8,9,10,11,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [1,2,11,15] [1] [2,11,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,3,4,5] [0,2,6,7,8,9,10,11,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 11 [6,15] [6] [15] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30026.split hK 5 [2,11,15] [15] [2,11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [1,3,4,5,15] [0,2,6,7,8,9,10,11,13,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 5 [2,11] [2] [11] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30026.split hK 12 [0,1,2,3,6,7,8,9,10,11,13,14,15] [0,1,3,6,7,8,9,11,13,14,15] [2,10] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [2,4,5,10] [0,1,3,6,7,8,9,11,12,13,14,15] (by decide)
     intro hK
     refine L_lib_30026.split hK 12 [2,10] [10] [2] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [2,4,5,11] [0,1,3,6,7,8,9,10,12,13,14,15] (by decide)
     intro hK
     refine L_lib_30026.split hK 1 [0,5,12,14] [0,14] [5,12] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [2,3,4,5,10] [0,1,6,7,8,9,11,13,14,15] (by decide)
     intro hK
     refine L_lib_30026.split hK 1 [5,12] [5] [12] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [1,4,5,6,15] [0,2,3,7,8,9,10,11,12,13,14] (by decide)
     intro hK
     refine L_lib_30026.split hK 3 [0,1,2,5,6,7,8,9,10,11,13,14,15] [0,1,6,7,8,9,11,13,14,15] [2,5,10] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [2,4,5,10] [0,1,3,6,7,8,9,11,13,14,15] (by decide)
     intro hK
     refine L_lib_30026.split hK 3 [2,5,10] [2,10] [5] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30026.leaf M h hK [1,4,5,6,12,15] [0,2,3,7,8,9,10,11,13,14] (by decide)
     intro hK
     exact L_lib_30026.leaf M h hK [1,4,6,12,13,15] [0,2,3,5,7,8,9,10,11,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 12 [0,1,2,3,6,7,8,9,10,11,13,14,15] [0,1,2,3,6,7,8,9,10,13,14,15] [11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [4,5,11] [0,1,2,3,6,7,8,9,10,12,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 1 [0,5,12,14] [0,14] [5,12] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [3,4,5,11] [0,1,6,7,8,9,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 1 [5,12] [5] [12] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [1,4,5,6,15] [0,2,3,7,8,9,10,11,12,13,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 3 [0,1,2,5,6,7,8,9,10,11,13,14,15] [0,2,7,8,9,10,11,13,14] [1,5,6,15] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [1,4,5,6,12,15] [0,2,3,7,8,9,10,11,13,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 3 [1,5,6,15] [1,6,15] [5] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [4,5,11] [0,1,2,3,6,7,8,9,10,13,14,15] (by decide)
    intro hK
    exact L_lib_30026.leaf M h hK [1,4,6,12,13,15] [0,2,3,5,7,8,9,10,11,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 6 [1,5,12,14] [1,5] [12,14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,3,4,5,6] [0,2,7,8,9,10,11,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 6 [12,14] [12] [14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [4,5,6,12] [0,1,2,7,8,9,10,11,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [2,11,15] [2] [11,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [2,3,4,5,10] [6,13,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [11,15] [11] [15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [3,4,5,11] [6,13,14] (by decide)
   intro hK
   exact L_lib_30026.leaf M h hK [0,1,2,3,4,5,7,10,15] [6,13,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 5 [0,1,2,7,8,9,11,15] [1,2] [0,7,8,9,11,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,5,10] [0,6,7,8,9,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 5 [0,7,8,9,11,15] [7] [0,8,9,11,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,5,7,10] [0,6,8,9,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 5 [0,8,9,11,15] [8] [0,9,11,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,5,8,10] [0,6,7,9,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 5 [0,9,11,15] [11] [0,9,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [3,4,5,11] [0,6,7,8,9,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 9 [6,15] [6] [15] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30026.split hK 5 [0,9,15] [15] [0,9] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,2,3,4,5,10,15] [0,6,7,8,9,13,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 5 [0,9] [0] [9] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30026.split hK 12 [0,1,2,3,6,7,8,9,10,11,13,14,15] [1,3,6,8,9,11,13,14,15] [0,2,7,10] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [0,2,4,5,7,10] [1,3,6,8,9,11,12,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 12 [0,2,7,10] [7] [0,2,10] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [0,2,4,5,8,10] [1,3,6,7,9,11,12,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 12 [0,2,10] [10] [0,2] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [0,2,4,5,7,11] [1,3,6,8,9,10,12,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 15 [5,12,14] [5] [12,14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [4,5,6,15] [0,1,2,3,7,8,9,10,11,12,13,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 15 [12,14] [14] [12] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [0,1,2,3,4,5,7,10] [6,8,9,13,14,15] (by decide)
    intro hK
    refine L_lib_30026.split hK 3 [0,1,2,5,6,7,8,9,10,11,13,14,15] [0,1,2,7,8,9,10,11,13,14] [5,6,15] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [4,5,6,12,15] [0,1,2,3,7,8,9,10,11,13,14] (by decide)
    intro hK
    refine L_lib_30026.split hK 3 [5,6,15] [5] [6,15] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30026.leaf M h hK [4,6,12,13,15] [0,1,2,3,5,7,8,9,10,11,14] (by decide)
    intro hK
    exact L_lib_30026.leaf M h hK [0,2,4,5,7,10] [1,3,6,8,9,11,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 11 [1,6,15] [6,15] [1] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [1,3,4,5,9] [0,2,6,7,8,10,11,13,14,15] (by decide)
   intro hK
   refine L_lib_30026.split hK 15 [5,12,14] [5] [12,14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [4,5,6,15] [0,1,2,7,8,9,10,11,13,14] (by decide)
   intro hK
   refine L_lib_30026.split hK 15 [12,14] [12] [14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30026.leaf M h hK [4,5,6,12,15] [0,1,2,7,8,9,10,11,13,14] (by decide)
   intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,5,9,10] [6,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 6 [1,5,12,14] [1,5] [12,14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,5,6,10] [0,7,8,9,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 6 [12,14] [12] [14] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [4,5,6,12] [0,7,8,9,13,14,15] (by decide)
  intro hK
  refine L_lib_30026.split hK 5 [0,9,15] [0] [9,15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [0,1,2,3,4,5,7,10] [6,13,14] (by decide)
  intro hK
  refine L_lib_30026.split hK 5 [9,15] [9] [15] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30026.leaf M h hK [1,2,3,4,5,9,10] [6,13,14] (by decide)
  intro hK
  exact L_lib_30026.leaf M h hK [0,1,2,3,4,5,7,10,15] [6,13,14] (by decide)
