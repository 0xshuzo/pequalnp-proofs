import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30969

def Nl : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [0, 21], [0, 1]]

def Hyp (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 22 → (∀ w ∈ Nl.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

def AK (M : List (List ℕ)) (K : List (ℕ × List ℕ)) : Prop := ∀ x ∈ K, ∃ w ∈ x.2, w ∈ M.getD x.1 []

theorem extra (M : List (List ℕ)) (h : Hyp M) (v : ℕ) (hv : v < 22) (hN : (Nl.getD v []).length ≤ 2) :
    ∃ w, w < 22 ∧ w ≠ v ∧ w ∉ Nl.getD v [] ∧ w ∈ M.getD v [] := by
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

def Y0 (v : ℕ) : List ℕ := (List.range 22).filter (fun w => w != v && !(Nl.getD v []).contains w)

def K0 : List (ℕ × List ℕ) := ((List.range 22).filter (fun v => decide ((Nl.getD v []).length ≤ 2))).map (fun v => (v, Y0 v))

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
  X.all (fun v => (decide (v < 22) && (Nl.getD v []).any (fun w => X.contains w)) ||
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
  A.contains 0 && B.contains 4 && A.all (fun v => !B.contains v) && cl K A && cl K B

theorem leaf (M : List (List ℕ)) (h : Hyp M) {K : List (ℕ × List ℕ)} (hK : AK M K) (A B : List ℕ)
    (hc : chk K A B = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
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
  have hp : ∀ i, f^[i] 0 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h4
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  have hq : ∀ i, g^[i] 4 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h7
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun i => f^[i] 0, fun i => g^[i] 4, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j he => ?_⟩
  · simp only [Function.iterate_succ_apply']; exact (hf _ (hp i)).2
  · simp only [Function.iterate_succ_apply']; exact (hg _ (hq i)).2
  · have h1 := hd _ (hp i)
    simp only at he
    rw [he] at h1
    have h2 := hq j
    simp [h2] at h1

end PEqualNP.Outside.L_lib_30969

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_30969 : (
(
  let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [0, 21], [0, 1]]
  ∀ M : List (List ℕ), M.length = 22 →
    (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  )
  ) := by
  intro N M hlen h
  have hK := L_lib_30969.init M h
  refine L_lib_30969.split hK 0 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [6,8,10,12,14,16,18,20] [3,4,5,7,9,11,13,15,17,19,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,6,8,10,12,14,16,18,20] [1,2,3,4,5,7,9,11,13,15,17,19,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13,15,17,19,21] [21] [3,4,5,7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,21] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 2 [0,1,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [0] [1,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 2 [1,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [6,8,10,12,14,16,18,20] [1,5,7,9,11,13,15,17,19,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,6,8,10,12,14,16,18,20] [1,3,4,5,7,9,11,13,15,17,19,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 20 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] [2,4,6,8,10,12,14,16,18] [1,3,5,7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15,17,19,21] [2,4,6,8,10,12,14,16,18,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 2 [1,5,7,9,11,13,15,17,19,21] [21] [1,5,7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,21] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 18 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,21] [2,4,6,8,10,12,14,16] [0,1,3,5,7,9,11,13,15,17,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15,17,19,20] [2,4,6,8,10,12,14,16,18] (by decide)
  intro hK
  refine L_lib_30969.split hK 16 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21] [2,4,6,8,10,12,14] [0,1,3,5,7,9,11,13,15,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15,17,18,19,20] [2,4,6,8,10,12,14,16] (by decide)
  intro hK
  refine L_lib_30969.split hK 14 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,17,18,19,20,21] [2,4,6,8,10,12] [0,1,3,5,7,9,11,13,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15,16,17,18,19,20] [2,4,6,8,10,12,14] (by decide)
  intro hK
  refine L_lib_30969.split hK 12 [0,1,2,3,4,5,6,7,8,9,10,11,15,16,17,18,19,20,21] [2,4,6,8,10] [0,1,3,5,7,9,11,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,14,15,16,17,18,19,20] [2,4,6,8,10,12] (by decide)
  intro hK
  refine L_lib_30969.split hK 10 [0,1,2,3,4,5,6,7,8,9,13,14,15,16,17,18,19,20,21] [2,4,6,8] [0,1,3,5,7,9,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,12,13,14,15,16,17,18,19,20] [2,4,6,8,10] (by decide)
  intro hK
  refine L_lib_30969.split hK 8 [0,1,2,3,4,5,6,7,11,12,13,14,15,16,17,18,19,20,21] [2,4,6] [0,1,3,5,7,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,8] (by decide)
  intro hK
  refine L_lib_30969.split hK 6 [0,1,2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20,21] [2,4] [0,1,3,5,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6] (by decide)
  intro hK
  refine L_lib_30969.split hK 1 [0,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [0] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 3 [0,1,2,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [0,2] [1,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,3] [1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 4 [0,1,2,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [2] [0,1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4] (by decide)
  intro hK
  refine L_lib_30969.split hK 2 [1,5,7,9,11,13,15,17,19] [1] [5,7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30969.split hK 20 [1,3,5,7,9,11,13,15,17,19] [3,5,7,9,11,13,15,17,19] [1] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2] [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13,15,17,19] [3,5,7,9,11,13,15,17,19] [4] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,3,5,7,9,11,13,15,17,19,21] [1,2,4,6,8,10,12,14,16,18,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2] [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [0,1,3,5,7,9,11,13,15,17] [2,4,6,8,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15,17,19] [2,4,6,8,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [2,4,6,8,10,12,14,16,18] [4,6,8,10,12,14,16,18] [2] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2] [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21] [0,1,3,5,7,9,11,13,15] [2,4,6,8,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15,17] [2,4,6,8,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [2,4,6,8,10,12,14,16,20,21] [4,6,8,10,12,14,16] [2,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2] [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [2,20,21] [20] [2,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15,17,20] [2,4,6,8,10,12,14,16,18,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [2,21] [21] [2] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15,17,21] [2,4,6,8,10,12,14,16,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,19,20,21] [0,1,3,5,7,9,11,13] [2,4,6,8,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15] [2,4,6,8,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [2,4,6,8,10,12,14,18,19,20,21] [4,6,8,10,12,14] [2,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2] [3,4,5,6,7,8,9,10,11,12,13,14,15] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [2,18,19,20,21] [18,19,20] [2,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15,18,19,20] [2,4,6,8,10,12,14,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [2,21] [21] [2] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15,21] [2,4,6,8,10,12,14,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,19,20,21] [0,1,3,5,7,9,11] [2,4,6,8,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13] [2,4,6,8,10,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [2,4,6,8,10,12,16,17,18,19,20,21] [4,6,8,10,12] [2,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2] [3,4,5,6,7,8,9,10,11,12,13] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [2,16,17,18,19,20,21] [16,17,18,19,20] [2,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,16,17,18,19,20] [2,4,6,8,10,12,14,15,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [2,21] [21] [2] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,21] [2,4,6,8,10,12,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [0,1,2,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,21] [0,1,3,5,7,9] [2,4,6,8,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11] [2,4,6,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [2,4,6,8,10,14,15,16,17,18,19,20,21] [4,6,8,10] [2,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2] [3,4,5,6,7,8,9,10,11] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [2,14,15,16,17,18,19,20,21] [14,15,16,17,18,19,20] [2,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,14,15,16,17,18,19,20] [2,4,6,8,10,12,13,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [2,21] [21] [2] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,21] [2,4,6,8,10,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [0,1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,19,20,21] [0,1,3,5,7] [2,4,6,8,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9] [2,4,6,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [2,4,6,8,12,13,14,15,16,17,18,19,20,21] [4,6,8] [2,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2] [3,4,5,6,7,8,9] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [2,12,13,14,15,16,17,18,19,20,21] [12,13,14,15,16,17,18,19,20] [2,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,12,13,14,15,16,17,18,19,20] [2,4,6,8,10,11,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [2,21] [21] [2] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,21] [2,4,6,8,10,11,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [0,1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,3,5] [2,4,6,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7] [2,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [2,4,6,10,11,12,13,14,15,16,17,18,19,20,21] [4,6] [2,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2] [3,4,5,6,7] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [2,10,11,12,13,14,15,16,17,18,19,20,21] [10,11,12,13,14,15,16,17,18,19,20] [2,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,8,9,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [2,21] [21] [2] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5,7,21] [2,4,6,8,9,10,11,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [1,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3] [2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [6,8,9,10,11,12,13,14,15,16,17,18,19,20] [7,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,6,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,5,7,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [7,21] [21] [7] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,21] [2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [0,1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,3] [2,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,5] [2,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [2,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [2,4,21] [8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,5,21] (by decide)
   intro hK
   exact L_lib_30969.leaf M h hK [0,1,3,5,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,7,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 2 [5,7,9,11,13,15,17,19] [5] [7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30969.split hK 4 [0,1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,21] [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [1,3,4,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [7,9,11,13,15,17,19] [0,8,10,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,6,8,10,12,14,16,18,20] [1,3,4,7,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,1,3,5,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,21] [0,5,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [1,3,4,6,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,5,9,10,11,12,13,14,15,16,17,18,19,20] [9,11,13,15,17,19] [0,5,10,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,8,10,12,14,16,18,20] [1,3,4,6,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,1,3,5,7,11,12,13,14,15,16,17,18,19,20,21] [1,3,21] [0,5,7,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,10,11,12,13,14,15,16,17,18,19,20] [1,3,4,6,8,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,5,7,11,12,13,14,15,16,17,18,19,20] [11,13,15,17,19] [0,5,7,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,10,12,14,16,18,20] [1,3,4,6,8,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,1,3,5,7,9,13,14,15,16,17,18,19,20,21] [1,3,21] [0,5,7,9,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,12,13,14,15,16,17,18,19,20] [1,3,4,6,8,10,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,5,7,9,13,14,15,16,17,18,19,20] [13,15,17,19] [0,5,7,9,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,12,14,16,18,20] [1,3,4,6,8,10,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,1,3,5,7,9,11,15,16,17,18,19,20,21] [1,3,21] [0,5,7,9,11,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,14,15,16,17,18,19,20] [1,3,4,6,8,10,12,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,5,7,9,11,15,16,17,18,19,20] [15,17,19] [0,5,7,9,11,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,14,16,18,20] [1,3,4,6,8,10,12,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,1,3,5,7,9,11,13,17,18,19,20,21] [1,3,21] [0,5,7,9,11,13,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,16,17,18,19,20] [1,3,4,6,8,10,12,14,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,5,7,9,11,13,17,18,19,20] [17,19] [0,5,7,9,11,13,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,16,18,20] [1,3,4,6,8,10,12,14,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,1,3,5,7,9,11,13,15,19,20,21] [1,3,21] [0,5,7,9,11,13,15,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,18,19,20] [1,3,4,6,8,10,12,14,16,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,5,7,9,11,13,15,19,20] [19] [0,5,7,9,11,13,15,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,18,20] [1,3,4,6,8,10,12,14,16,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 18 [0,1,3,5,7,9,11,13,15,17,21] [1,3,21] [0,5,7,9,11,13,15,17] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,19,20] [1,3,4,6,8,10,12,14,16,18,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 20 [1,3,5,7,9,11,13,15,17,19] [1,3] [5,7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,19,21] [1,3,4,6,8,10,12,14,16,18,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [0,1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [0,2] [1,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5] [1,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [1,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [8,10,12,14,16,18,20] [1,3,4,9,11,13,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,8,10,12,14,16,18,20] [1,3,4,6,7,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13,15,17,19] [7] [3,4,5,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,7,8,10,12,14,16,18,20] [1,2,3,4,5,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [0,1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21] [0,2,5] [1,3,4,6,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7] [1,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,6,10,11,12,13,14,15,16,17,18,19,20,21] [10,12,14,16,18,20] [1,3,4,6,11,13,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,10,12,14,16,18,20] [1,3,4,6,8,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,9,11,13,15,17,19] [9] [3,4,5,11,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,9,10,12,14,16,18,20] [1,2,3,4,5,6,7,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [1,3,4,9,11,13,15,17,19,21] [9] [1,3,4,11,13,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,9,10,12,14,16,18,20] [1,3,4,6,7,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [0,1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,19,20,21] [0,2,5,7] [1,3,4,6,8,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9] [1,3,4,6,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,6,8,12,13,14,15,16,17,18,19,20,21] [12,14,16,18,20] [1,3,4,6,8,13,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,12,14,16,18,20] [1,3,4,6,8,10,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,11,13,15,17,19] [11] [3,4,5,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,11,12,14,16,18,20] [1,2,3,4,5,6,7,8,9,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [1,3,4,11,13,15,17,19,21] [11] [1,3,4,13,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,11,12,14,16,18,20] [1,3,4,6,7,8,9,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,6,11,13,15,17,19,21] [11] [1,3,4,6,13,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,11,12,14,16,18,20] [1,3,4,6,8,9,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [0,1,2,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,21] [0,2,5,7,9] [1,3,4,6,8,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11] [1,3,4,6,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,6,8,10,14,15,16,17,18,19,20,21] [14,16,18,20] [1,3,4,6,8,10,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,14,16,18,20] [1,3,4,6,8,10,12,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,13,15,17,19] [13] [3,4,5,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,13,14,16,18,20] [1,2,3,4,5,6,7,8,9,10,11,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [1,3,4,13,15,17,19,21] [13] [1,3,4,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,13,14,16,18,20] [1,3,4,6,7,8,9,10,11,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,6,13,15,17,19,21] [13] [1,3,4,6,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,13,14,16,18,20] [1,3,4,6,8,9,10,11,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,6,8,13,15,17,19,21] [13] [1,3,4,6,8,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,13,14,16,18,20] [1,3,4,6,8,10,11,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,19,20,21] [0,2,5,7,9,11] [1,3,4,6,8,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13] [1,3,4,6,8,10,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,6,8,10,12,16,17,18,19,20,21] [16,18,20] [1,3,4,6,8,10,12,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,16,18,20] [1,3,4,6,8,10,12,14,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,15,17,19] [15] [3,4,5,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,15,16,18,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [1,3,4,15,17,19,21] [15] [1,3,4,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,15,16,18,20] [1,3,4,6,7,8,9,10,11,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,6,15,17,19,21] [15] [1,3,4,6,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,15,16,18,20] [1,3,4,6,8,9,10,11,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,6,8,15,17,19,21] [15] [1,3,4,6,8,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,15,16,18,20] [1,3,4,6,8,10,11,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,6,8,10,15,17,19,21] [15] [1,3,4,6,8,10,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,15,16,18,20] [1,3,4,6,8,10,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,19,20,21] [0,2,5,7,9,11,13] [1,3,4,6,8,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15] [1,3,4,6,8,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,6,8,10,12,14,18,19,20,21] [18,20] [1,3,4,6,8,10,12,14,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,18,20] [1,3,4,6,8,10,12,14,16,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,17,19] [17] [3,4,5,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,17,18,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [1,3,4,17,19,21] [17] [1,3,4,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,17,18,20] [1,3,4,6,7,8,9,10,11,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,6,17,19,21] [17] [1,3,4,6,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,17,18,20] [1,3,4,6,8,9,10,11,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,6,8,17,19,21] [17] [1,3,4,6,8,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,17,18,20] [1,3,4,6,8,10,11,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,6,8,10,17,19,21] [17] [1,3,4,6,8,10,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,17,18,20] [1,3,4,6,8,10,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,6,8,10,12,17,19,21] [17] [1,3,4,6,8,10,12,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,17,18,20] [1,3,4,6,8,10,12,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21] [0,2,5,7,9,11,13,15] [1,3,4,6,8,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17] [1,3,4,6,8,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,6,8,10,12,14,16,20,21] [20] [1,3,4,6,8,10,12,14,16,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,20] [1,3,4,6,8,10,12,14,16,18,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,19] [19] [3,4,5] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,19,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [1,3,4,19,21] [19] [1,3,4,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,19,20] [1,3,4,6,7,8,9,10,11,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,6,19,21] [19] [1,3,4,6,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,19,20] [1,3,4,6,8,9,10,11,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,6,8,19,21] [19] [1,3,4,6,8,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,19,20] [1,3,4,6,8,10,11,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,6,8,10,19,21] [19] [1,3,4,6,8,10,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,19,20] [1,3,4,6,8,10,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,6,8,10,12,19,21] [19] [1,3,4,6,8,10,12,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,19,20] [1,3,4,6,8,10,12,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,6,8,10,12,14,19,21] [19] [1,3,4,6,8,10,12,14,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,19,20] [1,3,4,6,8,10,12,14,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [0,2,5,7,9,11,13,15,17] [1,3,4,6,8,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,19] [1,3,4,6,8,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [1,3,4,21] [21] [1,3,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,21] [1,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,6,21] [21] [1,3,4,6] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,21] [1,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,6,8,21] [21] [1,3,4,6,8] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,21] [1,3,4,6,8,10,11,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,6,8,10,21] [21] [1,3,4,6,8,10] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,21] [1,3,4,6,8,10,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,6,8,10,12,21] [21] [1,3,4,6,8,10,12] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,21] [1,3,4,6,8,10,12,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,6,8,10,12,14,21] [21] [1,3,4,6,8,10,12,14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,21] [1,3,4,6,8,10,12,14,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,6,8,10,12,14,16,21] [21] [1,3,4,6,8,10,12,14,16] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,21] [1,3,4,6,8,10,12,14,16,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [1,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,21] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5] [3] [4,5] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 5 [1,3,4] [3] [1,4] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,3,5] [1,2,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,3,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [1,2,4,5,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [4,5] [4] [5] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 5 [1,3,4] [1] [3,4] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 7 [1,3,4,6] [3,4,6] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,5] [3,4,6,7] (by decide)
     intro hK
     refine L_lib_30969.split hK 9 [1,3,4,6,8] [3,4,6,8] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,5] [3,4,6,7,8,9] (by decide)
     intro hK
     refine L_lib_30969.split hK 11 [1,3,4,6,8,10] [3,4,6,8,10] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,5] [3,4,6,7,8,9,10,11] (by decide)
     intro hK
     refine L_lib_30969.split hK 13 [1,3,4,6,8,10,12] [3,4,6,8,10,12] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,5] [3,4,6,7,8,9,10,11,12,13] (by decide)
     intro hK
     refine L_lib_30969.split hK 15 [1,3,4,6,8,10,12,14] [3,4,6,8,10,12,14] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,5] [3,4,6,7,8,9,10,11,12,13,14,15] (by decide)
     intro hK
     refine L_lib_30969.split hK 17 [1,3,4,6,8,10,12,14,16] [3,4,6,8,10,12,14,16] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,5] [3,4,6,7,8,9,10,11,12,13,14,15,16,17] (by decide)
     intro hK
     refine L_lib_30969.split hK 19 [1,3,4,6,8,10,12,14,16,18] [3,4,6,8,10,12,14,16,18] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,5] [3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19] (by decide)
     intro hK
     refine L_lib_30969.split hK 20 [5,7,9,11,13,15,17,19] [7,9,11,13,15,17,19] [5] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
     intro hK
     refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [3,5] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,3,5] [2,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
     intro hK
     refine L_lib_30969.split hK 21 [3,5] [3] [5] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,5] [3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
     intro hK
     refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6,8,10,12,14,16,18,20] [7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,6,8,10,12,14,16,18,20] [4,5,7,9,11,13,15,17,19,21] (by decide)
     intro hK
     refine L_lib_30969.split hK 3 [7,9,11,13,15,17,19] [7] [9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,7] [4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
     intro hK
     refine L_lib_30969.split hK 3 [9,11,13,15,17,19] [9] [11,13,15,17,19] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,9] [4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
     intro hK
     refine L_lib_30969.split hK 3 [11,13,15,17,19] [11] [13,15,17,19] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,11] [4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,21] (by decide)
     intro hK
     refine L_lib_30969.split hK 3 [13,15,17,19] [13] [15,17,19] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,13] [4,5,6,7,8,9,10,11,12,14,15,16,17,18,19,20,21] (by decide)
     intro hK
     refine L_lib_30969.split hK 3 [15,17,19] [15] [17,19] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,15] [4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21] (by decide)
     intro hK
     refine L_lib_30969.split hK 3 [17,19] [17] [19] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,17] [4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,19] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [4,5] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,3,4,5] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6,8,10,12,14,16,18,20] [7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,3,6,8,10,12,14,16,18,20] [1,4,5,7,9,11,13,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [4,5] [4] [5] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 5 [3,4] [3] [4] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,2,3,5] [1,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [4,5] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [3,4] [3] [4] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 20 [5,7,9,11,13,15,17,19] [7,9,11,13,15,17,19] [5] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,7,9,11,13,15,17,19,21] [4,5,6,8,10,12,14,16,18,20] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [4,5] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [1,3,4] [3] [1,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,3,5] [1,2,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,6] [3] [1,4,6] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,3,5,7] [1,2,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,6,8] [3] [1,4,6,8] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,3,5,7,9] [1,2,4,6,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,6,8,10] [3] [1,4,6,8,10] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,3,5,7,9,11] [1,2,4,6,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,6,8,10,12] [3] [1,4,6,8,10,12] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,3,5,7,9,11,13] [1,2,4,6,8,10,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,6,8,10,12,14] [3] [1,4,6,8,10,12,14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,3,5,7,9,11,13,15] [1,2,4,6,8,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,6,8,10,12,14,16] [3] [1,4,6,8,10,12,14,16] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,3,5,7,9,11,13,15,17] [1,2,4,6,8,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,6,8,10,12,14,16,18] [3] [1,4,6,8,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,3,5,7,9,11,13,15,17,19] [1,2,4,6,8,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [1,4] [1] [4] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 7 [1,4,6] [4,6] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [1,4,6,8] [4,6,8] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9] (by decide)
    intro hK
    refine L_lib_30969.split hK 11 [1,4,6,8,10] [4,6,8,10] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11] (by decide)
    intro hK
    refine L_lib_30969.split hK 13 [1,4,6,8,10,12] [4,6,8,10,12] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13] (by decide)
    intro hK
    refine L_lib_30969.split hK 15 [1,4,6,8,10,12,14] [4,6,8,10,12,14] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,4,6,8,10,12,14,16] [4,6,8,10,12,14,16] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 19 [1,4,6,8,10,12,14,16,18] [4,6,8,10,12,14,16,18] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15,16,17,18,19] (by decide)
    intro hK
    refine L_lib_30969.split hK 20 [5,7,9,11,13,15,17,19] [7,9,11,13,15,17,19] [5] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [3,5] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,3,5] [2,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [3,5] [3] [5] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,5] [3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6,8,10,12,14,16,18,20] [7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,6,8,10,12,14,16,18,20] [4,5,7,9,11,13,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [7,9,11,13,15,17,19] [7] [9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,7] [4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [9,11,13,15,17,19] [9] [11,13,15,17,19] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,9] [4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [11,13,15,17,19] [11] [13,15,17,19] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,11] [4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [13,15,17,19] [13] [15,17,19] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,13] [4,5,6,7,8,9,10,11,12,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [15,17,19] [15] [17,19] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,15] [4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [17,19] [17] [19] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,17] [4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,19] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21] (by decide)
   intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [4,5] (by decide)
  intro hK
  refine L_lib_30969.split hK 2 [7,9,11,13,15,17,19] [7] [9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30969.split hK 6 [0,1,3,5,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,21] [0,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [1,3,4,5,6,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,9,10,11,12,13,14,15,16,17,18,19,20] [9,11,13,15,17,19] [0,10,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,8,10,12,14,16,18,20] [1,3,4,5,6,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,1,3,5,7,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,21] [0,7,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,10,11,12,13,14,15,16,17,18,19,20] [1,3,4,5,6,8,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,7,11,12,13,14,15,16,17,18,19,20] [11,13,15,17,19] [0,7,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,10,12,14,16,18,20] [1,3,4,5,6,8,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,1,3,5,7,9,13,14,15,16,17,18,19,20,21] [1,3,5,21] [0,7,9,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,12,13,14,15,16,17,18,19,20] [1,3,4,5,6,8,10,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,7,9,13,14,15,16,17,18,19,20] [13,15,17,19] [0,7,9,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,12,14,16,18,20] [1,3,4,5,6,8,10,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,1,3,5,7,9,11,15,16,17,18,19,20,21] [1,3,5,21] [0,7,9,11,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,14,15,16,17,18,19,20] [1,3,4,5,6,8,10,12,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,7,9,11,15,16,17,18,19,20] [15,17,19] [0,7,9,11,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,14,16,18,20] [1,3,4,5,6,8,10,12,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,1,3,5,7,9,11,13,17,18,19,20,21] [1,3,5,21] [0,7,9,11,13,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,16,17,18,19,20] [1,3,4,5,6,8,10,12,14,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,7,9,11,13,17,18,19,20] [17,19] [0,7,9,11,13,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,16,18,20] [1,3,4,5,6,8,10,12,14,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,1,3,5,7,9,11,13,15,19,20,21] [1,3,5,21] [0,7,9,11,13,15,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,17,18,19,20] [1,3,4,5,6,8,10,12,14,16,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,7,9,11,13,15,19,20] [19] [0,7,9,11,13,15,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,17,18,20] [1,3,4,5,6,8,10,12,14,16,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 18 [0,1,3,5,7,9,11,13,15,17,21] [1,3,5,21] [0,7,9,11,13,15,17] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,17,19,20] [1,3,4,5,6,8,10,12,14,16,18,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 20 [1,3,5,7,9,11,13,15,17,19] [1,3,5] [7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,17,19,21] [1,3,4,5,6,8,10,12,14,16,18,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [0,1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3] [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [4] [8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [3,4,5] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [8,9,10,11,12,13,14,15,16,17,18,19,20,21] [9,11,13,15,17,19,21] [8,10,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,8,10,12,14,16,18,20] [1,3,4,5,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,21] [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [1,3,4,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [9,11,13,15,17,19] [0,7,8,10,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,8,10,12,14,16,18,20] [1,3,4,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [0,1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21] [0,2] [1,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7] [1,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21] [5] [1,3,4,6,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7] [1,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,6,10,11,12,13,14,15,16,17,18,19,20,21] [6] [1,3,4,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,7] [1,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,10,11,12,13,14,15,16,17,18,19,20,21] [10,12,14,16,18,20] [1,3,4,11,13,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,10,12,14,16,18,20] [1,3,4,5,6,8,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13,15,17,19] [9] [3,4,5,7,11,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,9,10,12,14,16,18,20] [1,2,3,4,5,6,7,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [0,1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,19,20,21] [0,2,7] [1,3,4,5,6,8,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9] [1,3,4,5,6,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,5,6,8,12,13,14,15,16,17,18,19,20,21] [5] [1,3,4,6,8,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9] [1,3,4,6,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,6,8,12,13,14,15,16,17,18,19,20,21] [6] [1,3,4,8,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,7,9] [1,3,4,5,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,8,12,13,14,15,16,17,18,19,20,21] [12,14,16,18,20] [1,3,4,8,13,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,12,14,16,18,20] [1,3,4,5,6,8,10,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,11,13,15,17,19] [11] [3,4,5,7,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,11,12,14,16,18,20] [1,2,3,4,5,6,7,8,9,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,11,13,15,17,19,21] [11] [1,3,4,13,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,11,12,14,16,18,20] [1,3,4,5,6,8,9,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [0,1,2,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,21] [0,2,7,9] [1,3,4,5,6,8,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11] [1,3,4,5,6,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,5,6,8,10,14,15,16,17,18,19,20,21] [5] [1,3,4,6,8,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11] [1,3,4,6,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,6,8,10,14,15,16,17,18,19,20,21] [6] [1,3,4,8,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,7,9,11] [1,3,4,5,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,8,10,14,15,16,17,18,19,20,21] [14,16,18,20] [1,3,4,8,10,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,14,16,18,20] [1,3,4,5,6,8,10,12,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,13,15,17,19] [13] [3,4,5,7,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,13,14,16,18,20] [1,2,3,4,5,6,7,8,9,10,11,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,13,15,17,19,21] [13] [1,3,4,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,13,14,16,18,20] [1,3,4,5,6,8,9,10,11,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,8,13,15,17,19,21] [13] [1,3,4,8,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,13,14,16,18,20] [1,3,4,5,6,8,10,11,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,19,20,21] [0,2,7,9,11] [1,3,4,5,6,8,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13] [1,3,4,5,6,8,10,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,5,6,8,10,12,16,17,18,19,20,21] [5] [1,3,4,6,8,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13] [1,3,4,6,8,10,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,6,8,10,12,16,17,18,19,20,21] [6] [1,3,4,8,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,7,9,11,13] [1,3,4,5,8,10,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,8,10,12,16,17,18,19,20,21] [16,18,20] [1,3,4,8,10,12,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,16,18,20] [1,3,4,5,6,8,10,12,14,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,15,17,19] [15] [3,4,5,7,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,15,16,18,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,15,17,19,21] [15] [1,3,4,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,15,16,18,20] [1,3,4,5,6,8,9,10,11,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,8,15,17,19,21] [15] [1,3,4,8,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,15,16,18,20] [1,3,4,5,6,8,10,11,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,8,10,15,17,19,21] [15] [1,3,4,8,10,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,15,16,18,20] [1,3,4,5,6,8,10,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,19,20,21] [0,2,7,9,11,13] [1,3,4,5,6,8,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15] [1,3,4,5,6,8,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,5,6,8,10,12,14,18,19,20,21] [5] [1,3,4,6,8,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15] [1,3,4,6,8,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,6,8,10,12,14,18,19,20,21] [6] [1,3,4,8,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,7,9,11,13,15] [1,3,4,5,8,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,8,10,12,14,18,19,20,21] [18,20] [1,3,4,8,10,12,14,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,18,20] [1,3,4,5,6,8,10,12,14,16,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,17,19] [17] [3,4,5,7,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,17,18,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,17,19,21] [17] [1,3,4,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,17,18,20] [1,3,4,5,6,8,9,10,11,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,8,17,19,21] [17] [1,3,4,8,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,17,18,20] [1,3,4,5,6,8,10,11,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,8,10,17,19,21] [17] [1,3,4,8,10,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,17,18,20] [1,3,4,5,6,8,10,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,8,10,12,17,19,21] [17] [1,3,4,8,10,12,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,17,18,20] [1,3,4,5,6,8,10,12,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21] [0,2,7,9,11,13,15] [1,3,4,5,6,8,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,17] [1,3,4,5,6,8,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,5,6,8,10,12,14,16,20,21] [5] [1,3,4,6,8,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17] [1,3,4,6,8,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,6,8,10,12,14,16,20,21] [6] [1,3,4,8,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,7,9,11,13,15,17] [1,3,4,5,8,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,8,10,12,14,16,20,21] [20] [1,3,4,8,10,12,14,16,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,17,20] [1,3,4,5,6,8,10,12,14,16,18,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,19] [19] [3,4,5,7] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,19,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,19,21] [19] [1,3,4,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,19,20] [1,3,4,5,6,8,9,10,11,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,8,19,21] [19] [1,3,4,8,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,19,20] [1,3,4,5,6,8,10,11,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,8,10,19,21] [19] [1,3,4,8,10,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,19,20] [1,3,4,5,6,8,10,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,8,10,12,19,21] [19] [1,3,4,8,10,12,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,19,20] [1,3,4,5,6,8,10,12,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,8,10,12,14,19,21] [19] [1,3,4,8,10,12,14,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,19,20] [1,3,4,5,6,8,10,12,14,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [0,2,7,9,11,13,15,17] [1,3,4,5,6,8,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,17,19] [1,3,4,5,6,8,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,5,6,8,10,12,14,16,18] [5] [1,3,4,6,8,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,19] [1,3,4,6,8,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,6,8,10,12,14,16,18] [6] [1,3,4,8,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,7,9,11,13,15,17,19] [1,3,4,5,8,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4,21] [21] [1,3,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,21] [1,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,8,21] [21] [1,3,4,8] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,21] [1,3,4,5,6,8,10,11,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,8,10,21] [21] [1,3,4,8,10] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,21] [1,3,4,5,6,8,10,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,8,10,12,21] [21] [1,3,4,8,10,12] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,21] [1,3,4,5,6,8,10,12,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,8,10,12,14,21] [21] [1,3,4,8,10,12,14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,21] [1,3,4,5,6,8,10,12,14,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,8,10,12,14,16,21] [21] [1,3,4,8,10,12,14,16] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,7,9,11,13,15,17,21] [1,3,4,5,6,8,10,12,14,16,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [1,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,21] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [1,3,4] [1] [3,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 9 [1,3,4,8] [3,4,8] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,7] [3,4,5,6,8,9] (by decide)
    intro hK
    refine L_lib_30969.split hK 11 [1,3,4,8,10] [3,4,8,10] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,7] [3,4,5,6,8,9,10,11] (by decide)
    intro hK
    refine L_lib_30969.split hK 13 [1,3,4,8,10,12] [3,4,8,10,12] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,7] [3,4,5,6,8,9,10,11,12,13] (by decide)
    intro hK
    refine L_lib_30969.split hK 15 [1,3,4,8,10,12,14] [3,4,8,10,12,14] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,7] [3,4,5,6,8,9,10,11,12,13,14,15] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,3,4,8,10,12,14,16] [3,4,8,10,12,14,16] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,7] [3,4,5,6,8,9,10,11,12,13,14,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 19 [1,3,4,8,10,12,14,16,18] [3,4,8,10,12,14,16,18] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,7] [3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19] (by decide)
    intro hK
    refine L_lib_30969.split hK 20 [7,9,11,13,15,17,19] [9,11,13,15,17,19] [7] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7] [4,6,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20] [3,5,7] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,3,5,7] [2,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [3,5,7] [3,5] [7] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,7] [3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,8,10,12,14,16,18,20] [4,6,7,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6,8,9,10,11,12,13,14,15,16,17,18,19,20] [4,5,7] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,6,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,3,4,5,7] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6,8,10,12,14,16,18,20] [7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,3,6,8,10,12,14,16,18,20] [1,4,5,7,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [3,4] [3] [4] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 0 [3,4,5,7] [3,5,7] [4] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,3,5,7] [1,2,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 20 [7,9,11,13,15,17,19] [9,11,13,15,17,19] [7] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7] [4,6,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [7,9,11,13,15,17,19] [9,11,13,15,17,19] [7] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,9,11,13,15,17,19,21] [4,5,6,7,8,10,12,14,16,18,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [4,5,7] [4] [5,7] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,3,5,7] [1,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,7] [5] [7] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,3,7] [1,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,2,3,5,8,10,12,14,16,18,20] [1,4,6,7,9,11,13,15,17,19,21] (by decide)
   intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,8,9,10,11,12,13,14,15,16,17,18,19,20] [4,6,7] (by decide)
  intro hK
  refine L_lib_30969.split hK 2 [9,11,13,15,17,19] [9] [11,13,15,17,19] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30969.split hK 8 [0,1,3,5,7,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,7,21] [0,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,10,11,12,13,14,15,16,17,18,19,20] [1,3,4,5,6,7,8,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,11,12,13,14,15,16,17,18,19,20] [11,13,15,17,19] [0,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,10,12,14,16,18,20] [1,3,4,5,6,7,8,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,1,3,5,7,9,13,14,15,16,17,18,19,20,21] [1,3,5,7,21] [0,9,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,12,13,14,15,16,17,18,19,20] [1,3,4,5,6,7,8,10,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,9,13,14,15,16,17,18,19,20] [13,15,17,19] [0,9,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,12,14,16,18,20] [1,3,4,5,6,7,8,10,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,1,3,5,7,9,11,15,16,17,18,19,20,21] [1,3,5,7,21] [0,9,11,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,14,15,16,17,18,19,20] [1,3,4,5,6,7,8,10,12,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,9,11,15,16,17,18,19,20] [15,17,19] [0,9,11,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,14,16,18,20] [1,3,4,5,6,7,8,10,12,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,1,3,5,7,9,11,13,17,18,19,20,21] [1,3,5,7,21] [0,9,11,13,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,16,17,18,19,20] [1,3,4,5,6,7,8,10,12,14,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,9,11,13,17,18,19,20] [17,19] [0,9,11,13,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,16,18,20] [1,3,4,5,6,7,8,10,12,14,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,1,3,5,7,9,11,13,15,19,20,21] [1,3,5,7,21] [0,9,11,13,15,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,17,18,19,20] [1,3,4,5,6,7,8,10,12,14,16,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,9,11,13,15,19,20] [19] [0,9,11,13,15,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,17,18,20] [1,3,4,5,6,7,8,10,12,14,16,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 18 [0,1,3,5,7,9,11,13,15,17,21] [1,3,5,7,21] [0,9,11,13,15,17] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,17,19,20] [1,3,4,5,6,7,8,10,12,14,16,18,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 20 [1,3,5,7,9,11,13,15,17,19] [1,3,5,7] [9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,17,19,21] [1,3,4,5,6,7,8,10,12,14,16,18,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [0,1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3,5] [4,6,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7] [4,6,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [4,6,10,11,12,13,14,15,16,17,18,19,20,21] [4,6] [10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,9,10,11,12,13,14,15,16,17,18,19,20] [3,4,5,6,7] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [10,11,12,13,14,15,16,17,18,19,20,21] [11,13,15,17,19,21] [10,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,10,12,14,16,18,20] [1,3,4,5,6,7,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [0,1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3] [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [4] [8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,9,10,11,12,13,14,15,16,17,18,19,20] [3,4,5] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [8,9,10,11,12,13,14,15,16,17,18,19,20,21] [11,13,15,17,19,21] [8,9,10,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,10,12,14,16,18,20] [1,3,4,5,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,1,3,5,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,21] [0,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,10,11,12,13,14,15,16,17,18,19,20] [1,3,4,5,6,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,9,10,11,12,13,14,15,16,17,18,19,20] [11,13,15,17,19] [0,9,10,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,10,12,14,16,18,20] [1,3,4,5,6,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [0,1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,19,20,21] [0,2] [1,3,4,5,6,7,8,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9] [1,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,5,6,7,8,12,13,14,15,16,17,18,19,20,21] [5,7] [1,3,4,6,8,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9] [1,3,4,6,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,6,8,12,13,14,15,16,17,18,19,20,21] [6,8] [1,3,4,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,9] [1,3,4,5,7,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,12,13,14,15,16,17,18,19,20,21] [12,14,16,18,20] [1,3,4,13,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,12,14,16,18,20] [1,3,4,5,6,7,8,10,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [0,1,2,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,21] [0,2,9] [1,3,4,5,6,7,8,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11] [1,3,4,5,6,7,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,5,6,7,8,10,14,15,16,17,18,19,20,21] [5,7] [1,3,4,6,8,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11] [1,3,4,6,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,6,8,10,14,15,16,17,18,19,20,21] [6,8] [1,3,4,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,9,11] [1,3,4,5,7,10,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,10,14,15,16,17,18,19,20,21] [14,16,18,20] [1,3,4,10,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,14,16,18,20] [1,3,4,5,6,7,8,10,12,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,13,15,17,19,21] [13] [1,3,4,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,13,14,16,18,20] [1,3,4,5,6,7,8,10,11,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13,15,17,19] [11,13] [3,4,5,7,9,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,11,12,13,14,16,18,20] [1,2,3,4,5,6,7,8,9,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,19,20,21] [0,2,9,11] [1,3,4,5,6,7,8,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13] [1,3,4,5,6,7,8,10,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,5,6,7,8,10,12,16,17,18,19,20,21] [5,7] [1,3,4,6,8,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13] [1,3,4,6,8,10,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,6,8,10,12,16,17,18,19,20,21] [6,8] [1,3,4,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,9,11,13] [1,3,4,5,7,10,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,10,12,16,17,18,19,20,21] [16,18,20] [1,3,4,10,12,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,16,18,20] [1,3,4,5,6,7,8,10,12,14,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,15,17,19,21] [15] [1,3,4,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,15,16,18,20] [1,3,4,5,6,7,8,10,11,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,9,15,17,19] [15] [3,4,5,7,9,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,15,16,18,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,10,15,17,19,21] [15] [1,3,4,10,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,15,16,18,20] [1,3,4,5,6,7,8,10,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,19,20,21] [0,2,9,11,13] [1,3,4,5,6,7,8,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15] [1,3,4,5,6,7,8,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,5,6,7,8,10,12,14,18,19,20,21] [5,7] [1,3,4,6,8,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15] [1,3,4,6,8,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,6,8,10,12,14,18,19,20,21] [6,8] [1,3,4,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,9,11,13,15] [1,3,4,5,7,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,10,12,14,18,19,20,21] [18,20] [1,3,4,10,12,14,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,18,20] [1,3,4,5,6,7,8,10,12,14,16,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,17,19,21] [17] [1,3,4,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,17,18,20] [1,3,4,5,6,7,8,10,11,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,9,17,19] [17] [3,4,5,7,9,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,17,18,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,10,17,19,21] [17] [1,3,4,10,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,17,18,20] [1,3,4,5,6,7,8,10,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,10,12,17,19,21] [17] [1,3,4,10,12,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,17,18,20] [1,3,4,5,6,7,8,10,12,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21] [0,2,9,11,13,15] [1,3,4,5,6,7,8,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,17] [1,3,4,5,6,7,8,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,5,6,7,8,10,12,14,16,20,21] [5,7] [1,3,4,6,8,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17] [1,3,4,6,8,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,6,8,10,12,14,16,20,21] [6,8] [1,3,4,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,9,11,13,15,17] [1,3,4,5,7,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,10,12,14,16,20,21] [20] [1,3,4,10,12,14,16,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,17,20] [1,3,4,5,6,7,8,10,12,14,16,18,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,19,21] [19] [1,3,4,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,19,20] [1,3,4,5,6,7,8,10,11,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,9,19] [19] [3,4,5,7,9] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,19,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,10,19,21] [19] [1,3,4,10,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,19,20] [1,3,4,5,6,7,8,10,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,10,12,19,21] [19] [1,3,4,10,12,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,19,20] [1,3,4,5,6,7,8,10,12,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,10,12,14,19,21] [19] [1,3,4,10,12,14,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,19,20] [1,3,4,5,6,7,8,10,12,14,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [0,2,9,11,13,15,17] [1,3,4,5,6,7,8,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,17,19] [1,3,4,5,6,7,8,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,5,6,7,8,10,12,14,16,18] [5,7] [1,3,4,6,8,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,19] [1,3,4,6,8,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,6,8,10,12,14,16,18] [6,8] [1,3,4,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,9,11,13,15,17,19] [1,3,4,5,7,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4,21] [21] [1,3,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,21] [1,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,10,21] [21] [1,3,4,10] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,21] [1,3,4,5,6,7,8,10,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,10,12,21] [21] [1,3,4,10,12] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,21] [1,3,4,5,6,7,8,10,12,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,10,12,14,21] [21] [1,3,4,10,12,14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,21] [1,3,4,5,6,7,8,10,12,14,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,10,12,14,16,21] [21] [1,3,4,10,12,14,16] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,11,13,15,17,21] [1,3,4,5,6,7,8,10,12,14,16,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,21] [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,10,11,12,13,14,15,16,17,18,19,20] [1,3,4,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [11,13,15,17,19] [0,7,8,9,10,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,9,10,12,14,16,18,20] [1,3,4,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [1,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,21] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [1,3,4] [1] [3,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 11 [1,3,4,10] [3,4,10] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,9] [3,4,5,6,7,8,10,11] (by decide)
    intro hK
    refine L_lib_30969.split hK 13 [1,3,4,10,12] [3,4,10,12] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,9] [3,4,5,6,7,8,10,11,12,13] (by decide)
    intro hK
    refine L_lib_30969.split hK 15 [1,3,4,10,12,14] [3,4,10,12,14] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,9] [3,4,5,6,7,8,10,11,12,13,14,15] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,3,4,10,12,14,16] [3,4,10,12,14,16] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,9] [3,4,5,6,7,8,10,11,12,13,14,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 19 [1,3,4,10,12,14,16,18] [3,4,10,12,14,16,18] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,9] [3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19] (by decide)
    intro hK
    refine L_lib_30969.split hK 20 [9,11,13,15,17,19] [11,13,15,17,19] [9] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,8,10,11,12,13,14,15,16,17,18,19,20] [3,5,7,9] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,3,5,7,9] [2,4,6,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [3,5,7,9] [3,5,7] [9] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,9] [3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,10,12,14,16,18,20] [4,6,8,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6,8,10,11,12,13,14,15,16,17,18,19,20] [4,5,7,9] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,6,8,10,11,12,13,14,15,16,17,18,19,20] [2,3,4,5,7,9] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6,8,10,12,14,16,18,20] [7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,3,6,8,10,12,14,16,18,20] [1,4,5,7,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [3,4] [3] [4] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 0 [3,4,5,7,9] [3,5,7,9] [4] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,3,5,7,9] [1,2,4,6,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 20 [9,11,13,15,17,19] [11,13,15,17,19] [9] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [7,9,11,13,15,17,19] [11,13,15,17,19] [7,9] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,11,13,15,17,19,21] [4,5,6,7,8,9,10,12,14,16,18,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 11 [1,3,4,10] [4,10] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11] (by decide)
    intro hK
    refine L_lib_30969.split hK 13 [1,3,4,10,12] [4,10,12] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13] (by decide)
    intro hK
    refine L_lib_30969.split hK 15 [1,3,4,10,12,14] [4,10,12,14] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14,15] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,3,4,10,12,14,16] [4,10,12,14,16] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 18 [0,9,11,13,15,17] [11,13,15,17] [0,9] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 19 [1,3,4,10,12,14,16,18] [4,10,12,14,16,18] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14,15,16,17,18,19] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [4,5,7,9] [4] [5,7,9] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,3,5,7,9] [1,4,6,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 16 [0,9,11,13,15,20] [11,13,15] [0,9,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 14 [0,9,11,13,18,20] [11,13] [0,9,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,8,10,11,12,13,14,15,16,17,18,19,20] [3,5,7,9] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,3,5,7,9] [2,4,6,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 12 [0,9,11,16,18,20] [11] [0,9,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [7,9] [7] [9] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 1 [5,7,9] [5] [7,9] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,2,3,7,9] [1,4,5,6,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
     intro hK
     refine L_lib_30969.split hK 5 [8,9,10,12,14,16,18,20] [8,10,12,14,16,18,20] [9] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,2,3,5,8,10,12,14,16,18,20] [1,4,6,7,9,11,13,15,17,19,21] (by decide)
     intro hK
     refine L_lib_30969.split hK 1 [7,9] [7] [9] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,7,8,10,11,12,13,14,15,16,17,18,19,20] [2,3,4,5,9] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,2,3,7,8,10,12,14,16,18,20] [1,4,5,9,11,13,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,7,9] [5,7] [9] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,3,9] [1,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,2,3,5,7,10,12,14,16,18,20] [1,4,6,8,9,11,13,15,17,19,21] (by decide)
   intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,10,11,12,13,14,15,16,17,18,19,20] [4,6,8,9] (by decide)
  intro hK
  refine L_lib_30969.split hK 2 [11,13,15,17,19] [11] [13,15,17,19] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30969.split hK 10 [0,1,3,5,7,9,13,14,15,16,17,18,19,20,21] [1,3,5,7,9,21] [0,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16,17,18,19,20] [1,3,4,5,6,7,8,9,10,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,13,14,15,16,17,18,19,20] [13,15,17,19] [0,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,12,14,16,18,20] [1,3,4,5,6,7,8,9,10,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,1,3,5,7,9,11,15,16,17,18,19,20,21] [1,3,5,7,9,21] [0,11,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,14,15,16,17,18,19,20] [1,3,4,5,6,7,8,9,10,12,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,11,15,16,17,18,19,20] [15,17,19] [0,11,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,14,16,18,20] [1,3,4,5,6,7,8,9,10,12,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,1,3,5,7,9,11,13,17,18,19,20,21] [1,3,5,7,9,21] [0,11,13,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,16,17,18,19,20] [1,3,4,5,6,7,8,9,10,12,14,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,11,13,17,18,19,20] [17,19] [0,11,13,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,16,18,20] [1,3,4,5,6,7,8,9,10,12,14,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,1,3,5,7,9,11,13,15,19,20,21] [1,3,5,7,9,21] [0,11,13,15,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,17,18,19,20] [1,3,4,5,6,7,8,9,10,12,14,16,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,11,13,15,19,20] [19] [0,11,13,15,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,17,18,20] [1,3,4,5,6,7,8,9,10,12,14,16,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 18 [0,1,3,5,7,9,11,13,15,17,21] [1,3,5,7,9,21] [0,11,13,15,17] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,17,19,20] [1,3,4,5,6,7,8,9,10,12,14,16,18,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 20 [1,3,5,7,9,11,13,15,17,19] [1,3,5,7,9] [11,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,17,19,21] [1,3,4,5,6,7,8,9,10,12,14,16,18,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [0,1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,19,20,21] [0,1,2,3,5,7] [4,6,8,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [4,6,8,12,13,14,15,16,17,18,19,20,21] [4,6,8] [12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,11,12,13,14,15,16,17,18,19,20] [3,4,5,6,7,8,9] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [12,13,14,15,16,17,18,19,20,21] [13,15,17,19,21] [12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,12,14,16,18,20] [1,3,4,5,6,7,8,9,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [0,1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3,5] [4,6,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7] [4,6,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [4,6,10,11,12,13,14,15,16,17,18,19,20,21] [4,6] [10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,11,12,13,14,15,16,17,18,19,20] [3,4,5,6,7] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [10,11,12,13,14,15,16,17,18,19,20,21] [13,15,17,19,21] [10,11,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,12,14,16,18,20] [1,3,4,5,6,7,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,1,3,5,7,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,7,21] [0,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16,17,18,19,20] [1,3,4,5,6,7,8,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,11,12,13,14,15,16,17,18,19,20] [13,15,17,19] [0,11,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,12,14,16,18,20] [1,3,4,5,6,7,8,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [0,1,2,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,21] [0,2] [1,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11] [1,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,21] [5,7,9] [1,3,4,6,8,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11] [1,3,4,6,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,6,8,10,14,15,16,17,18,19,20,21] [6,8,10] [1,3,4,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,11] [1,3,4,5,7,9,12,13,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,14,15,16,17,18,19,20,21] [14,16,18,20] [1,3,4,15,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,14,16,18,20] [1,3,4,5,6,7,8,9,10,12,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,19,20,21] [0,2,11] [1,3,4,5,6,7,8,9,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13] [1,3,4,5,6,7,8,9,10,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,5,6,7,8,9,10,12,16,17,18,19,20,21] [5,7,9] [1,3,4,6,8,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13] [1,3,4,6,8,10,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,6,8,10,12,16,17,18,19,20,21] [6,8,10] [1,3,4,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,11,13] [1,3,4,5,7,9,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,12,16,17,18,19,20,21] [16,18,20] [1,3,4,12,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,16,18,20] [1,3,4,5,6,7,8,9,10,12,14,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,15,17,19,21] [15] [1,3,4,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,15,16,18,20] [1,3,4,5,6,7,8,9,10,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,19,20,21] [0,2,11,13] [1,3,4,5,6,7,8,9,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15] [1,3,4,5,6,7,8,9,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,5,6,7,8,9,10,12,14,18,19,20,21] [5,7,9] [1,3,4,6,8,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15] [1,3,4,6,8,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,6,8,10,12,14,18,19,20,21] [6,8,10] [1,3,4,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,11,13,15] [1,3,4,5,7,9,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,12,14,18,19,20,21] [18,20] [1,3,4,12,14,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,18,20] [1,3,4,5,6,7,8,9,10,12,14,16,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,17,19,21] [17] [1,3,4,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,17,18,20] [1,3,4,5,6,7,8,9,10,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,12,17,19,21] [17] [1,3,4,12,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,17,18,20] [1,3,4,5,6,7,8,9,10,12,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13,15,17,19] [13,15,17] [3,4,5,7,9,11,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,13,14,15,16,17,18,20] [1,2,3,4,5,6,7,8,9,10,11,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21] [0,2,11,13,15] [1,3,4,5,6,7,8,9,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,17] [1,3,4,5,6,7,8,9,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,5,6,7,8,9,10,12,14,16,20,21] [5,7,9] [1,3,4,6,8,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17] [1,3,4,6,8,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,6,8,10,12,14,16,20,21] [6,8,10] [1,3,4,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,11,13,15,17] [1,3,4,5,7,9,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,12,14,16,20,21] [20] [1,3,4,12,14,16,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,17,20] [1,3,4,5,6,7,8,9,10,12,14,16,18,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,19,21] [19] [1,3,4,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,19,20] [1,3,4,5,6,7,8,9,10,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,12,19,21] [19] [1,3,4,12,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,19,20] [1,3,4,5,6,7,8,9,10,12,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,9,11,19] [19] [3,4,5,7,9,11] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,19,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,12,14,19,21] [19] [1,3,4,12,14,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,19,20] [1,3,4,5,6,7,8,9,10,12,14,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [0,2,11,13,15,17] [1,3,4,5,6,7,8,9,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,17,19] [1,3,4,5,6,7,8,9,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,5,6,7,8,9,10,12,14,16,18] [5,7,9] [1,3,4,6,8,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,19] [1,3,4,6,8,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,6,8,10,12,14,16,18] [6,8,10] [1,3,4,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,11,13,15,17,19] [1,3,4,5,7,9,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4,21] [21] [1,3,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,21] [1,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,12,21] [21] [1,3,4,12] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,21] [1,3,4,5,6,7,8,9,10,12,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,12,14,21] [21] [1,3,4,12,14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,21] [1,3,4,5,6,7,8,9,10,12,14,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,12,14,16,21] [21] [1,3,4,12,14,16] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,13,15,17,21] [1,3,4,5,6,7,8,9,10,12,14,16,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [0,1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3] [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [4] [8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,11,12,13,14,15,16,17,18,19,20] [3,4,5] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [8,9,10,11,12,13,14,15,16,17,18,19,20,21] [13,15,17,19,21] [8,9,10,11,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,12,14,16,18,20] [1,3,4,5,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,1,3,5,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,21] [0,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16,17,18,19,20] [1,3,4,5,6,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,9,10,11,12,13,14,15,16,17,18,19,20] [13,15,17,19] [0,9,10,11,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,12,14,16,18,20] [1,3,4,5,6,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,21] [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16,17,18,19,20] [1,3,4,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [13,15,17,19] [0,7,8,9,10,11,12,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,11,12,14,16,18,20] [1,3,4,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [1,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,21] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [1,3,4] [1] [3,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 13 [1,3,4,12] [3,4,12] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,11] [3,4,5,6,7,8,9,10,12,13] (by decide)
    intro hK
    refine L_lib_30969.split hK 15 [1,3,4,12,14] [3,4,12,14] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,11] [3,4,5,6,7,8,9,10,12,13,14,15] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,3,4,12,14,16] [3,4,12,14,16] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,11] [3,4,5,6,7,8,9,10,12,13,14,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 19 [1,3,4,12,14,16,18] [3,4,12,14,16,18] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,11] [3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19] (by decide)
    intro hK
    refine L_lib_30969.split hK 20 [11,13,15,17,19] [13,15,17,19] [11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,8,10,12,13,14,15,16,17,18,19,20] [3,5,7,9,11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11] [2,4,6,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [3,5,7,9,11] [3,5,7,9] [11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,11] [3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,12,14,16,18,20] [4,6,8,10,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6,8,10,12,13,14,15,16,17,18,19,20] [4,5,7,9,11] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,6,8,10,12,13,14,15,16,17,18,19,20] [2,3,4,5,7,9,11] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6,8,10,12,14,16,18,20] [7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,3,6,8,10,12,14,16,18,20] [1,4,5,7,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [3,4] [3] [4] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 0 [3,4,5,7,9,11] [3,5,7,9,11] [4] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,3,5,7,9,11] [1,2,4,6,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 20 [11,13,15,17,19] [13,15,17,19] [11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 13 [1,3,4,12] [4,12] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13] (by decide)
    intro hK
    refine L_lib_30969.split hK 15 [1,3,4,12,14] [4,12,14] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13,14,15] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,3,4,12,14,16] [4,12,14,16] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13,14,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 18 [0,11,13,15,17] [13,15,17] [0,11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 19 [1,3,4,12,14,16,18] [4,12,14,16,18] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13,14,15,16,17,18,19] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [7,9,11,13,15,17,19] [13,15,17,19] [7,9,11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,13,15,17,19,21] [4,5,6,7,8,9,10,11,12,14,16,18,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 16 [0,11,13,15,20] [13,15] [0,11,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [4,5,7,9,11] [4] [5,7,9,11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,3,5,7,9,11] [1,4,6,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 14 [0,11,13,18,20] [13] [0,11,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13,14] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,8,10,12,13,14,15,16,17,18,19,20] [3,5,7,9,11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11] [2,4,6,8,10,12,13,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 13 [1,3] [1] [3] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 15 [1,3] [3] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,11,13] [3,4,5,6,7,8,9,10,12,14,15] (by decide)
     intro hK
     refine L_lib_30969.split hK 17 [1,3] [3] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,11,13] [3,4,5,6,7,8,9,10,12,14,15,16,17] (by decide)
     intro hK
     refine L_lib_30969.split hK 19 [1,3] [3] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,11,13] [3,4,5,6,7,8,9,10,12,14,15,16,17,18,19] (by decide)
     intro hK
     refine L_lib_30969.split hK 21 [3,5,7,9,11] [3,5,7,9] [11] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,11,13] [3,4,5,6,7,8,9,10,12,14,15,16,17,18,19,20,21] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,12,14,16,18,20] [4,6,8,10,11,13,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 15 [1,3] [1] [3] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 17 [1,3] [3] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,11,13,15] [3,4,5,6,7,8,9,10,12,14,16,17] (by decide)
     intro hK
     refine L_lib_30969.split hK 19 [1,3] [3] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,11,13,15] [3,4,5,6,7,8,9,10,12,14,16,17,18,19] (by decide)
     intro hK
     refine L_lib_30969.split hK 21 [3,5,7,9,11] [3,5,7,9] [11] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,11,13,15] [3,4,5,6,7,8,9,10,12,14,16,17,18,19,20,21] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,12,14,16,18,20] [4,6,8,10,11,13,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,3] [1] [3] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 19 [1,3] [3] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,11,13,15,17] [3,4,5,6,7,8,9,10,12,14,16,18,19] (by decide)
     intro hK
     refine L_lib_30969.split hK 21 [3,5,7,9,11] [3,5,7,9] [11] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,11,13,15,17] [3,4,5,6,7,8,9,10,12,14,16,18,19,20,21] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,12,14,16,18,20] [4,6,8,10,11,13,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 18 [0,11] [0] [11] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 9 [12,14,16,18,20] [12,14,16,18] [20] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,12,14,16,18] [4,6,8,10,11,13,15,17,19,20] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16,17,18] [1,3,4,5,6,7,8,9,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 16 [0,11,20] [20] [0,11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,13,15,17,18] [1,3,4,5,6,7,8,9,10,12,14,16,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 14 [0,11,18,20] [20] [0,11,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,13,15,16,17,18] [1,3,4,5,6,7,8,9,10,12,14,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [12,14,16,18,20] [20] [12,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,20] [4,6,8,10,11,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 10 [0,14,16,18,20] [20] [0,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16,17,18] [1,3,4,5,6,7,8,9,10,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 12 [0,11,16,18,20] [20] [0,11,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,13,14,15,16,17,18] [1,3,4,5,6,7,8,9,10,12,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [10,11,12,14,16,18,20] [20] [10,11,12,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,20] [4,6,8,9,10,11,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 8 [0,11,12,14,16,18,20] [20] [0,11,12,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16,17,18] [1,3,4,5,6,7,8,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [8,9,10,11,12,14,16,18,20] [20] [8,9,10,11,12,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,20] [4,6,7,8,9,10,11,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 6 [0,9,10,11,12,14,16,18,20] [20] [0,9,10,11,12,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16,17,18] [1,3,4,5,6,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,14,16,18,20] [20] [0,7,8,9,10,11,12,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16,17,18] [1,3,4,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 16 [0,11] [0] [11] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 9 [12,14,16,18] [12,14,16] [18] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,12,14,16] [4,6,8,10,11,13,15,17,18,19,20] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16] [1,3,4,5,6,7,8,9,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 14 [0,11,18] [18] [0,11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,13,15,16] [1,3,4,5,6,7,8,9,10,12,14,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [12,14,16,18] [18] [12,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,18,19,20] [4,6,8,10,11,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 10 [0,14,16,18] [18] [0,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16] [1,3,4,5,6,7,8,9,10,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 12 [0,11,16,18] [18] [0,11,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,13,14,15,16] [1,3,4,5,6,7,8,9,10,12,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [10,11,12,14,16,18] [18] [10,11,12,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,18,19,20] [4,6,8,9,10,11,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 8 [0,11,12,14,16,18] [18] [0,11,12,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16] [1,3,4,5,6,7,8,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [8,9,10,11,12,14,16,18] [18] [8,9,10,11,12,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,18,19,20] [4,6,7,8,9,10,11,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 6 [0,9,10,11,12,14,16,18] [18] [0,9,10,11,12,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16] [1,3,4,5,6,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,14,16,18] [18] [0,7,8,9,10,11,12,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,11,12,13,14,15,16] [1,3,4,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 14 [0,11] [0] [11] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 9 [12,14,16] [12,14] [16] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,12,14] [4,6,8,10,11,13,15,16,17,18,19,20] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,11,12,13,14] [3,4,5,6,7,8,9,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [12,14,16] [16] [12,14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,16,17] [4,6,8,10,11,12,13,14,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 10 [0,14,16] [16] [0,14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,11,12,13,14] [3,4,5,6,7,8,9,10,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 12 [0,11,16] [16] [0,11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,11,13,14] [3,4,5,6,7,8,9,10,12,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [10,11,12,14,16] [16] [10,11,12,14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,16,17] [4,6,8,9,10,11,12,13,14,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 8 [0,11,12,14,16] [16] [0,11,12,14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,11,12,13,14] [3,4,5,6,7,8,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [8,9,10,11,12,14,16] [16] [8,9,10,11,12,14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,16,17] [4,6,7,8,9,10,11,12,13,14,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 6 [0,9,10,11,12,14,16] [16] [0,9,10,11,12,14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,11,12,13,14] [3,4,5,6,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,14,16] [16] [0,7,8,9,10,11,12,14] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,11,12,13,14] [3,4,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [12,14] [12] [14] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 1 [5,7,9,11] [5,7,9] [11] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,5,7,9,12,13,14,15,16,17,18,19,20] [2,3,4,6,8,10,11] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,2,3,5,7,9,12,14,16,18,20] [1,4,6,8,10,11,13,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,7,9,11] [5,7,9] [11] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,5,7,9,14,15,16,17,18,19,20] [2,3,4,6,8,10,11,12,13] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,2,3,5,7,9,14,16,18,20] [1,4,6,8,10,11,12,13,15,17,19,21] (by decide)
   intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,12,13,14,15,16,17,18,19,20] [4,6,8,10,11] (by decide)
  intro hK
  refine L_lib_30969.split hK 2 [13,15,17,19] [13] [15,17,19] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30969.split hK 12 [0,1,3,5,7,9,11,15,16,17,18,19,20,21] [1,3,5,7,9,11,21] [0,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,15,16,17,18,19,20] [1,3,4,5,6,7,8,9,10,11,12,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,15,16,17,18,19,20] [15,17,19] [0,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,16,18,20] [1,3,4,5,6,7,8,9,10,11,12,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,1,3,5,7,9,11,13,17,18,19,20,21] [1,3,5,7,9,11,21] [0,13,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,16,17,18,19,20] [1,3,4,5,6,7,8,9,10,11,12,14,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,13,17,18,19,20] [17,19] [0,13,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,16,18,20] [1,3,4,5,6,7,8,9,10,11,12,14,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,1,3,5,7,9,11,13,15,19,20,21] [1,3,5,7,9,11,21] [0,13,15,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,17,18,19,20] [1,3,4,5,6,7,8,9,10,11,12,14,16,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,13,15,19,20] [19] [0,13,15,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,17,18,20] [1,3,4,5,6,7,8,9,10,11,12,14,16,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 18 [0,1,3,5,7,9,11,13,15,17,21] [1,3,5,7,9,11,21] [0,13,15,17] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,17,19,20] [1,3,4,5,6,7,8,9,10,11,12,14,16,18,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 20 [1,3,5,7,9,11,13,15,17,19] [1,3,5,7,9,11] [13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,17,19,21] [1,3,4,5,6,7,8,9,10,11,12,14,16,18,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [0,1,2,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,21] [0,1,2,3,5,7,9] [4,6,8,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [4,6,8,10,14,15,16,17,18,19,20,21] [4,6,8,10] [14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,13,14,15,16,17,18,19,20] [3,4,5,6,7,8,9,10,11] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [14,15,16,17,18,19,20,21] [15,17,19,21] [14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,16,18,20] [1,3,4,5,6,7,8,9,10,11,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [0,1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,19,20,21] [0,1,2,3,5,7] [4,6,8,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [4,6,8,12,13,14,15,16,17,18,19,20,21] [4,6,8] [12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,13,14,15,16,17,18,19,20] [3,4,5,6,7,8,9] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [12,13,14,15,16,17,18,19,20,21] [15,17,19,21] [12,13,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,16,18,20] [1,3,4,5,6,7,8,9,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,1,3,5,7,9,13,14,15,16,17,18,19,20,21] [1,3,5,7,9,21] [0,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,15,16,17,18,19,20] [1,3,4,5,6,7,8,9,10,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,13,14,15,16,17,18,19,20] [15,17,19] [0,13,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,16,18,20] [1,3,4,5,6,7,8,9,10,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,19,20,21] [0,2] [1,3,4,5,6,7,8,9,10,11,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13] [1,3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,5,6,7,8,9,10,11,12,16,17,18,19,20,21] [5,7,9,11] [1,3,4,6,8,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13] [1,3,4,6,8,10,12,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,6,8,10,12,16,17,18,19,20,21] [6,8,10,12] [1,3,4,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,12,13] [1,3,4,5,7,9,11,14,15,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,16,17,18,19,20,21] [16,18,20] [1,3,4,17,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,16,18,20] [1,3,4,5,6,7,8,9,10,11,12,14,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,19,20,21] [0,2,13] [1,3,4,5,6,7,8,9,10,11,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15] [1,3,4,5,6,7,8,9,10,11,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,5,6,7,8,9,10,11,12,14,18,19,20,21] [5,7,9,11] [1,3,4,6,8,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15] [1,3,4,6,8,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,6,8,10,12,14,18,19,20,21] [6,8,10,12] [1,3,4,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,12,13,15] [1,3,4,5,7,9,11,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,14,18,19,20,21] [18,20] [1,3,4,14,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,18,20] [1,3,4,5,6,7,8,9,10,11,12,14,16,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,17,19,21] [17] [1,3,4,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,17,18,20] [1,3,4,5,6,7,8,9,10,11,12,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21] [0,2,13,15] [1,3,4,5,6,7,8,9,10,11,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,17] [1,3,4,5,6,7,8,9,10,11,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,5,6,7,8,9,10,11,12,14,16,20,21] [5,7,9,11] [1,3,4,6,8,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17] [1,3,4,6,8,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,6,8,10,12,14,16,20,21] [6,8,10,12] [1,3,4,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,12,13,15,17] [1,3,4,5,7,9,11,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,14,16,20,21] [20] [1,3,4,14,16,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,17,20] [1,3,4,5,6,7,8,9,10,11,12,14,16,18,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,19,21] [19] [1,3,4,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,19,20] [1,3,4,5,6,7,8,9,10,11,12,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,14,19,21] [19] [1,3,4,14,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,19,20] [1,3,4,5,6,7,8,9,10,11,12,14,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [0,2,13,15,17] [1,3,4,5,6,7,8,9,10,11,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,17,19] [1,3,4,5,6,7,8,9,10,11,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,5,6,7,8,9,10,11,12,14,16,18] [5,7,9,11] [1,3,4,6,8,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,19] [1,3,4,6,8,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,6,8,10,12,14,16,18] [6,8,10,12] [1,3,4,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,12,13,15,17,19] [1,3,4,5,7,9,11,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4,21] [21] [1,3,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,21] [1,3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,14,21] [21] [1,3,4,14] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,21] [1,3,4,5,6,7,8,9,10,11,12,14,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,14,16,21] [21] [1,3,4,14,16] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,15,17,21] [1,3,4,5,6,7,8,9,10,11,12,14,16,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13,15,17,19] [15,17,19] [3,4,5,7,9,11,13] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,15,16,17,18,19,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [0,1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3,5] [4,6,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7] [4,6,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [4,6,10,11,12,13,14,15,16,17,18,19,20,21] [4,6] [10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,13,14,15,16,17,18,19,20] [3,4,5,6,7] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [10,11,12,13,14,15,16,17,18,19,20,21] [15,17,19,21] [10,11,12,13,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,16,18,20] [1,3,4,5,6,7,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,1,3,5,7,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,7,21] [0,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,15,16,17,18,19,20] [1,3,4,5,6,7,8,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,11,12,13,14,15,16,17,18,19,20] [15,17,19] [0,11,12,13,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,16,18,20] [1,3,4,5,6,7,8,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [0,1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3] [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [4] [8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,13,14,15,16,17,18,19,20] [3,4,5] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [8,9,10,11,12,13,14,15,16,17,18,19,20,21] [15,17,19,21] [8,9,10,11,12,13,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,16,18,20] [1,3,4,5,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,1,3,5,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,21] [0,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,15,16,17,18,19,20] [1,3,4,5,6,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,9,10,11,12,13,14,15,16,17,18,19,20] [15,17,19] [0,9,10,11,12,13,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,16,18,20] [1,3,4,5,6,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,21] [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,15,16,17,18,19,20] [1,3,4,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [15,17,19] [0,7,8,9,10,11,12,13,14,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,13,14,16,18,20] [1,3,4,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [1,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,21] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [1,3,4] [1] [3,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 15 [1,3,4,14] [3,4,14] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,13] [3,4,5,6,7,8,9,10,11,12,14,15] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,3,4,14,16] [3,4,14,16] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,13] [3,4,5,6,7,8,9,10,11,12,14,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 19 [1,3,4,14,16,18] [3,4,14,16,18] [1] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,13] [3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,19] (by decide)
    intro hK
    refine L_lib_30969.split hK 20 [13,15,17,19] [15,17,19] [13] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13] [4,6,8,10,12,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,8,10,12,14,15,16,17,18,19,20] [3,5,7,9,11,13] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13] [2,4,6,8,10,12,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [3,5,7,9,11,13] [3,5,7,9,11] [13] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,13] [3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,14,16,18,20] [4,6,8,10,12,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6,8,10,12,14,15,16,17,18,19,20] [4,5,7,9,11,13] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,6,8,10,12,14,15,16,17,18,19,20] [2,3,4,5,7,9,11,13] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6,8,10,12,14,16,18,20] [7,9,11,13,15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,3,6,8,10,12,14,16,18,20] [1,4,5,7,9,11,13,15,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [3,4] [3] [4] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13] [3,5,7,9,11,13] [4] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,3,5,7,9,11,13] [1,2,4,6,8,10,12,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 20 [13,15,17,19] [15,17,19] [13] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13] [4,6,8,10,12,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 15 [1,3,4,14] [4,14] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13] [4,6,8,10,12,14,15] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,3,4,14,16] [4,14,16] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13] [4,6,8,10,12,14,15,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 18 [0,13,15,17] [15,17] [0,13] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13] [4,6,8,10,12,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 19 [1,3,4,14,16,18] [4,14,16,18] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13] [4,6,8,10,12,14,15,16,17,18,19] (by decide)
    intro hK
    refine L_lib_30969.split hK 16 [0,13,15,20] [15] [0,13,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13] [4,6,8,10,12,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [7,9,11,13,15,17,19] [15,17,19] [7,9,11,13] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,15,17,19,21] [4,5,6,7,8,9,10,11,12,13,14,16,18,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [4,5,7,9,11,13] [4] [5,7,9,11,13] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,3,5,7,9,11,13] [1,4,6,8,10,12,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,8,10,12,14,15,16,17,18,19,20] [3,5,7,9,11,13] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13] [2,4,6,8,10,12,14,15,16,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 15 [1,3] [1] [3] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 17 [1,3] [3] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,13,15] [3,4,5,6,7,8,9,10,11,12,14,16,17] (by decide)
     intro hK
     refine L_lib_30969.split hK 19 [1,3] [3] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,13,15] [3,4,5,6,7,8,9,10,11,12,14,16,17,18,19] (by decide)
     intro hK
     refine L_lib_30969.split hK 21 [3,5,7,9,11,13] [3,5,7,9,11] [13] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,13,15] [3,4,5,6,7,8,9,10,11,12,14,16,17,18,19,20,21] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,14,16,18,20] [4,6,8,10,12,13,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,3] [1] [3] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 19 [1,3] [3] [1] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,13,15,17] [3,4,5,6,7,8,9,10,11,12,14,16,18,19] (by decide)
     intro hK
     refine L_lib_30969.split hK 21 [3,5,7,9,11,13] [3,5,7,9,11] [13] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,13,15,17] [3,4,5,6,7,8,9,10,11,12,14,16,18,19,20,21] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,14,16,18,20] [4,6,8,10,12,13,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 18 [0,13] [0] [13] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 11 [14,16,18,20] [14,16,18] [20] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,14,16,18] [4,6,8,10,12,13,15,17,19,20] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,14,15,16,17,18] [1,3,4,5,6,7,8,9,10,11,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 16 [0,13,20] [20] [0,13] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,15,17,18] [1,3,4,5,6,7,8,9,10,11,12,14,16,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 11 [14,16,18,20] [20] [14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,20] [4,6,8,10,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 12 [0,16,18,20] [20] [0,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,14,15,16,17,18] [1,3,4,5,6,7,8,9,10,11,12,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 14 [0,13,18,20] [20] [0,13,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,15,16,17,18] [1,3,4,5,6,7,8,9,10,11,12,14,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [12,13,14,16,18,20] [20] [12,13,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,20] [4,6,8,10,11,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 10 [0,13,14,16,18,20] [20] [0,13,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,14,15,16,17,18] [1,3,4,5,6,7,8,9,10,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [10,11,12,13,14,16,18,20] [20] [10,11,12,13,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,20] [4,6,8,9,10,11,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 8 [0,11,12,13,14,16,18,20] [20] [0,11,12,13,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,14,15,16,17,18] [1,3,4,5,6,7,8,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [8,9,10,11,12,13,14,16,18,20] [20] [8,9,10,11,12,13,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,20] [4,6,7,8,9,10,11,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 6 [0,9,10,11,12,13,14,16,18,20] [20] [0,9,10,11,12,13,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,14,15,16,17,18] [1,3,4,5,6,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,13,14,16,18,20] [20] [0,7,8,9,10,11,12,13,14,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,14,15,16,17,18] [1,3,4,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 16 [0,13] [0] [13] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 11 [14,16,18] [14,16] [18] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,14,16] [4,6,8,10,12,13,15,17,18,19,20] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,14,15,16] [1,3,4,5,6,7,8,9,10,11,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 11 [14,16,18] [18] [14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,18,19,20] [4,6,8,10,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 12 [0,16,18] [18] [0,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,14,15,16] [1,3,4,5,6,7,8,9,10,11,12,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 14 [0,13,18] [18] [0,13] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,15,16] [1,3,4,5,6,7,8,9,10,11,12,14,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [12,13,14,16,18] [18] [12,13,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,18,19,20] [4,6,8,10,11,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 10 [0,13,14,16,18] [18] [0,13,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,14,15,16] [1,3,4,5,6,7,8,9,10,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [10,11,12,13,14,16,18] [18] [10,11,12,13,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,18,19,20] [4,6,8,9,10,11,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 8 [0,11,12,13,14,16,18] [18] [0,11,12,13,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,14,15,16] [1,3,4,5,6,7,8,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [8,9,10,11,12,13,14,16,18] [18] [8,9,10,11,12,13,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,18,19,20] [4,6,7,8,9,10,11,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 6 [0,9,10,11,12,13,14,16,18] [18] [0,9,10,11,12,13,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,14,15,16] [1,3,4,5,6,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,13,14,16,18] [18] [0,7,8,9,10,11,12,13,14,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,13,14,15,16] [1,3,4,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 11 [14,16] [14] [16] (by decide) (by decide) ?_ ?_
    ·intro hK
     refine L_lib_30969.split hK 1 [5,7,9,11,13] [5,7,9,11] [13] (by decide) (by decide) ?_ ?_
     ·intro hK
      exact L_lib_30969.leaf M h hK [0,1,5,7,9,11,14,15,16,17,18,19,20] [2,3,4,6,8,10,12,13] (by decide)
     intro hK
     exact L_lib_30969.leaf M h hK [0,2,3,5,7,9,11,14,16,18,20] [1,4,6,8,10,12,13,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,7,9,11,13] [5,7,9,11] [13] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,5,7,9,11,16,17,18,19,20] [2,3,4,6,8,10,12,13,14,15] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,2,3,5,7,9,11,16,18,20] [1,4,6,8,10,12,13,14,15,17,19,21] (by decide)
   intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,14,15,16,17,18,19,20] [4,6,8,10,12,13] (by decide)
  intro hK
  refine L_lib_30969.split hK 2 [15,17,19] [15] [17,19] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30969.split hK 14 [0,1,3,5,7,9,11,13,17,18,19,20,21] [1,3,5,7,9,11,13,21] [0,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,17,18,19,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,17,18,19,20] [17,19] [0,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,18,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,1,3,5,7,9,11,13,15,19,20,21] [1,3,5,7,9,11,13,21] [0,15,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,17,18,19,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,15,19,20] [19] [0,15,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,17,18,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 18 [0,1,3,5,7,9,11,13,15,17,21] [1,3,5,7,9,11,13,21] [0,15,17] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,17,19,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,18,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 20 [1,3,5,7,9,11,13,15,17,19] [1,3,5,7,9,11,13] [15,17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,17,19,21] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,18,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,19,20,21] [0,1,2,3,5,7,9,11] [4,6,8,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13] [4,6,8,10,12,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [4,6,8,10,12,16,17,18,19,20,21] [4,6,8,10,12] [16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,15,16,17,18,19,20] [3,4,5,6,7,8,9,10,11,12,13] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [16,17,18,19,20,21] [17,19,21] [16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,18,20] [1,3,4,5,6,7,8,9,10,11,12,13,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [0,1,2,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,21] [0,1,2,3,5,7,9] [4,6,8,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [4,6,8,10,14,15,16,17,18,19,20,21] [4,6,8,10] [14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,15,16,17,18,19,20] [3,4,5,6,7,8,9,10,11] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [14,15,16,17,18,19,20,21] [17,19,21] [14,15,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,18,20] [1,3,4,5,6,7,8,9,10,11,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,1,3,5,7,9,11,15,16,17,18,19,20,21] [1,3,5,7,9,11,21] [0,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,17,18,19,20] [1,3,4,5,6,7,8,9,10,11,12,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,15,16,17,18,19,20] [17,19] [0,15,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,18,20] [1,3,4,5,6,7,8,9,10,11,12,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,19,20,21] [0,2] [1,3,4,5,6,7,8,9,10,11,12,13,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,5,6,7,8,9,10,11,12,13,14,18,19,20,21] [5,7,9,11,13] [1,3,4,6,8,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15] [1,3,4,6,8,10,12,14,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,6,8,10,12,14,18,19,20,21] [6,8,10,12,14] [1,3,4,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,12,14,15] [1,3,4,5,7,9,11,13,16,17,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,18,19,20,21] [18,20] [1,3,4,19,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,18,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21] [0,2,15] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,17] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,5,6,7,8,9,10,11,12,13,14,16,20,21] [5,7,9,11,13] [1,3,4,6,8,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17] [1,3,4,6,8,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,6,8,10,12,14,16,20,21] [6,8,10,12,14] [1,3,4,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,12,14,15,17] [1,3,4,5,7,9,11,13,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,16,20,21] [20] [1,3,4,16,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,17,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,18,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,19,21] [19] [1,3,4,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,19,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [0,2,15,17] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,17,19] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,5,6,7,8,9,10,11,12,13,14,16,18] [5,7,9,11,13] [1,3,4,6,8,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,19] [1,3,4,6,8,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,6,8,10,12,14,16,18] [6,8,10,12,14] [1,3,4,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,12,14,15,17,19] [1,3,4,5,7,9,11,13,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [1,3,4,21] [21] [1,3,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,21] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,16,21] [21] [1,3,4,16] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,17,21] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [0,1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,19,20,21] [0,1,2,3,5,7] [4,6,8,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [4,6,8,12,13,14,15,16,17,18,19,20,21] [4,6,8] [12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,15,16,17,18,19,20] [3,4,5,6,7,8,9] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [12,13,14,15,16,17,18,19,20,21] [17,19,21] [12,13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,18,20] [1,3,4,5,6,7,8,9,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,1,3,5,7,9,13,14,15,16,17,18,19,20,21] [1,3,5,7,9,21] [0,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,17,18,19,20] [1,3,4,5,6,7,8,9,10,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,13,14,15,16,17,18,19,20] [17,19] [0,13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,18,20] [1,3,4,5,6,7,8,9,10,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13,15,17,19] [17,19] [3,4,5,7,9,11,13,15] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,17,18,19,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [0,1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3,5] [4,6,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7] [4,6,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [4,6,10,11,12,13,14,15,16,17,18,19,20,21] [4,6] [10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,15,16,17,18,19,20] [3,4,5,6,7] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [10,11,12,13,14,15,16,17,18,19,20,21] [17,19,21] [10,11,12,13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,18,20] [1,3,4,5,6,7,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,1,3,5,7,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,7,21] [0,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,17,18,19,20] [1,3,4,5,6,7,8,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,11,12,13,14,15,16,17,18,19,20] [17,19] [0,11,12,13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,18,20] [1,3,4,5,6,7,8,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [0,1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3] [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [4] [8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,15,16,17,18,19,20] [3,4,5] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [8,9,10,11,12,13,14,15,16,17,18,19,20,21] [17,19,21] [8,9,10,11,12,13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,18,20] [1,3,4,5,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,1,3,5,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,21] [0,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,17,18,19,20] [1,3,4,5,6,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,9,10,11,12,13,14,15,16,17,18,19,20] [17,19] [0,9,10,11,12,13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,18,20] [1,3,4,5,6,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,21] [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,17,18,19,20] [1,3,4,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [17,19] [0,7,8,9,10,11,12,13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16,18,20] [1,3,4,17,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [1,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,21] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [16,18,20] [16] [18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13,15] [3,5,7,9,11,13] [4,15] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,3,5,7,9,11,13,16,18,20] [1,2,4,6,8,10,12,14,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 15 [1,3,4] [4] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,16,17,18,19,20] [4,6,8,10,12,14,15] (by decide)
    intro hK
    refine L_lib_30969.split hK 16 [0,15,20] [0] [15,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,16] [4,6,8,10,12,14,15,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 18 [0,15,17] [0] [15,17] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,16,18] [4,6,8,10,12,14,15,17,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 16 [15,20] [20] [15] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,16,20] [4,6,8,10,12,14,15,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 14 [0,18,20] [18,20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,15,16] [1,3,4,5,6,7,8,9,10,11,12,13,14,17,18,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 12 [0,15,16,18,20] [15,16,18,20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,14] [4,6,8,10,12,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 10 [0,13,14,15,16,18,20] [13,14,15,16,18,20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,12] [4,6,8,10,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 8 [0,11,12,13,14,15,16,18,20] [11,12,13,14,15,16,18,20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,10] [4,6,8,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 6 [0,9,10,11,12,13,14,15,16,18,20] [9,10,11,12,13,14,15,16,18,20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,8] [4,6,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,13,14,15,16,18,20] [7,8,9,10,11,12,13,14,15,16,18,20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,6] [4,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 11 [14,15,16,18,20] [14] [15,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,14] [4,6,8,10,12,13,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 11 [15,16,18,20] [18,20] [15,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,18,19,20] [4,6,8,10,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [12,13,14,15,16,18,20] [12] [13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,12] [4,6,8,10,11,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [13,14,15,16,18,20] [13,14] [15,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,13,14] [4,6,8,10,11,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [15,16,18,20] [18,20] [15,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,18,19,20] [4,6,8,10,11,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [10,11,12,13,14,15,16,18,20] [10] [11,12,13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,10] [4,6,8,9,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [11,12,13,14,15,16,18,20] [11,12] [13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,11,12] [4,6,8,9,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [13,14,15,16,18,20] [13,14] [15,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,13,14] [4,6,8,9,10,11,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [15,16,18,20] [18,20] [15,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,18,19,20] [4,6,8,9,10,11,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [8,9,10,11,12,13,14,15,16,18,20] [8] [9,10,11,12,13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,8] [4,6,7,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [9,10,11,12,13,14,15,16,18,20] [9,10] [11,12,13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,9,10] [4,6,7,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [11,12,13,14,15,16,18,20] [11,12] [13,14,15,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,11,12] [4,6,7,8,9,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [13,14,15,16,18,20] [13,14] [15,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,13,14] [4,6,7,8,9,10,11,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [15,16,18,20] [18,20] [15,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,18,19,20] [4,6,7,8,9,10,11,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [4,6,8,10,12,14,15,17,19] [5,7,9,11,13,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,3,5,7,9,11,13,16,18,20] [1,4,6,8,10,12,14,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,7,9,11,13,16,18,20] [7] [5,9,11,13,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,7,8] [2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,9,11,13,16,18,20] [9] [5,11,13,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,9,10] [2,3,4,5,6,7,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,11,13,16,18,20] [11] [5,13,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,11,12] [2,3,4,5,6,7,8,9,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,13,16,18,20] [13] [5,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,13,14] [2,3,4,5,6,7,8,9,10,11,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,16,18,20] [18,20] [5,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,18,19,20] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6] [7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,6] [4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [7,8,9,10,11,12,13,14,15,16,17,18,19,20] [7,8] [9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,7,8] [4,5,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [9,10,11,12,13,14,15,16,17,18,19,20] [9,10] [11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,9,10] [4,5,6,7,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [11,12,13,14,15,16,17,18,19,20] [11,12] [13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,11,12] [4,5,6,7,8,9,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [13,14,15,16,17,18,19,20] [13,14] [15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,13,14] [4,5,6,7,8,9,10,11,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [15,16,17,18,19,20] [17,18,19,20] [15,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,17,18,19,20] [4,5,6,7,8,9,10,11,12,13,14,15,16] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,3,4,16] [4] [1,3,16] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,16,18,19,20] [4,6,8,10,12,14,15,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 19 [1,3,4,16,18] [4] [1,3,16,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,16,18,20] [4,6,8,10,12,14,15,17,19] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,8,10,12,14,15,17,19] [3,5,7,9,11,13,16,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,16,18,20] [2,4,6,8,10,12,14,15,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 15 [1,3] [1] [3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,15] [3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,1,5,7,9,11,13,16,17,18,19,20] [2,3,4,6,8,10,12,14,15] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,15,20] [0,15] [20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,15,16] [1,3,4,5,6,7,8,9,10,11,12,13,17,18,19,20,21] (by decide)
   intro hK
   exact L_lib_30969.leaf M h hK [0,2,15,17,18] [1,3,4,5,6,7,8,9,10,11,12,13,14,16,19,20,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 2 [17,19] [17] [19] (by decide) (by decide) ?_ ?_
  ·intro hK
   refine L_lib_30969.split hK 16 [0,1,3,5,7,9,11,13,15,19,20,21] [1,3,5,7,9,11,13,15,21] [0,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,19,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 16 [0,19,20] [19] [0,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 18 [0,1,3,5,7,9,11,13,15,17,21] [1,3,5,7,9,11,13,15,21] [0,17] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,19,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 20 [1,3,5,7,9,11,13,15,17,19] [1,3,5,7,9,11,13,15] [17,19] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,19,21] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,19,20,21] [0,1,2,3,5,7,9,11,13] [4,6,8,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15] [4,6,8,10,12,14,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [4,6,8,10,12,14,18,19,20,21] [4,6,8,10,12,14] [18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,17,18,19,20] [3,4,5,6,7,8,9,10,11,12,13,14,15] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [18,19,20,21] [19,21] [18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,19,20,21] [0,1,2,3,5,7,9,11] [4,6,8,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13] [4,6,8,10,12,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [4,6,8,10,12,16,17,18,19,20,21] [4,6,8,10,12] [16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,17,18,19,20] [3,4,5,6,7,8,9,10,11,12,13] (by decide)
   intro hK
   refine L_lib_30969.split hK 13 [16,17,18,19,20,21] [19,21] [16,17,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,5,6,7,8,9,10,11,12,13,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,1,3,5,7,9,11,13,17,18,19,20,21] [1,3,5,7,9,11,13,21] [0,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,19,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 14 [0,17,18,19,20] [19] [0,17,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21] [0,2] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21] [5,7,9,11,13,15] [1,3,4,6,8,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17] [1,3,4,6,8,10,12,14,16,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,6,8,10,12,14,16,20,21] [6,8,10,12,14,16] [1,3,4,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,12,14,16,17] [1,3,4,5,7,9,11,13,15,18,19,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,20,21] [20] [1,3,4,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [0,2,17] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,19] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18] [5,7,9,11,13,15] [1,3,4,6,8,10,12,14,16,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,19] [1,3,4,6,8,10,12,14,16,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 19 [1,3,4,6,8,10,12,14,16,18] [6,8,10,12,14,16] [1,3,4,18] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,6,8,10,12,14,16,17,19] [1,3,4,5,7,9,11,13,15,18,20,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 17 [1,3,4,21] [21] [1,3,4] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,21] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [0,1,2,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,21] [0,1,2,3,5,7,9] [4,6,8,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [4,6,8,10,14,15,16,17,18,19,20,21] [4,6,8,10] [14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,17,18,19,20] [3,4,5,6,7,8,9,10,11] (by decide)
   intro hK
   refine L_lib_30969.split hK 11 [14,15,16,17,18,19,20,21] [19,21] [14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,5,6,7,8,9,10,11,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,1,3,5,7,9,11,15,16,17,18,19,20,21] [1,3,5,7,9,11,21] [0,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,19,20] [1,3,4,5,6,7,8,9,10,11,12,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 12 [0,15,16,17,18,19,20] [19] [0,15,16,17,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,5,6,7,8,9,10,11,12,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [0,1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,19,20,21] [0,1,2,3,5,7] [4,6,8,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [4,6,8,12,13,14,15,16,17,18,19,20,21] [4,6,8] [12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,17,18,19,20] [3,4,5,6,7,8,9] (by decide)
   intro hK
   refine L_lib_30969.split hK 9 [12,13,14,15,16,17,18,19,20,21] [19,21] [12,13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,5,6,7,8,9,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,1,3,5,7,9,13,14,15,16,17,18,19,20,21] [1,3,5,7,9,21] [0,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,19,20] [1,3,4,5,6,7,8,9,10,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 10 [0,13,14,15,16,17,18,19,20] [19] [0,13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,5,6,7,8,9,10,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13,15,17,19] [19] [3,4,5,7,9,11,13,15,17] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,19,20] [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [0,1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3,5] [4,6,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5,7] [4,6,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [4,6,10,11,12,13,14,15,16,17,18,19,20,21] [4,6] [10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,17,18,19,20] [3,4,5,6,7] (by decide)
   intro hK
   refine L_lib_30969.split hK 7 [10,11,12,13,14,15,16,17,18,19,20,21] [19,21] [10,11,12,13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,5,6,7,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,1,3,5,7,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,7,21] [0,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,19,20] [1,3,4,5,6,7,8,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 8 [0,11,12,13,14,15,16,17,18,19,20] [19] [0,11,12,13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,5,6,7,8,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [0,1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3] [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [4] [8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,17,18,19,20] [3,4,5] (by decide)
   intro hK
   refine L_lib_30969.split hK 5 [8,9,10,11,12,13,14,15,16,17,18,19,20,21] [19,21] [8,9,10,11,12,13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,5,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,1,3,5,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,21] [0,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,19,20] [1,3,4,5,6,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 6 [0,9,10,11,12,13,14,15,16,17,18,19,20] [19] [0,9,10,11,12,13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,5,6,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,21] [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,19,20] [1,3,4,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [19] [0,7,8,9,10,11,12,13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,2,17,18,20] [1,3,4,19,21] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [1,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,2,3,21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
   ·intro hK
    exact L_lib_30969.leaf M h hK [0,1,21] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
   intro hK
   refine L_lib_30969.split hK 15 [18,20] [18] [20] (by decide) (by decide) ?_ ?_
   ·intro hK
    refine L_lib_30969.split hK 18 [0,17] [0] [17] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15,18] [4,6,8,10,12,14,16,17,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 16 [0,20] [20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,17,18] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,19,20,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 14 [0,17,18,20] [17,18,20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15,16] [4,6,8,10,12,14,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 12 [0,15,16,17,18,20] [15,16,17,18,20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,14] [4,6,8,10,12,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 10 [0,13,14,15,16,17,18,20] [13,14,15,16,17,18,20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,12] [4,6,8,10,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 8 [0,11,12,13,14,15,16,17,18,20] [11,12,13,14,15,16,17,18,20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,10] [4,6,8,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 6 [0,9,10,11,12,13,14,15,16,17,18,20] [9,10,11,12,13,14,15,16,17,18,20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,8] [4,6,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,13,14,15,16,17,18,20] [7,8,9,10,11,12,13,14,15,16,17,18,20] [0] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,6] [4,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13,15,17] [3,5,7,9,11,13,15] [4,17] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,3,5,7,9,11,13,15,18,20] [1,2,4,6,8,10,12,14,16,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 13 [16,17,18,20] [16] [17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,16] [4,6,8,10,12,14,15,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 13 [17,18,20] [20] [17,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,20] [4,6,8,10,12,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 11 [14,15,16,17,18,20] [14] [15,16,17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,14] [4,6,8,10,12,13,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 11 [15,16,17,18,20] [15,16] [17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,15,16] [4,6,8,10,12,13,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 11 [17,18,20] [20] [17,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,20] [4,6,8,10,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [12,13,14,15,16,17,18,20] [12] [13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,12] [4,6,8,10,11,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [13,14,15,16,17,18,20] [13,14] [15,16,17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,13,14] [4,6,8,10,11,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [15,16,17,18,20] [15,16] [17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,15,16] [4,6,8,10,11,12,13,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 9 [17,18,20] [20] [17,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,20] [4,6,8,10,11,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [10,11,12,13,14,15,16,17,18,20] [10] [11,12,13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,10] [4,6,8,9,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [11,12,13,14,15,16,17,18,20] [11,12] [13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,11,12] [4,6,8,9,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [13,14,15,16,17,18,20] [13,14] [15,16,17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,13,14] [4,6,8,9,10,11,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [15,16,17,18,20] [15,16] [17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,15,16] [4,6,8,9,10,11,12,13,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 7 [17,18,20] [20] [17,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,20] [4,6,8,9,10,11,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [8,9,10,11,12,13,14,15,16,17,18,20] [8] [9,10,11,12,13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,8] [4,6,7,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [9,10,11,12,13,14,15,16,17,18,20] [9,10] [11,12,13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,9,10] [4,6,7,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [11,12,13,14,15,16,17,18,20] [11,12] [13,14,15,16,17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,11,12] [4,6,7,8,9,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [13,14,15,16,17,18,20] [13,14] [15,16,17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,13,14] [4,6,7,8,9,10,11,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [15,16,17,18,20] [15,16] [17,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,15,16] [4,6,7,8,9,10,11,12,13,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 5 [17,18,20] [20] [17,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,20] [4,6,7,8,9,10,11,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [4,6,8,10,12,14,16,17,19] [5,7,9,11,13,15,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,2,3,5,7,9,11,13,15,18,20] [1,4,6,8,10,12,14,16,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,7,9,11,13,15,18,20] [7] [5,9,11,13,15,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,7,8] [2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,9,11,13,15,18,20] [9] [5,11,13,15,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,9,10] [2,3,4,5,6,7,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,11,13,15,18,20] [11] [5,13,15,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,11,12] [2,3,4,5,6,7,8,9,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,13,15,18,20] [13] [5,15,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,13,14] [2,3,4,5,6,7,8,9,10,11,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,15,18,20] [15] [5,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,15,16] [2,3,4,5,6,7,8,9,10,11,12,13,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 1 [5,18,20] [20] [5,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,20] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [6] [7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,6] [4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [7,8,9,10,11,12,13,14,15,16,17,18,19,20] [7,8] [9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,7,8] [4,5,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [9,10,11,12,13,14,15,16,17,18,19,20] [9,10] [11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,9,10] [4,5,6,7,11,12,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [11,12,13,14,15,16,17,18,19,20] [11,12] [13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,11,12] [4,5,6,7,8,9,13,14,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [13,14,15,16,17,18,19,20] [13,14] [15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,13,14] [4,5,6,7,8,9,10,11,15,16,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [15,16,17,18,19,20] [15,16] [17,18,19,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,15,16] [4,5,6,7,8,9,10,11,12,13,17,18,19,20] (by decide)
    intro hK
    refine L_lib_30969.split hK 3 [17,18,19,20] [19,20] [17,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,19,20] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,3,4] [4] [1,3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15,18,19,20] [4,6,8,10,12,14,16,17] (by decide)
    intro hK
    refine L_lib_30969.split hK 19 [1,3,4,18] [4] [1,3,18] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15,18,20] [4,6,8,10,12,14,16,17,19] (by decide)
    intro hK
    refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,8,10,12,14,16,17,19] [3,5,7,9,11,13,15,18,20] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15,18,20] [2,4,6,8,10,12,14,16,17,19,21] (by decide)
    intro hK
    refine L_lib_30969.split hK 17 [1,3] [1] [3] (by decide) (by decide) ?_ ?_
    ·intro hK
     exact L_lib_30969.leaf M h hK [0,1,2,17] [3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21] (by decide)
    intro hK
    exact L_lib_30969.leaf M h hK [0,1,5,7,9,11,13,15,18,19,20] [2,3,4,6,8,10,12,14,16,17] (by decide)
   intro hK
   exact L_lib_30969.leaf M h hK [0,2,17,18] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 18 [0,1,3,5,7,9,11,13,15,17,21] [1,3,5,7,9,11,13,15,17,21] [0] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,19,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 20 [1,3,5,7,9,11,13,15,17,19] [1,3,5,7,9,11,13,15,17] [19] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,19,21] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 16 [0,1,3,5,7,9,11,13,15,19,20,21] [1,3,5,7,9,11,13,15,21] [0,19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,19,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 16 [0,19,20] [19,20] [0] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15,17,18] [4,6,8,10,12,14,16,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 14 [0,1,3,5,7,9,11,13,17,18,19,20,21] [1,3,5,7,9,11,13,21] [0,17,18,19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,19,20] [1,3,4,5,6,7,8,9,10,11,12,13,14,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 14 [0,17,18,19,20] [17,18,19,20] [0] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15,16] [4,6,8,10,12,14,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 12 [0,1,3,5,7,9,11,15,16,17,18,19,20,21] [1,3,5,7,9,11,21] [0,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,19,20] [1,3,4,5,6,7,8,9,10,11,12,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 12 [0,15,16,17,18,19,20] [15,16,17,18,19,20] [0] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,14] [4,6,8,10,12,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 10 [0,1,3,5,7,9,13,14,15,16,17,18,19,20,21] [1,3,5,7,9,21] [0,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,19,20] [1,3,4,5,6,7,8,9,10,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 10 [0,13,14,15,16,17,18,19,20] [13,14,15,16,17,18,19,20] [0] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,12] [4,6,8,10,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 8 [0,1,3,5,7,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,7,21] [0,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,19,20] [1,3,4,5,6,7,8,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 8 [0,11,12,13,14,15,16,17,18,19,20] [11,12,13,14,15,16,17,18,19,20] [0] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,10] [4,6,8,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 6 [0,1,3,5,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,5,21] [0,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,19,20] [1,3,4,5,6,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 6 [0,9,10,11,12,13,14,15,16,17,18,19,20] [9,10,11,12,13,14,15,16,17,18,19,20] [0] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,8] [4,6,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 4 [0,1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1,3,21] [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,19,20] [1,3,4,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 4 [0,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [7,8,9,10,11,12,13,14,15,16,17,18,19,20] [0] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,6] [4,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21] [0,1,2,3,5,7,9,11,13,15] [4,6,8,10,12,14,16,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15,17] [4,6,8,10,12,14,16,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 17 [4,6,8,10,12,14,16,20,21] [4,6,8,10,12,14,16] [20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,19,20] [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] (by decide)
  intro hK
  refine L_lib_30969.split hK 17 [20,21] [21] [20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15,17,21] [4,6,8,10,12,14,16,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 0 [3,4,5,7,9,11,13,15,17,19] [3,5,7,9,11,13,15,17] [4,19] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,3,5,7,9,11,13,15,17,20] [1,2,4,6,8,10,12,14,16,18,19,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,19,20,21] [0,1,2,3,5,7,9,11,13] [4,6,8,10,12,14,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15] [4,6,8,10,12,14,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 15 [4,6,8,10,12,14,18,19,20,21] [4,6,8,10,12,14] [18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,19,20] [3,4,5,6,7,8,9,10,11,12,13,14,15] (by decide)
  intro hK
  refine L_lib_30969.split hK 15 [18,19,20,21] [18] [19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15,18] [4,6,8,10,12,14,16,17,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 15 [19,20,21] [21] [19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15,21] [4,6,8,10,12,14,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 13 [0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,19,20,21] [0,1,2,3,5,7,9,11] [4,6,8,10,12,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13] [4,6,8,10,12,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 13 [4,6,8,10,12,16,17,18,19,20,21] [4,6,8,10,12] [16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,19,20] [3,4,5,6,7,8,9,10,11,12,13] (by decide)
  intro hK
  refine L_lib_30969.split hK 13 [16,17,18,19,20,21] [16] [17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,16] [4,6,8,10,12,14,15,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 13 [17,18,19,20,21] [17,18] [19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,17,18] [4,6,8,10,12,14,15,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 13 [19,20,21] [21] [19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,21] [4,6,8,10,12,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 11 [0,1,2,3,4,5,6,7,8,9,10,14,15,16,17,18,19,20,21] [0,1,2,3,5,7,9] [4,6,8,10,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11] [4,6,8,10,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 11 [4,6,8,10,14,15,16,17,18,19,20,21] [4,6,8,10] [14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,19,20] [3,4,5,6,7,8,9,10,11] (by decide)
  intro hK
  refine L_lib_30969.split hK 11 [14,15,16,17,18,19,20,21] [14] [15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,14] [4,6,8,10,12,13,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 11 [15,16,17,18,19,20,21] [15,16] [17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,15,16] [4,6,8,10,12,13,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 11 [17,18,19,20,21] [17,18] [19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,17,18] [4,6,8,10,12,13,14,15,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 11 [19,20,21] [21] [19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,21] [4,6,8,10,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 9 [0,1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,19,20,21] [0,1,2,3,5,7] [4,6,8,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9] [4,6,8,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 9 [4,6,8,12,13,14,15,16,17,18,19,20,21] [4,6,8] [12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,19,20] [3,4,5,6,7,8,9] (by decide)
  intro hK
  refine L_lib_30969.split hK 9 [12,13,14,15,16,17,18,19,20,21] [12] [13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,12] [4,6,8,10,11,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 9 [13,14,15,16,17,18,19,20,21] [13,14] [15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,13,14] [4,6,8,10,11,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 9 [15,16,17,18,19,20,21] [15,16] [17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,15,16] [4,6,8,10,11,12,13,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 9 [17,18,19,20,21] [17,18] [19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,17,18] [4,6,8,10,11,12,13,14,15,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 9 [19,20,21] [21] [19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,21] [4,6,8,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 7 [0,1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3,5] [4,6,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7] [4,6,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 7 [4,6,10,11,12,13,14,15,16,17,18,19,20,21] [4,6] [10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,19,20] [3,4,5,6,7] (by decide)
  intro hK
  refine L_lib_30969.split hK 7 [10,11,12,13,14,15,16,17,18,19,20,21] [10] [11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,10] [4,6,8,9,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 7 [11,12,13,14,15,16,17,18,19,20,21] [11,12] [13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,11,12] [4,6,8,9,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 7 [13,14,15,16,17,18,19,20,21] [13,14] [15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,13,14] [4,6,8,9,10,11,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 7 [15,16,17,18,19,20,21] [15,16] [17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,15,16] [4,6,8,9,10,11,12,13,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 7 [17,18,19,20,21] [17,18] [19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,17,18] [4,6,8,9,10,11,12,13,14,15,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 7 [19,20,21] [21] [19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,21] [4,6,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 5 [0,1,2,3,4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [0,1,2,3] [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5] [4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 5 [4,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [4] [8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,19,20] [3,4,5] (by decide)
  intro hK
  refine L_lib_30969.split hK 5 [8,9,10,11,12,13,14,15,16,17,18,19,20,21] [8] [9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,8] [4,6,7,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 5 [9,10,11,12,13,14,15,16,17,18,19,20,21] [9,10] [11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,9,10] [4,6,7,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 5 [11,12,13,14,15,16,17,18,19,20,21] [11,12] [13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,11,12] [4,6,7,8,9,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 5 [13,14,15,16,17,18,19,20,21] [13,14] [15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,13,14] [4,6,7,8,9,10,11,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 5 [15,16,17,18,19,20,21] [15,16] [17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,15,16] [4,6,7,8,9,10,11,12,13,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 5 [17,18,19,20,21] [17,18] [19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,17,18] [4,6,7,8,9,10,11,12,13,14,15,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 5 [19,20,21] [21] [19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,21] [4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 1 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [4,6,8,10,12,14,16,18,19,21] [5,7,9,11,13,15,17,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,3,5,7,9,11,13,15,17,20] [1,4,6,8,10,12,14,16,18,19,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 1 [5,7,9,11,13,15,17,20] [7] [5,9,11,13,15,17,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,7,8] [2,3,4,5,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 1 [5,9,11,13,15,17,20] [9] [5,11,13,15,17,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,9,10] [2,3,4,5,6,7,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 1 [5,11,13,15,17,20] [11] [5,13,15,17,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,11,12] [2,3,4,5,6,7,8,9,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 1 [5,13,15,17,20] [13] [5,15,17,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,13,14] [2,3,4,5,6,7,8,9,10,11,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 1 [5,15,17,20] [15] [5,17,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,15,16] [2,3,4,5,6,7,8,9,10,11,12,13,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 1 [5,17,20] [17] [5,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,17,18] [2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 3 [1,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [1] [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 3 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [6] [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,6] [4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 3 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [7,8] [9,10,11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,7,8] [4,5,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 3 [9,10,11,12,13,14,15,16,17,18,19,20,21] [9,10] [11,12,13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,9,10] [4,5,6,7,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 3 [11,12,13,14,15,16,17,18,19,20,21] [11,12] [13,14,15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,11,12] [4,5,6,7,8,9,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 3 [13,14,15,16,17,18,19,20,21] [13,14] [15,16,17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,13,14] [4,5,6,7,8,9,10,11,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 3 [15,16,17,18,19,20,21] [15,16] [17,18,19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,15,16] [4,5,6,7,8,9,10,11,12,13,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 3 [17,18,19,20,21] [17,18] [19,20,21] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,17,18] [4,5,6,7,8,9,10,11,12,13,14,15,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 3 [19,20,21] [21] [19,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,21] [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] (by decide)
  intro hK
  refine L_lib_30969.split hK 19 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [0,2] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,19] [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 19 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [4,6,8,10,12,14,16,18] [1,3,5,7,9,11,13,15,17] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,3,5,7,9,11,13,15,17,20] [4,6,8,10,12,14,16,18,19] (by decide)
  intro hK
  refine L_lib_30969.split hK 19 [1,3,5,7,9,11,13,15,17] [5,7,9,11,13,15,17] [1,3] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,2,5,7,9,11,13,15,17,19] [1,3,4,6,8,10,12,14,16,18,20,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 21 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] [2,4,6,8,10,12,14,16,18,19] [3,5,7,9,11,13,15,17,20] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,3,5,7,9,11,13,15,17,20] [2,4,6,8,10,12,14,16,18,19,21] (by decide)
  intro hK
  refine L_lib_30969.split hK 19 [1,3] [1] [3] (by decide) (by decide) ?_ ?_
  ·intro hK
   exact L_lib_30969.leaf M h hK [0,1,2,19] [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21] (by decide)
  intro hK
  exact L_lib_30969.leaf M h hK [0,1,5,7,9,11,13,15,17,20] [2,3,4,6,8,10,12,14,16,18,19] (by decide)
