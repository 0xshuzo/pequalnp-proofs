import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28960


def Arcs (M : List (List ℕ)) : List ℕ → List ℕ → Prop
  | v :: l, w :: s => w ∈ M.getD v [] ∧ Arcs M l s
  | _, _ => True

theorem arcs_ok (M : List (List ℕ)) (S : List ℕ) : ∀ (l s : List ℕ), Arcs M l s →
    l.length = s.length → (∀ w ∈ s, w ∈ S) → ∀ v ∈ l, ∃ w ∈ S, w ∈ M.getD v []
  | [], _, _, _, _, v, hv => by cases hv
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | a :: l, b :: s, h, hl, hs, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨b, hs b List.mem_cons_self, h.1⟩
    · exact arcs_ok M S l s h.2 (by simpa using hl) (fun w hw => hs w (List.mem_cons_of_mem _ hw)) v hv

theorem extra (L K : List ℕ) (hK : K.length = 2) (hc : 3 ≤ L.toFinset.card) :
    ∃ w ∈ L, w ∉ K := by
  by_contra h
  push Not at h
  have hs : L.toFinset ⊆ K.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact h x hx
  have h1 := Finset.card_le_card hs
  have h2 := List.toFinset_card_le K
  omega

theorem walkA (M : List (List ℕ)) (LA : List ℕ) (a : ℕ) (ha : a ∈ LA)
    (hA : ∀ v ∈ LA, ∃ w ∈ LA, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) ∧ ∀ i, p i ∈ LA := by
  choose f hf1 hf2 using hA
  let g : {v // v ∈ LA} → {v // v ∈ LA} := fun x => ⟨f x.1 x.2, hf1 x.1 x.2⟩
  refine ⟨fun i => (g^[i] ⟨a, ha⟩).1, rfl, ?_, fun i => (g^[i] ⟨a, ha⟩).2⟩
  intro i
  show (g^[i+1] ⟨a, ha⟩).1 ∈ _
  rw [Function.iterate_succ_apply']
  exact hf2 _ _

theorem key (M : List (List ℕ)) (LA LB sa sb : List ℕ)
    (h : 3 ∈ LA ∧ 6 ∈ LB ∧ (∀ v ∈ LA, v ∉ LB) ∧ LA.length = sa.length ∧ LB.length = sb.length ∧
      (∀ w ∈ sa, w ∈ LA) ∧ (∀ w ∈ sb, w ∈ LB))
    (ha : Arcs M LA sa) (hb : Arcs M LB sb) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨h3, h5, hd, hla, hlb, hsa, hsb⟩ := h
  obtain ⟨p, hp0, hp1, hp2⟩ := walkA M LA 3 h3 (arcs_ok M LA LA sa ha hla hsa)
  obtain ⟨q, hq0, hq1, hq2⟩ := walkA M LB 6 h5 (arcs_ok M LB LB sb hb hlb hsb)
  refine ⟨p, q, hp0, hq0, fun i => ⟨hp1 i, hq1 i⟩, ?_⟩
  intro i j h
  exact hd _ (hp2 i) (h ▸ hq2 j)

end PEqualNP.Outside.L_lib_28960

set_option maxHeartbeats 20000000 in
open PEqualNP.Outside.L_lib_28960 in
theorem PEqualNP.Outside.L_lib_28960 : let N : List (List ℕ) := [[5, 6], [2, 3], [3, 7], [4, 8], [0, 9], [1, 2, 6], [1, 2], [3, 4], [0, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen hM
  have n0_5 : 5 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 5 (by simp [N])
  have n0_6 : 6 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 6 (by simp [N])
  have n1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by simp [N])
  have n1_3 : 3 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 3 (by simp [N])
  have n2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by simp [N])
  have n2_7 : 7 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 7 (by simp [N])
  have n3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by simp [N])
  have n3_8 : 8 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 8 (by simp [N])
  have n4_0 : 0 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 0 (by simp [N])
  have n4_9 : 9 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 9 (by simp [N])
  have n5_1 : 1 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 1 (by simp [N])
  have n5_2 : 2 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 2 (by simp [N])
  have n5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by simp [N])
  have n6_1 : 1 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 1 (by simp [N])
  have n6_2 : 2 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 2 (by simp [N])
  have n7_3 : 3 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 3 (by simp [N])
  have n7_4 : 4 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 4 (by simp [N])
  have n8_0 : 0 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 0 (by simp [N])
  have n8_4 : 4 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 4 (by simp [N])
  have n9_0 : 0 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 0 (by simp [N])
  have n9_1 : 1 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 1 (by simp [N])
  obtain ⟨w0, e0, x0⟩ := extra (M.getD 0 []) (N.getD 0 []) (by simp [N]) (hM 0 (by norm_num)).2.2
  have c0 : w0 = 1 ∨ w0 = 2 ∨ w0 = 3 ∨ w0 = 4 ∨ w0 = 7 ∨ w0 = 8 ∨ w0 = 9 := by
    have := (hM 0 (by norm_num)).2.1 w0 e0
    simp [N] at x0
    omega
  obtain ⟨w1, e1, x1⟩ := extra (M.getD 1 []) (N.getD 1 []) (by simp [N]) (hM 1 (by norm_num)).2.2
  have c1 : w1 = 0 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 7 ∨ w1 = 8 ∨ w1 = 9 := by
    have := (hM 1 (by norm_num)).2.1 w1 e1
    simp [N] at x1
    omega
  obtain ⟨w2, e2, x2⟩ := extra (M.getD 2 []) (N.getD 2 []) (by simp [N]) (hM 2 (by norm_num)).2.2
  have c2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 8 ∨ w2 = 9 := by
    have := (hM 2 (by norm_num)).2.1 w2 e2
    simp [N] at x2
    omega
  obtain ⟨w3, e3, x3⟩ := extra (M.getD 3 []) (N.getD 3 []) (by simp [N]) (hM 3 (by norm_num)).2.2
  have c3 : w3 = 0 ∨ w3 = 1 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 9 := by
    have := (hM 3 (by norm_num)).2.1 w3 e3
    simp [N] at x3
    omega
  obtain ⟨w4, e4, x4⟩ := extra (M.getD 4 []) (N.getD 4 []) (by simp [N]) (hM 4 (by norm_num)).2.2
  have c4 : w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 := by
    have := (hM 4 (by norm_num)).2.1 w4 e4
    simp [N] at x4
    omega
  obtain ⟨w6, e6, x6⟩ := extra (M.getD 6 []) (N.getD 6 []) (by simp [N]) (hM 6 (by norm_num)).2.2
  have c6 : w6 = 0 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 := by
    have := (hM 6 (by norm_num)).2.1 w6 e6
    simp [N] at x6
    omega
  obtain ⟨w7, e7, x7⟩ := extra (M.getD 7 []) (N.getD 7 []) (by simp [N]) (hM 7 (by norm_num)).2.2
  have c7 : w7 = 0 ∨ w7 = 1 ∨ w7 = 2 ∨ w7 = 5 ∨ w7 = 6 ∨ w7 = 8 ∨ w7 = 9 := by
    have := (hM 7 (by norm_num)).2.1 w7 e7
    simp [N] at x7
    omega
  obtain ⟨w8, e8, x8⟩ := extra (M.getD 8 []) (N.getD 8 []) (by simp [N]) (hM 8 (by norm_num)).2.2
  have c8 : w8 = 1 ∨ w8 = 2 ∨ w8 = 3 ∨ w8 = 5 ∨ w8 = 6 ∨ w8 = 7 ∨ w8 = 9 := by
    have := (hM 8 (by norm_num)).2.1 w8 e8
    simp [N] at x8
    omega
  obtain ⟨w9, e9, x9⟩ := extra (M.getD 9 []) (N.getD 9 []) (by simp [N]) (hM 9 (by norm_num)).2.2
  have c9 : w9 = 2 ∨ w9 = 3 ∨ w9 = 4 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 := by
    have := (hM 9 (by norm_num)).2.1 w9 e9
    simp [N] at x9
    omega
  rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key M [3,1,4,9] [6,0,2,7] [4,3,9,1] [2,6,7,0] (by decide) ⟨n3_4, n1_3, n4_9, n9_1, trivial⟩ ⟨n6_2, n0_6, n2_7, e7, trivial⟩
  · rcases c9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key M [3,0,1,5,8] [6,2,4,7,9] [8,5,3,1,0] [2,7,9,4,2] (by decide) ⟨n3_8, n0_5, n1_3, n5_1, n8_0, trivial⟩ ⟨n6_2, n2_7, n4_9, n7_4, e9, trivial⟩
    · exact key M [3,4,9] [6,1,2,7] [4,9,3] [1,2,7,1] (by decide) ⟨n3_4, n4_9, e9, trivial⟩ ⟨n6_1, n1_2, n2_7, e7, trivial⟩
    · exact key M [3,0,1,5,8] [6,2,4,7,9] [8,5,3,1,0] [2,7,9,4,4] (by decide) ⟨n3_8, n0_5, n1_3, n5_1, n8_0, trivial⟩ ⟨n6_2, n2_7, n4_9, n7_4, e9, trivial⟩
    · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key M [3,2,4,5,9] [6,0,1] [4,3,9,2,5] [1,6,0] (by decide) ⟨n3_4, n2_3, n4_9, n5_2, e9, trivial⟩ ⟨n6_1, n0_6, e1, trivial⟩
      · exact key M [3,0,2,5,8] [6,1,4,9] [8,5,3,2,0] [1,4,9,1] (by decide) ⟨n3_8, n0_5, n2_3, n5_2, n8_0, trivial⟩ ⟨n6_1, e1, n4_9, n9_1, trivial⟩
      · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [3,0,1,8] [6,2,4,5,7,9] [8,1,3,0] [2,7,9,2,4,5] (by decide) ⟨n3_8, e0, n1_3, n8_0, trivial⟩ ⟨n6_2, n2_7, n4_9, n5_2, n7_4, e9, trivial⟩
        · exact key M [3,0,2,4] [6,1,5] [4,2,3,0] [1,5,1] (by decide) ⟨n3_4, e0, n2_3, n4_0, trivial⟩ ⟨n6_1, e1, n5_1, trivial⟩
        · exact key M [3,0,4] [6,1,5] [4,3,0] [1,5,1] (by decide) ⟨n3_4, e0, n4_0, trivial⟩ ⟨n6_1, e1, n5_1, trivial⟩
        · exact key M [3,0,4] [6,1,5] [4,4,0] [1,5,1] (by decide) ⟨n3_4, e0, n4_0, trivial⟩ ⟨n6_1, e1, n5_1, trivial⟩
        · exact key M [3,0,4,7] [6,1,5] [4,7,0,3] [1,5,1] (by decide) ⟨n3_4, e0, n4_0, n7_3, trivial⟩ ⟨n6_1, e1, n5_1, trivial⟩
        · exact key M [3,0,8] [6,1,5] [8,8,0] [1,5,1] (by decide) ⟨n3_8, e0, n8_0, trivial⟩ ⟨n6_1, e1, n5_1, trivial⟩
        · exact key M [3,0,4,9] [6,1,5] [4,9,0,0] [1,5,1] (by decide) ⟨n3_4, e0, n4_0, n9_0, trivial⟩ ⟨n6_1, e1, n5_1, trivial⟩
      · exact key M [3,0,2,4,5] [6,1] [4,5,3,0,2] [1,6] (by decide) ⟨n3_4, n0_5, n2_3, n4_0, n5_2, trivial⟩ ⟨n6_1, e1, trivial⟩
      · exact key M [3,0,2,4,5] [6,1,7] [4,5,3,0,2] [1,7,1] (by decide) ⟨n3_4, n0_5, n2_3, n4_0, n5_2, trivial⟩ ⟨n6_1, e1, e7, trivial⟩
      · exact key M [3,2,4,5,9] [6,0,1,8] [4,3,9,2,5] [1,6,8,0] (by decide) ⟨n3_4, n2_3, n4_9, n5_2, e9, trivial⟩ ⟨n6_1, n0_6, e1, n8_0, trivial⟩
      · exact key M [3,0,2,4,5] [6,1,9] [4,5,3,0,2] [1,9,1] (by decide) ⟨n3_4, n0_5, n2_3, n4_0, n5_2, trivial⟩ ⟨n6_1, e1, n9_1, trivial⟩
    · exact key M [3,0,1,5,8] [6,2,4,7,9] [8,5,3,1,0] [2,7,9,4,6] (by decide) ⟨n3_8, n0_5, n1_3, n5_1, n8_0, trivial⟩ ⟨n6_2, n2_7, n4_9, n7_4, e9, trivial⟩
    · exact key M [3,0,1,5,8] [6,2,4,7,9] [8,5,3,1,0] [2,7,9,4,7] (by decide) ⟨n3_8, n0_5, n1_3, n5_1, n8_0, trivial⟩ ⟨n6_2, n2_7, n4_9, n7_4, e9, trivial⟩
    · exact key M [3,4,8,9] [6,1,2,7] [4,9,4,8] [1,2,7,1] (by decide) ⟨n3_4, n4_9, n8_4, e9, trivial⟩ ⟨n6_1, n1_2, n2_7, e7, trivial⟩
  · exact key M [3,0,1,4,5] [6,2,7] [4,5,3,0,1] [2,7,2] (by decide) ⟨n3_4, n0_5, n1_3, n4_0, n5_1, trivial⟩ ⟨n6_2, n2_7, e7, trivial⟩
  · exact key M [3,1,4,9] [6,2,5,7] [4,3,9,1] [2,7,2,5] (by decide) ⟨n3_4, n1_3, n4_9, n9_1, trivial⟩ ⟨n6_2, n2_7, n5_2, e7, trivial⟩
  · exact key M [3,0,1,4,5] [6,2,7] [4,5,3,0,1] [2,7,6] (by decide) ⟨n3_4, n0_5, n1_3, n4_0, n5_1, trivial⟩ ⟨n6_2, n2_7, e7, trivial⟩
  · exact key M [3,1,4,9] [6,0,2,7,8] [4,3,9,1] [2,6,7,8,0] (by decide) ⟨n3_4, n1_3, n4_9, n9_1, trivial⟩ ⟨n6_2, n0_6, n2_7, e7, n8_0, trivial⟩
  · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key M [3,1,4] [6,0,2,7,9] [4,3,1] [2,6,7,9,0] (by decide) ⟨n3_4, n1_3, e4, trivial⟩ ⟨n6_2, n0_6, n2_7, e7, n9_0, trivial⟩
    · exact key M [3,0,1,5,8] [6,2,4,7] [8,5,3,1,0] [2,7,2,4] (by decide) ⟨n3_8, n0_5, n1_3, n5_1, n8_0, trivial⟩ ⟨n6_2, n2_7, e4, n7_4, trivial⟩
    · exact key M [3,4] [6,0,2,7,9] [4,3] [2,6,7,9,0] (by decide) ⟨n3_4, e4, trivial⟩ ⟨n6_2, n0_6, n2_7, e7, n9_0, trivial⟩
    · exact key M [3,1,4,5] [6,0,2,7,9] [4,3,5,1] [2,6,7,9,0] (by decide) ⟨n3_4, n1_3, e4, n5_1, trivial⟩ ⟨n6_2, n0_6, n2_7, e7, n9_0, trivial⟩
    · exact key M [3,0,1,5,8] [6,2,4,7] [8,5,3,1,0] [2,7,6,4] (by decide) ⟨n3_8, n0_5, n1_3, n5_1, n8_0, trivial⟩ ⟨n6_2, n2_7, e4, n7_4, trivial⟩
    · exact key M [3,0,1,5,8] [6,2,4,7] [8,5,3,1,0] [2,7,7,4] (by decide) ⟨n3_8, n0_5, n1_3, n5_1, n8_0, trivial⟩ ⟨n6_2, n2_7, e4, n7_4, trivial⟩
    · exact key M [3,4,8] [6,0,2,7,9] [4,8,4] [2,6,7,9,0] (by decide) ⟨n3_4, e4, n8_4, trivial⟩ ⟨n6_2, n0_6, n2_7, e7, n9_0, trivial⟩
