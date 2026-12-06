import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29080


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
    (h : 1 ∈ LA ∧ 13 ∈ LB ∧ (∀ v ∈ LA, v ∉ LB) ∧ LA.length = sa.length ∧ LB.length = sb.length ∧
      (∀ w ∈ sa, w ∈ LA) ∧ (∀ w ∈ sb, w ∈ LB))
    (ha : Arcs M LA sa) (hb : Arcs M LB sb) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨h3, h5, hd, hla, hlb, hsa, hsb⟩ := h
  obtain ⟨p, hp0, hp1, hp2⟩ := walkA M LA 1 h3 (arcs_ok M LA LA sa ha hla hsa)
  obtain ⟨q, hq0, hq1, hq2⟩ := walkA M LB 13 h5 (arcs_ok M LB LB sb hb hlb hsb)
  refine ⟨p, q, hp0, hq0, fun i => ⟨hp1 i, hq1 i⟩, ?_⟩
  intro i j h
  exact hd _ (hp2 i) (h ▸ hq2 j)

end PEqualNP.Outside.L_lib_29080

set_option maxHeartbeats 20000000 in
open PEqualNP.Outside.L_lib_29080 in
theorem PEqualNP.Outside.L_lib_29080 : let N : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 4], [4, 5], [5, 10], [11, 12], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [5, 6], [0, 6, 12], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen hM
  have n0_7 : 7 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 7 (by simp [N])
  have n0_8 : 8 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 8 (by simp [N])
  have n0_9 : 9 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 9 (by simp [N])
  have n1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by simp [N])
  have n1_3 : 3 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 3 (by simp [N])
  have n2_3 : 3 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 3 (by simp [N])
  have n2_4 : 4 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 4 (by simp [N])
  have n3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by simp [N])
  have n3_5 : 5 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 5 (by simp [N])
  have n4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by simp [N])
  have n4_10 : 10 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 10 (by simp [N])
  have n5_11 : 11 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 11 (by simp [N])
  have n5_12 : 12 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 12 (by simp [N])
  have n6_0 : 0 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 0 (by simp [N])
  have n6_13 : 13 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 13 (by simp [N])
  have n7_1 : 1 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 1 (by simp [N])
  have n7_2 : 2 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 2 (by simp [N])
  have n7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have n7_9 : 9 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 9 (by simp [N])
  have n8_1 : 1 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 1 (by simp [N])
  have n8_2 : 2 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 2 (by simp [N])
  have n8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 9 (by simp [N])
  have n9_1 : 1 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 1 (by simp [N])
  have n9_2 : 2 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 2 (by simp [N])
  have n10_5 : 5 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 5 (by simp [N])
  have n10_6 : 6 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 6 (by simp [N])
  have n11_0 : 0 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 0 (by simp [N])
  have n11_6 : 6 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 6 (by simp [N])
  have n11_12 : 12 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 12 (by simp [N])
  have n12_0 : 0 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 0 (by simp [N])
  have n12_6 : 6 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 6 (by simp [N])
  have n13_0 : 0 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 0 (by simp [N])
  have n13_1 : 1 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 1 (by simp [N])
  obtain ⟨w1, e1, x1⟩ := extra (M.getD 1 []) (N.getD 1 []) (by simp [N]) (hM 1 (by norm_num)).2.2
  have c1 : w1 = 0 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 7 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 ∨ w1 = 11 ∨ w1 = 12 ∨ w1 = 13 := by
    have := (hM 1 (by norm_num)).2.1 w1 e1
    simp [N] at x1
    omega
  obtain ⟨w2, e2, x2⟩ := extra (M.getD 2 []) (N.getD 2 []) (by simp [N]) (hM 2 (by norm_num)).2.2
  have c2 : w2 = 0 ∨ w2 = 1 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 9 ∨ w2 = 10 ∨ w2 = 11 ∨ w2 = 12 ∨ w2 = 13 := by
    have := (hM 2 (by norm_num)).2.1 w2 e2
    simp [N] at x2
    omega
  obtain ⟨w3, e3, x3⟩ := extra (M.getD 3 []) (N.getD 3 []) (by simp [N]) (hM 3 (by norm_num)).2.2
  have c3 : w3 = 0 ∨ w3 = 1 ∨ w3 = 2 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 ∨ w3 = 11 ∨ w3 = 12 ∨ w3 = 13 := by
    have := (hM 3 (by norm_num)).2.1 w3 e3
    simp [N] at x3
    omega
  obtain ⟨w4, e4, x4⟩ := extra (M.getD 4 []) (N.getD 4 []) (by simp [N]) (hM 4 (by norm_num)).2.2
  have c4 : w4 = 0 ∨ w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 ∨ w4 = 11 ∨ w4 = 12 ∨ w4 = 13 := by
    have := (hM 4 (by norm_num)).2.1 w4 e4
    simp [N] at x4
    omega
  obtain ⟨w5, e5, x5⟩ := extra (M.getD 5 []) (N.getD 5 []) (by simp [N]) (hM 5 (by norm_num)).2.2
  have c5 : w5 = 0 ∨ w5 = 1 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 6 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 13 := by
    have := (hM 5 (by norm_num)).2.1 w5 e5
    simp [N] at x5
    omega
  obtain ⟨w6, e6, x6⟩ := extra (M.getD 6 []) (N.getD 6 []) (by simp [N]) (hM 6 (by norm_num)).2.2
  have c6 : w6 = 1 ∨ w6 = 2 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 ∨ w6 = 11 ∨ w6 = 12 := by
    have := (hM 6 (by norm_num)).2.1 w6 e6
    simp [N] at x6
    omega
  obtain ⟨w9, e9, x9⟩ := extra (M.getD 9 []) (N.getD 9 []) (by simp [N]) (hM 9 (by norm_num)).2.2
  have c9 : w9 = 0 ∨ w9 = 3 ∨ w9 = 4 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 ∨ w9 = 11 ∨ w9 = 12 ∨ w9 = 13 := by
    have := (hM 9 (by norm_num)).2.1 w9 e9
    simp [N] at x9
    omega
  obtain ⟨w10, e10, x10⟩ := extra (M.getD 10 []) (N.getD 10 []) (by simp [N]) (hM 10 (by norm_num)).2.2
  have c10 : w10 = 0 ∨ w10 = 1 ∨ w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 ∨ w10 = 11 ∨ w10 = 12 ∨ w10 = 13 := by
    have := (hM 10 (by norm_num)).2.1 w10 e10
    simp [N] at x10
    omega
  obtain ⟨w12, e12, x12⟩ := extra (M.getD 12 []) (N.getD 12 []) (by simp [N]) (hM 12 (by norm_num)).2.2
  have c12 : w12 = 1 ∨ w12 = 2 ∨ w12 = 3 ∨ w12 = 4 ∨ w12 = 5 ∨ w12 = 7 ∨ w12 = 8 ∨ w12 = 9 ∨ w12 = 10 ∨ w12 = 11 ∨ w12 = 13 := by
    have := (hM 12 (by norm_num)).2.1 w12 e12
    simp [N] at x12
    omega
  obtain ⟨w13, e13, x13⟩ := extra (M.getD 13 []) (N.getD 13 []) (by simp [N]) (hM 13 (by norm_num)).2.2
  have c13 : w13 = 2 ∨ w13 = 3 ∨ w13 = 4 ∨ w13 = 5 ∨ w13 = 6 ∨ w13 = 7 ∨ w13 = 8 ∨ w13 = 9 ∨ w13 = 10 ∨ w13 = 11 ∨ w13 = 12 := by
    have := (hM 13 (by norm_num)).2.1 w13 e13
    simp [N] at x13
    omega
  rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key M [1,0,3,5,7,11] [13,2,4,6,10] [3,7,5,11,1,0] [2,4,10,13,6] (by decide) ⟨n1_3, n0_7, n3_5, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, n2_4, n4_10, n6_13, n10_6, trivial⟩
  · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key M [1,0,2,4,7,10] [13,3,5,6,11] [2,7,4,10,1,0] [3,5,11,13,6] (by decide) ⟨n1_2, n0_7, n2_4, n4_10, n7_1, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
      · exact key M [1,2,4,10] [13,3,5,6,11] [2,4,10,1] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
      · exact key M [1,2,4,10] [13,3,5,6,11] [2,4,10,2] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
      · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [1,0,2,7] [13,3,4,10] [2,7,0,1] [3,4,10,3] (by decide) ⟨n1_2, n0_7, e2, n7_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,2] [13,3,4,10] [2,1] [3,4,10,3] (by decide) ⟨n1_2, e2, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,0,2,5,7,11] [13,3,4,10] [2,7,5,11,1,0] [3,4,10,3] (by decide) ⟨n1_2, n0_7, e2, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,0,2,6,7] [13,3,4,10] [2,7,6,0,1] [3,4,10,3] (by decide) ⟨n1_2, n0_7, e2, n6_0, n7_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,2,7] [13,3,4,10] [2,7,1] [3,4,10,3] (by decide) ⟨n1_2, e2, n7_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,2,8] [13,3,4,10] [2,8,1] [3,4,10,3] (by decide) ⟨n1_2, e2, n8_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,2,9] [13,3,4,10] [2,9,1] [3,4,10,3] (by decide) ⟨n1_2, e2, n9_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [1,0,2,4,7] [13,3,5,6,11] [2,7,4,0,1] [3,5,11,13,6] (by decide) ⟨n1_2, n0_7, n2_4, e4, n7_1, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4] [13,3,5,6,11] [2,4,1] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4] [13,3,5,6,11] [2,4,2] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,0,2,6,7,10] [13,3,4] [2,7,10,0,1,6] [3,4,3] (by decide) ⟨n1_2, n0_7, e2, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, n3_4, e4, trivial⟩
          · exact key M [1,0,2,5,7,10,11] [13,3,4,6] [2,7,10,11,1,5,0] [3,4,6,13] (by decide) ⟨n1_2, n0_7, e2, n5_11, n7_1, n10_5, n11_0, trivial⟩ ⟨e13, n3_4, e4, n6_13, trivial⟩
          · exact key M [1,2,4,7] [13,3,5,6,11] [2,4,7,1] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, n7_1, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4,8] [13,3,5,6,11] [2,4,8,1] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, n8_1, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4,9] [13,3,5,6,11] [2,4,9,1] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, n9_1, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,0,2,4,7,11] [13,3,5,6,12] [2,7,4,11,1,0] [3,5,12,13,6] (by decide) ⟨n1_2, n0_7, n2_4, e4, n7_1, n11_0, trivial⟩ ⟨e13, n3_5, n5_12, n6_13, n12_6, trivial⟩
          · exact key M [1,0,2,5,7,10,11] [13,3,4,6,12] [2,7,10,11,1,5,0] [3,4,12,13,6] (by decide) ⟨n1_2, n0_7, e2, n5_11, n7_1, n10_5, n11_0, trivial⟩ ⟨e13, n3_4, e4, n6_13, n12_6, trivial⟩
          · exact key M [1,0,2,6,7,10] [13,3,4] [2,7,10,0,1,6] [3,4,13] (by decide) ⟨n1_2, n0_7, e2, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, n3_4, e4, trivial⟩
        · exact key M [1,0,2,7,11] [13,3,4,10] [2,7,11,1,0] [3,4,10,3] (by decide) ⟨n1_2, n0_7, e2, n7_1, n11_0, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,0,2,7,12] [13,3,4,10] [2,7,12,1,0] [3,4,10,3] (by decide) ⟨n1_2, n0_7, e2, n7_1, n12_0, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,3,4,10] [13,0,2,7] [3,4,10,3] [0,7,13,2] (by decide) ⟨n1_3, n3_4, n4_10, e10, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
      · exact key M [1,2,4,10] [13,3,5,6,11] [2,4,10,4] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
      · exact key M [1,2,4,7,10] [13,3,5,6,11] [2,4,10,1,7] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, n7_1, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
      · exact key M [1,2,4,8,10] [13,3,5,6,11] [2,4,10,1,8] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, n8_1, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
      · exact key M [1,2,4,9,10] [13,3,5,6,11] [2,4,10,1,9] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, n9_1, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
      · exact key M [1,0,2,4,7,10,11] [13,3,5,6,12] [2,7,4,10,1,11,0] [3,5,12,13,6] (by decide) ⟨n1_2, n0_7, n2_4, n4_10, n7_1, e10, n11_0, trivial⟩ ⟨e13, n3_5, n5_12, n6_13, n12_6, trivial⟩
      · exact key M [1,0,2,4,7,10,12] [13,3,5,6,11] [2,7,4,10,1,12,0] [3,5,11,13,6] (by decide) ⟨n1_2, n0_7, n2_4, n4_10, n7_1, e10, n12_0, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
      · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [1,0,2,7] [13,3,4,10] [2,7,0,1] [3,4,10,13] (by decide) ⟨n1_2, n0_7, e2, n7_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,2] [13,3,4,10] [2,1] [3,4,10,13] (by decide) ⟨n1_2, e2, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,0,2,5,7,11] [13,3,4,10] [2,7,5,11,1,0] [3,4,10,13] (by decide) ⟨n1_2, n0_7, e2, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,0,2,6,7] [13,3,4,10] [2,7,6,0,1] [3,4,10,13] (by decide) ⟨n1_2, n0_7, e2, n6_0, n7_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,2,7] [13,3,4,10] [2,7,1] [3,4,10,13] (by decide) ⟨n1_2, e2, n7_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,2,8] [13,3,4,10] [2,8,1] [3,4,10,13] (by decide) ⟨n1_2, e2, n8_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,2,9] [13,3,4,10] [2,9,1] [3,4,10,13] (by decide) ⟨n1_2, e2, n9_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [1,0,2,4,7] [13,3,5,6,11] [2,7,4,0,1] [3,5,11,13,6] (by decide) ⟨n1_2, n0_7, n2_4, e4, n7_1, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4] [13,3,5,6,11] [2,4,1] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4] [13,3,5,6,11] [2,4,2] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,0,2,6,7,10] [13,3,4] [2,7,10,0,1,6] [3,4,3] (by decide) ⟨n1_2, n0_7, e2, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, n3_4, e4, trivial⟩
          · exact key M [1,0,2,5,7,10,11] [13,3,4,6] [2,7,10,11,1,5,0] [3,4,6,13] (by decide) ⟨n1_2, n0_7, e2, n5_11, n7_1, n10_5, n11_0, trivial⟩ ⟨e13, n3_4, e4, n6_13, trivial⟩
          · exact key M [1,2,4,7] [13,3,5,6,11] [2,4,7,1] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, n7_1, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4,8] [13,3,5,6,11] [2,4,8,1] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, n8_1, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4,9] [13,3,5,6,11] [2,4,9,1] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, n9_1, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,0,2,4,7,11] [13,3,5,6,12] [2,7,4,11,1,0] [3,5,12,13,6] (by decide) ⟨n1_2, n0_7, n2_4, e4, n7_1, n11_0, trivial⟩ ⟨e13, n3_5, n5_12, n6_13, n12_6, trivial⟩
          · exact key M [1,0,2,5,7,10,11] [13,3,4,6,12] [2,7,10,11,1,5,0] [3,4,12,13,6] (by decide) ⟨n1_2, n0_7, e2, n5_11, n7_1, n10_5, n11_0, trivial⟩ ⟨e13, n3_4, e4, n6_13, n12_6, trivial⟩
          · exact key M [1,0,2,6,7,10] [13,3,4] [2,7,10,0,1,6] [3,4,13] (by decide) ⟨n1_2, n0_7, e2, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, n3_4, e4, trivial⟩
        · exact key M [1,0,2,7,11] [13,3,4,10] [2,7,11,1,0] [3,4,10,13] (by decide) ⟨n1_2, n0_7, e2, n7_1, n11_0, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · exact key M [1,0,2,7,12] [13,3,4,10] [2,7,12,1,0] [3,4,10,13] (by decide) ⟨n1_2, n0_7, e2, n7_1, n12_0, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
        · rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [1,3,5,6,11] [13,0,2,7] [3,5,11,1,6] [0,7,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
          · rcases c9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [1,2,3,5,6,11] [13,0,9] [2,3,5,11,2,6] [0,9,0] (by decide) ⟨n1_2, n2_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
            · exact key M [1,2,4,6,10] [13,0,3,9] [2,4,10,2,6] [0,9,0,3] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, e3, e9, trivial⟩
            · exact key M [1,2,3,5,6,11] [13,0,4,9,10] [2,3,5,11,2,6] [0,9,10,4,13] (by decide) ⟨n1_2, n2_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, n4_10, e9, e10, trivial⟩
            · exact key M [1,2,4,6,10] [13,0,5,9,11] [2,4,10,2,6] [0,9,11,5,0] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
            · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [1,3,5,12] [13,0,2,7] [3,5,12,1] [0,7,13,2] (by decide) ⟨n1_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
              · exact key M [1,2,3,5,12] [13,0,6,9] [2,3,5,12,2] [0,9,0,6] (by decide) ⟨n1_2, n2_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
              · exact key M [1,2,4,6,10] [13,3,5,12] [2,4,10,2,6] [3,5,12,3] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨e13, n3_5, n5_12, e12, trivial⟩
              · exact key M [1,2,4,5,12] [13,0,6,9] [2,4,5,12,4] [0,9,0,6] (by decide) ⟨n1_2, n2_4, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
              · exact key M [1,2,4,6,10] [13,3,5,12] [2,4,10,2,6] [3,5,12,5] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨e13, n3_5, n5_12, e12, trivial⟩
              · exact key M [1,3,5,7,12] [13,0,2,8] [3,5,12,1,7] [0,8,13,2] (by decide) ⟨n1_3, n3_5, n5_12, n7_1, e12, trivial⟩ ⟨n13_0, n0_8, e2, n8_2, trivial⟩
              · exact key M [1,3,5,8,12] [13,0,2,7] [3,5,12,1,8] [0,7,13,2] (by decide) ⟨n1_3, n3_5, n5_12, n8_1, e12, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
              · exact key M [1,3,5,9,12] [13,0,2,7] [3,5,12,1,9] [0,7,13,2] (by decide) ⟨n1_3, n3_5, n5_12, n9_1, e12, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
              · exact key M [1,3,5,10,12] [13,0,2,7] [3,5,12,5,10] [0,7,13,2] (by decide) ⟨n1_3, n3_5, n5_12, n10_5, e12, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
              · exact key M [1,2,4,6,10] [13,3,5,11,12] [2,4,10,2,6] [3,5,11,12,11] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨e13, n3_5, n5_11, n11_12, e12, trivial⟩
              · exact key M [1,2,4,6,10] [13,3,5,12] [2,4,10,2,6] [3,5,12,13] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨e13, n3_5, n5_12, e12, trivial⟩
            · exact key M [1,2,3,5,6,11] [13,0,7,9] [2,3,5,11,2,6] [0,7,9,7] (by decide) ⟨n1_2, n2_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n7_9, e9, trivial⟩
            · exact key M [1,2,3,5,6,11] [13,0,8,9] [2,3,5,11,2,6] [0,8,9,8] (by decide) ⟨n1_2, n2_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_8, n8_9, e9, trivial⟩
            · exact key M [1,2,3,5,6,11] [13,0,9,10] [2,3,5,11,2,6] [0,9,10,13] (by decide) ⟨n1_2, n2_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, e10, trivial⟩
            · exact key M [1,2,3,5,6,12] [13,0,9,11] [2,3,5,12,2,6] [0,9,11,0] (by decide) ⟨n1_2, n2_3, n3_5, n5_12, e6, n12_6, trivial⟩ ⟨n13_0, n0_9, e9, n11_0, trivial⟩
            · exact key M [1,2,3,5,6,11] [13,0,9,12] [2,3,5,11,2,6] [0,9,12,0] (by decide) ⟨n1_2, n2_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
            · exact key M [1,2,3,5,6,11] [13,0,9] [2,3,5,11,2,6] [0,9,13] (by decide) ⟨n1_2, n2_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
          · exact key M [1,3,5,6,11] [13,0,2,7] [3,5,11,3,6] [0,7,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
          · exact key M [1,3,4,6,10] [13,0,2,7] [3,4,10,4,6] [0,7,13,2] (by decide) ⟨n1_3, n3_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
          · exact key M [1,3,5,6,11] [13,0,2,7] [3,5,11,5,6] [0,7,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
          · exact key M [1,3,5,6,7,11] [13,0,2,8] [3,5,11,7,1,6] [0,8,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n7_1, n11_6, trivial⟩ ⟨n13_0, n0_8, e2, n8_2, trivial⟩
          · exact key M [1,3,5,6,8,11] [13,0,2,7] [3,5,11,8,1,6] [0,7,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n8_1, n11_6, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
          · exact key M [1,3,5,6,9,11] [13,0,2,7] [3,5,11,9,1,6] [0,7,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n9_1, n11_6, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
          · exact key M [1,3,5,6,10,11] [13,0,2,7] [3,5,11,10,5,6] [0,7,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n10_5, n11_6, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
          · exact key M [1,3,5,6,11] [13,0,2,7] [3,5,11,11,6] [0,7,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
          · exact key M [1,3,5,6,12] [13,0,2,7] [3,5,12,12,6] [0,7,13,2] (by decide) ⟨n1_3, n3_5, n5_12, e6, n12_6, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
    · exact key M [1,3] [13,0,2,4,6,7,10] [3,1] [0,7,4,10,0,2,6] (by decide) ⟨n1_3, e3, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n6_0, n7_2, n10_6, trivial⟩
    · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key M [1,0,7] [13,2,3] [0,7,1] [3,3,2] (by decide) ⟨e1, n0_7, n7_1, trivial⟩ ⟨e13, n2_3, e3, trivial⟩
      · exact key M [1,0,4,6,7,10] [13,2,3] [4,7,10,0,1,6] [3,3,2] (by decide) ⟨e1, n0_7, n4_10, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, n2_3, e3, trivial⟩
      · exact key M [1,0,5,7,11] [13,2,3] [5,7,11,1,0] [3,3,2] (by decide) ⟨e1, n0_7, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, n2_3, e3, trivial⟩
      · exact key M [1,0,6,7] [13,2,3] [6,7,0,1] [3,3,2] (by decide) ⟨e1, n0_7, n6_0, n7_1, trivial⟩ ⟨e13, n2_3, e3, trivial⟩
      · exact key M [1,7] [13,2,3] [7,1] [3,3,2] (by decide) ⟨e1, n7_1, trivial⟩ ⟨e13, n2_3, e3, trivial⟩
      · exact key M [1,8] [13,2,3] [8,1] [3,3,2] (by decide) ⟨e1, n8_1, trivial⟩ ⟨e13, n2_3, e3, trivial⟩
      · exact key M [1,9] [13,2,3] [9,1] [3,3,2] (by decide) ⟨e1, n9_1, trivial⟩ ⟨e13, n2_3, e3, trivial⟩
      · exact key M [1,0,6,7,10] [13,2,3] [10,7,0,1,6] [3,3,2] (by decide) ⟨e1, n0_7, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, n2_3, e3, trivial⟩
      · exact key M [1,0,7,11] [13,2,3] [11,7,1,0] [3,3,2] (by decide) ⟨e1, n0_7, n7_1, n11_0, trivial⟩ ⟨e13, n2_3, e3, trivial⟩
      · exact key M [1,0,7,12] [13,2,3] [12,7,1,0] [3,3,2] (by decide) ⟨e1, n0_7, n7_1, n12_0, trivial⟩ ⟨e13, n2_3, e3, trivial⟩
      · rcases c9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [1,2,3] [13,0,9] [2,3,2] [0,9,0] (by decide) ⟨n1_2, n2_3, e3, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [1,0,2,4,9,10] [13,3,5,6,11] [2,9,4,10,1,0] [3,5,11,13,6] (by decide) ⟨n1_2, n0_9, n2_4, n4_10, n9_1, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4,10] [13,3,5,6,11] [2,4,10,1] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4,10] [13,3,5,6,11] [2,4,10,2] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [1,0,2,9] [13,3,4,10] [2,9,0,1] [3,4,10,3] (by decide) ⟨n1_2, n0_9, e2, n9_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
            · exact key M [1,2] [13,3,4,10] [2,1] [3,4,10,3] (by decide) ⟨n1_2, e2, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
            · exact key M [1,0,2,5,9,11] [13,3,4,10] [2,9,5,11,1,0] [3,4,10,3] (by decide) ⟨n1_2, n0_9, e2, n5_11, n9_1, n11_0, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
            · exact key M [1,0,2,6,9] [13,3,4,10] [2,9,6,0,1] [3,4,10,3] (by decide) ⟨n1_2, n0_9, e2, n6_0, n9_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
            · exact key M [1,2,7] [13,3,4,10] [2,7,1] [3,4,10,3] (by decide) ⟨n1_2, e2, n7_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
            · exact key M [1,2,8] [13,3,4,10] [2,8,1] [3,4,10,3] (by decide) ⟨n1_2, e2, n8_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
            · exact key M [1,2,9] [13,3,4,10] [2,9,1] [3,4,10,3] (by decide) ⟨n1_2, e2, n9_1, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
            · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [1,0,2,4,9] [13,3,5,6,11] [2,9,4,0,1] [3,5,11,13,6] (by decide) ⟨n1_2, n0_9, n2_4, e4, n9_1, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
              · exact key M [1,2,4] [13,3,5,6,11] [2,4,1] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
              · exact key M [1,2,4] [13,3,5,6,11] [2,4,2] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
              · exact key M [1,0,2,6,9,10] [13,3,4] [2,9,10,0,1,6] [3,4,3] (by decide) ⟨n1_2, n0_9, e2, n6_0, n9_1, n10_6, trivial⟩ ⟨e13, n3_4, e4, trivial⟩
              · exact key M [1,0,2,5,9,10,11] [13,3,4,6] [2,9,10,11,1,5,0] [3,4,6,13] (by decide) ⟨n1_2, n0_9, e2, n5_11, n9_1, n10_5, n11_0, trivial⟩ ⟨e13, n3_4, e4, n6_13, trivial⟩
              · exact key M [1,0,2,6,8,10] [13,3,4,7,9] [2,8,10,0,1,6] [3,4,7,9,3] (by decide) ⟨n1_2, n0_8, e2, n6_0, n8_1, n10_6, trivial⟩ ⟨e13, n3_4, e4, n7_9, e9, trivial⟩
              · exact key M [1,0,2,6,7,10] [13,3,4,8,9] [2,7,10,0,1,6] [3,4,8,9,3] (by decide) ⟨n1_2, n0_7, e2, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, n3_4, e4, n8_9, e9, trivial⟩
              · exact key M [1,2,4,9] [13,3,5,6,11] [2,4,9,1] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, n9_1, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
              · exact key M [1,0,2,4,9,11] [13,3,5,6,12] [2,9,4,11,1,0] [3,5,12,13,6] (by decide) ⟨n1_2, n0_9, n2_4, e4, n9_1, n11_0, trivial⟩ ⟨e13, n3_5, n5_12, n6_13, n12_6, trivial⟩
              · exact key M [1,0,2,5,9,10,11] [13,3,4,6,12] [2,9,10,11,1,5,0] [3,4,12,13,6] (by decide) ⟨n1_2, n0_9, e2, n5_11, n9_1, n10_5, n11_0, trivial⟩ ⟨e13, n3_4, e4, n6_13, n12_6, trivial⟩
              · exact key M [1,0,2,6,9,10] [13,3,4] [2,9,10,0,1,6] [3,4,13] (by decide) ⟨n1_2, n0_9, e2, n6_0, n9_1, n10_6, trivial⟩ ⟨e13, n3_4, e4, trivial⟩
            · exact key M [1,0,2,9,11] [13,3,4,10] [2,9,11,1,0] [3,4,10,3] (by decide) ⟨n1_2, n0_9, e2, n9_1, n11_0, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
            · exact key M [1,0,2,9,12] [13,3,4,10] [2,9,12,1,0] [3,4,10,3] (by decide) ⟨n1_2, n0_9, e2, n9_1, n12_0, trivial⟩ ⟨e13, n3_4, n4_10, e10, trivial⟩
            · exact key M [1,3,4,10] [13,0,2,7] [3,4,10,3] [0,7,13,2] (by decide) ⟨n1_3, n3_4, n4_10, e10, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
          · exact key M [1,2,4,10] [13,3,5,6,11] [2,4,10,4] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4,7,10] [13,3,5,6,11] [2,4,10,1,7] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, n7_1, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4,8,10] [13,3,5,6,11] [2,4,10,1,8] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, n8_1, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,4,9,10] [13,3,5,6,11] [2,4,10,1,9] [3,5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, n9_1, e10, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,0,2,4,9,10,11] [13,3,5,6,12] [2,9,4,10,1,11,0] [3,5,12,13,6] (by decide) ⟨n1_2, n0_9, n2_4, n4_10, n9_1, e10, n11_0, trivial⟩ ⟨e13, n3_5, n5_12, n6_13, n12_6, trivial⟩
          · exact key M [1,0,2,4,9,10,12] [13,3,5,6,11] [2,9,4,10,1,12,0] [3,5,11,13,6] (by decide) ⟨n1_2, n0_9, n2_4, n4_10, n9_1, e10, n12_0, trivial⟩ ⟨e13, n3_5, n5_11, n6_13, n11_6, trivial⟩
          · rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [1,2,4,6,10] [13,0,3,5,9,11] [2,4,10,1,6] [0,9,5,11,3,0] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, n3_5, n5_11, e9, n11_0, trivial⟩
            · exact key M [1,2,4,6,10] [13,0,3,5,9,11] [2,4,10,2,6] [0,9,5,11,3,0] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, n3_5, n5_11, e9, n11_0, trivial⟩
            · exact key M [1,3,5,6,11] [13,0,2,4,7,10] [3,5,11,3,6] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
            · exact key M [1,2,4,6,10] [13,0,3,5,9,11] [2,4,10,4,6] [0,9,5,11,3,0] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, n3_5, n5_11, e9, n11_0, trivial⟩
            · exact key M [1,3,5,6,11] [13,0,2,4,7,10] [3,5,11,5,6] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
            · exact key M [1,2,4,6,7,10] [13,0,3,5,9,11] [2,4,10,7,1,6] [0,9,5,11,3,0] (by decide) ⟨n1_2, n2_4, n4_10, e6, n7_1, n10_6, trivial⟩ ⟨n13_0, n0_9, n3_5, n5_11, e9, n11_0, trivial⟩
            · exact key M [1,2,4,6,8,10] [13,0,3,5,9,11] [2,4,10,8,1,6] [0,9,5,11,3,0] (by decide) ⟨n1_2, n2_4, n4_10, e6, n8_1, n10_6, trivial⟩ ⟨n13_0, n0_9, n3_5, n5_11, e9, n11_0, trivial⟩
            · exact key M [1,3,5,6,9,11] [13,0,2,4,7,10] [3,5,11,9,1,6] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_11, e6, n9_1, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
            · exact key M [1,2,4,6,10] [13,0,3,5,9,11] [2,4,10,10,6] [0,9,5,11,3,0] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, n3_5, n5_11, e9, n11_0, trivial⟩
            · exact key M [1,3,5,6,11] [13,0,2,4,7,10] [3,5,11,11,6] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
            · exact key M [1,3,5,6,12] [13,0,2,4,7,10] [3,5,12,12,6] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_12, e6, n12_6, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
        · exact key M [1,2,3] [13,0,4,6,9,10] [2,3,2] [0,9,10,0,4,6] (by decide) ⟨n1_2, n2_3, e3, trivial⟩ ⟨n13_0, n0_9, n4_10, n6_0, e9, n10_6, trivial⟩
        · exact key M [1,2,3] [13,0,5,9,11] [2,3,2] [0,9,11,5,0] (by decide) ⟨n1_2, n2_3, e3, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
        · exact key M [1,2,3] [13,0,6,9] [2,3,2] [0,9,0,6] (by decide) ⟨n1_2, n2_3, e3, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
        · exact key M [1,2,3] [13,0,7,9] [2,3,2] [0,7,9,7] (by decide) ⟨n1_2, n2_3, e3, trivial⟩ ⟨n13_0, n0_7, n7_9, e9, trivial⟩
        · exact key M [1,2,3] [13,0,8,9] [2,3,2] [0,8,9,8] (by decide) ⟨n1_2, n2_3, e3, trivial⟩ ⟨n13_0, n0_8, n8_9, e9, trivial⟩
        · exact key M [1,2,3] [13,0,6,9,10] [2,3,2] [0,9,0,10,6] (by decide) ⟨n1_2, n2_3, e3, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, n10_6, trivial⟩
        · exact key M [1,2,3] [13,0,9,11] [2,3,2] [0,9,11,0] (by decide) ⟨n1_2, n2_3, e3, trivial⟩ ⟨n13_0, n0_9, e9, n11_0, trivial⟩
        · exact key M [1,2,3] [13,0,9,12] [2,3,2] [0,9,12,0] (by decide) ⟨n1_2, n2_3, e3, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
        · exact key M [1,2,3] [13,0,9] [2,3,2] [0,9,13] (by decide) ⟨n1_2, n2_3, e3, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
    · exact key M [1,0,2,4,5,7,11] [13,3,6] [2,7,4,5,11,1,0] [3,6,13] (by decide) ⟨n1_2, n0_7, n2_4, n4_5, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, e3, n6_13, trivial⟩
    · exact key M [1,3,7] [13,0,2,4,6,8,10] [3,7,1] [0,8,4,10,0,2,6] (by decide) ⟨n1_3, e3, n7_1, trivial⟩ ⟨n13_0, n0_8, n2_4, n4_10, n6_0, n8_2, n10_6, trivial⟩
    · exact key M [1,3,8] [13,0,2,4,6,7,10] [3,8,1] [0,7,4,10,0,2,6] (by decide) ⟨n1_3, e3, n8_1, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n6_0, n7_2, n10_6, trivial⟩
    · exact key M [1,3,9] [13,0,2,4,6,7,10] [3,9,1] [0,7,4,10,0,2,6] (by decide) ⟨n1_3, e3, n9_1, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n6_0, n7_2, n10_6, trivial⟩
    · exact key M [1,0,2,4,5,7,11] [13,3,6,10] [2,7,4,5,11,1,0] [3,10,13,6] (by decide) ⟨n1_2, n0_7, n2_4, n4_5, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, e3, n6_13, n10_6, trivial⟩
    · exact key M [1,0,2,4,5,7,12] [13,3,6,11] [2,7,4,5,12,1,0] [3,11,13,6] (by decide) ⟨n1_2, n0_7, n2_4, n4_5, n5_12, n7_1, n12_0, trivial⟩ ⟨e13, e3, n6_13, n11_6, trivial⟩
    · exact key M [1,0,2,4,5,7,11] [13,3,6,12] [2,7,4,5,11,1,0] [3,12,13,6] (by decide) ⟨n1_2, n0_7, n2_4, n4_5, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, e3, n6_13, n12_6, trivial⟩
    · exact key M [1,0,2,4,6,7,10] [13,3] [2,7,4,10,0,1,6] [3,13] (by decide) ⟨n1_2, n0_7, n2_4, n4_10, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, e3, trivial⟩
  · exact key M [1,0,3,5,7,11] [13,4,6,10] [3,7,5,11,1,0] [4,10,13,6] (by decide) ⟨n1_3, n0_7, n3_5, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, n4_10, n6_13, n10_6, trivial⟩
  · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key M [1,0,3,4,7,10] [13,5,6,11] [3,7,4,10,1,0] [5,11,13,6] (by decide) ⟨n1_3, n0_7, n3_4, n4_10, n7_1, e10, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
    · exact key M [1,3,4,10] [13,5,6,11] [3,4,10,1] [5,11,13,6] (by decide) ⟨n1_3, n3_4, n4_10, e10, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
    · exact key M [1,2,4,10] [13,5,6,11] [2,4,10,2] [5,11,13,6] (by decide) ⟨n1_2, n2_4, n4_10, e10, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
    · exact key M [1,3,4,10] [13,5,6,11] [3,4,10,3] [5,11,13,6] (by decide) ⟨n1_3, n3_4, n4_10, e10, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
    · exact key M [1,3,4,10] [13,5,6,11] [3,4,10,4] [5,11,13,6] (by decide) ⟨n1_3, n3_4, n4_10, e10, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
    · exact key M [1,3,4,7,10] [13,5,6,11] [3,4,10,1,7] [5,11,13,6] (by decide) ⟨n1_3, n3_4, n4_10, n7_1, e10, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
    · exact key M [1,3,4,8,10] [13,5,6,11] [3,4,10,1,8] [5,11,13,6] (by decide) ⟨n1_3, n3_4, n4_10, n8_1, e10, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
    · exact key M [1,3,4,9,10] [13,5,6,11] [3,4,10,1,9] [5,11,13,6] (by decide) ⟨n1_3, n3_4, n4_10, n9_1, e10, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
    · exact key M [1,0,3,4,7,10,11] [13,5,6,12] [3,7,4,10,1,11,0] [5,12,13,6] (by decide) ⟨n1_3, n0_7, n3_4, n4_10, n7_1, e10, n11_0, trivial⟩ ⟨e13, n5_12, n6_13, n12_6, trivial⟩
    · exact key M [1,0,3,4,7,10,12] [13,5,6,11] [3,7,4,10,1,12,0] [5,11,13,6] (by decide) ⟨n1_3, n0_7, n3_4, n4_10, n7_1, e10, n12_0, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
    · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key M [1,0,3,4,7] [13,5,6,11] [3,7,4,0,1] [5,11,13,6] (by decide) ⟨n1_3, n0_7, n3_4, e4, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
      · exact key M [1,3,4] [13,5,6,11] [3,4,1] [5,11,13,6] (by decide) ⟨n1_3, n3_4, e4, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
      · exact key M [1,2,4] [13,5,6,11] [2,4,2] [5,11,13,6] (by decide) ⟨n1_2, n2_4, e4, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
      · exact key M [1,3,4] [13,5,6,11] [3,4,3] [5,11,13,6] (by decide) ⟨n1_3, n3_4, e4, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
      · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [1,3,5,12] [13,0,2,4,7,10] [3,5,12,1] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
        · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [1,0,2,7] [13,5,6,11] [2,7,0,1] [5,11,13,6] (by decide) ⟨n1_2, n0_7, e2, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2] [13,5,6,11] [2,1] [5,11,13,6] (by decide) ⟨n1_2, e2, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,0,3,4,6,7] [13,2,5,12] [3,7,4,6,0,1] [5,5,12,2] (by decide) ⟨n1_3, n0_7, n3_4, e4, n6_0, n7_1, trivial⟩ ⟨e13, e2, n5_12, e12, trivial⟩
          · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [1,0,3,7] [13,5,6,11] [3,7,0,1] [5,11,13,6] (by decide) ⟨n1_3, n0_7, e3, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · exact key M [1,3] [13,5,6,11] [3,1] [5,11,13,6] (by decide) ⟨n1_3, e3, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · exact key M [1,2,3] [13,5,6,11] [2,3,2] [5,11,13,6] (by decide) ⟨n1_2, n2_3, e3, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · exact key M [1,0,3,6,7] [13,2,4,5,12] [3,7,6,0,1] [5,4,5,12,2] (by decide) ⟨n1_3, n0_7, e3, n6_0, n7_1, trivial⟩ ⟨e13, n2_4, n4_5, n5_12, e12, trivial⟩
            · exact key M [1,3,7] [13,5,6,11] [3,7,1] [5,11,13,6] (by decide) ⟨n1_3, e3, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · exact key M [1,3,8] [13,5,6,11] [3,8,1] [5,11,13,6] (by decide) ⟨n1_3, e3, n8_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · exact key M [1,3,9] [13,5,6,11] [3,9,1] [5,11,13,6] (by decide) ⟨n1_3, e3, n9_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · exact key M [1,0,3,6,7,10] [13,2,4,5,12] [3,7,10,0,1,6] [5,4,5,12,2] (by decide) ⟨n1_3, n0_7, e3, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, n2_4, n4_5, n5_12, e12, trivial⟩
            · exact key M [1,0,3,7,11] [13,5,6,12] [3,7,11,1,0] [5,12,13,6] (by decide) ⟨n1_3, n0_7, e3, n7_1, n11_0, trivial⟩ ⟨e13, n5_12, n6_13, n12_6, trivial⟩
            · exact key M [1,2,3,12] [13,5,6,11] [2,3,12,2] [5,11,13,6] (by decide) ⟨n1_2, n2_3, e3, e12, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [1,0,7] [13,5,6,11] [0,7,1] [5,11,13,6] (by decide) ⟨e1, n0_7, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
              · exact key M [1,0,4,6,7] [13,2,3,5,12] [4,7,6,0,1] [5,3,5,12,2] (by decide) ⟨e1, n0_7, e4, n6_0, n7_1, trivial⟩ ⟨e13, n2_3, n3_5, n5_12, e12, trivial⟩
              · rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [1,5,6,11] [13,0,2,3,7] [5,11,1,6] [0,7,3,13,2] (by decide) ⟨e1, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_3, e3, n7_2, trivial⟩
                · rcases c9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [1,2,6] [13,0,9] [2,6,2] [0,9,0] (by decide) ⟨n1_2, e2, e6, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
                  · exact key M [1,2,6] [13,0,3,9] [2,6,2] [0,9,13,3] (by decide) ⟨n1_2, e2, e6, trivial⟩ ⟨n13_0, n0_9, e3, e9, trivial⟩
                  · exact key M [1,2,6] [13,0,4,9,10] [2,6,2] [0,9,10,4,13] (by decide) ⟨n1_2, e2, e6, trivial⟩ ⟨n13_0, n0_9, n4_10, e9, e10, trivial⟩
                  · exact key M [1,2,6] [13,0,5,9,11] [2,6,2] [0,9,11,5,0] (by decide) ⟨n1_2, e2, e6, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
                  · exact key M [1,2,3,5,12] [13,0,6,9] [2,3,5,12,2] [0,9,0,6] (by decide) ⟨n1_2, n2_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
                  · exact key M [1,2,6] [13,0,7,9] [2,6,2] [0,7,9,7] (by decide) ⟨n1_2, e2, e6, trivial⟩ ⟨n13_0, n0_7, n7_9, e9, trivial⟩
                  · exact key M [1,2,6] [13,0,8,9] [2,6,2] [0,8,9,8] (by decide) ⟨n1_2, e2, e6, trivial⟩ ⟨n13_0, n0_8, n8_9, e9, trivial⟩
                  · exact key M [1,2,6] [13,0,9,10] [2,6,2] [0,9,10,13] (by decide) ⟨n1_2, e2, e6, trivial⟩ ⟨n13_0, n0_9, e9, e10, trivial⟩
                  · exact key M [1,2,6] [13,0,9,11] [2,6,2] [0,9,11,0] (by decide) ⟨n1_2, e2, e6, trivial⟩ ⟨n13_0, n0_9, e9, n11_0, trivial⟩
                  · exact key M [1,2,6] [13,0,9,12] [2,6,2] [0,9,12,0] (by decide) ⟨n1_2, e2, e6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
                  · exact key M [1,2,6] [13,0,9] [2,6,2] [0,9,13] (by decide) ⟨n1_2, e2, e6, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
                · exact key M [1,3,5,6,11] [13,0,2,4,7,10] [3,5,11,3,6] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
                · exact key M [1,4,5,6,11] [13,0,2,3,7] [5,5,11,4,6] [0,7,3,13,2] (by decide) ⟨e1, n4_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_3, e3, n7_2, trivial⟩
                · exact key M [1,5,6,11] [13,0,2,3,7] [5,11,5,6] [0,7,3,13,2] (by decide) ⟨e1, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_3, e3, n7_2, trivial⟩
                · exact key M [1,5,6,7,11] [13,0,2,3,8] [5,11,7,1,6] [0,8,3,13,2] (by decide) ⟨e1, n5_11, e6, n7_1, n11_6, trivial⟩ ⟨n13_0, n0_8, n2_3, e3, n8_2, trivial⟩
                · exact key M [1,5,6,8,11] [13,0,2,3,7] [5,11,8,1,6] [0,7,3,13,2] (by decide) ⟨e1, n5_11, e6, n8_1, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_3, e3, n7_2, trivial⟩
                · exact key M [1,5,6,9,11] [13,0,2,3,7] [5,11,9,1,6] [0,7,3,13,2] (by decide) ⟨e1, n5_11, e6, n9_1, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_3, e3, n7_2, trivial⟩
                · exact key M [1,5,6,10,11] [13,0,2,3,7] [5,11,10,5,6] [0,7,3,13,2] (by decide) ⟨e1, n5_11, e6, n10_5, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_3, e3, n7_2, trivial⟩
                · exact key M [1,5,6,11] [13,0,2,3,7] [5,11,11,6] [0,7,3,13,2] (by decide) ⟨e1, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_3, e3, n7_2, trivial⟩
                · exact key M [1,5,6,12] [13,0,2,3,7] [5,12,12,6] [0,7,3,13,2] (by decide) ⟨e1, n5_12, e6, n12_6, trivial⟩ ⟨n13_0, n0_7, n2_3, e3, n7_2, trivial⟩
              · exact key M [1,0,6,7] [13,2,3,5,12] [6,7,0,1] [5,3,5,12,2] (by decide) ⟨e1, n0_7, n6_0, n7_1, trivial⟩ ⟨e13, n2_3, n3_5, n5_12, e12, trivial⟩
              · exact key M [1,7] [13,5,6,11] [7,1] [5,11,13,6] (by decide) ⟨e1, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
              · exact key M [1,8] [13,5,6,11] [8,1] [5,11,13,6] (by decide) ⟨e1, n8_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
              · exact key M [1,9] [13,5,6,11] [9,1] [5,11,13,6] (by decide) ⟨e1, n9_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
              · exact key M [1,0,6,7,10] [13,2,3,5,12] [10,7,0,1,6] [5,3,5,12,2] (by decide) ⟨e1, n0_7, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, n2_3, n3_5, n5_12, e12, trivial⟩
              · exact key M [1,0,7,11] [13,5,6,12] [11,7,1,0] [5,12,13,6] (by decide) ⟨e1, n0_7, n7_1, n11_0, trivial⟩ ⟨e13, n5_12, n6_13, n12_6, trivial⟩
              · exact key M [1,0,7,12] [13,5,6,11] [12,7,1,0] [5,11,13,6] (by decide) ⟨e1, n0_7, n7_1, n12_0, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
              · rcases c9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [1,2,3,5,12] [13,0,9] [2,3,5,12,2] [0,9,0] (by decide) ⟨n1_2, n2_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
                · exact key M [1,2,4,5,12] [13,0,3,9] [2,4,5,12,2] [0,9,13,3] (by decide) ⟨n1_2, n2_4, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, e3, e9, trivial⟩
                · exact key M [1,2,3,5,12] [13,0,4,9,10] [2,3,5,12,2] [0,9,10,4,13] (by decide) ⟨n1_2, n2_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, n4_10, e9, e10, trivial⟩
                · rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [1,3,4,6] [13,0,5,9,11] [3,4,6,1] [0,9,11,5,0] (by decide) ⟨n1_3, n3_4, e4, e6, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
                  · exact key M [1,2,6] [13,0,5,9,11] [2,6,2] [0,9,11,5,0] (by decide) ⟨n1_2, e2, e6, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
                  · exact key M [1,3,4,6] [13,0,5,9,11] [3,4,6,3] [0,9,11,5,0] (by decide) ⟨n1_3, n3_4, e4, e6, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
                  · exact key M [1,3,4,6] [13,0,5,9,11] [3,4,6,4] [0,9,11,5,0] (by decide) ⟨n1_3, n3_4, e4, e6, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
                  · exact key M [1,3,5,6,11] [13,0,2,4,7,10] [3,5,11,5,6] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
                  · exact key M [1,3,4,6,7] [13,0,5,9,11] [3,4,6,7,1] [0,9,11,5,0] (by decide) ⟨n1_3, n3_4, e4, e6, n7_1, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
                  · exact key M [1,3,4,6,8] [13,0,5,9,11] [3,4,6,8,1] [0,9,11,5,0] (by decide) ⟨n1_3, n3_4, e4, e6, n8_1, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
                  · exact key M [1,3,5,6,9,11] [13,0,2,4,7,10] [3,5,11,9,1,6] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_11, e6, n9_1, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
                  · exact key M [1,3,4,6,10] [13,0,5,9,11] [3,4,10,10,6] [0,9,11,5,0] (by decide) ⟨n1_3, n3_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
                  · exact key M [1,3,4,6,11] [13,0,5,9,12] [3,4,6,11,6] [0,9,12,5,0] (by decide) ⟨n1_3, n3_4, e4, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, n5_12, e9, n12_0, trivial⟩
                  · exact key M [1,3,4,6,12] [13,0,5,9,11] [3,4,6,12,6] [0,9,11,5,0] (by decide) ⟨n1_3, n3_4, e4, e6, n12_6, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
                · exact key M [1,2,3,5,12] [13,0,6,9] [2,3,5,12,2] [0,9,0,6] (by decide) ⟨n1_2, n2_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
                · exact key M [1,2,3,5,12] [13,0,7,9] [2,3,5,12,2] [0,7,9,7] (by decide) ⟨n1_2, n2_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_7, n7_9, e9, trivial⟩
                · exact key M [1,2,3,5,12] [13,0,8,9] [2,3,5,12,2] [0,8,9,8] (by decide) ⟨n1_2, n2_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_8, n8_9, e9, trivial⟩
                · exact key M [1,2,3,5,12] [13,0,9,10] [2,3,5,12,2] [0,9,10,13] (by decide) ⟨n1_2, n2_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, e9, e10, trivial⟩
                · exact key M [1,2,3,5,12] [13,0,9,11] [2,3,5,12,2] [0,9,11,0] (by decide) ⟨n1_2, n2_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, e9, n11_0, trivial⟩
                · rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [1,3,5,6,11] [13,0,9,12] [3,5,11,1,6] [0,9,12,0] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
                  · exact key M [1,2,6] [13,0,9,12] [2,6,2] [0,9,12,0] (by decide) ⟨n1_2, e2, e6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
                  · exact key M [1,3,5,6,11] [13,0,9,12] [3,5,11,3,6] [0,9,12,0] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
                  · exact key M [1,3,4,6] [13,0,9,12] [3,4,6,4] [0,9,12,0] (by decide) ⟨n1_3, n3_4, e4, e6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
                  · exact key M [1,3,5,6,11] [13,0,9,12] [3,5,11,5,6] [0,9,12,0] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
                  · exact key M [1,3,5,6,7,11] [13,0,9,12] [3,5,11,7,1,6] [0,9,12,0] (by decide) ⟨n1_3, n3_5, n5_11, e6, n7_1, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
                  · exact key M [1,3,5,6,8,11] [13,0,9,12] [3,5,11,8,1,6] [0,9,12,0] (by decide) ⟨n1_3, n3_5, n5_11, e6, n8_1, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
                  · exact key M [1,3,5,6,9,11] [13,0,2,4,7,10] [3,5,11,9,1,6] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_11, e6, n9_1, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
                  · exact key M [1,3,5,6,10,11] [13,0,9,12] [3,5,11,10,5,6] [0,9,12,0] (by decide) ⟨n1_3, n3_5, n5_11, e6, n10_5, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
                  · exact key M [1,3,5,6,11] [13,0,9,12] [3,5,11,11,6] [0,9,12,0] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
                  · exact key M [1,3,5,6,12] [13,0,2,4,7,10] [3,5,12,12,6] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_12, e6, n12_6, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
                · exact key M [1,2,3,5,12] [13,0,9] [2,3,5,12,2] [0,9,13] (by decide) ⟨n1_2, n2_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
          · exact key M [1,2,7] [13,5,6,11] [2,7,1] [5,11,13,6] (by decide) ⟨n1_2, e2, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,8] [13,5,6,11] [2,8,1] [5,11,13,6] (by decide) ⟨n1_2, e2, n8_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,9] [13,5,6,11] [2,9,1] [5,11,13,6] (by decide) ⟨n1_2, e2, n9_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,0,3,4,6,7] [13,2,5,10,12] [3,7,4,6,0,1] [5,10,12,5,2] (by decide) ⟨n1_3, n0_7, n3_4, e4, n6_0, n7_1, trivial⟩ ⟨e13, e2, n5_12, n10_5, e12, trivial⟩
          · exact key M [1,0,2,7,11] [13,5,6,12] [2,7,11,1,0] [5,12,13,6] (by decide) ⟨n1_2, n0_7, e2, n7_1, n11_0, trivial⟩ ⟨e13, n5_12, n6_13, n12_6, trivial⟩
          · exact key M [1,2,12] [13,5,6,11] [2,12,2] [5,11,13,6] (by decide) ⟨n1_2, e2, e12, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,0,3,4,6,7] [13,2,5,12] [3,7,4,6,0,1] [5,13,12,2] (by decide) ⟨n1_3, n0_7, n3_4, e4, n6_0, n7_1, trivial⟩ ⟨e13, e2, n5_12, e12, trivial⟩
        · exact key M [1,0,2,4,6,7] [13,3,5,12] [2,7,4,6,0,1] [5,5,12,3] (by decide) ⟨n1_2, n0_7, n2_4, e4, n6_0, n7_1, trivial⟩ ⟨e13, n3_5, n5_12, e12, trivial⟩
        · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [1,0,2,7] [13,5,6,11] [2,7,0,1] [5,11,13,6] (by decide) ⟨n1_2, n0_7, e2, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2] [13,5,6,11] [2,1] [5,11,13,6] (by decide) ⟨n1_2, e2, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [1,0,3,7] [13,5,6,11] [3,7,0,1] [5,11,13,6] (by decide) ⟨n1_3, n0_7, e3, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · exact key M [1,3] [13,5,6,11] [3,1] [5,11,13,6] (by decide) ⟨n1_3, e3, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · exact key M [1,2,3] [13,5,6,11] [2,3,2] [5,11,13,6] (by decide) ⟨n1_2, n2_3, e3, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · exact key M [1,0,3,6,7] [13,4,5,12] [3,7,6,0,1] [5,5,12,4] (by decide) ⟨n1_3, n0_7, e3, n6_0, n7_1, trivial⟩ ⟨e13, n4_5, n5_12, e12, trivial⟩
            · exact key M [1,3,7] [13,5,6,11] [3,7,1] [5,11,13,6] (by decide) ⟨n1_3, e3, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · exact key M [1,3,8] [13,5,6,11] [3,8,1] [5,11,13,6] (by decide) ⟨n1_3, e3, n8_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · exact key M [1,3,9] [13,5,6,11] [3,9,1] [5,11,13,6] (by decide) ⟨n1_3, e3, n9_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · exact key M [1,0,3,6,7,10] [13,4,5,12] [3,7,10,0,1,6] [5,5,12,4] (by decide) ⟨n1_3, n0_7, e3, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, n4_5, n5_12, e12, trivial⟩
            · exact key M [1,0,3,7,11] [13,5,6,12] [3,7,11,1,0] [5,12,13,6] (by decide) ⟨n1_3, n0_7, e3, n7_1, n11_0, trivial⟩ ⟨e13, n5_12, n6_13, n12_6, trivial⟩
            · exact key M [1,0,3,7,12] [13,5,6,11] [3,7,12,1,0] [5,11,13,6] (by decide) ⟨n1_3, n0_7, e3, n7_1, n12_0, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [1,0,7] [13,5,6,11] [0,7,1] [5,11,13,6] (by decide) ⟨e1, n0_7, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
              · exact key M [1,4,5,12] [13,0,2,3,7] [4,5,12,4] [0,7,3,13,2] (by decide) ⟨e1, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_7, n2_3, e3, n7_2, trivial⟩
              · exact key M [1,4,5,12] [13,0,2,3,7] [5,5,12,4] [0,7,3,13,2] (by decide) ⟨e1, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_7, n2_3, e3, n7_2, trivial⟩
              · exact key M [1,0,6,7] [13,4,5,12] [6,7,0,1] [5,5,12,4] (by decide) ⟨e1, n0_7, n6_0, n7_1, trivial⟩ ⟨e13, n4_5, n5_12, e12, trivial⟩
              · exact key M [1,7] [13,5,6,11] [7,1] [5,11,13,6] (by decide) ⟨e1, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
              · exact key M [1,8] [13,5,6,11] [8,1] [5,11,13,6] (by decide) ⟨e1, n8_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
              · exact key M [1,9] [13,5,6,11] [9,1] [5,11,13,6] (by decide) ⟨e1, n9_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
              · exact key M [1,0,6,7,10] [13,4,5,12] [10,7,0,1,6] [5,5,12,4] (by decide) ⟨e1, n0_7, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, n4_5, n5_12, e12, trivial⟩
              · exact key M [1,0,7,11] [13,5,6,12] [11,7,1,0] [5,12,13,6] (by decide) ⟨e1, n0_7, n7_1, n11_0, trivial⟩ ⟨e13, n5_12, n6_13, n12_6, trivial⟩
              · exact key M [1,4,5,12] [13,0,2,3,7] [12,5,12,4] [0,7,3,13,2] (by decide) ⟨e1, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_7, n2_3, e3, n7_2, trivial⟩
              · rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [1,3,4,6] [13,0,2,5,7,11] [3,4,6,1] [0,7,5,11,2,0] (by decide) ⟨n1_3, n3_4, e4, e6, trivial⟩ ⟨n13_0, n0_7, e2, n5_11, n7_2, n11_0, trivial⟩
                · rcases c9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [1,2,5,6,11] [13,0,9] [2,5,11,2,6] [0,9,0] (by decide) ⟨n1_2, e2, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
                  · exact key M [1,2,5,6,11] [13,0,3,9] [2,5,11,2,6] [0,9,13,3] (by decide) ⟨n1_2, e2, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e3, e9, trivial⟩
                  · exact key M [1,2,5,6,11] [13,0,4,9,10] [2,5,11,2,6] [0,9,10,4,13] (by decide) ⟨n1_2, e2, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, n4_10, e9, e10, trivial⟩
                  · exact key M [1,2,4,6] [13,0,5,9,11] [2,4,6,2] [0,9,11,5,0] (by decide) ⟨n1_2, n2_4, e4, e6, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
                  · exact key M [1,3,4,5,12] [13,0,6,9] [3,4,5,12,4] [0,9,0,6] (by decide) ⟨n1_3, n3_4, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
                  · exact key M [1,2,5,6,11] [13,0,7,9] [2,5,11,2,6] [0,7,9,7] (by decide) ⟨n1_2, e2, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n7_9, e9, trivial⟩
                  · exact key M [1,2,5,6,11] [13,0,8,9] [2,5,11,2,6] [0,8,9,8] (by decide) ⟨n1_2, e2, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_8, n8_9, e9, trivial⟩
                  · exact key M [1,3,4,5,12] [13,0,9,10] [3,4,5,12,4] [0,9,10,13] (by decide) ⟨n1_3, n3_4, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, e9, e10, trivial⟩
                  · exact key M [1,3,4,5,12] [13,0,9,11] [3,4,5,12,4] [0,9,11,0] (by decide) ⟨n1_3, n3_4, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, e9, n11_0, trivial⟩
                  · exact key M [1,2,5,6,11] [13,0,9,12] [2,5,11,2,6] [0,9,12,0] (by decide) ⟨n1_2, e2, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
                  · exact key M [1,2,5,6,11] [13,0,9] [2,5,11,2,6] [0,9,13] (by decide) ⟨n1_2, e2, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
                · exact key M [1,3,4,6] [13,0,2,5,7,11] [3,4,6,3] [0,7,5,11,2,0] (by decide) ⟨n1_3, n3_4, e4, e6, trivial⟩ ⟨n13_0, n0_7, e2, n5_11, n7_2, n11_0, trivial⟩
                · exact key M [1,3,4,6] [13,0,2,5,7,11] [3,4,6,4] [0,7,5,11,2,0] (by decide) ⟨n1_3, n3_4, e4, e6, trivial⟩ ⟨n13_0, n0_7, e2, n5_11, n7_2, n11_0, trivial⟩
                · exact key M [1,3,5,6,11] [13,0,2,4,7,10] [3,5,11,5,6] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
                · exact key M [1,3,4,6,7] [13,0,2,5,8,11] [3,4,6,7,1] [0,8,5,11,2,0] (by decide) ⟨n1_3, n3_4, e4, e6, n7_1, trivial⟩ ⟨n13_0, n0_8, e2, n5_11, n8_2, n11_0, trivial⟩
                · exact key M [1,3,4,6,8] [13,0,2,5,7,11] [3,4,6,8,1] [0,7,5,11,2,0] (by decide) ⟨n1_3, n3_4, e4, e6, n8_1, trivial⟩ ⟨n13_0, n0_7, e2, n5_11, n7_2, n11_0, trivial⟩
                · exact key M [1,3,4,6,9] [13,0,2,5,7,11] [3,4,6,9,1] [0,7,5,11,2,0] (by decide) ⟨n1_3, n3_4, e4, e6, n9_1, trivial⟩ ⟨n13_0, n0_7, e2, n5_11, n7_2, n11_0, trivial⟩
                · exact key M [1,3,4,6,10] [13,0,2,5,7,11] [3,4,10,10,6] [0,7,5,11,2,0] (by decide) ⟨n1_3, n3_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_7, e2, n5_11, n7_2, n11_0, trivial⟩
                · exact key M [1,3,4,6,11] [13,0,2,5,7,12] [3,4,6,11,6] [0,7,5,12,2,0] (by decide) ⟨n1_3, n3_4, e4, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, e2, n5_12, n7_2, n12_0, trivial⟩
                · exact key M [1,3,4,6,12] [13,0,2,5,7,11] [3,4,6,12,6] [0,7,5,11,2,0] (by decide) ⟨n1_3, n3_4, e4, e6, n12_6, trivial⟩ ⟨n13_0, n0_7, e2, n5_11, n7_2, n11_0, trivial⟩
          · exact key M [1,0,2,6,7] [13,4,5,12] [2,7,6,0,1] [5,5,12,4] (by decide) ⟨n1_2, n0_7, e2, n6_0, n7_1, trivial⟩ ⟨e13, n4_5, n5_12, e12, trivial⟩
          · exact key M [1,2,7] [13,5,6,11] [2,7,1] [5,11,13,6] (by decide) ⟨n1_2, e2, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,8] [13,5,6,11] [2,8,1] [5,11,13,6] (by decide) ⟨n1_2, e2, n8_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,9] [13,5,6,11] [2,9,1] [5,11,13,6] (by decide) ⟨n1_2, e2, n9_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,0,2,6,7,10] [13,4,5,12] [2,7,10,0,1,6] [5,5,12,4] (by decide) ⟨n1_2, n0_7, e2, n6_0, n7_1, n10_6, trivial⟩ ⟨e13, n4_5, n5_12, e12, trivial⟩
          · exact key M [1,0,2,7,11] [13,5,6,12] [2,7,11,1,0] [5,12,13,6] (by decide) ⟨n1_2, n0_7, e2, n7_1, n11_0, trivial⟩ ⟨e13, n5_12, n6_13, n12_6, trivial⟩
          · exact key M [1,0,2,7,12] [13,5,6,11] [2,7,12,1,0] [5,11,13,6] (by decide) ⟨n1_2, n0_7, e2, n7_1, n12_0, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,3,4,5,12] [13,0,2,7] [3,4,5,12,4] [0,7,13,2] (by decide) ⟨n1_3, n3_4, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
        · exact key M [1,0,3,4,6,7] [13,5,12] [3,7,4,6,0,1] [5,12,5] (by decide) ⟨n1_3, n0_7, n3_4, e4, n6_0, n7_1, trivial⟩ ⟨e13, n5_12, e12, trivial⟩
        · exact key M [1,3,5,7,12] [13,0,2,4,8,10] [3,5,12,1,7] [0,8,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_12, n7_1, e12, trivial⟩ ⟨n13_0, n0_8, n2_4, n4_10, n8_2, e10, trivial⟩
        · exact key M [1,3,5,8,12] [13,0,2,4,7,10] [3,5,12,1,8] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_12, n8_1, e12, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
        · exact key M [1,3,5,9,12] [13,0,2,4,7,10] [3,5,12,1,9] [0,7,4,10,2,13] (by decide) ⟨n1_3, n3_5, n5_12, n9_1, e12, trivial⟩ ⟨n13_0, n0_7, n2_4, n4_10, n7_2, e10, trivial⟩
        · exact key M [1,0,3,4,6,7] [13,5,10,12] [3,7,4,6,0,1] [5,12,5,10] (by decide) ⟨n1_3, n0_7, n3_4, e4, n6_0, n7_1, trivial⟩ ⟨e13, n5_12, n10_5, e12, trivial⟩
        · exact key M [1,0,3,4,6,7] [13,5,11,12] [3,7,4,6,0,1] [5,11,12,11] (by decide) ⟨n1_3, n0_7, n3_4, e4, n6_0, n7_1, trivial⟩ ⟨e13, n5_11, n11_12, e12, trivial⟩
        · exact key M [1,0,3,4,6,7] [13,5,12] [3,7,4,6,0,1] [5,12,13] (by decide) ⟨n1_3, n0_7, n3_4, e4, n6_0, n7_1, trivial⟩ ⟨e13, n5_12, e12, trivial⟩
      · exact key M [1,3,4,7] [13,5,6,11] [3,4,7,1] [5,11,13,6] (by decide) ⟨n1_3, n3_4, e4, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
      · exact key M [1,3,4,8] [13,5,6,11] [3,4,8,1] [5,11,13,6] (by decide) ⟨n1_3, n3_4, e4, n8_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
      · exact key M [1,3,4,9] [13,5,6,11] [3,4,9,1] [5,11,13,6] (by decide) ⟨n1_3, n3_4, e4, n9_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
      · exact key M [1,0,3,4,7,11] [13,5,6,12] [3,7,4,11,1,0] [5,12,13,6] (by decide) ⟨n1_3, n0_7, n3_4, e4, n7_1, n11_0, trivial⟩ ⟨e13, n5_12, n6_13, n12_6, trivial⟩
      · exact key M [1,0,3,4,7,12] [13,5,6,11] [3,7,4,12,1,0] [5,11,13,6] (by decide) ⟨n1_3, n0_7, n3_4, e4, n7_1, n12_0, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
      · rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [1,3,5,6,11] [13,0,2,4,7] [3,5,11,1,6] [0,7,4,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, e4, n7_2, trivial⟩
        · rcases c9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [1,2,4,6,10] [13,0,9] [2,4,10,2,6] [0,9,0] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
          · exact key M [1,2,4,6,10] [13,0,3,5,9,11] [2,4,10,2,6] [0,9,5,11,3,0] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, n3_5, n5_11, e9, n11_0, trivial⟩
          · exact key M [1,2,3,5,6,11] [13,0,4,9] [2,3,5,11,2,6] [0,9,13,4] (by decide) ⟨n1_2, n2_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e4, e9, trivial⟩
          · exact key M [1,2,4,6,10] [13,0,5,9,11] [2,4,10,2,6] [0,9,11,5,0] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
          · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [1,2,4,5,12] [13,0,6,9] [2,4,5,12,1] [0,9,0,6] (by decide) ⟨n1_2, n2_4, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
            · exact key M [1,2,4,5,12] [13,0,6,9] [2,4,5,12,2] [0,9,0,6] (by decide) ⟨n1_2, n2_4, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
            · exact key M [1,2,4,6,10] [13,3,5,12] [2,4,10,2,6] [5,5,12,3] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨e13, n3_5, n5_12, e12, trivial⟩
            · exact key M [1,2,4,5,12] [13,0,6,9] [2,4,5,12,4] [0,9,0,6] (by decide) ⟨n1_2, n2_4, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
            · exact key M [1,2,4,6,10] [13,5,12] [2,4,10,2,6] [5,12,5] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨e13, n5_12, e12, trivial⟩
            · exact key M [1,2,4,5,7,12] [13,0,6,9] [2,4,5,12,1,7] [0,9,0,6] (by decide) ⟨n1_2, n2_4, n4_5, n5_12, n7_1, e12, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
            · exact key M [1,2,4,5,8,12] [13,0,6,9] [2,4,5,12,1,8] [0,9,0,6] (by decide) ⟨n1_2, n2_4, n4_5, n5_12, n8_1, e12, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
            · exact key M [1,3,5,9,12] [13,0,2,4,7] [3,5,12,1,9] [0,7,4,13,2] (by decide) ⟨n1_3, n3_5, n5_12, n9_1, e12, trivial⟩ ⟨n13_0, n0_7, n2_4, e4, n7_2, trivial⟩
            · exact key M [1,2,4,5,10,12] [13,0,6,9] [2,4,5,12,5,10] [0,9,0,6] (by decide) ⟨n1_2, n2_4, n4_5, n5_12, n10_5, e12, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
            · exact key M [1,2,4,6,10] [13,5,11,12] [2,4,10,2,6] [5,11,12,11] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨e13, n5_11, n11_12, e12, trivial⟩
            · exact key M [1,2,4,6,10] [13,5,12] [2,4,10,2,6] [5,12,13] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨e13, n5_12, e12, trivial⟩
          · exact key M [1,2,4,6,10] [13,0,7,9] [2,4,10,2,6] [0,7,9,7] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_7, n7_9, e9, trivial⟩
          · exact key M [1,2,4,6,10] [13,0,8,9] [2,4,10,2,6] [0,8,9,8] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_8, n8_9, e9, trivial⟩
          · exact key M [1,2,4,5,6,11] [13,0,9,10] [2,4,5,11,2,6] [0,9,10,13] (by decide) ⟨n1_2, n2_4, n4_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, e10, trivial⟩
          · exact key M [1,2,4,5,6,12] [13,0,9,11] [2,4,5,12,2,6] [0,9,11,0] (by decide) ⟨n1_2, n2_4, n4_5, n5_12, e6, n12_6, trivial⟩ ⟨n13_0, n0_9, e9, n11_0, trivial⟩
          · exact key M [1,2,4,5,6,11] [13,0,9,12] [2,4,5,11,2,6] [0,9,12,0] (by decide) ⟨n1_2, n2_4, n4_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
          · exact key M [1,2,4,6,10] [13,0,9] [2,4,10,2,6] [0,9,13] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
        · exact key M [1,3,5,6,11] [13,0,2,4,7] [3,5,11,3,6] [0,7,4,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, e4, n7_2, trivial⟩
        · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [1,0,2,7] [13,5,6,11] [2,7,0,1] [5,11,13,6] (by decide) ⟨n1_2, n0_7, e2, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2] [13,5,6,11] [2,1] [5,11,13,6] (by decide) ⟨n1_2, e2, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,3,4,6,10] [13,0,2,5,7,11] [3,4,10,4,6] [0,7,5,11,2,0] (by decide) ⟨n1_3, n3_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_7, e2, n5_11, n7_2, n11_0, trivial⟩
          · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [1,3,5,12] [13,0,2,4,7] [3,5,12,1] [0,7,4,13,2] (by decide) ⟨n1_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_7, n2_4, e4, n7_2, trivial⟩
            · rcases c9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [1,2,4,6,10] [13,0,9] [2,4,10,4,6] [0,9,0] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
              · exact key M [1,2,4,6,10] [13,0,3,5,9,11] [2,4,10,4,6] [0,9,5,11,3,0] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, n3_5, n5_11, e9, n11_0, trivial⟩
              · exact key M [1,2,3,5,12] [13,0,4,9] [2,3,5,12,2] [0,9,13,4] (by decide) ⟨n1_2, n2_3, n3_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, e4, e9, trivial⟩
              · exact key M [1,3,4,6,10] [13,0,5,9,11] [3,4,10,4,6] [0,9,11,5,0] (by decide) ⟨n1_3, n3_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, n5_11, e9, n11_0, trivial⟩
              · exact key M [1,2,4,5,12] [13,0,6,9] [2,4,5,12,2] [0,9,0,6] (by decide) ⟨n1_2, n2_4, n4_5, n5_12, e12, trivial⟩ ⟨n13_0, n0_9, n6_0, e9, trivial⟩
              · exact key M [1,2,4,6,10] [13,0,7,9] [2,4,10,4,6] [0,7,9,7] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_7, n7_9, e9, trivial⟩
              · exact key M [1,2,4,6,10] [13,0,8,9] [2,4,10,4,6] [0,8,9,8] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_8, n8_9, e9, trivial⟩
              · exact key M [1,2,4,5,6,11] [13,0,9,10] [2,4,5,11,4,6] [0,9,10,13] (by decide) ⟨n1_2, n2_4, n4_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_9, e9, e10, trivial⟩
              · exact key M [1,3,4,6,10] [13,0,9,11] [3,4,10,4,6] [0,9,11,0] (by decide) ⟨n1_3, n3_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, e9, n11_0, trivial⟩
              · exact key M [1,3,4,6,10] [13,0,9,12] [3,4,10,4,6] [0,9,12,0] (by decide) ⟨n1_3, n3_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, e9, n12_0, trivial⟩
              · exact key M [1,2,4,6,10] [13,0,9] [2,4,10,4,6] [0,9,13] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_9, e9, trivial⟩
            · exact key M [1,2,4,6,10] [13,3,5,12] [2,4,10,4,6] [5,5,12,3] (by decide) ⟨n1_2, n2_4, n4_10, e6, n10_6, trivial⟩ ⟨e13, n3_5, n5_12, e12, trivial⟩
            · exact key M [1,0,2,6,7] [13,4,5,12] [2,7,6,0,1] [5,5,12,4] (by decide) ⟨n1_2, n0_7, e2, n6_0, n7_1, trivial⟩ ⟨e13, n4_5, n5_12, e12, trivial⟩
            · exact key M [1,3,4,6,10] [13,5,12] [3,4,10,4,6] [5,12,5] (by decide) ⟨n1_3, n3_4, n4_10, e6, n10_6, trivial⟩ ⟨e13, n5_12, e12, trivial⟩
            · exact key M [1,3,5,7,12] [13,0,2,4,8] [3,5,12,1,7] [0,8,4,13,2] (by decide) ⟨n1_3, n3_5, n5_12, n7_1, e12, trivial⟩ ⟨n13_0, n0_8, n2_4, e4, n8_2, trivial⟩
            · exact key M [1,3,5,8,12] [13,0,2,4,7] [3,5,12,1,8] [0,7,4,13,2] (by decide) ⟨n1_3, n3_5, n5_12, n8_1, e12, trivial⟩ ⟨n13_0, n0_7, n2_4, e4, n7_2, trivial⟩
            · exact key M [1,3,5,9,12] [13,0,2,4,7] [3,5,12,1,9] [0,7,4,13,2] (by decide) ⟨n1_3, n3_5, n5_12, n9_1, e12, trivial⟩ ⟨n13_0, n0_7, n2_4, e4, n7_2, trivial⟩
            · exact key M [1,0,2,6,7] [13,5,10,12] [2,7,6,0,1] [5,12,5,10] (by decide) ⟨n1_2, n0_7, e2, n6_0, n7_1, trivial⟩ ⟨e13, n5_12, n10_5, e12, trivial⟩
            · exact key M [1,3,4,6,10] [13,5,11,12] [3,4,10,4,6] [5,11,12,11] (by decide) ⟨n1_3, n3_4, n4_10, e6, n10_6, trivial⟩ ⟨e13, n5_11, n11_12, e12, trivial⟩
            · exact key M [1,3,4,6,10] [13,5,12] [3,4,10,4,6] [5,12,13] (by decide) ⟨n1_3, n3_4, n4_10, e6, n10_6, trivial⟩ ⟨e13, n5_12, e12, trivial⟩
          · exact key M [1,2,7] [13,5,6,11] [2,7,1] [5,11,13,6] (by decide) ⟨n1_2, e2, n7_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,8] [13,5,6,11] [2,8,1] [5,11,13,6] (by decide) ⟨n1_2, e2, n8_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,2,9] [13,5,6,11] [2,9,1] [5,11,13,6] (by decide) ⟨n1_2, e2, n9_1, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,3,4,5,6,11] [13,0,2,7,10] [3,4,5,11,4,6] [0,7,10,2,13] (by decide) ⟨n1_3, n3_4, n4_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, e10, trivial⟩
          · exact key M [1,0,2,7,11] [13,5,6,12] [2,7,11,1,0] [5,12,13,6] (by decide) ⟨n1_2, n0_7, e2, n7_1, n11_0, trivial⟩ ⟨e13, n5_12, n6_13, n12_6, trivial⟩
          · exact key M [1,0,2,7,12] [13,5,6,11] [2,7,12,1,0] [5,11,13,6] (by decide) ⟨n1_2, n0_7, e2, n7_1, n12_0, trivial⟩ ⟨e13, n5_11, n6_13, n11_6, trivial⟩
          · exact key M [1,3,4,6,10] [13,0,2,7] [3,4,10,4,6] [0,7,13,2] (by decide) ⟨n1_3, n3_4, n4_10, e6, n10_6, trivial⟩ ⟨n13_0, n0_7, e2, n7_2, trivial⟩
        · exact key M [1,3,5,6,11] [13,0,2,4,7] [3,5,11,5,6] [0,7,4,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, e4, n7_2, trivial⟩
        · exact key M [1,3,5,6,7,11] [13,0,2,4,8] [3,5,11,7,1,6] [0,8,4,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n7_1, n11_6, trivial⟩ ⟨n13_0, n0_8, n2_4, e4, n8_2, trivial⟩
        · exact key M [1,3,5,6,8,11] [13,0,2,4,7] [3,5,11,8,1,6] [0,7,4,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n8_1, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, e4, n7_2, trivial⟩
        · exact key M [1,3,5,6,9,11] [13,0,2,4,7] [3,5,11,9,1,6] [0,7,4,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n9_1, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, e4, n7_2, trivial⟩
        · exact key M [1,3,5,6,10,11] [13,0,2,4,7] [3,5,11,10,5,6] [0,7,4,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n10_5, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, e4, n7_2, trivial⟩
        · exact key M [1,3,5,6,11] [13,0,2,4,7] [3,5,11,11,6] [0,7,4,13,2] (by decide) ⟨n1_3, n3_5, n5_11, e6, n11_6, trivial⟩ ⟨n13_0, n0_7, n2_4, e4, n7_2, trivial⟩
        · exact key M [1,3,5,6,12] [13,0,2,4,7] [3,5,12,12,6] [0,7,4,13,2] (by decide) ⟨n1_3, n3_5, n5_12, e6, n12_6, trivial⟩ ⟨n13_0, n0_7, n2_4, e4, n7_2, trivial⟩
  · exact key M [1,0,3,5,7,11] [13,6] [3,7,5,11,1,0] [6,13] (by decide) ⟨n1_3, n0_7, n3_5, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, n6_13, trivial⟩
  · exact key M [1,0,3,5,8,11] [13,2,4,6,7,10] [3,8,5,11,1,0] [7,4,10,13,2,6] (by decide) ⟨n1_3, n0_8, n3_5, n5_11, n8_1, n11_0, trivial⟩ ⟨e13, n2_4, n4_10, n6_13, n7_2, n10_6, trivial⟩
  · exact key M [1,0,3,5,7,11] [13,2,4,6,8,10] [3,7,5,11,1,0] [8,4,10,13,2,6] (by decide) ⟨n1_3, n0_7, n3_5, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, n2_4, n4_10, n6_13, n8_2, n10_6, trivial⟩
  · exact key M [1,0,3,5,7,11] [13,2,4,6,9,10] [3,7,5,11,1,0] [9,4,10,13,2,6] (by decide) ⟨n1_3, n0_7, n3_5, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, n2_4, n4_10, n6_13, n9_2, n10_6, trivial⟩
  · exact key M [1,0,2,4,5,7,11] [13,6,10] [2,7,4,5,11,1,0] [10,13,6] (by decide) ⟨n1_2, n0_7, n2_4, n4_5, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, n6_13, n10_6, trivial⟩
  · exact key M [1,0,3,5,7,12] [13,6,11] [3,7,5,12,1,0] [11,13,6] (by decide) ⟨n1_3, n0_7, n3_5, n5_12, n7_1, n12_0, trivial⟩ ⟨e13, n6_13, n11_6, trivial⟩
  · exact key M [1,0,3,5,7,11] [13,6,12] [3,7,5,11,1,0] [12,13,6] (by decide) ⟨n1_3, n0_7, n3_5, n5_11, n7_1, n11_0, trivial⟩ ⟨e13, n6_13, n12_6, trivial⟩
