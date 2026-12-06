import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29099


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
    (h : 7 ∈ LA ∧ 11 ∈ LB ∧ (∀ v ∈ LA, v ∉ LB) ∧ LA.length = sa.length ∧ LB.length = sb.length ∧
      (∀ w ∈ sa, w ∈ LA) ∧ (∀ w ∈ sb, w ∈ LB))
    (ha : Arcs M LA sa) (hb : Arcs M LB sb) :
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨h3, h5, hd, hla, hlb, hsa, hsb⟩ := h
  obtain ⟨p, hp0, hp1, hp2⟩ := walkA M LA 7 h3 (arcs_ok M LA LA sa ha hla hsa)
  obtain ⟨q, hq0, hq1, hq2⟩ := walkA M LB 11 h5 (arcs_ok M LB LB sb hb hlb hsb)
  refine ⟨p, q, hp0, hq0, fun i => ⟨hp1 i, hq1 i⟩, ?_⟩
  intro i j h
  exact hd _ (hp2 i) (h ▸ hq2 j)

end PEqualNP.Outside.L_lib_29099

set_option maxHeartbeats 20000000 in
open PEqualNP.Outside.L_lib_29099 in
theorem PEqualNP.Outside.L_lib_29099 : (
  let N : List (List ℕ) := [[1, 3], [2, 9], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [2, 12], [0, 13], [0, 2], [0, 1]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  have n0_1 : 1 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 1 (by simp [N])
  have n0_3 : 3 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 3 (by simp [N])
  have n1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by simp [N])
  have n1_9 : 9 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 9 (by simp [N])
  have n2_0 : 0 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 0 (by simp [N])
  have n2_14 : 14 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 14 (by simp [N])
  have n3_1 : 1 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 1 (by simp [N])
  have n3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by simp [N])
  have n4_2 : 2 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 2 (by simp [N])
  have n4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 5 (by simp [N])
  have n5_1 : 1 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 1 (by simp [N])
  have n5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by simp [N])
  have n6_2 : 2 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 2 (by simp [N])
  have n6_7 : 7 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 7 (by simp [N])
  have n7_1 : 1 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 1 (by simp [N])
  have n7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have n8_1 : 1 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 1 (by simp [N])
  have n8_2 : 2 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 2 (by simp [N])
  have n9_2 : 2 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 2 (by simp [N])
  have n9_10 : 10 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 10 (by simp [N])
  have n10_0 : 0 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 0 (by simp [N])
  have n10_11 : 11 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 11 (by simp [N])
  have n11_2 : 2 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 2 (by simp [N])
  have n11_12 : 12 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 12 (by simp [N])
  have n12_0 : 0 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 0 (by simp [N])
  have n12_13 : 13 ∈ M.getD 12 [] := (hM 12 (by norm_num)).1 13 (by simp [N])
  have n13_0 : 0 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 0 (by simp [N])
  have n13_2 : 2 ∈ M.getD 13 [] := (hM 13 (by norm_num)).1 2 (by simp [N])
  have n14_0 : 0 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 0 (by simp [N])
  have n14_1 : 1 ∈ M.getD 14 [] := (hM 14 (by norm_num)).1 1 (by simp [N])
  obtain ⟨w0, e0, x0⟩ := extra (M.getD 0 []) (N.getD 0 []) (by simp [N]) (hM 0 (by norm_num)).2.2
  have c0 : w0 = 2 ∨ w0 = 4 ∨ w0 = 5 ∨ w0 = 6 ∨ w0 = 7 ∨ w0 = 8 ∨ w0 = 9 ∨ w0 = 10 ∨ w0 = 11 ∨ w0 = 12 ∨ w0 = 13 ∨ w0 = 14 := by
    have := (hM 0 (by norm_num)).2.1 w0 e0
    simp [N] at x0
    omega
  obtain ⟨w1, e1, x1⟩ := extra (M.getD 1 []) (N.getD 1 []) (by simp [N]) (hM 1 (by norm_num)).2.2
  have c1 : w1 = 0 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 7 ∨ w1 = 8 ∨ w1 = 10 ∨ w1 = 11 ∨ w1 = 12 ∨ w1 = 13 ∨ w1 = 14 := by
    have := (hM 1 (by norm_num)).2.1 w1 e1
    simp [N] at x1
    omega
  obtain ⟨w2, e2, x2⟩ := extra (M.getD 2 []) (N.getD 2 []) (by simp [N]) (hM 2 (by norm_num)).2.2
  have c2 : w2 = 1 ∨ w2 = 3 ∨ w2 = 4 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 9 ∨ w2 = 10 ∨ w2 = 11 ∨ w2 = 12 ∨ w2 = 13 := by
    have := (hM 2 (by norm_num)).2.1 w2 e2
    simp [N] at x2
    omega
  obtain ⟨w3, e3, x3⟩ := extra (M.getD 3 []) (N.getD 3 []) (by simp [N]) (hM 3 (by norm_num)).2.2
  have c3 : w3 = 0 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 ∨ w3 = 11 ∨ w3 = 12 ∨ w3 = 13 ∨ w3 = 14 := by
    have := (hM 3 (by norm_num)).2.1 w3 e3
    simp [N] at x3
    omega
  obtain ⟨w4, e4, x4⟩ := extra (M.getD 4 []) (N.getD 4 []) (by simp [N]) (hM 4 (by norm_num)).2.2
  have c4 : w4 = 0 ∨ w4 = 1 ∨ w4 = 3 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 ∨ w4 = 10 ∨ w4 = 11 ∨ w4 = 12 ∨ w4 = 13 ∨ w4 = 14 := by
    have := (hM 4 (by norm_num)).2.1 w4 e4
    simp [N] at x4
    omega
  obtain ⟨w5, e5, x5⟩ := extra (M.getD 5 []) (N.getD 5 []) (by simp [N]) (hM 5 (by norm_num)).2.2
  have c5 : w5 = 0 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 ∨ w5 = 11 ∨ w5 = 12 ∨ w5 = 13 ∨ w5 = 14 := by
    have := (hM 5 (by norm_num)).2.1 w5 e5
    simp [N] at x5
    omega
  obtain ⟨w6, e6, x6⟩ := extra (M.getD 6 []) (N.getD 6 []) (by simp [N]) (hM 6 (by norm_num)).2.2
  have c6 : w6 = 0 ∨ w6 = 1 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 ∨ w6 = 11 ∨ w6 = 12 ∨ w6 = 13 ∨ w6 = 14 := by
    have := (hM 6 (by norm_num)).2.1 w6 e6
    simp [N] at x6
    omega
  obtain ⟨w7, e7, x7⟩ := extra (M.getD 7 []) (N.getD 7 []) (by simp [N]) (hM 7 (by norm_num)).2.2
  have c7 : w7 = 0 ∨ w7 = 2 ∨ w7 = 3 ∨ w7 = 4 ∨ w7 = 5 ∨ w7 = 6 ∨ w7 = 9 ∨ w7 = 10 ∨ w7 = 11 ∨ w7 = 12 ∨ w7 = 13 ∨ w7 = 14 := by
    have := (hM 7 (by norm_num)).2.1 w7 e7
    simp [N] at x7
    omega
  obtain ⟨w8, e8, x8⟩ := extra (M.getD 8 []) (N.getD 8 []) (by simp [N]) (hM 8 (by norm_num)).2.2
  have c8 : w8 = 0 ∨ w8 = 3 ∨ w8 = 4 ∨ w8 = 5 ∨ w8 = 6 ∨ w8 = 7 ∨ w8 = 9 ∨ w8 = 10 ∨ w8 = 11 ∨ w8 = 12 ∨ w8 = 13 ∨ w8 = 14 := by
    have := (hM 8 (by norm_num)).2.1 w8 e8
    simp [N] at x8
    omega
  obtain ⟨w9, e9, x9⟩ := extra (M.getD 9 []) (N.getD 9 []) (by simp [N]) (hM 9 (by norm_num)).2.2
  have c9 : w9 = 0 ∨ w9 = 1 ∨ w9 = 3 ∨ w9 = 4 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 11 ∨ w9 = 12 ∨ w9 = 13 ∨ w9 = 14 := by
    have := (hM 9 (by norm_num)).2.1 w9 e9
    simp [N] at x9
    omega
  obtain ⟨w10, e10, x10⟩ := extra (M.getD 10 []) (N.getD 10 []) (by simp [N]) (hM 10 (by norm_num)).2.2
  have c10 : w10 = 1 ∨ w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 ∨ w10 = 12 ∨ w10 = 13 ∨ w10 = 14 := by
    have := (hM 10 (by norm_num)).2.1 w10 e10
    simp [N] at x10
    omega
  obtain ⟨w11, e11, x11⟩ := extra (M.getD 11 []) (N.getD 11 []) (by simp [N]) (hM 11 (by norm_num)).2.2
  have c11 : w11 = 0 ∨ w11 = 1 ∨ w11 = 3 ∨ w11 = 4 ∨ w11 = 5 ∨ w11 = 6 ∨ w11 = 7 ∨ w11 = 8 ∨ w11 = 9 ∨ w11 = 10 ∨ w11 = 13 ∨ w11 = 14 := by
    have := (hM 11 (by norm_num)).2.1 w11 e11
    simp [N] at x11
    omega
  obtain ⟨w12, e12, x12⟩ := extra (M.getD 12 []) (N.getD 12 []) (by simp [N]) (hM 12 (by norm_num)).2.2
  have c12 : w12 = 1 ∨ w12 = 2 ∨ w12 = 3 ∨ w12 = 4 ∨ w12 = 5 ∨ w12 = 6 ∨ w12 = 7 ∨ w12 = 8 ∨ w12 = 9 ∨ w12 = 10 ∨ w12 = 11 ∨ w12 = 14 := by
    have := (hM 12 (by norm_num)).2.1 w12 e12
    simp [N] at x12
    omega
  obtain ⟨w13, e13, x13⟩ := extra (M.getD 13 []) (N.getD 13 []) (by simp [N]) (hM 13 (by norm_num)).2.2
  have c13 : w13 = 1 ∨ w13 = 3 ∨ w13 = 4 ∨ w13 = 5 ∨ w13 = 6 ∨ w13 = 7 ∨ w13 = 8 ∨ w13 = 9 ∨ w13 = 10 ∨ w13 = 11 ∨ w13 = 12 ∨ w13 = 14 := by
    have := (hM 13 (by norm_num)).2.1 w13 e13
    simp [N] at x13
    omega
  obtain ⟨w14, e14, x14⟩ := extra (M.getD 14 []) (N.getD 14 []) (by simp [N]) (hM 14 (by norm_num)).2.2
  have c14 : w14 = 2 ∨ w14 = 3 ∨ w14 = 4 ∨ w14 = 5 ∨ w14 = 6 ∨ w14 = 7 ∨ w14 = 8 ∨ w14 = 9 ∨ w14 = 10 ∨ w14 = 11 ∨ w14 = 12 ∨ w14 = 13 := by
    have := (hM 14 (by norm_num)).2.1 w14 e14
    simp [N] at x14
    omega
  rcases c8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key M [7,0,3,4,5,6,8] [11,1,2,14] [8,3,4,5,6,7,0] [2,2,14,1] (by decide) ⟨n7_8, n0_3, n3_4, n4_5, n5_6, n6_7, e8, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
  · exact key M [7,3,4,5,6,8] [11,1,2,14] [8,4,5,6,7,3] [2,2,14,1] (by decide) ⟨n7_8, n3_4, n4_5, n5_6, n6_7, e8, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
  · exact key M [7,4,5,6,8] [11,1,2,14] [8,5,6,7,4] [2,2,14,1] (by decide) ⟨n7_8, n4_5, n5_6, n6_7, e8, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
  · exact key M [7,5,6,8] [11,1,2,14] [8,6,7,5] [2,2,14,1] (by decide) ⟨n7_8, n5_6, n6_7, e8, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
  · exact key M [7,6,8] [11,1,2,14] [8,7,6] [2,2,14,1] (by decide) ⟨n7_8, n6_7, e8, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
  · exact key M [7,8] [11,1,2,14] [8,7] [2,2,14,1] (by decide) ⟨n7_8, e8, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
  · exact key M [7,0,3,4,5,6,8,9,10] [11,1,2,14] [8,3,4,5,6,7,9,10,0] [2,2,14,1] (by decide) ⟨n7_8, n0_3, n3_4, n4_5, n5_6, n6_7, e8, n9_10, n10_0, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
  · exact key M [7,0,3,4,5,6,8,10] [11,1,2,14] [8,3,4,5,6,7,10,0] [2,2,14,1] (by decide) ⟨n7_8, n0_3, n3_4, n4_5, n5_6, n6_7, e8, n10_0, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
  · rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key M [7,1,2,14] [11,0,3,4,5,6,12] [1,2,14,1] [12,3,4,5,6,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, n5_6, e6, n12_0, trivial⟩
    · rcases c14 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key M [7,0,1,9,10] [11,2,14] [1,1,9,10,0] [2,14,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, e14, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,3,4,14] [1,1,9,10,0] [2,14,4,2,3] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n3_4, n4_2, e14, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,4,14] [1,1,9,10,0] [2,14,2,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n4_2, e14, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,5,6,14] [1,1,9,10,0] [2,14,6,2,5] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n5_6, n6_2, e14, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,6,14] [1,1,9,10,0] [2,14,2,6] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n6_2, e14, trivial⟩
      · exact key M [7,2,8,14] [11,0,1,9,10,12] [8,14,2,7] [12,1,9,10,0,0] (by decide) ⟨n7_8, n2_14, n8_2, e14, trivial⟩ ⟨n11_12, n0_1, n1_9, n9_10, n10_0, n12_0, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,8,14] [1,1,9,10,0] [2,14,2,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n8_2, e14, trivial⟩
      · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [7,0,1] [11,2,9,14] [1,1,0] [2,14,2,9] (by decide) ⟨n7_1, n0_1, e1, trivial⟩ ⟨n11_2, n2_14, n9_2, e14, trivial⟩
        · exact key M [7,1,3] [11,2,9,14] [1,3,1] [2,14,2,9] (by decide) ⟨n7_1, e1, n3_1, trivial⟩ ⟨n11_2, n2_14, n9_2, e14, trivial⟩
        · exact key M [7,1,4,5] [11,2,9,14] [1,4,5,1] [2,14,2,9] (by decide) ⟨n7_1, e1, n4_5, n5_1, trivial⟩ ⟨n11_2, n2_14, n9_2, e14, trivial⟩
        · exact key M [7,1,5] [11,2,9,14] [1,5,1] [2,14,2,9] (by decide) ⟨n7_1, e1, n5_1, trivial⟩ ⟨n11_2, n2_14, n9_2, e14, trivial⟩
        · exact key M [7,1,6] [11,2,9,14] [1,6,7] [2,14,2,9] (by decide) ⟨n7_1, e1, n6_7, trivial⟩ ⟨n11_2, n2_14, n9_2, e14, trivial⟩
        · exact key M [7,1] [11,2,9,14] [1,7] [2,14,2,9] (by decide) ⟨n7_1, e1, trivial⟩ ⟨n11_2, n2_14, n9_2, e14, trivial⟩
        · exact key M [7,1,8] [11,2,9,14] [1,8,1] [2,14,2,9] (by decide) ⟨n7_1, e1, n8_1, trivial⟩ ⟨n11_2, n2_14, n9_2, e14, trivial⟩
        · exact key M [7,0,1,10] [11,2,9,14] [1,1,10,0] [2,14,2,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, n2_14, n9_2, e14, trivial⟩
        · exact key M [7,2,8,9,14] [11,0,1,12] [8,14,2,2,9] [12,1,11,0] (by decide) ⟨n7_8, n2_14, n8_2, n9_2, e14, trivial⟩ ⟨n11_12, n0_1, e1, n12_0, trivial⟩
        · exact key M [7,0,1,12] [11,2,9,14] [1,1,12,0] [2,14,2,9] (by decide) ⟨n7_1, n0_1, e1, n12_0, trivial⟩ ⟨n11_2, n2_14, n9_2, e14, trivial⟩
        · exact key M [7,0,1,13] [11,2,9,14] [1,1,13,0] [2,14,2,9] (by decide) ⟨n7_1, n0_1, e1, n13_0, trivial⟩ ⟨n11_2, n2_14, n9_2, e14, trivial⟩
        · exact key M [7,1,14] [11,0,2,3,4] [1,14,1] [2,3,0,4,2] (by decide) ⟨n7_1, e1, n14_1, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
      · rcases c9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [7,0,1,9] [11,2,10,14] [1,1,9,0] [2,14,11,10] (by decide) ⟨n7_1, n0_1, n1_9, e9, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
        · exact key M [7,1,9] [11,2,10,14] [1,9,1] [2,14,11,10] (by decide) ⟨n7_1, n1_9, e9, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
        · exact key M [7,1,3,9] [11,2,10,14] [1,9,1,3] [2,14,11,10] (by decide) ⟨n7_1, n1_9, n3_1, e9, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
        · exact key M [7,1,4,5,9] [11,2,10,14] [1,9,5,1,4] [2,14,11,10] (by decide) ⟨n7_1, n1_9, n4_5, n5_1, e9, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
        · exact key M [7,1,5,9] [11,2,10,14] [1,9,1,5] [2,14,11,10] (by decide) ⟨n7_1, n1_9, n5_1, e9, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
        · exact key M [7,1,6,9] [11,2,10,14] [1,9,7,6] [2,14,11,10] (by decide) ⟨n7_1, n1_9, n6_7, e9, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
        · exact key M [7,1,9] [11,2,10,14] [1,9,7] [2,14,11,10] (by decide) ⟨n7_1, n1_9, e9, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
        · exact key M [7,1,8,9] [11,2,10,14] [1,9,1,8] [2,14,11,10] (by decide) ⟨n7_1, n1_9, n8_1, e9, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [7,1,9,10] [11,0,2,3,4] [1,9,10,1] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
          · exact key M [7,2,8,10,14] [11,0,1,9,12] [8,14,2,2,10] [12,1,9,11,0] (by decide) ⟨n7_8, n2_14, n8_2, e10, e14, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,2,3,4,8,10,14] [11,0,1,9,12] [8,14,4,2,2,3,10] [12,1,9,11,0] (by decide) ⟨n7_8, n2_14, n3_4, n4_2, n8_2, e10, e14, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,2,4,8,10,14] [11,0,1,9,12] [8,14,2,2,4,10] [12,1,9,11,0] (by decide) ⟨n7_8, n2_14, n4_2, n8_2, e10, e14, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,2,5,6,8,10,14] [11,0,1,9,12] [8,14,6,2,2,5,10] [12,1,9,11,0] (by decide) ⟨n7_8, n2_14, n5_6, n6_2, n8_2, e10, e14, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,1,6,9,10] [11,0,2,3,4] [1,9,7,10,6] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n6_7, n9_10, e10, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
          · exact key M [7,1,9,10] [11,0,2,3,4] [1,9,10,7] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
          · exact key M [7,1,8,9,10] [11,0,2,3,4] [1,9,1,10,8] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n8_1, n9_10, e10, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
          · exact key M [7,1,9,10] [11,0,2,3,4] [1,9,10,9] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
          · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [7,0,1] [11,2,10,14] [1,1,0] [2,14,11,10] (by decide) ⟨n7_1, n0_1, e1, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
            · exact key M [7,1,3] [11,2,10,14] [1,3,1] [2,14,11,10] (by decide) ⟨n7_1, e1, n3_1, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
            · exact key M [7,1,4,5] [11,2,10,14] [1,4,5,1] [2,14,11,10] (by decide) ⟨n7_1, e1, n4_5, n5_1, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
            · exact key M [7,1,5] [11,2,10,14] [1,5,1] [2,14,11,10] (by decide) ⟨n7_1, e1, n5_1, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
            · exact key M [7,1,6] [11,2,10,14] [1,6,7] [2,14,11,10] (by decide) ⟨n7_1, e1, n6_7, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
            · exact key M [7,1] [11,2,10,14] [1,7] [2,14,11,10] (by decide) ⟨n7_1, e1, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
            · exact key M [7,1,8] [11,2,10,14] [1,8,1] [2,14,11,10] (by decide) ⟨n7_1, e1, n8_1, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
            · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [7,1,2] [11,0,3,4,5,12] [1,2,1] [12,3,4,5,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, trivial⟩
                · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [7,0,3,4,5,6] [11,1,2] [0,3,4,5,6,7] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,2,10,12,13,14] [11,0,1,9] [2,14,12,13,2,10] [0,1,9,11] (by decide) ⟨e7, n2_14, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,9] [2,3,0,4,2] [1,9,11] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, n1_9, e9, trivial⟩
                    · exact key M [7,2,10,12,13,14] [11,1,3,9] [2,14,12,13,2,10] [3,9,1,11] (by decide) ⟨e7, n2_14, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n1_9, n3_1, e9, trivial⟩
                    · exact key M [7,2,10,12,13,14] [11,1,4,5,9] [2,14,12,13,2,10] [4,9,5,1,11] (by decide) ⟨e7, n2_14, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n1_9, n4_5, n5_1, e9, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,5,9] [2,3,0,4,2] [5,9,1,11] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, n1_9, n5_1, e9, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,6,9] [2,3,0,4,2] [6,9,1,11] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, n1_9, e6, e9, trivial⟩
                    · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,3,4] [11,1,9,12,13] [2,3,0,4,2] [12,9,11,13,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, e9, n12_13, e13, trivial⟩
                      · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,0,2] [11,1,3,9,12,13] [2,2,0] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,4] [11,1,3,9,12,13] [2,4,0,2] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, n4_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,5] [11,1,3,9,12,13] [2,5,0,2] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, e5, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,6] [11,1,3,9,12,13] [2,6,0,2] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, n6_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2] [11,1,3,9,12,13] [2,7,0] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,8,12] [1,2,1] [12,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,9,12] [1,2,1] [12,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,10,12] [1,2,1] [12,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,13] [1,2,1] [12,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,14] [1,2,1] [12,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n14_0, trivial⟩
                      · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,0,2,3] [11,1,4,5,9,12,13] [2,3,0,2] [12,9,5,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                        · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact key M [7,1,2] [11,0,3,4,12] [1,2,1] [12,3,4,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, e4, n12_0, trivial⟩
                          · exact key M [7,0,2,3,5] [11,1,4,9,12,13] [2,3,0,5,2] [12,9,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, e5, trivial⟩ ⟨n11_12, n1_9, e4, e9, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,3,4,12,13] [1,1,10,0] [12,4,3,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n3_4, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,2,3,5] [11,1,4,6,9,12,13] [2,3,0,5,2] [12,9,6,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, e5, trivial⟩ ⟨n11_12, n1_9, e4, e6, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,4,10,12,13] [11,0,2,3,5] [1,10,7,12,13,4] [2,3,0,5,2] (by decide) ⟨n7_1, e1, e4, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, e5, trivial⟩
                          · exact key M [7,0,1,10] [11,4,8,12,13] [1,1,10,0] [12,8,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, e8, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,9,12,13] [1,1,10,0] [12,9,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13] [1,2,1] [12,10,11,13,4] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,12,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,13,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13,14] [1,2,1] [12,14,11,13,4,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, e14, trivial⟩
                        · exact key M [7,0,2,3,6] [11,1,4,5,9,12,13] [2,3,0,6,2] [12,9,5,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, n6_2, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,3] [11,1,4,5,9,12,13] [2,3,0,7] [12,9,5,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,3,8,12] [1,2,1] [12,3,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,9,12] [1,2,1] [12,3,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,10,12] [1,2,1] [12,3,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,13] [1,2,1] [12,3,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,14] [1,2,1] [12,3,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n14_0, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,5,9,12,13] [2,3,0,4,2] [12,9,1,11,13,5] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, n5_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,6,9,12,13] [2,3,0,4,2] [12,9,1,11,13,6] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, e6, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,10,12,13] [11,0,2,3,4] [1,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,0,1,10] [11,8,12,13] [1,1,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,10] [11,9,12,13] [1,1,10,0] [12,11,13,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13] [1,2,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13,14] [1,2,1] [12,11,13,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
                    · exact key M [7,0,1,10] [11,8] [1,1,10,0] [8,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨e11, e8, trivial⟩
                    · exact key M [7,0,1,10] [11,9] [1,1,10,0] [9,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨e11, e9, trivial⟩
                    · exact key M [7,1,2] [11,10] [1,2,1] [10,11] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, trivial⟩
                    · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,3,4] [11,1,9,12] [2,3,0,4,2] [12,9,11,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, e9, e12, trivial⟩
                      · exact key M [7,2,10,12,14] [11,0,1,9,13] [2,14,12,2,10] [13,1,9,11,0] (by decide) ⟨e7, n2_14, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,2,3,4,10,12,14] [11,0,1,9,13] [2,14,4,2,12,3,10] [13,1,9,11,0] (by decide) ⟨e7, n2_14, n3_4, n4_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,2,4,10,12,14] [11,0,1,9,13] [2,14,2,12,4,10] [13,1,9,11,0] (by decide) ⟨e7, n2_14, n4_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,5,9,12] [2,3,0,4,2] [12,9,1,11,5] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, n5_1, e9, e12, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,6,9,12] [2,3,0,4,2] [12,9,1,11,6] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, e6, e9, e12, trivial⟩
                      · exact key M [7,2,10,12,14] [11,0,1,9,13] [2,14,12,7,10] [13,1,9,11,0] (by decide) ⟨e7, n2_14, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,0,1,10] [11,8,12] [1,1,10,0] [12,11,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, e12, trivial⟩
                      · exact key M [7,0,1,10] [11,9,12] [1,1,10,0] [12,11,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12] [1,2,1] [12,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, trivial⟩
                      · exact key M [7,0,1,10] [11,12] [1,1,10,0] [12,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12,14] [1,2,1] [12,11,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, e14, trivial⟩
                    · exact key M [7,1,2] [11,10,14] [1,2,1] [14,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, e14, trivial⟩
                  · exact key M [7,3,4,5,6] [11,1,2] [3,4,5,6,7] [2,2,1] (by decide) ⟨e7, n3_4, n4_5, n5_6, n6_7, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,4,5,6] [11,1,2] [4,5,6,7] [2,2,1] (by decide) ⟨e7, n4_5, n5_6, n6_7, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,5,6] [11,1,2] [5,6,7] [2,2,1] (by decide) ⟨e7, n5_6, n6_7, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,6] [11,1,2] [6,7] [2,2,1] (by decide) ⟨e7, n6_7, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,6,9,10] [11,1,2] [9,3,4,5,6,7,10,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n9_10, n10_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,6,10] [11,1,2] [10,3,4,5,6,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n10_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,2,8,10,12,13,14] [11,0,1,9] [8,14,2,12,13,2,10] [0,1,9,11] (by decide) ⟨n7_8, n2_14, n8_2, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,9] [8,3,0,4,2,2] [1,9,11] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, n1_9, e9, trivial⟩
                    · exact key M [7,2,8,10,12,13,14] [11,1,3,9] [8,14,2,12,13,2,10] [3,9,1,11] (by decide) ⟨n7_8, n2_14, n8_2, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n1_9, n3_1, e9, trivial⟩
                    · exact key M [7,2,8,10,12,13,14] [11,1,4,5,9] [8,14,2,12,13,2,10] [4,9,5,1,11] (by decide) ⟨n7_8, n2_14, n8_2, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n1_9, n4_5, n5_1, e9, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,5,9] [8,3,0,4,2,2] [5,9,1,11] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, n1_9, n5_1, e9, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,6,9] [8,3,0,4,2,2] [6,9,1,11] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, n1_9, e6, e9, trivial⟩
                    · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,3,4,8] [11,1,9,12,13] [8,3,0,4,2,2] [12,9,11,13,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, e9, n12_13, e13, trivial⟩
                      · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,0,2,8] [11,1,3,9,12,13] [8,2,0,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,4,8] [11,1,3,9,12,13] [8,4,0,2,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,5,8] [11,1,3,9,12,13] [8,5,0,2,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, e5, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,6,8] [11,1,3,9,12,13] [8,6,0,2,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, n6_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,8] [11,1,3,9,12,13] [8,7,0,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,8,12] [1,2,1] [12,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,9,12] [1,2,1] [12,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,10,12] [1,2,1] [12,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,13] [1,2,1] [12,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,14] [1,2,1] [12,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n14_0, trivial⟩
                      · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,0,2,3,8] [11,1,4,5,9,12,13] [8,3,0,2,2] [12,9,5,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n8_2, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                        · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact key M [7,1,2] [11,0,3,4,12] [1,2,1] [12,3,4,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, e4, n12_0, trivial⟩
                          · exact key M [7,0,2,3,5,8] [11,1,4,9,12,13] [8,3,0,5,2,2] [12,9,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, e5, n8_2, trivial⟩ ⟨n11_12, n1_9, e4, e9, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,3,4,12,13] [1,1,10,0] [12,4,3,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n3_4, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,2,3,5,8] [11,1,4,6,9,12,13] [8,3,0,5,2,2] [12,9,6,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, e5, n8_2, trivial⟩ ⟨n11_12, n1_9, e4, e6, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,4,10,12,13] [11,0,2,3,5] [1,10,7,12,13,4] [2,3,0,5,2] (by decide) ⟨n7_1, e1, e4, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, e5, trivial⟩
                          · exact key M [7,0,1,10] [11,4,8,12,13] [1,1,10,0] [12,8,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, e8, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,9,12,13] [1,1,10,0] [12,9,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13] [1,2,1] [12,10,11,13,4] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,12,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,13,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13,14] [1,2,1] [12,14,11,13,4,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, e14, trivial⟩
                        · exact key M [7,0,2,3,6,8] [11,1,4,5,9,12,13] [8,3,0,6,2,2] [12,9,5,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n6_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,3,8] [11,1,4,5,9,12,13] [8,3,0,7,2] [12,9,5,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n8_2, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,3,8,12] [1,2,1] [12,3,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,9,12] [1,2,1] [12,3,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,10,12] [1,2,1] [12,3,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,13] [1,2,1] [12,3,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,14] [1,2,1] [12,3,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n14_0, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,5,9,12,13] [8,3,0,4,2,2] [12,9,1,11,13,5] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n5_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,6,9,12,13] [8,3,0,4,2,2] [12,9,1,11,13,6] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, e6, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,10,12,13] [11,0,2,3,4] [1,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,0,1,10] [11,8,12,13] [1,1,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,10] [11,9,12,13] [1,1,10,0] [12,11,13,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13] [1,2,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13,14] [1,2,1] [12,11,13,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
                    · exact key M [7,0,1,10] [11,8] [1,1,10,0] [8,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨e11, e8, trivial⟩
                    · exact key M [7,0,1,10] [11,9] [1,1,10,0] [9,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨e11, e9, trivial⟩
                    · exact key M [7,1,2] [11,10] [1,2,1] [10,11] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, trivial⟩
                    · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,3,4,8] [11,1,9,12] [8,3,0,4,2,2] [12,9,11,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, e9, e12, trivial⟩
                      · exact key M [7,2,8,10,12,14] [11,0,1,9,13] [8,14,2,12,2,10] [13,1,9,11,0] (by decide) ⟨n7_8, n2_14, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,2,3,4,8,10,12,14] [11,0,1,9,13] [8,14,4,2,2,12,3,10] [13,1,9,11,0] (by decide) ⟨n7_8, n2_14, n3_4, n4_2, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,2,4,8,10,12,14] [11,0,1,9,13] [8,14,2,2,12,4,10] [13,1,9,11,0] (by decide) ⟨n7_8, n2_14, n4_2, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,5,9,12] [8,3,0,4,2,2] [12,9,1,11,5] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n5_1, e9, e12, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,6,9,12] [8,3,0,4,2,2] [12,9,1,11,6] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, e6, e9, e12, trivial⟩
                      · exact key M [7,2,8,10,12,14] [11,0,1,9,13] [8,14,2,12,7,10] [13,1,9,11,0] (by decide) ⟨n7_8, n2_14, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,0,1,10] [11,8,12] [1,1,10,0] [12,11,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, e12, trivial⟩
                      · exact key M [7,0,1,10] [11,9,12] [1,1,10,0] [12,11,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12] [1,2,1] [12,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, trivial⟩
                      · exact key M [7,0,1,10] [11,12] [1,1,10,0] [12,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12,14] [1,2,1] [12,11,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, e14, trivial⟩
                    · exact key M [7,1,2] [11,10,14] [1,2,1] [14,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, e14, trivial⟩
                  · exact key M [7,0,3,4,5,6,12] [11,1,2] [12,3,4,5,6,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n12_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,6,13] [11,1,2] [13,3,4,5,6,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n13_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,6,14] [11,1,2] [14,3,4,5,6,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n14_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,12] [1,2,1] [12,3,4,5,3,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,12] [1,2,1] [12,3,4,5,4,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, trivial⟩
                · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [7,0,3,4,5] [11,1,2] [0,3,4,5,7] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, e5, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,2,10,12,13,14] [11,0,1,9] [2,14,12,13,2,10] [0,1,9,11] (by decide) ⟨e7, n2_14, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,9] [2,3,0,4,2] [1,9,11] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, n1_9, e9, trivial⟩
                    · exact key M [7,2,10,12,13,14] [11,1,3,9] [2,14,12,13,2,10] [3,9,1,11] (by decide) ⟨e7, n2_14, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n1_9, n3_1, e9, trivial⟩
                    · exact key M [7,2,10,12,13,14] [11,1,4,5,9] [2,14,12,13,2,10] [4,9,5,1,11] (by decide) ⟨e7, n2_14, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n1_9, n4_5, n5_1, e9, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,5,9] [2,3,0,4,2] [5,9,1,11] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, n1_9, n5_1, e9, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,6,9] [2,3,0,4,2] [6,9,1,11] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, n1_9, e6, e9, trivial⟩
                    · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,1,10,12,13] [11,0,2,3,4] [1,10,12,13,1] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,0,2] [11,1,3,9,12,13] [2,2,0] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,3,10,12,13] [11,0,2,4] [1,10,1,12,13,3] [2,4,0,2] (by decide) ⟨n7_1, e1, n3_1, e10, n12_13, e13, trivial⟩ ⟨n11_2, e0, n2_0, n4_2, trivial⟩
                        · exact key M [7,0,2,5] [11,1,3,9,12,13] [2,5,0,7] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, e5, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,6] [11,1,3,9,12,13] [2,6,0,2] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, n6_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2] [11,1,3,9,12,13] [2,7,0] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,8,12] [1,2,1] [12,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,9,12] [1,2,1] [12,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,10,12] [1,2,1] [12,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,13] [1,2,1] [12,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,14] [1,2,1] [12,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n14_0, trivial⟩
                      · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,0,2,3] [11,1,4,5,9,12,13] [2,3,0,2] [12,9,5,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                        · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact key M [7,1,2] [11,0,3,4,12] [1,2,1] [12,3,4,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, e4, n12_0, trivial⟩
                          · exact key M [7,0,2,3,5] [11,1,4,9,12,13] [2,3,0,5,7] [12,9,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, e5, trivial⟩ ⟨n11_12, n1_9, e4, e9, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,3,4,12,13] [1,1,10,0] [12,4,3,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n3_4, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,2,3,5] [11,1,4,6,9,12,13] [2,3,0,5,7] [12,9,6,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, e5, trivial⟩ ⟨n11_12, n1_9, e4, e6, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,4,10,12,13] [11,0,2,3,5,6] [1,10,7,12,13,4] [2,3,0,5,6,2] (by decide) ⟨n7_1, e1, e4, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, n5_6, n6_2, trivial⟩
                          · exact key M [7,0,1,10] [11,4,8,12,13] [1,1,10,0] [12,8,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, e8, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,9,12,13] [1,1,10,0] [12,9,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13] [1,2,1] [12,10,11,13,4] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,12,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,13,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13,14] [1,2,1] [12,14,11,13,4,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, e14, trivial⟩
                        · exact key M [7,0,2,3,6] [11,1,4,5,9,12,13] [2,3,0,6,2] [12,9,5,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, n6_2, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,3] [11,1,4,5,9,12,13] [2,3,0,7] [12,9,5,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,3,8,12] [1,2,1] [12,3,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,9,12] [1,2,1] [12,3,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,10,12] [1,2,1] [12,3,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,13] [1,2,1] [12,3,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,14] [1,2,1] [12,3,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n14_0, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,5,9,12,13] [2,3,0,4,2] [12,9,1,11,13,5] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, n5_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,6,10,12,13] [11,0,2,3,4] [1,10,7,12,13,6] [2,3,0,4,2] (by decide) ⟨n7_1, e1, n6_7, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,1,10,12,13] [11,0,2,3,4] [1,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,0,1,10] [11,8,12,13] [1,1,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,10] [11,9,12,13] [1,1,10,0] [12,11,13,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13] [1,2,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13,14] [1,2,1] [12,11,13,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
                    · exact key M [7,0,1,10] [11,8] [1,1,10,0] [8,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨e11, e8, trivial⟩
                    · exact key M [7,0,1,10] [11,9] [1,1,10,0] [9,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨e11, e9, trivial⟩
                    · exact key M [7,1,2] [11,10] [1,2,1] [10,11] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, trivial⟩
                    · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,3,4] [11,1,9,12] [2,3,0,4,2] [12,9,11,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, e9, e12, trivial⟩
                      · exact key M [7,2,10,12,14] [11,0,1,9,13] [2,14,12,2,10] [13,1,9,11,0] (by decide) ⟨e7, n2_14, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,2,3,4,10,12,14] [11,0,1,9,13] [2,14,4,2,12,3,10] [13,1,9,11,0] (by decide) ⟨e7, n2_14, n3_4, n4_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,2,4,10,12,14] [11,0,1,9,13] [2,14,2,12,4,10] [13,1,9,11,0] (by decide) ⟨e7, n2_14, n4_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,5,9,12] [2,3,0,4,2] [12,9,1,11,5] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, n5_1, e9, e12, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,6,9,12] [2,3,0,4,2] [12,9,1,11,6] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, e6, e9, e12, trivial⟩
                      · exact key M [7,1,10,12] [11,0,2,3,4] [1,10,12,7] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, e12, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,0,1,10] [11,8,12] [1,1,10,0] [12,11,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, e12, trivial⟩
                      · exact key M [7,0,1,10] [11,9,12] [1,1,10,0] [12,11,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12] [1,2,1] [12,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, trivial⟩
                      · exact key M [7,0,1,10] [11,12] [1,1,10,0] [12,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12,14] [1,2,1] [12,11,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, e14, trivial⟩
                    · exact key M [7,1,2] [11,10,14] [1,2,1] [14,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, e14, trivial⟩
                  · exact key M [7,3,4,5] [11,1,2] [3,4,5,7] [2,2,1] (by decide) ⟨e7, n3_4, n4_5, e5, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,4,5] [11,1,2] [4,5,7] [2,2,1] (by decide) ⟨e7, n4_5, e5, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,5] [11,1,2] [5,7] [2,2,1] (by decide) ⟨e7, e5, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,6] [11,1,2] [6,7] [2,2,1] (by decide) ⟨e7, n6_7, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,9,10] [11,1,2] [9,3,4,5,7,10,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, e5, n9_10, n10_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,10] [11,1,2] [10,3,4,5,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, e5, n10_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,2,8,10,12,13,14] [11,0,1,9] [8,14,2,12,13,2,10] [0,1,9,11] (by decide) ⟨n7_8, n2_14, n8_2, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,9] [8,3,0,4,2,2] [1,9,11] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, n1_9, e9, trivial⟩
                    · exact key M [7,2,8,10,12,13,14] [11,1,3,9] [8,14,2,12,13,2,10] [3,9,1,11] (by decide) ⟨n7_8, n2_14, n8_2, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n1_9, n3_1, e9, trivial⟩
                    · exact key M [7,2,8,10,12,13,14] [11,1,4,5,9] [8,14,2,12,13,2,10] [4,9,5,1,11] (by decide) ⟨n7_8, n2_14, n8_2, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n1_9, n4_5, n5_1, e9, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,5,9] [8,3,0,4,2,2] [5,9,1,11] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, n1_9, n5_1, e9, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,6,9] [8,3,0,4,2,2] [6,9,1,11] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, n1_9, e6, e9, trivial⟩
                    · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,1,10,12,13] [11,0,2,3,4] [1,10,12,13,1] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,0,2,8] [11,1,3,9,12,13] [8,2,0,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,3,10,12,13] [11,0,2,4] [1,10,1,12,13,3] [2,4,0,2] (by decide) ⟨n7_1, e1, n3_1, e10, n12_13, e13, trivial⟩ ⟨n11_2, e0, n2_0, n4_2, trivial⟩
                        · exact key M [7,0,2,5,8] [11,1,3,9,12,13] [8,5,0,7,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, e5, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,6,8] [11,1,3,9,12,13] [8,6,0,2,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, n6_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,8] [11,1,3,9,12,13] [8,7,0,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,8,12] [1,2,1] [12,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,9,12] [1,2,1] [12,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,10,12] [1,2,1] [12,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,13] [1,2,1] [12,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,14] [1,2,1] [12,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n14_0, trivial⟩
                      · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,0,2,3,8] [11,1,4,5,9,12,13] [8,3,0,2,2] [12,9,5,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n8_2, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                        · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact key M [7,1,2] [11,0,3,4,12] [1,2,1] [12,3,4,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, e4, n12_0, trivial⟩
                          · exact key M [7,0,2,3,5,8] [11,1,4,9,12,13] [8,3,0,5,7,2] [12,9,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, e5, n8_2, trivial⟩ ⟨n11_12, n1_9, e4, e9, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,3,4,12,13] [1,1,10,0] [12,4,3,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n3_4, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,2,3,5,8] [11,1,4,6,9,12,13] [8,3,0,5,7,2] [12,9,6,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, e5, n8_2, trivial⟩ ⟨n11_12, n1_9, e4, e6, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,4,10,12,13] [11,0,2,3,5,6] [1,10,7,12,13,4] [2,3,0,5,6,2] (by decide) ⟨n7_1, e1, e4, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, n5_6, n6_2, trivial⟩
                          · exact key M [7,0,1,10] [11,4,8,12,13] [1,1,10,0] [12,8,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, e8, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,9,12,13] [1,1,10,0] [12,9,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13] [1,2,1] [12,10,11,13,4] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,12,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,13,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13,14] [1,2,1] [12,14,11,13,4,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, e14, trivial⟩
                        · exact key M [7,0,2,3,6,8] [11,1,4,5,9,12,13] [8,3,0,6,2,2] [12,9,5,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n6_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,3,8] [11,1,4,5,9,12,13] [8,3,0,7,2] [12,9,5,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n8_2, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,3,8,12] [1,2,1] [12,3,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,9,12] [1,2,1] [12,3,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,10,12] [1,2,1] [12,3,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,13] [1,2,1] [12,3,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,14] [1,2,1] [12,3,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n14_0, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,5,9,12,13] [8,3,0,4,2,2] [12,9,1,11,13,5] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n5_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,6,10,12,13] [11,0,2,3,4] [1,10,7,12,13,6] [2,3,0,4,2] (by decide) ⟨n7_1, e1, n6_7, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,1,10,12,13] [11,0,2,3,4] [1,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,0,1,10] [11,8,12,13] [1,1,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,10] [11,9,12,13] [1,1,10,0] [12,11,13,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13] [1,2,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13,14] [1,2,1] [12,11,13,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
                    · exact key M [7,0,1,10] [11,8] [1,1,10,0] [8,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨e11, e8, trivial⟩
                    · exact key M [7,0,1,10] [11,9] [1,1,10,0] [9,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨e11, e9, trivial⟩
                    · exact key M [7,1,2] [11,10] [1,2,1] [10,11] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, trivial⟩
                    · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,3,4,8] [11,1,9,12] [8,3,0,4,2,2] [12,9,11,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, e9, e12, trivial⟩
                      · exact key M [7,2,8,10,12,14] [11,0,1,9,13] [8,14,2,12,2,10] [13,1,9,11,0] (by decide) ⟨n7_8, n2_14, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,2,3,4,8,10,12,14] [11,0,1,9,13] [8,14,4,2,2,12,3,10] [13,1,9,11,0] (by decide) ⟨n7_8, n2_14, n3_4, n4_2, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,2,4,8,10,12,14] [11,0,1,9,13] [8,14,2,2,12,4,10] [13,1,9,11,0] (by decide) ⟨n7_8, n2_14, n4_2, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,5,9,12] [8,3,0,4,2,2] [12,9,1,11,5] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n5_1, e9, e12, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,6,9,12] [8,3,0,4,2,2] [12,9,1,11,6] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, e6, e9, e12, trivial⟩
                      · exact key M [7,1,10,12] [11,0,2,3,4] [1,10,12,7] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, e12, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,0,1,10] [11,8,12] [1,1,10,0] [12,11,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, e12, trivial⟩
                      · exact key M [7,0,1,10] [11,9,12] [1,1,10,0] [12,11,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12] [1,2,1] [12,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, trivial⟩
                      · exact key M [7,0,1,10] [11,12] [1,1,10,0] [12,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12,14] [1,2,1] [12,11,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, e14, trivial⟩
                    · exact key M [7,1,2] [11,10,14] [1,2,1] [14,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, e14, trivial⟩
                  · exact key M [7,0,3,4,5,12] [11,1,2] [12,3,4,5,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, e5, n12_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,13] [11,1,2] [13,3,4,5,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, e5, n13_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,14] [11,1,2] [14,3,4,5,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, e5, n14_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,8,12] [1,2,1] [12,3,4,5,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, e8, n12_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,9,12] [1,2,1] [12,3,4,5,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, e9, n12_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,10,12] [1,2,1] [12,3,4,5,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n10_0, n12_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,12] [1,2,1] [12,3,4,5,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,12] [1,2,1] [12,3,4,5,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,12,13] [1,2,1] [12,3,4,5,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, n13_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,12,14] [1,2,1] [12,3,4,5,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, n14_0, trivial⟩
              · exact key M [7,0,1,10] [11,2,3,4] [1,1,10,0] [2,3,4,2] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, e2, n3_4, n4_2, trivial⟩
              · exact key M [7,0,1,10] [11,2,4] [1,1,10,0] [2,4,2] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, e2, n4_2, trivial⟩
              · exact key M [7,0,1,10] [11,2,5,6] [1,1,10,0] [2,5,6,2] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, e2, n5_6, n6_2, trivial⟩
              · exact key M [7,0,1,10] [11,2,6] [1,1,10,0] [2,6,2] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, e2, n6_2, trivial⟩
              · exact key M [7,2,8] [11,0,1,9,12] [8,7,2] [12,1,9,11,0] (by decide) ⟨n7_8, e2, n8_2, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
              · exact key M [7,0,1,10] [11,2,8] [1,1,10,0] [2,8,2] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, e2, n8_2, trivial⟩
              · exact key M [7,0,1,10] [11,2,9] [1,1,10,0] [2,9,2] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, e2, n9_2, trivial⟩
              · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [7,0,3,4,5,6] [11,2,10] [0,3,4,5,6,7] [2,10,11] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [7,2,10,12,13] [11,0,1,9] [2,10,12,13,2] [0,1,9,11] (by decide) ⟨e7, e2, e10, n12_13, n13_2, trivial⟩ ⟨e11, n0_1, n1_9, e9, trivial⟩
                  · exact key M [7,0,2,3,4] [11,1,9] [2,3,0,4,2] [1,9,11] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, n1_9, e9, trivial⟩
                  · exact key M [7,2,10,12,13] [11,1,3,9] [2,10,12,13,2] [3,9,1,11] (by decide) ⟨e7, e2, e10, n12_13, n13_2, trivial⟩ ⟨e11, n1_9, n3_1, e9, trivial⟩
                  · exact key M [7,2,10,12,13] [11,1,4,5,9] [2,10,12,13,2] [4,9,5,1,11] (by decide) ⟨e7, e2, e10, n12_13, n13_2, trivial⟩ ⟨e11, n1_9, n4_5, n5_1, e9, trivial⟩
                  · exact key M [7,0,2,3,4] [11,1,5,9] [2,3,0,4,2] [5,9,1,11] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, n1_9, n5_1, e9, trivial⟩
                  · exact key M [7,0,2,3,4] [11,1,6,9] [2,3,0,4,2] [6,9,1,11] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, n1_9, e6, e9, trivial⟩
                  · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,1,10,12,13] [11,0,2,3,4] [1,10,12,13,1] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2] [11,1,3,9,12,13] [2,2,0] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,3,10,12,13] [11,0,2,4] [1,10,1,12,13,3] [2,4,0,2] (by decide) ⟨n7_1, e1, n3_1, e10, n12_13, e13, trivial⟩ ⟨n11_2, e0, n2_0, n4_2, trivial⟩
                      · exact key M [7,0,2,5,6] [11,1,3,9,12,13] [2,5,0,6,2] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, n5_6, n6_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,6] [11,1,3,9,12,13] [2,6,0,2] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, n6_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,0,2] [11,1,3,9,12,13] [2,7,0] [12,9,1,11,13,3] (by decide) ⟨e7, e0, n2_0, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,2,14] [11,0,8,12] [1,2,14,1] [12,8,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, e8, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,9,12] [1,2,14,1] [12,9,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, e9, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,10,12] [1,2,14,1] [12,10,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n10_0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,12] [1,2,14,1] [12,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,12] [1,2,14,1] [12,12,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,12,13] [1,2,14,1] [12,13,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n12_0, n13_0, trivial⟩
                      · exact key M [7,1,3,10,12,13] [11,0,2,14] [1,10,1,12,13,3] [2,14,0,0] (by decide) ⟨n7_1, e1, n3_1, e10, n12_13, e13, trivial⟩ ⟨n11_2, e0, n2_0, n14_0, trivial⟩
                    · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,1,2,14] [11,0,3,12] [1,2,14,1] [12,3,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                      · exact key M [7,0,2,3] [11,1,4,5,9,12,13] [2,3,0,2] [12,9,5,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                      · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,1,2,14] [11,0,3,4,12] [1,2,14,1] [12,3,4,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, e4, n12_0, trivial⟩
                        · exact key M [7,0,2,3,5,6] [11,1,4,9,12,13] [2,3,0,5,6,2] [12,9,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, n5_6, n6_2, trivial⟩ ⟨n11_12, n1_9, e4, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,10] [11,3,4,12,13] [1,1,10,0] [12,4,3,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n3_4, e4, n12_13, e13, trivial⟩
                        · rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact key M [7,1,2,14] [11,0,3,5,12] [1,2,14,1] [12,3,5,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, e5, n12_0, trivial⟩
                          · exact key M [7,0,2,3,5] [11,1,4,6,9,12,13] [2,3,0,5,2] [12,9,6,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, e5, trivial⟩ ⟨n11_12, n1_9, e4, e6, e9, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,3,4,5,12,13] [1,1,10,0] [12,4,5,3,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n3_4, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,5,12,13] [1,1,10,0] [12,5,4,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,2,3,5] [11,1,4,6,9,12,13] [2,3,0,5,7] [12,9,6,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, e5, trivial⟩ ⟨n11_12, n1_9, e4, e6, e9, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,5,8,12,13] [1,1,10,0] [12,5,8,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, e8, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,5,9,12,13] [1,1,10,0] [12,5,9,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,2,14] [11,4,5,10,12,13] [1,2,14,1] [12,5,10,11,13,4] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n4_5, e5, n10_11, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,5,12,13] [1,1,10,0] [12,5,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,5,12,13] [1,1,10,0] [12,5,12,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,5,12,13] [1,1,10,0] [12,5,13,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,2] [11,4,5,10,12,13,14] [1,1,2,0] [12,5,14,11,13,4,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n4_5, e5, n10_11, n12_13, e13, e14, trivial⟩
                        · exact key M [7,1,4,10,12,13] [11,0,2,3,5,6] [1,10,7,12,13,4] [2,3,0,5,6,2] (by decide) ⟨n7_1, e1, e4, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, n5_6, n6_2, trivial⟩
                        · exact key M [7,0,1,10] [11,4,8,12,13] [1,1,10,0] [12,8,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, e8, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,10] [11,4,9,12,13] [1,1,10,0] [12,9,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,2,14] [11,4,10,12,13] [1,2,14,1] [12,10,11,13,4] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,12,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,13,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,2] [11,4,10,12,13,14] [1,1,2,0] [12,14,11,13,4,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, e14, trivial⟩
                      · exact key M [7,0,2,3,6] [11,1,4,5,9,12,13] [2,3,0,6,2] [12,9,5,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, n6_2, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,3] [11,1,4,5,9,12,13] [2,3,0,7] [12,9,5,1,11,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,8,12] [1,2,14,1] [12,3,8,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, e8, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,9,12] [1,2,14,1] [12,3,9,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, e9, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,10,12] [1,2,14,1] [12,3,10,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n10_0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,12] [1,2,14,1] [12,3,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,12] [1,2,14,1] [12,3,12,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,12,13] [1,2,14,1] [12,3,13,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n13_0, trivial⟩
                      · exact key M [7,1,4,5,10,12,13] [11,0,2,3,14] [1,10,5,1,12,13,4] [2,3,0,14,0] (by decide) ⟨n7_1, e1, n4_5, n5_1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, n14_0, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,5,9,12,13] [2,3,0,4,2] [12,9,1,11,13,5] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, n5_1, e9, n12_13, e13, trivial⟩
                    · exact key M [7,1,6,10,12,13] [11,0,2,3,4] [1,10,7,12,13,6] [2,3,0,4,2] (by decide) ⟨n7_1, e1, n6_7, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · exact key M [7,1,10,12,13] [11,0,2,3,4] [1,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · exact key M [7,0,1,10] [11,8,12,13] [1,1,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,10] [11,9,12,13] [1,1,10,0] [12,11,13,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                    · exact key M [7,1,2,14] [11,10,12,13] [1,2,14,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,2] [11,10,12,13,14] [1,1,2,0] [12,11,13,14,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
                  · exact key M [7,0,1,10] [11,8] [1,1,10,0] [8,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨e11, e8, trivial⟩
                  · exact key M [7,0,1,10] [11,9] [1,1,10,0] [9,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨e11, e9, trivial⟩
                  · exact key M [7,1,2,14] [11,10] [1,2,14,1] [10,11] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨e11, n10_11, trivial⟩
                  · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,0,2,3,4] [11,1,9,12] [2,3,0,4,2] [12,9,11,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, e9, e12, trivial⟩
                    · exact key M [7,2,10,12] [11,0,1,9,13] [2,10,12,2] [13,1,9,11,0] (by decide) ⟨e7, e2, e10, e12, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                    · exact key M [7,2,3,4,10,12] [11,0,1,9,13] [2,10,4,2,12,3] [13,1,9,11,0] (by decide) ⟨e7, e2, n3_4, n4_2, e10, e12, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                    · exact key M [7,2,4,10,12] [11,0,1,9,13] [2,10,2,12,4] [13,1,9,11,0] (by decide) ⟨e7, e2, n4_2, e10, e12, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,5,9,12] [2,3,0,4,2] [12,9,1,11,5] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, n5_1, e9, e12, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,6,9,12] [2,3,0,4,2] [12,9,1,11,6] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, n1_9, e6, e9, e12, trivial⟩
                    · exact key M [7,1,10,12] [11,0,2,3,4] [1,10,12,7] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, e12, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · exact key M [7,0,1,10] [11,8,12] [1,1,10,0] [12,11,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, e12, trivial⟩
                    · exact key M [7,0,1,10] [11,9,12] [1,1,10,0] [12,11,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, e12, trivial⟩
                    · exact key M [7,1,2,14] [11,10,12] [1,2,14,1] [12,11,10] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n10_11, e12, trivial⟩
                    · exact key M [7,0,1,10] [11,12] [1,1,10,0] [12,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e12, trivial⟩
                    · exact key M [7,0,1,2] [11,10,12,14] [1,1,2,0] [12,11,14,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n10_11, e12, e14, trivial⟩
                  · exact key M [7,0,1,2] [11,10,14] [1,1,2,0] [14,11,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨e11, n10_11, e14, trivial⟩
                · exact key M [7,3,4,5,6] [11,2,10] [3,4,5,6,7] [2,10,11] (by decide) ⟨e7, n3_4, n4_5, n5_6, n6_7, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · exact key M [7,4,5,6] [11,2,10] [4,5,6,7] [2,10,11] (by decide) ⟨e7, n4_5, n5_6, n6_7, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · exact key M [7,5,6] [11,2,10] [5,6,7] [2,10,11] (by decide) ⟨e7, n5_6, n6_7, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · exact key M [7,6] [11,2,10] [6,7] [2,10,11] (by decide) ⟨e7, n6_7, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · exact key M [7,0,3,4,5,6,9,10] [11,1,2,14] [9,3,4,5,6,7,10,0] [2,2,14,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n9_10, n10_0, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
                · exact key M [7,0,3,4,5,6,10] [11,1,2,14] [10,3,4,5,6,7,0] [2,2,14,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n10_0, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
                · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [7,2,8,10,12,13] [11,0,1,9] [8,10,2,12,13,2] [0,1,9,11] (by decide) ⟨n7_8, e2, n8_2, e10, n12_13, n13_2, trivial⟩ ⟨e11, n0_1, n1_9, e9, trivial⟩
                  · exact key M [7,0,2,3,4,8] [11,1,9] [8,3,0,4,2,2] [1,9,11] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, n1_9, e9, trivial⟩
                  · exact key M [7,2,8,10,12,13] [11,1,3,9] [8,10,2,12,13,2] [3,9,1,11] (by decide) ⟨n7_8, e2, n8_2, e10, n12_13, n13_2, trivial⟩ ⟨e11, n1_9, n3_1, e9, trivial⟩
                  · exact key M [7,2,8,10,12,13] [11,1,4,5,9] [8,10,2,12,13,2] [4,9,5,1,11] (by decide) ⟨n7_8, e2, n8_2, e10, n12_13, n13_2, trivial⟩ ⟨e11, n1_9, n4_5, n5_1, e9, trivial⟩
                  · exact key M [7,0,2,3,4,8] [11,1,5,9] [8,3,0,4,2,2] [5,9,1,11] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, n1_9, n5_1, e9, trivial⟩
                  · exact key M [7,0,2,3,4,8] [11,1,6,9] [8,3,0,4,2,2] [6,9,1,11] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, n1_9, e6, e9, trivial⟩
                  · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,1,10,12,13] [11,0,2,3,4] [1,10,12,13,1] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,8] [11,1,3,9,12,13] [8,2,0,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,3,10,12,13] [11,0,2,4] [1,10,1,12,13,3] [2,4,0,2] (by decide) ⟨n7_1, e1, n3_1, e10, n12_13, e13, trivial⟩ ⟨n11_2, e0, n2_0, n4_2, trivial⟩
                      · exact key M [7,0,2,5,6,8] [11,1,3,9,12,13] [8,5,0,6,2,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, n5_6, n6_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,6,8] [11,1,3,9,12,13] [8,6,0,2,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, n6_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,8] [11,1,3,9,12,13] [8,7,0,2] [12,9,1,11,13,3] (by decide) ⟨n7_8, e0, n2_0, n8_2, trivial⟩ ⟨n11_12, n1_9, n3_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,2,14] [11,0,8,12] [1,2,14,1] [12,8,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, e8, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,9,12] [1,2,14,1] [12,9,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, e9, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,10,12] [1,2,14,1] [12,10,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n10_0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,12] [1,2,14,1] [12,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,12] [1,2,14,1] [12,12,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,12,13] [1,2,14,1] [12,13,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n12_0, n13_0, trivial⟩
                      · exact key M [7,1,3,10,12,13] [11,0,2,14] [1,10,1,12,13,3] [2,14,0,0] (by decide) ⟨n7_1, e1, n3_1, e10, n12_13, e13, trivial⟩ ⟨n11_2, e0, n2_0, n14_0, trivial⟩
                    · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,1,2,14] [11,0,3,12] [1,2,14,1] [12,3,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                      · exact key M [7,0,2,3,8] [11,1,4,5,9,12,13] [8,3,0,2,2] [12,9,5,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n8_2, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                      · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,1,2,14] [11,0,3,4,12] [1,2,14,1] [12,3,4,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, e4, n12_0, trivial⟩
                        · exact key M [7,0,2,3,5,6,8] [11,1,4,9,12,13] [8,3,0,5,6,2,2] [12,9,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n5_6, n6_2, n8_2, trivial⟩ ⟨n11_12, n1_9, e4, e9, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,10] [11,3,4,12,13] [1,1,10,0] [12,4,3,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n3_4, e4, n12_13, e13, trivial⟩
                        · rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact key M [7,1,2,14] [11,0,3,5,12] [1,2,14,1] [12,3,5,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, e5, n12_0, trivial⟩
                          · exact key M [7,0,2,3,5,8] [11,1,4,6,9,12,13] [8,3,0,5,2,2] [12,9,6,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, e5, n8_2, trivial⟩ ⟨n11_12, n1_9, e4, e6, e9, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,3,4,5,12,13] [1,1,10,0] [12,4,5,3,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n3_4, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,5,12,13] [1,1,10,0] [12,5,4,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,2,3,5,8] [11,1,4,6,9,12,13] [8,3,0,5,7,2] [12,9,6,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, e5, n8_2, trivial⟩ ⟨n11_12, n1_9, e4, e6, e9, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,5,8,12,13] [1,1,10,0] [12,5,8,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, e8, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,5,9,12,13] [1,1,10,0] [12,5,9,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,2,14] [11,4,5,10,12,13] [1,2,14,1] [12,5,10,11,13,4] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n4_5, e5, n10_11, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,5,12,13] [1,1,10,0] [12,5,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,5,12,13] [1,1,10,0] [12,5,12,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,10] [11,4,5,12,13] [1,1,10,0] [12,5,13,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,2] [11,4,5,10,12,13,14] [1,1,2,0] [12,5,14,11,13,4,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n4_5, e5, n10_11, n12_13, e13, e14, trivial⟩
                        · exact key M [7,1,4,10,12,13] [11,0,2,3,5,6] [1,10,7,12,13,4] [2,3,0,5,6,2] (by decide) ⟨n7_1, e1, e4, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, n5_6, n6_2, trivial⟩
                        · exact key M [7,0,1,10] [11,4,8,12,13] [1,1,10,0] [12,8,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, e8, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,10] [11,4,9,12,13] [1,1,10,0] [12,9,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,2,14] [11,4,10,12,13] [1,2,14,1] [12,10,11,13,4] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,11,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,12,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,10] [11,4,12,13] [1,1,10,0] [12,13,13,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,2] [11,4,10,12,13,14] [1,1,2,0] [12,14,11,13,4,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, e14, trivial⟩
                      · exact key M [7,0,2,3,6,8] [11,1,4,5,9,12,13] [8,3,0,6,2,2] [12,9,5,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n6_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,3,8] [11,1,4,5,9,12,13] [8,3,0,7,2] [12,9,5,1,11,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n8_2, trivial⟩ ⟨n11_12, n1_9, n4_5, n5_1, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,8,12] [1,2,14,1] [12,3,8,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, e8, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,9,12] [1,2,14,1] [12,3,9,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, e9, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,10,12] [1,2,14,1] [12,3,10,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n10_0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,12] [1,2,14,1] [12,3,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,12] [1,2,14,1] [12,3,12,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,12,13] [1,2,14,1] [12,3,13,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n13_0, trivial⟩
                      · exact key M [7,1,4,5,10,12,13] [11,0,2,3,14] [1,10,5,1,12,13,4] [2,3,0,14,0] (by decide) ⟨n7_1, e1, n4_5, n5_1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, n14_0, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,5,9,12,13] [8,3,0,4,2,2] [12,9,1,11,13,5] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n5_1, e9, n12_13, e13, trivial⟩
                    · exact key M [7,1,6,10,12,13] [11,0,2,3,4] [1,10,7,12,13,6] [2,3,0,4,2] (by decide) ⟨n7_1, e1, n6_7, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · exact key M [7,1,10,12,13] [11,0,2,3,4] [1,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · exact key M [7,0,1,10] [11,8,12,13] [1,1,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,10] [11,9,12,13] [1,1,10,0] [12,11,13,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                    · exact key M [7,1,2,14] [11,10,12,13] [1,2,14,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,2] [11,10,12,13,14] [1,1,2,0] [12,11,13,14,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
                  · exact key M [7,0,1,10] [11,8] [1,1,10,0] [8,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨e11, e8, trivial⟩
                  · exact key M [7,0,1,10] [11,9] [1,1,10,0] [9,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨e11, e9, trivial⟩
                  · exact key M [7,1,2,14] [11,10] [1,2,14,1] [10,11] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨e11, n10_11, trivial⟩
                  · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,0,2,3,4,8] [11,1,9,12] [8,3,0,4,2,2] [12,9,11,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, e9, e12, trivial⟩
                    · exact key M [7,2,8,10,12] [11,0,1,9,13] [8,10,2,12,2] [13,1,9,11,0] (by decide) ⟨n7_8, e2, n8_2, e10, e12, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                    · exact key M [7,2,3,4,8,10,12] [11,0,1,9,13] [8,10,4,2,2,12,3] [13,1,9,11,0] (by decide) ⟨n7_8, e2, n3_4, n4_2, n8_2, e10, e12, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                    · exact key M [7,2,4,8,10,12] [11,0,1,9,13] [8,10,2,2,12,4] [13,1,9,11,0] (by decide) ⟨n7_8, e2, n4_2, n8_2, e10, e12, trivial⟩ ⟨e11, n0_1, n1_9, e9, n13_0, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,5,9,12] [8,3,0,4,2,2] [12,9,1,11,5] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, n5_1, e9, e12, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,6,9,12] [8,3,0,4,2,2] [12,9,1,11,6] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, n1_9, e6, e9, e12, trivial⟩
                    · exact key M [7,1,10,12] [11,0,2,3,4] [1,10,12,7] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, e12, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · exact key M [7,0,1,10] [11,8,12] [1,1,10,0] [12,11,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, e12, trivial⟩
                    · exact key M [7,0,1,10] [11,9,12] [1,1,10,0] [12,11,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, e12, trivial⟩
                    · exact key M [7,1,2,14] [11,10,12] [1,2,14,1] [12,11,10] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n10_11, e12, trivial⟩
                    · exact key M [7,0,1,10] [11,12] [1,1,10,0] [12,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e12, trivial⟩
                    · exact key M [7,0,1,2] [11,10,12,14] [1,1,2,0] [12,11,14,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n10_11, e12, e14, trivial⟩
                  · exact key M [7,0,1,2] [11,10,14] [1,1,2,0] [14,11,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨e11, n10_11, e14, trivial⟩
                · exact key M [7,0,3,4,5,6,12] [11,2,10] [12,3,4,5,6,7,0] [2,10,11] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n12_0, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · exact key M [7,0,3,4,5,6,13] [11,2,10] [13,3,4,5,6,7,0] [2,10,11] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n13_0, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · exact key M [7,0,3,4,5,6,14] [11,2,10] [14,3,4,5,6,7,0] [2,10,11] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n14_0, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
              · exact key M [7,0,1,10] [11,2] [1,1,10,0] [2,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, e2, trivial⟩
              · exact key M [7,0,1,10] [11,2,12,13] [1,1,10,0] [2,12,13,2] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, e2, n12_13, n13_2, trivial⟩
              · exact key M [7,0,1,10] [11,2,13] [1,1,10,0] [2,13,2] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, e2, n13_2, trivial⟩
            · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [7,1,2] [11,0,3,4,5,12] [1,2,1] [12,3,4,5,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, trivial⟩
                · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [7,0,3,4,5,6] [11,1,2] [0,3,4,5,6,7] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,2,10,12,13,14] [11,0,1] [2,14,12,13,2,10] [0,1,11] (by decide) ⟨e7, n2_14, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n0_1, e1, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1] [2,3,0,4,2] [1,11] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, e1, trivial⟩
                    · exact key M [7,2,10,12,13,14] [11,1,3] [2,14,12,13,2,10] [3,11,1] (by decide) ⟨e7, n2_14, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, e1, n3_1, trivial⟩
                    · exact key M [7,2,10,12,13,14] [11,1,4,5] [2,14,12,13,2,10] [4,11,5,1] (by decide) ⟨e7, n2_14, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, e1, n4_5, n5_1, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,5] [2,3,0,4,2] [5,11,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, e1, n5_1, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,6] [2,3,0,4,2] [6,11,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, e1, e6, trivial⟩
                    · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,3,4] [11,1,12,13] [2,3,0,4,2] [12,11,13,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, n12_13, e13, trivial⟩
                      · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,0,2] [11,1,3,12,13] [2,2,0] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,4] [11,1,3,12,13] [2,4,0,2] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, n4_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,5] [11,1,3,12,13] [2,5,0,2] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, e5, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,6] [11,1,3,12,13] [2,6,0,2] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, n6_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2] [11,1,3,12,13] [2,7,0] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,8,12] [1,2,1] [12,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,9,12] [1,2,1] [12,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,10,12] [1,2,1] [12,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,13] [1,2,1] [12,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,14] [1,2,1] [12,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n14_0, trivial⟩
                      · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,0,2,3] [11,1,4,5,12,13] [2,3,0,2] [12,11,5,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                        · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact key M [7,1,2] [11,0,3,4,12] [1,2,1] [12,3,4,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, e4, n12_0, trivial⟩
                          · exact key M [7,0,2,3,5] [11,1,4,12,13] [2,3,0,5,2] [12,11,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, e5, trivial⟩ ⟨n11_12, e1, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,3,4,12,13] [1,1,9,10,0] [12,4,3,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n3_4, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,2,3,5] [11,1,4,6,12,13] [2,3,0,5,2] [12,11,6,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, e5, trivial⟩ ⟨n11_12, e1, e4, e6, n12_13, e13, trivial⟩
                          · exact key M [7,1,4,9,10,12,13] [11,0,2,3,5] [1,9,7,10,12,13,4] [2,3,0,5,2] (by decide) ⟨n7_1, n1_9, e4, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, e5, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,8,12,13] [1,1,9,10,0] [12,8,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, e8, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,9,12,13] [1,2,1] [12,9,11,13,4] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13] [1,2,1] [12,10,11,13,4] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,12,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,13,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13,14] [1,2,1] [12,14,11,13,4,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, e14, trivial⟩
                        · exact key M [7,0,2,3,6] [11,1,4,5,12,13] [2,3,0,6,2] [12,11,5,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, n6_2, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,3] [11,1,4,5,12,13] [2,3,0,7] [12,11,5,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,3,8,12] [1,2,1] [12,3,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,9,12] [1,2,1] [12,3,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,10,12] [1,2,1] [12,3,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,13] [1,2,1] [12,3,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,14] [1,2,1] [12,3,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n14_0, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,5,12,13] [2,3,0,4,2] [12,11,1,13,5] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, n5_1, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,6,12,13] [2,3,0,4,2] [12,11,1,13,6] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, e6, n12_13, e13, trivial⟩
                      · exact key M [7,1,9,10,12,13] [11,0,2,3,4] [1,9,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,0,1,9,10] [11,8,12,13] [1,1,9,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,9,12,13] [1,2,1] [12,11,13,9] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13] [1,2,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13,14] [1,2,1] [12,11,13,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
                    · exact key M [7,0,1,9,10] [11,8] [1,1,9,10,0] [8,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨e11, e8, trivial⟩
                    · exact key M [7,1,2] [11,9] [1,2,1] [9,11] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, e9, trivial⟩
                    · exact key M [7,1,2] [11,10] [1,2,1] [10,11] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, trivial⟩
                    · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,3,4] [11,1,12] [2,3,0,4,2] [12,11,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, e12, trivial⟩
                      · exact key M [7,2,10,12,14] [11,0,1,13] [2,14,12,2,10] [13,1,11,0] (by decide) ⟨e7, n2_14, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,2,3,4,10,12,14] [11,0,1,13] [2,14,4,2,12,3,10] [13,1,11,0] (by decide) ⟨e7, n2_14, n3_4, n4_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,2,4,10,12,14] [11,0,1,13] [2,14,2,12,4,10] [13,1,11,0] (by decide) ⟨e7, n2_14, n4_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,5,12] [2,3,0,4,2] [12,11,1,5] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, n5_1, e12, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,6,12] [2,3,0,4,2] [12,11,1,6] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, e6, e12, trivial⟩
                      · exact key M [7,2,10,12,14] [11,0,1,13] [2,14,12,7,10] [13,1,11,0] (by decide) ⟨e7, n2_14, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,0,1,9,10] [11,8,12] [1,1,9,10,0] [12,11,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, e12, trivial⟩
                      · exact key M [7,1,2] [11,9,12] [1,2,1] [12,11,9] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e9, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12] [1,2,1] [12,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, trivial⟩
                      · exact key M [7,0,1,9,10] [11,12] [1,1,9,10,0] [12,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12,14] [1,2,1] [12,11,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, e14, trivial⟩
                    · exact key M [7,1,2] [11,10,14] [1,2,1] [14,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, e14, trivial⟩
                  · exact key M [7,3,4,5,6] [11,1,2] [3,4,5,6,7] [2,2,1] (by decide) ⟨e7, n3_4, n4_5, n5_6, n6_7, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,4,5,6] [11,1,2] [4,5,6,7] [2,2,1] (by decide) ⟨e7, n4_5, n5_6, n6_7, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,5,6] [11,1,2] [5,6,7] [2,2,1] (by decide) ⟨e7, n5_6, n6_7, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,6] [11,1,2] [6,7] [2,2,1] (by decide) ⟨e7, n6_7, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,6,9,10] [11,1,2] [9,3,4,5,6,7,10,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n9_10, n10_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,6,10] [11,1,2] [10,3,4,5,6,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n10_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,2,8,10,12,13,14] [11,0,1] [8,14,2,12,13,2,10] [0,1,11] (by decide) ⟨n7_8, n2_14, n8_2, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n0_1, e1, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1] [8,3,0,4,2,2] [1,11] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, e1, trivial⟩
                    · exact key M [7,2,8,10,12,13,14] [11,1,3] [8,14,2,12,13,2,10] [3,11,1] (by decide) ⟨n7_8, n2_14, n8_2, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, e1, n3_1, trivial⟩
                    · exact key M [7,2,8,10,12,13,14] [11,1,4,5] [8,14,2,12,13,2,10] [4,11,5,1] (by decide) ⟨n7_8, n2_14, n8_2, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, e1, n4_5, n5_1, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,5] [8,3,0,4,2,2] [5,11,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, e1, n5_1, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,6] [8,3,0,4,2,2] [6,11,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, e1, e6, trivial⟩
                    · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,3,4,8] [11,1,12,13] [8,3,0,4,2,2] [12,11,13,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, n12_13, e13, trivial⟩
                      · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,0,2,8] [11,1,3,12,13] [8,2,0,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,4,8] [11,1,3,12,13] [8,4,0,2,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,5,8] [11,1,3,12,13] [8,5,0,2,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, e5, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,6,8] [11,1,3,12,13] [8,6,0,2,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, n6_2, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,8] [11,1,3,12,13] [8,7,0,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,8,12] [1,2,1] [12,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,9,12] [1,2,1] [12,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,10,12] [1,2,1] [12,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,13] [1,2,1] [12,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,14] [1,2,1] [12,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n14_0, trivial⟩
                      · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,0,2,3,8] [11,1,4,5,12,13] [8,3,0,2,2] [12,11,5,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n8_2, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                        · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact key M [7,1,2] [11,0,3,4,12] [1,2,1] [12,3,4,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, e4, n12_0, trivial⟩
                          · exact key M [7,0,2,3,5,8] [11,1,4,12,13] [8,3,0,5,2,2] [12,11,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, e5, n8_2, trivial⟩ ⟨n11_12, e1, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,3,4,12,13] [1,1,9,10,0] [12,4,3,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n3_4, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,2,3,5,8] [11,1,4,6,12,13] [8,3,0,5,2,2] [12,11,6,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, e5, n8_2, trivial⟩ ⟨n11_12, e1, e4, e6, n12_13, e13, trivial⟩
                          · exact key M [7,1,4,9,10,12,13] [11,0,2,3,5] [1,9,7,10,12,13,4] [2,3,0,5,2] (by decide) ⟨n7_1, n1_9, e4, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, e5, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,8,12,13] [1,1,9,10,0] [12,8,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, e8, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,9,12,13] [1,2,1] [12,9,11,13,4] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13] [1,2,1] [12,10,11,13,4] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,12,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,13,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13,14] [1,2,1] [12,14,11,13,4,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, e14, trivial⟩
                        · exact key M [7,0,2,3,6,8] [11,1,4,5,12,13] [8,3,0,6,2,2] [12,11,5,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n6_2, n8_2, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,3,8] [11,1,4,5,12,13] [8,3,0,7,2] [12,11,5,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n8_2, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,3,8,12] [1,2,1] [12,3,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,9,12] [1,2,1] [12,3,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,10,12] [1,2,1] [12,3,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,13] [1,2,1] [12,3,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,14] [1,2,1] [12,3,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n14_0, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,5,12,13] [8,3,0,4,2,2] [12,11,1,13,5] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, n5_1, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,6,12,13] [8,3,0,4,2,2] [12,11,1,13,6] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, e6, n12_13, e13, trivial⟩
                      · exact key M [7,1,9,10,12,13] [11,0,2,3,4] [1,9,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,0,1,9,10] [11,8,12,13] [1,1,9,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,9,12,13] [1,2,1] [12,11,13,9] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13] [1,2,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13,14] [1,2,1] [12,11,13,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
                    · exact key M [7,0,1,9,10] [11,8] [1,1,9,10,0] [8,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨e11, e8, trivial⟩
                    · exact key M [7,1,2] [11,9] [1,2,1] [9,11] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, e9, trivial⟩
                    · exact key M [7,1,2] [11,10] [1,2,1] [10,11] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, trivial⟩
                    · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,3,4,8] [11,1,12] [8,3,0,4,2,2] [12,11,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, e12, trivial⟩
                      · exact key M [7,2,8,10,12,14] [11,0,1,13] [8,14,2,12,2,10] [13,1,11,0] (by decide) ⟨n7_8, n2_14, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,2,3,4,8,10,12,14] [11,0,1,13] [8,14,4,2,2,12,3,10] [13,1,11,0] (by decide) ⟨n7_8, n2_14, n3_4, n4_2, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,2,4,8,10,12,14] [11,0,1,13] [8,14,2,2,12,4,10] [13,1,11,0] (by decide) ⟨n7_8, n2_14, n4_2, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,5,12] [8,3,0,4,2,2] [12,11,1,5] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, n5_1, e12, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,6,12] [8,3,0,4,2,2] [12,11,1,6] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, e6, e12, trivial⟩
                      · exact key M [7,2,8,10,12,14] [11,0,1,13] [8,14,2,12,7,10] [13,1,11,0] (by decide) ⟨n7_8, n2_14, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,0,1,9,10] [11,8,12] [1,1,9,10,0] [12,11,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, e12, trivial⟩
                      · exact key M [7,1,2] [11,9,12] [1,2,1] [12,11,9] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e9, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12] [1,2,1] [12,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, trivial⟩
                      · exact key M [7,0,1,9,10] [11,12] [1,1,9,10,0] [12,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12,14] [1,2,1] [12,11,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, e14, trivial⟩
                    · exact key M [7,1,2] [11,10,14] [1,2,1] [14,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, e14, trivial⟩
                  · exact key M [7,0,3,4,5,6,12] [11,1,2] [12,3,4,5,6,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n12_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,6,13] [11,1,2] [13,3,4,5,6,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n13_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,6,14] [11,1,2] [14,3,4,5,6,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n14_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,12] [1,2,1] [12,3,4,5,3,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,12] [1,2,1] [12,3,4,5,4,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, trivial⟩
                · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [7,0,3,4,5] [11,1,2] [0,3,4,5,7] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, e5, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,2,10,12,13,14] [11,0,1] [2,14,12,13,2,10] [0,1,11] (by decide) ⟨e7, n2_14, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n0_1, e1, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1] [2,3,0,4,2] [1,11] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, e1, trivial⟩
                    · exact key M [7,2,10,12,13,14] [11,1,3] [2,14,12,13,2,10] [3,11,1] (by decide) ⟨e7, n2_14, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, e1, n3_1, trivial⟩
                    · exact key M [7,2,10,12,13,14] [11,1,4,5] [2,14,12,13,2,10] [4,11,5,1] (by decide) ⟨e7, n2_14, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, e1, n4_5, n5_1, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,5] [2,3,0,4,2] [5,11,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, e1, n5_1, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,6] [2,3,0,4,2] [6,11,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, e1, e6, trivial⟩
                    · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,1,9,10,12,13] [11,0,2,3,4] [1,9,10,12,13,1] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,0,2] [11,1,3,12,13] [2,2,0] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,1,3,9,10,12,13] [11,0,2,4] [1,9,1,10,12,13,3] [2,4,0,2] (by decide) ⟨n7_1, n1_9, n3_1, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, e0, n2_0, n4_2, trivial⟩
                        · exact key M [7,0,2,5] [11,1,3,12,13] [2,5,0,7] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, e5, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,6] [11,1,3,12,13] [2,6,0,2] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, n6_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2] [11,1,3,12,13] [2,7,0] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,8,12] [1,2,1] [12,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,9,12] [1,2,1] [12,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,10,12] [1,2,1] [12,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,13] [1,2,1] [12,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,14] [1,2,1] [12,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n14_0, trivial⟩
                      · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,0,2,3] [11,1,4,5,12,13] [2,3,0,2] [12,11,5,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                        · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact key M [7,1,2] [11,0,3,4,12] [1,2,1] [12,3,4,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, e4, n12_0, trivial⟩
                          · exact key M [7,0,2,3,5] [11,1,4,12,13] [2,3,0,5,7] [12,11,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, e5, trivial⟩ ⟨n11_12, e1, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,3,4,12,13] [1,1,9,10,0] [12,4,3,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n3_4, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,2,3,5] [11,1,4,6,12,13] [2,3,0,5,7] [12,11,6,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, e5, trivial⟩ ⟨n11_12, e1, e4, e6, n12_13, e13, trivial⟩
                          · exact key M [7,1,4,9,10,12,13] [11,0,2,3,5,6] [1,9,7,10,12,13,4] [2,3,0,5,6,2] (by decide) ⟨n7_1, n1_9, e4, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, n5_6, n6_2, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,8,12,13] [1,1,9,10,0] [12,8,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, e8, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,9,12,13] [1,2,1] [12,9,11,13,4] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13] [1,2,1] [12,10,11,13,4] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,12,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,13,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13,14] [1,2,1] [12,14,11,13,4,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, e14, trivial⟩
                        · exact key M [7,0,2,3,6] [11,1,4,5,12,13] [2,3,0,6,2] [12,11,5,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, n6_2, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,3] [11,1,4,5,12,13] [2,3,0,7] [12,11,5,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,3,8,12] [1,2,1] [12,3,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,9,12] [1,2,1] [12,3,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,10,12] [1,2,1] [12,3,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,13] [1,2,1] [12,3,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,14] [1,2,1] [12,3,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n14_0, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,5,12,13] [2,3,0,4,2] [12,11,1,13,5] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, n5_1, n12_13, e13, trivial⟩
                      · exact key M [7,1,6,9,10,12,13] [11,0,2,3,4] [1,9,7,10,12,13,6] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n6_7, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,1,9,10,12,13] [11,0,2,3,4] [1,9,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,0,1,9,10] [11,8,12,13] [1,1,9,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,9,12,13] [1,2,1] [12,11,13,9] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13] [1,2,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13,14] [1,2,1] [12,11,13,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
                    · exact key M [7,0,1,9,10] [11,8] [1,1,9,10,0] [8,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨e11, e8, trivial⟩
                    · exact key M [7,1,2] [11,9] [1,2,1] [9,11] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, e9, trivial⟩
                    · exact key M [7,1,2] [11,10] [1,2,1] [10,11] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, trivial⟩
                    · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,3,4] [11,1,12] [2,3,0,4,2] [12,11,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, e12, trivial⟩
                      · exact key M [7,2,10,12,14] [11,0,1,13] [2,14,12,2,10] [13,1,11,0] (by decide) ⟨e7, n2_14, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,2,3,4,10,12,14] [11,0,1,13] [2,14,4,2,12,3,10] [13,1,11,0] (by decide) ⟨e7, n2_14, n3_4, n4_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,2,4,10,12,14] [11,0,1,13] [2,14,2,12,4,10] [13,1,11,0] (by decide) ⟨e7, n2_14, n4_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,5,12] [2,3,0,4,2] [12,11,1,5] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, n5_1, e12, trivial⟩
                      · exact key M [7,0,2,3,4] [11,1,6,12] [2,3,0,4,2] [12,11,1,6] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, e6, e12, trivial⟩
                      · exact key M [7,1,9,10,12] [11,0,2,3,4] [1,9,10,12,7] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, e12, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,0,1,9,10] [11,8,12] [1,1,9,10,0] [12,11,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, e12, trivial⟩
                      · exact key M [7,1,2] [11,9,12] [1,2,1] [12,11,9] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e9, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12] [1,2,1] [12,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, trivial⟩
                      · exact key M [7,0,1,9,10] [11,12] [1,1,9,10,0] [12,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12,14] [1,2,1] [12,11,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, e14, trivial⟩
                    · exact key M [7,1,2] [11,10,14] [1,2,1] [14,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, e14, trivial⟩
                  · exact key M [7,3,4,5] [11,1,2] [3,4,5,7] [2,2,1] (by decide) ⟨e7, n3_4, n4_5, e5, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,4,5] [11,1,2] [4,5,7] [2,2,1] (by decide) ⟨e7, n4_5, e5, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,5] [11,1,2] [5,7] [2,2,1] (by decide) ⟨e7, e5, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,6] [11,1,2] [6,7] [2,2,1] (by decide) ⟨e7, n6_7, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,9,10] [11,1,2] [9,3,4,5,7,10,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, e5, n9_10, n10_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,10] [11,1,2] [10,3,4,5,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, e5, n10_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,2,8,10,12,13,14] [11,0,1] [8,14,2,12,13,2,10] [0,1,11] (by decide) ⟨n7_8, n2_14, n8_2, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, n0_1, e1, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1] [8,3,0,4,2,2] [1,11] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, e1, trivial⟩
                    · exact key M [7,2,8,10,12,13,14] [11,1,3] [8,14,2,12,13,2,10] [3,11,1] (by decide) ⟨n7_8, n2_14, n8_2, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, e1, n3_1, trivial⟩
                    · exact key M [7,2,8,10,12,13,14] [11,1,4,5] [8,14,2,12,13,2,10] [4,11,5,1] (by decide) ⟨n7_8, n2_14, n8_2, e10, n12_13, n13_2, e14, trivial⟩ ⟨e11, e1, n4_5, n5_1, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,5] [8,3,0,4,2,2] [5,11,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, e1, n5_1, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,6] [8,3,0,4,2,2] [6,11,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, e1, e6, trivial⟩
                    · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,1,9,10,12,13] [11,0,2,3,4] [1,9,10,12,13,1] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,0,2,8] [11,1,3,12,13] [8,2,0,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,1,3,9,10,12,13] [11,0,2,4] [1,9,1,10,12,13,3] [2,4,0,2] (by decide) ⟨n7_1, n1_9, n3_1, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, e0, n2_0, n4_2, trivial⟩
                        · exact key M [7,0,2,5,8] [11,1,3,12,13] [8,5,0,7,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, e5, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,6,8] [11,1,3,12,13] [8,6,0,2,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, n6_2, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,8] [11,1,3,12,13] [8,7,0,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,8,12] [1,2,1] [12,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,9,12] [1,2,1] [12,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,10,12] [1,2,1] [12,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12] [1,2,1] [12,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,13] [1,2,1] [12,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,12,14] [1,2,1] [12,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e0, n12_0, n14_0, trivial⟩
                      · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,0,2,3,8] [11,1,4,5,12,13] [8,3,0,2,2] [12,11,5,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n8_2, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                        · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact key M [7,1,2] [11,0,3,4,12] [1,2,1] [12,3,4,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, e4, n12_0, trivial⟩
                          · exact key M [7,0,2,3,5,8] [11,1,4,12,13] [8,3,0,5,7,2] [12,11,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, e5, n8_2, trivial⟩ ⟨n11_12, e1, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,3,4,12,13] [1,1,9,10,0] [12,4,3,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n3_4, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,2,3,5,8] [11,1,4,6,12,13] [8,3,0,5,7,2] [12,11,6,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, e5, n8_2, trivial⟩ ⟨n11_12, e1, e4, e6, n12_13, e13, trivial⟩
                          · exact key M [7,1,4,9,10,12,13] [11,0,2,3,5,6] [1,9,7,10,12,13,4] [2,3,0,5,6,2] (by decide) ⟨n7_1, n1_9, e4, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, n5_6, n6_2, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,8,12,13] [1,1,9,10,0] [12,8,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, e8, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,9,12,13] [1,2,1] [12,9,11,13,4] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13] [1,2,1] [12,10,11,13,4] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,12,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,13,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                          · exact key M [7,1,2] [11,4,10,12,13,14] [1,2,1] [12,14,11,13,4,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, e14, trivial⟩
                        · exact key M [7,0,2,3,6,8] [11,1,4,5,12,13] [8,3,0,6,2,2] [12,11,5,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n6_2, n8_2, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                        · exact key M [7,0,2,3,8] [11,1,4,5,12,13] [8,3,0,7,2] [12,11,5,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n8_2, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                        · exact key M [7,1,2] [11,0,3,8,12] [1,2,1] [12,3,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e8, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,9,12] [1,2,1] [12,3,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, e9, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,10,12] [1,2,1] [12,3,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n10_0, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12] [1,2,1] [12,3,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,13] [1,2,1] [12,3,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n13_0, trivial⟩
                        · exact key M [7,1,2] [11,0,3,12,14] [1,2,1] [12,3,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n14_0, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,5,12,13] [8,3,0,4,2,2] [12,11,1,13,5] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, n5_1, n12_13, e13, trivial⟩
                      · exact key M [7,1,6,9,10,12,13] [11,0,2,3,4] [1,9,7,10,12,13,6] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n6_7, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,1,9,10,12,13] [11,0,2,3,4] [1,9,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,0,1,9,10] [11,8,12,13] [1,1,9,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,9,12,13] [1,2,1] [12,11,13,9] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13] [1,2,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                      · exact key M [7,1,2] [11,10,12,13,14] [1,2,1] [12,11,13,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
                    · exact key M [7,0,1,9,10] [11,8] [1,1,9,10,0] [8,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨e11, e8, trivial⟩
                    · exact key M [7,1,2] [11,9] [1,2,1] [9,11] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, e9, trivial⟩
                    · exact key M [7,1,2] [11,10] [1,2,1] [10,11] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, trivial⟩
                    · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,3,4,8] [11,1,12] [8,3,0,4,2,2] [12,11,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, e12, trivial⟩
                      · exact key M [7,2,8,10,12,14] [11,0,1,13] [8,14,2,12,2,10] [13,1,11,0] (by decide) ⟨n7_8, n2_14, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,2,3,4,8,10,12,14] [11,0,1,13] [8,14,4,2,2,12,3,10] [13,1,11,0] (by decide) ⟨n7_8, n2_14, n3_4, n4_2, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,2,4,8,10,12,14] [11,0,1,13] [8,14,2,2,12,4,10] [13,1,11,0] (by decide) ⟨n7_8, n2_14, n4_2, n8_2, e10, e12, e14, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,5,12] [8,3,0,4,2,2] [12,11,1,5] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, n5_1, e12, trivial⟩
                      · exact key M [7,0,2,3,4,8] [11,1,6,12] [8,3,0,4,2,2] [12,11,1,6] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, e6, e12, trivial⟩
                      · exact key M [7,1,9,10,12] [11,0,2,3,4] [1,9,10,12,7] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, e12, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                      · exact key M [7,0,1,9,10] [11,8,12] [1,1,9,10,0] [12,11,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, e12, trivial⟩
                      · exact key M [7,1,2] [11,9,12] [1,2,1] [12,11,9] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, e9, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12] [1,2,1] [12,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, trivial⟩
                      · exact key M [7,0,1,9,10] [11,12] [1,1,9,10,0] [12,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e12, trivial⟩
                      · exact key M [7,1,2] [11,10,12,14] [1,2,1] [12,11,14,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n10_11, e12, e14, trivial⟩
                    · exact key M [7,1,2] [11,10,14] [1,2,1] [14,11,10] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨e11, n10_11, e14, trivial⟩
                  · exact key M [7,0,3,4,5,12] [11,1,2] [12,3,4,5,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, e5, n12_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,13] [11,1,2] [13,3,4,5,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, e5, n13_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                  · exact key M [7,0,3,4,5,14] [11,1,2] [14,3,4,5,7,0] [2,2,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, e5, n14_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,8,12] [1,2,1] [12,3,4,5,8,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, e8, n12_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,9,12] [1,2,1] [12,3,4,5,9,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, e9, n12_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,10,12] [1,2,1] [12,3,4,5,10,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n10_0, n12_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,12] [1,2,1] [12,3,4,5,11,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,12] [1,2,1] [12,3,4,5,12,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,12,13] [1,2,1] [12,3,4,5,13,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, n13_0, trivial⟩
                · exact key M [7,1,2] [11,0,3,4,5,12,14] [1,2,1] [12,3,4,5,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, e5, n12_0, n14_0, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,3,4] [1,1,9,10,0] [2,3,4,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n3_4, n4_2, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,4] [1,1,9,10,0] [2,4,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n4_2, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,5,6] [1,1,9,10,0] [2,5,6,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n5_6, n6_2, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,6] [1,1,9,10,0] [2,6,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n6_2, trivial⟩
              · exact key M [7,2,8] [11,0,1,12] [8,7,2] [12,1,11,0] (by decide) ⟨n7_8, e2, n8_2, trivial⟩ ⟨n11_12, n0_1, e1, n12_0, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,8] [1,1,9,10,0] [2,8,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n8_2, trivial⟩
              · exact key M [7,2,8,9] [11,0,1,12] [8,9,2,2] [12,1,11,0] (by decide) ⟨n7_8, e2, n8_2, n9_2, trivial⟩ ⟨n11_12, n0_1, e1, n12_0, trivial⟩
              · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [7,0,3,4,5,6] [11,2,10] [0,3,4,5,6,7] [2,10,11] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [7,2,10,12,13] [11,0,1] [2,10,12,13,2] [0,1,11] (by decide) ⟨e7, e2, e10, n12_13, n13_2, trivial⟩ ⟨e11, n0_1, e1, trivial⟩
                  · exact key M [7,0,2,3,4] [11,1] [2,3,0,4,2] [1,11] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, e1, trivial⟩
                  · exact key M [7,2,10,12,13] [11,1,3] [2,10,12,13,2] [3,11,1] (by decide) ⟨e7, e2, e10, n12_13, n13_2, trivial⟩ ⟨e11, e1, n3_1, trivial⟩
                  · exact key M [7,2,10,12,13] [11,1,4,5] [2,10,12,13,2] [4,11,5,1] (by decide) ⟨e7, e2, e10, n12_13, n13_2, trivial⟩ ⟨e11, e1, n4_5, n5_1, trivial⟩
                  · exact key M [7,0,2,3,4] [11,1,5] [2,3,0,4,2] [5,11,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, e1, n5_1, trivial⟩
                  · exact key M [7,0,2,3,4] [11,1,6] [2,3,0,4,2] [6,11,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨e11, e1, e6, trivial⟩
                  · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,1,9,10,12,13] [11,0,2,3,4] [1,9,10,12,13,1] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2] [11,1,3,12,13] [2,2,0] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                      · exact key M [7,1,3,9,10,12,13] [11,0,2,4] [1,9,1,10,12,13,3] [2,4,0,2] (by decide) ⟨n7_1, n1_9, n3_1, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, e0, n2_0, n4_2, trivial⟩
                      · exact key M [7,0,2,5,6] [11,1,3,12,13] [2,5,0,6,2] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, n5_6, n6_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,6] [11,1,3,12,13] [2,6,0,2] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, n6_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                      · exact key M [7,0,2] [11,1,3,12,13] [2,7,0] [12,11,1,13,3] (by decide) ⟨e7, e0, n2_0, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                      · exact key M [7,1,2,14] [11,0,8,12] [1,2,14,1] [12,8,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, e8, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,9,12] [1,2,14,1] [12,9,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, e9, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,10,12] [1,2,14,1] [12,10,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n10_0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,12] [1,2,14,1] [12,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,12] [1,2,14,1] [12,12,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,12,13] [1,2,14,1] [12,13,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n12_0, n13_0, trivial⟩
                      · exact key M [7,1,3,9,10,12,13] [11,0,2,14] [1,9,1,10,12,13,3] [2,14,0,0] (by decide) ⟨n7_1, n1_9, n3_1, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, e0, n2_0, n14_0, trivial⟩
                    · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,1,2,14] [11,0,3,12] [1,2,14,1] [12,3,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                      · exact key M [7,0,2,3] [11,1,4,5,12,13] [2,3,0,2] [12,11,5,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                      · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,1,2,14] [11,0,3,4,12] [1,2,14,1] [12,3,4,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, e4, n12_0, trivial⟩
                        · exact key M [7,0,2,3,5,6] [11,1,4,12,13] [2,3,0,5,6,2] [12,11,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, n5_6, n6_2, trivial⟩ ⟨n11_12, e1, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,9,10] [11,3,4,12,13] [1,1,9,10,0] [12,4,3,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n3_4, e4, n12_13, e13, trivial⟩
                        · rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact key M [7,1,2,14] [11,0,3,5,12] [1,2,14,1] [12,3,5,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, e5, n12_0, trivial⟩
                          · exact key M [7,0,2,3,5] [11,1,4,6,12,13] [2,3,0,5,2] [12,11,6,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, e5, trivial⟩ ⟨n11_12, e1, e4, e6, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,3,4,5,12,13] [1,1,9,10,0] [12,4,5,3,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n3_4, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,5,12,13] [1,1,9,10,0] [12,5,4,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,2,3,5] [11,1,4,6,12,13] [2,3,0,5,7] [12,11,6,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, e5, trivial⟩ ⟨n11_12, e1, e4, e6, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,5,8,12,13] [1,1,9,10,0] [12,5,8,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, e8, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,2] [11,4,5,9,12,13] [1,1,2,0] [12,5,9,11,13,4] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n4_5, e5, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,2,14] [11,4,5,10,12,13] [1,2,14,1] [12,5,10,11,13,4] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n4_5, e5, n10_11, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,5,12,13] [1,1,9,10,0] [12,5,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,5,12,13] [1,1,9,10,0] [12,5,12,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,5,12,13] [1,1,9,10,0] [12,5,13,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,2] [11,4,5,10,12,13,14] [1,1,2,0] [12,5,14,11,13,4,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n4_5, e5, n10_11, n12_13, e13, e14, trivial⟩
                        · exact key M [7,1,4,9,10,12,13] [11,0,2,3,5,6] [1,9,7,10,12,13,4] [2,3,0,5,6,2] (by decide) ⟨n7_1, n1_9, e4, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, n5_6, n6_2, trivial⟩
                        · exact key M [7,0,1,9,10] [11,4,8,12,13] [1,1,9,10,0] [12,8,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, e8, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,2] [11,4,9,12,13] [1,1,2,0] [12,9,11,13,4] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e4, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,2,14] [11,4,10,12,13] [1,2,14,1] [12,10,11,13,4] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,12,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,13,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,2] [11,4,10,12,13,14] [1,1,2,0] [12,14,11,13,4,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, e14, trivial⟩
                      · exact key M [7,0,2,3,6] [11,1,4,5,12,13] [2,3,0,6,2] [12,11,5,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, n6_2, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,3] [11,1,4,5,12,13] [2,3,0,7] [12,11,5,1,13,4] (by decide) ⟨e7, n0_3, n2_0, e3, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,8,12] [1,2,14,1] [12,3,8,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, e8, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,9,12] [1,2,14,1] [12,3,9,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, e9, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,10,12] [1,2,14,1] [12,3,10,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n10_0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,12] [1,2,14,1] [12,3,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,12] [1,2,14,1] [12,3,12,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,12,13] [1,2,14,1] [12,3,13,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n13_0, trivial⟩
                      · exact key M [7,1,4,5,9,10,12,13] [11,0,2,3,14] [1,9,5,1,10,12,13,4] [2,3,0,14,0] (by decide) ⟨n7_1, n1_9, n4_5, n5_1, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, n14_0, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,5,12,13] [2,3,0,4,2] [12,11,1,13,5] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, n5_1, n12_13, e13, trivial⟩
                    · exact key M [7,1,6,9,10,12,13] [11,0,2,3,4] [1,9,7,10,12,13,6] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n6_7, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · exact key M [7,1,9,10,12,13] [11,0,2,3,4] [1,9,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · exact key M [7,0,1,9,10] [11,8,12,13] [1,1,9,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,2] [11,9,12,13] [1,1,2,0] [12,11,13,9] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                    · exact key M [7,1,2,14] [11,10,12,13] [1,2,14,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,2] [11,10,12,13,14] [1,1,2,0] [12,11,13,14,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
                  · exact key M [7,0,1,9,10] [11,8] [1,1,9,10,0] [8,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨e11, e8, trivial⟩
                  · exact key M [7,0,1,2] [11,9] [1,1,2,0] [9,11] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨e11, e9, trivial⟩
                  · exact key M [7,1,2,14] [11,10] [1,2,14,1] [10,11] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨e11, n10_11, trivial⟩
                  · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,0,2,3,4] [11,1,12] [2,3,0,4,2] [12,11,1] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, e12, trivial⟩
                    · exact key M [7,2,10,12] [11,0,1,13] [2,10,12,2] [13,1,11,0] (by decide) ⟨e7, e2, e10, e12, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                    · exact key M [7,2,3,4,10,12] [11,0,1,13] [2,10,4,2,12,3] [13,1,11,0] (by decide) ⟨e7, e2, n3_4, n4_2, e10, e12, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                    · exact key M [7,2,4,10,12] [11,0,1,13] [2,10,2,12,4] [13,1,11,0] (by decide) ⟨e7, e2, n4_2, e10, e12, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,5,12] [2,3,0,4,2] [12,11,1,5] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, n5_1, e12, trivial⟩
                    · exact key M [7,0,2,3,4] [11,1,6,12] [2,3,0,4,2] [12,11,1,6] (by decide) ⟨e7, n0_3, n2_0, n3_4, n4_2, trivial⟩ ⟨n11_12, e1, e6, e12, trivial⟩
                    · exact key M [7,2,10,12] [11,0,1,13] [2,10,12,7] [13,1,11,0] (by decide) ⟨e7, e2, e10, e12, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                    · exact key M [7,0,1,9,10] [11,8,12] [1,1,9,10,0] [12,11,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, e12, trivial⟩
                    · exact key M [7,0,1,2] [11,9,12] [1,1,2,0] [12,11,9] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e9, e12, trivial⟩
                    · exact key M [7,1,2,14] [11,10,12] [1,2,14,1] [12,11,10] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n10_11, e12, trivial⟩
                    · exact key M [7,0,1,9,10] [11,12] [1,1,9,10,0] [12,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e12, trivial⟩
                    · exact key M [7,0,1,2] [11,10,12,14] [1,1,2,0] [12,11,14,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n10_11, e12, e14, trivial⟩
                  · exact key M [7,0,1,2] [11,10,14] [1,1,2,0] [14,11,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨e11, n10_11, e14, trivial⟩
                · exact key M [7,3,4,5,6] [11,2,10] [3,4,5,6,7] [2,10,11] (by decide) ⟨e7, n3_4, n4_5, n5_6, n6_7, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · exact key M [7,4,5,6] [11,2,10] [4,5,6,7] [2,10,11] (by decide) ⟨e7, n4_5, n5_6, n6_7, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · exact key M [7,5,6] [11,2,10] [5,6,7] [2,10,11] (by decide) ⟨e7, n5_6, n6_7, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · exact key M [7,6] [11,2,10] [6,7] [2,10,11] (by decide) ⟨e7, n6_7, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · exact key M [7,0,3,4,5,6,9,10] [11,1,2,14] [9,3,4,5,6,7,10,0] [2,2,14,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n9_10, n10_0, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
                · exact key M [7,0,3,4,5,6,10] [11,1,2,14] [10,3,4,5,6,7,0] [2,2,14,1] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n10_0, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
                · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [7,2,8,10,12,13] [11,0,1] [8,10,2,12,13,2] [0,1,11] (by decide) ⟨n7_8, e2, n8_2, e10, n12_13, n13_2, trivial⟩ ⟨e11, n0_1, e1, trivial⟩
                  · exact key M [7,0,2,3,4,8] [11,1] [8,3,0,4,2,2] [1,11] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, e1, trivial⟩
                  · exact key M [7,2,8,10,12,13] [11,1,3] [8,10,2,12,13,2] [3,11,1] (by decide) ⟨n7_8, e2, n8_2, e10, n12_13, n13_2, trivial⟩ ⟨e11, e1, n3_1, trivial⟩
                  · exact key M [7,2,8,10,12,13] [11,1,4,5] [8,10,2,12,13,2] [4,11,5,1] (by decide) ⟨n7_8, e2, n8_2, e10, n12_13, n13_2, trivial⟩ ⟨e11, e1, n4_5, n5_1, trivial⟩
                  · exact key M [7,0,2,3,4,8] [11,1,5] [8,3,0,4,2,2] [5,11,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, e1, n5_1, trivial⟩
                  · exact key M [7,0,2,3,4,8] [11,1,6] [8,3,0,4,2,2] [6,11,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨e11, e1, e6, trivial⟩
                  · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,1,9,10,12,13] [11,0,2,3,4] [1,9,10,12,13,1] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,0,2,8] [11,1,3,12,13] [8,2,0,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                      · exact key M [7,1,3,9,10,12,13] [11,0,2,4] [1,9,1,10,12,13,3] [2,4,0,2] (by decide) ⟨n7_1, n1_9, n3_1, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, e0, n2_0, n4_2, trivial⟩
                      · exact key M [7,0,2,5,6,8] [11,1,3,12,13] [8,5,0,6,2,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, n5_6, n6_2, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,6,8] [11,1,3,12,13] [8,6,0,2,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, n6_2, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,8] [11,1,3,12,13] [8,7,0,2] [12,11,1,13,3] (by decide) ⟨n7_8, e0, n2_0, n8_2, trivial⟩ ⟨n11_12, e1, n3_1, n12_13, e13, trivial⟩
                      · exact key M [7,1,2,14] [11,0,8,12] [1,2,14,1] [12,8,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, e8, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,9,12] [1,2,14,1] [12,9,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, e9, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,10,12] [1,2,14,1] [12,10,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n10_0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,12] [1,2,14,1] [12,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,12] [1,2,14,1] [12,12,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,12,13] [1,2,14,1] [12,13,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e0, n12_0, n13_0, trivial⟩
                      · exact key M [7,1,3,9,10,12,13] [11,0,2,14] [1,9,1,10,12,13,3] [2,14,0,0] (by decide) ⟨n7_1, n1_9, n3_1, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, e0, n2_0, n14_0, trivial⟩
                    · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · exact key M [7,1,2,14] [11,0,3,12] [1,2,14,1] [12,3,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                      · exact key M [7,0,2,3,8] [11,1,4,5,12,13] [8,3,0,2,2] [12,11,5,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n8_2, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                      · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · exact key M [7,1,2,14] [11,0,3,4,12] [1,2,14,1] [12,3,4,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, e4, n12_0, trivial⟩
                        · exact key M [7,0,2,3,5,6,8] [11,1,4,12,13] [8,3,0,5,6,2,2] [12,11,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n5_6, n6_2, n8_2, trivial⟩ ⟨n11_12, e1, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,9,10] [11,3,4,12,13] [1,1,9,10,0] [12,4,3,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n3_4, e4, n12_13, e13, trivial⟩
                        · rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                          · exact key M [7,1,2,14] [11,0,3,5,12] [1,2,14,1] [12,3,5,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, e5, n12_0, trivial⟩
                          · exact key M [7,0,2,3,5,8] [11,1,4,6,12,13] [8,3,0,5,2,2] [12,11,6,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, e5, n8_2, trivial⟩ ⟨n11_12, e1, e4, e6, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,3,4,5,12,13] [1,1,9,10,0] [12,4,5,3,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n3_4, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,5,12,13] [1,1,9,10,0] [12,5,4,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,2,3,5,8] [11,1,4,6,12,13] [8,3,0,5,7,2] [12,11,6,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, e5, n8_2, trivial⟩ ⟨n11_12, e1, e4, e6, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,5,8,12,13] [1,1,9,10,0] [12,5,8,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, e8, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,2] [11,4,5,9,12,13] [1,1,2,0] [12,5,9,11,13,4] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n4_5, e5, e9, n12_13, e13, trivial⟩
                          · exact key M [7,1,2,14] [11,4,5,10,12,13] [1,2,14,1] [12,5,10,11,13,4] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n4_5, e5, n10_11, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,5,12,13] [1,1,9,10,0] [12,5,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,5,12,13] [1,1,9,10,0] [12,5,12,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,9,10] [11,4,5,12,13] [1,1,9,10,0] [12,5,13,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n4_5, e5, n12_13, e13, trivial⟩
                          · exact key M [7,0,1,2] [11,4,5,10,12,13,14] [1,1,2,0] [12,5,14,11,13,4,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n4_5, e5, n10_11, n12_13, e13, e14, trivial⟩
                        · exact key M [7,1,4,9,10,12,13] [11,0,2,3,5,6] [1,9,7,10,12,13,4] [2,3,0,5,6,2] (by decide) ⟨n7_1, n1_9, e4, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, n5_6, n6_2, trivial⟩
                        · exact key M [7,0,1,9,10] [11,4,8,12,13] [1,1,9,10,0] [12,8,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, e8, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,2] [11,4,9,12,13] [1,1,2,0] [12,9,11,13,4] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e4, e9, n12_13, e13, trivial⟩
                        · exact key M [7,1,2,14] [11,4,10,12,13] [1,2,14,1] [12,10,11,13,4] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,11,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,12,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,9,10] [11,4,12,13] [1,1,9,10,0] [12,13,13,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e4, n12_13, e13, trivial⟩
                        · exact key M [7,0,1,2] [11,4,10,12,13,14] [1,1,2,0] [12,14,11,13,4,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e4, n10_11, n12_13, e13, e14, trivial⟩
                      · exact key M [7,0,2,3,6,8] [11,1,4,5,12,13] [8,3,0,6,2,2] [12,11,5,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n6_2, n8_2, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                      · exact key M [7,0,2,3,8] [11,1,4,5,12,13] [8,3,0,7,2] [12,11,5,1,13,4] (by decide) ⟨n7_8, n0_3, n2_0, e3, n8_2, trivial⟩ ⟨n11_12, e1, n4_5, n5_1, n12_13, e13, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,8,12] [1,2,14,1] [12,3,8,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, e8, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,9,12] [1,2,14,1] [12,3,9,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, e9, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,10,12] [1,2,14,1] [12,3,10,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n10_0, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,12] [1,2,14,1] [12,3,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,12] [1,2,14,1] [12,3,12,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, trivial⟩
                      · exact key M [7,1,2,14] [11,0,3,12,13] [1,2,14,1] [12,3,13,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, e3, n12_0, n13_0, trivial⟩
                      · exact key M [7,1,4,5,9,10,12,13] [11,0,2,3,14] [1,9,5,1,10,12,13,4] [2,3,0,14,0] (by decide) ⟨n7_1, n1_9, n4_5, n5_1, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, e3, n14_0, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,5,12,13] [8,3,0,4,2,2] [12,11,1,13,5] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, n5_1, n12_13, e13, trivial⟩
                    · exact key M [7,1,6,9,10,12,13] [11,0,2,3,4] [1,9,7,10,12,13,6] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n6_7, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · exact key M [7,1,9,10,12,13] [11,0,2,3,4] [1,9,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                    · exact key M [7,0,1,9,10] [11,8,12,13] [1,1,9,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,2] [11,9,12,13] [1,1,2,0] [12,11,13,9] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                    · exact key M [7,1,2,14] [11,10,12,13] [1,2,14,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                    · exact key M [7,0,1,2] [11,10,12,13,14] [1,1,2,0] [12,11,13,14,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
                  · exact key M [7,0,1,9,10] [11,8] [1,1,9,10,0] [8,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨e11, e8, trivial⟩
                  · exact key M [7,0,1,2] [11,9] [1,1,2,0] [9,11] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨e11, e9, trivial⟩
                  · exact key M [7,1,2,14] [11,10] [1,2,14,1] [10,11] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨e11, n10_11, trivial⟩
                  · rcases c12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact key M [7,0,2,3,4,8] [11,1,12] [8,3,0,4,2,2] [12,11,1] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, e12, trivial⟩
                    · exact key M [7,2,8,10,12] [11,0,1,13] [8,10,2,12,2] [13,1,11,0] (by decide) ⟨n7_8, e2, n8_2, e10, e12, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                    · exact key M [7,2,3,4,8,10,12] [11,0,1,13] [8,10,4,2,2,12,3] [13,1,11,0] (by decide) ⟨n7_8, e2, n3_4, n4_2, n8_2, e10, e12, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                    · exact key M [7,2,4,8,10,12] [11,0,1,13] [8,10,2,2,12,4] [13,1,11,0] (by decide) ⟨n7_8, e2, n4_2, n8_2, e10, e12, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,5,12] [8,3,0,4,2,2] [12,11,1,5] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, n5_1, e12, trivial⟩
                    · exact key M [7,0,2,3,4,8] [11,1,6,12] [8,3,0,4,2,2] [12,11,1,6] (by decide) ⟨n7_8, n0_3, n2_0, n3_4, n4_2, n8_2, trivial⟩ ⟨n11_12, e1, e6, e12, trivial⟩
                    · exact key M [7,2,8,10,12] [11,0,1,13] [8,10,2,12,7] [13,1,11,0] (by decide) ⟨n7_8, e2, n8_2, e10, e12, trivial⟩ ⟨e11, n0_1, e1, n13_0, trivial⟩
                    · exact key M [7,0,1,9,10] [11,8,12] [1,1,9,10,0] [12,11,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, e12, trivial⟩
                    · exact key M [7,0,1,2] [11,9,12] [1,1,2,0] [12,11,9] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e9, e12, trivial⟩
                    · exact key M [7,1,2,14] [11,10,12] [1,2,14,1] [12,11,10] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n10_11, e12, trivial⟩
                    · exact key M [7,0,1,9,10] [11,12] [1,1,9,10,0] [12,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e12, trivial⟩
                    · exact key M [7,0,1,2] [11,10,12,14] [1,1,2,0] [12,11,14,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n10_11, e12, e14, trivial⟩
                  · exact key M [7,0,1,2] [11,10,14] [1,1,2,0] [14,11,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨e11, n10_11, e14, trivial⟩
                · exact key M [7,0,3,4,5,6,12] [11,2,10] [12,3,4,5,6,7,0] [2,10,11] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n12_0, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · exact key M [7,0,3,4,5,6,13] [11,2,10] [13,3,4,5,6,7,0] [2,10,11] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n13_0, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
                · exact key M [7,0,3,4,5,6,14] [11,2,10] [14,3,4,5,6,7,0] [2,10,11] (by decide) ⟨e7, n0_3, n3_4, n4_5, n5_6, n6_7, n14_0, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
              · exact key M [7,0,1,9,10] [11,2] [1,1,9,10,0] [2,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,12,13] [1,1,9,10,0] [2,12,13,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n12_13, n13_2, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,13] [1,1,9,10,0] [2,13,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n13_2, trivial⟩
            · exact key M [7,0,1,12] [11,2,10,14] [1,1,12,0] [2,14,11,10] (by decide) ⟨n7_1, n0_1, e1, n12_0, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
            · exact key M [7,0,1,13] [11,2,10,14] [1,1,13,0] [2,14,11,10] (by decide) ⟨n7_1, n0_1, e1, n13_0, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
            · exact key M [7,1,14] [11,0,2,3,4] [1,14,1] [2,3,0,4,2] (by decide) ⟨n7_1, e1, n14_1, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
          · exact key M [7,2,8,10,13,14] [11,0,1,9,12] [8,14,2,13,2,10] [12,1,9,11,0] (by decide) ⟨n7_8, n2_14, n8_2, e10, n13_2, e14, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,2,8,10,14] [11,0,1,9,12] [8,14,2,14,10] [12,1,9,11,0] (by decide) ⟨n7_8, n2_14, n8_2, e10, e14, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
        · exact key M [7,0,1,9,12] [11,2,10,14] [1,1,9,12,0] [2,14,11,10] (by decide) ⟨n7_1, n0_1, n1_9, e9, n12_0, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
        · exact key M [7,0,1,9,13] [11,2,10,14] [1,1,9,13,0] [2,14,11,10] (by decide) ⟨n7_1, n0_1, n1_9, e9, n13_0, trivial⟩ ⟨n11_2, n2_14, n10_11, e14, trivial⟩
        · exact key M [7,1,9,14] [11,0,2,3,4] [1,9,14,1] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, e9, n14_1, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,14] [1,1,9,10,0] [2,14,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, e14, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,12,13,14] [1,1,9,10,0] [2,14,13,2,12] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n12_13, n13_2, e14, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,13,14] [1,1,9,10,0] [2,14,2,13] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n13_2, e14, trivial⟩
    · exact key M [7,1,2,14] [11,0,3,4,5,6,12] [1,2,14,1] [12,3,4,5,6,3,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, n5_6, e6, n12_0, trivial⟩
    · exact key M [7,1,2,14] [11,0,3,4,5,6,12] [1,2,14,1] [12,3,4,5,6,4,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, n5_6, e6, n12_0, trivial⟩
    · exact key M [7,1,2,14] [11,0,3,4,5,6,12] [1,2,14,1] [12,3,4,5,6,5,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, n5_6, e6, n12_0, trivial⟩
    · exact key M [7,1,2,14] [11,0,3,4,5,6,8,12] [1,2,14,1] [12,3,4,5,6,8,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, n5_6, e6, e8, n12_0, trivial⟩
    · exact key M [7,1,2,14] [11,0,3,4,5,6,9,10,12] [1,2,14,1] [12,3,4,5,6,9,10,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, n5_6, e6, n9_10, n10_0, n12_0, trivial⟩
    · exact key M [7,1,2,14] [11,0,3,4,5,6,10,12] [1,2,14,1] [12,3,4,5,6,10,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, n5_6, e6, n10_0, n12_0, trivial⟩
    · exact key M [7,1,2,14] [11,0,3,4,5,6,12] [1,2,14,1] [12,3,4,5,6,11,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, n5_6, e6, n12_0, trivial⟩
    · exact key M [7,1,2,14] [11,0,3,4,5,6,12] [1,2,14,1] [12,3,4,5,6,12,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, n5_6, e6, n12_0, trivial⟩
    · exact key M [7,1,2,14] [11,0,3,4,5,6,12,13] [1,2,14,1] [12,3,4,5,6,13,0,0] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, n5_6, e6, n12_0, n13_0, trivial⟩
    · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key M [7,1,2] [11,0,3,4,5,6,12,14] [1,2,1] [12,3,4,5,6,14,0,0] (by decide) ⟨n7_1, n1_2, e2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, n5_6, e6, n12_0, n14_0, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,3,4] [1,1,9,10,0] [2,3,4,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n3_4, n4_2, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,4] [1,1,9,10,0] [2,4,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n4_2, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,5,6] [1,1,9,10,0] [2,5,6,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n5_6, n6_2, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,6] [1,1,9,10,0] [2,6,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n6_2, trivial⟩
      · exact key M [7,2,8] [11,0,1,9,10,12] [8,7,2] [12,1,9,10,0,0] (by decide) ⟨n7_8, e2, n8_2, trivial⟩ ⟨n11_12, n0_1, n1_9, n9_10, n10_0, n12_0, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,8] [1,1,9,10,0] [2,8,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n8_2, trivial⟩
      · exact key M [7,2,8,9] [11,0,3,4,5,6,12,14] [8,9,2,2] [12,3,4,5,6,14,0,0] (by decide) ⟨n7_8, e2, n8_2, n9_2, trivial⟩ ⟨n11_12, n0_3, n3_4, n4_5, n5_6, e6, n12_0, n14_0, trivial⟩
      · rcases c9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [7,0,1,9] [11,2,10] [1,1,9,0] [2,10,11] (by decide) ⟨n7_1, n0_1, n1_9, e9, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
        · exact key M [7,1,9] [11,2,10] [1,9,1] [2,10,11] (by decide) ⟨n7_1, n1_9, e9, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
        · exact key M [7,1,3,9] [11,2,10] [1,9,1,3] [2,10,11] (by decide) ⟨n7_1, n1_9, n3_1, e9, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
        · exact key M [7,1,4,5,9] [11,2,10] [1,9,5,1,4] [2,10,11] (by decide) ⟨n7_1, n1_9, n4_5, n5_1, e9, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
        · exact key M [7,1,5,9] [11,2,10] [1,9,1,5] [2,10,11] (by decide) ⟨n7_1, n1_9, n5_1, e9, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
        · exact key M [7,1,6,9] [11,2,10] [1,9,7,6] [2,10,11] (by decide) ⟨n7_1, n1_9, n6_7, e9, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
        · exact key M [7,1,9] [11,2,10] [1,9,7] [2,10,11] (by decide) ⟨n7_1, n1_9, e9, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
        · exact key M [7,1,8,9] [11,2,10] [1,9,1,8] [2,10,11] (by decide) ⟨n7_1, n1_9, n8_1, e9, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [7,1,9,10] [11,0,2,3,4] [1,9,10,1] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
          · exact key M [7,2,8,10] [11,0,1,9,12] [8,10,2,2] [12,1,9,11,0] (by decide) ⟨n7_8, e2, n8_2, e10, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,2,3,4,8,10] [11,0,1,9,12] [8,10,4,2,2,3] [12,1,9,11,0] (by decide) ⟨n7_8, e2, n3_4, n4_2, n8_2, e10, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,2,4,8,10] [11,0,1,9,12] [8,10,2,2,4] [12,1,9,11,0] (by decide) ⟨n7_8, e2, n4_2, n8_2, e10, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,2,5,6,8,10] [11,0,1,9,12] [8,10,6,2,2,5] [12,1,9,11,0] (by decide) ⟨n7_8, e2, n5_6, n6_2, n8_2, e10, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,2,6,8,10] [11,0,1,9,12] [8,10,2,2,6] [12,1,9,11,0] (by decide) ⟨n7_8, e2, n6_2, n8_2, e10, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,2,8,10] [11,0,1,9,12] [8,10,2,7] [12,1,9,11,0] (by decide) ⟨n7_8, e2, n8_2, e10, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,2,8,10] [11,0,1,9,12] [8,10,2,8] [12,1,9,11,0] (by decide) ⟨n7_8, e2, n8_2, e10, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,1,9,10] [11,0,2,3,4] [1,9,10,9] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
          · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [7,0,1] [11,2,10] [1,1,0] [2,10,11] (by decide) ⟨n7_1, n0_1, e1, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
            · exact key M [7,1,3] [11,2,10] [1,3,1] [2,10,11] (by decide) ⟨n7_1, e1, n3_1, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
            · exact key M [7,1,4,5] [11,2,10] [1,4,5,1] [2,10,11] (by decide) ⟨n7_1, e1, n4_5, n5_1, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
            · exact key M [7,1,5] [11,2,10] [1,5,1] [2,10,11] (by decide) ⟨n7_1, e1, n5_1, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
            · exact key M [7,1,6] [11,2,10] [1,6,7] [2,10,11] (by decide) ⟨n7_1, e1, n6_7, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
            · exact key M [7,1] [11,2,10] [1,7] [2,10,11] (by decide) ⟨n7_1, e1, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
            · exact key M [7,1,8] [11,2,10] [1,8,1] [2,10,11] (by decide) ⟨n7_1, e1, n8_1, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
            · rcases c14 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [7,0,1,10] [11,2,14] [1,1,10,0] [2,14,2] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, n2_14, e14, trivial⟩
              · exact key M [7,0,1,10] [11,2,3,4,14] [1,1,10,0] [2,14,4,2,3] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, n2_14, n3_4, n4_2, e14, trivial⟩
              · exact key M [7,0,1,10] [11,2,4,14] [1,1,10,0] [2,14,2,4] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, n2_14, n4_2, e14, trivial⟩
              · exact key M [7,0,1,10] [11,2,5,6,14] [1,1,10,0] [2,14,6,2,5] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, n2_14, n5_6, n6_2, e14, trivial⟩
              · exact key M [7,0,1,10] [11,2,6,14] [1,1,10,0] [2,14,2,6] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, n2_14, n6_2, e14, trivial⟩
              · exact key M [7,2,8,14] [11,0,1,9,12] [8,14,2,7] [12,1,9,11,0] (by decide) ⟨n7_8, n2_14, n8_2, e14, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
              · exact key M [7,0,1,10] [11,2,8,14] [1,1,10,0] [2,14,2,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, n2_14, n8_2, e14, trivial⟩
              · exact key M [7,0,1,10] [11,2,9,14] [1,1,10,0] [2,14,2,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, n2_14, n9_2, e14, trivial⟩
              · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [7,1,10,12,13] [11,0,2,3,4] [1,10,12,13,1] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                · exact key M [7,0,1,2] [11,3,4,5,6,10,12,13,14] [1,1,2,0] [12,4,5,6,14,11,13,3,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n3_4, n4_5, n5_6, e6, n10_11, n12_13, e13, e14, trivial⟩
                · exact key M [7,0,1,2] [11,4,5,6,10,12,13,14] [1,1,2,0] [12,5,6,14,11,13,4,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n4_5, n5_6, e6, n10_11, n12_13, e13, e14, trivial⟩
                · exact key M [7,0,1,2] [11,5,6,10,12,13,14] [1,1,2,0] [12,6,14,11,13,5,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n5_6, e6, n10_11, n12_13, e13, e14, trivial⟩
                · exact key M [7,0,1,2] [11,6,10,12,13,14] [1,1,2,0] [12,14,11,13,6,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e6, n10_11, n12_13, e13, e14, trivial⟩
                · exact key M [7,1,10,12,13] [11,0,2,3,4] [1,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, e1, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                · exact key M [7,0,1,10] [11,8,12,13] [1,1,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                · exact key M [7,0,1,10] [11,9,12,13] [1,1,10,0] [12,11,13,9] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                · exact key M [7,1,2,14] [11,10,12,13] [1,2,14,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                · exact key M [7,0,1,10] [11,12,13] [1,1,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                · exact key M [7,0,1,2] [11,10,12,13,14] [1,1,2,0] [12,11,13,14,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
              · exact key M [7,0,1,10] [11,2,14] [1,1,10,0] [2,14,11] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, n2_14, e14, trivial⟩
              · exact key M [7,0,1,10] [11,2,12,13,14] [1,1,10,0] [2,14,13,2,12] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, n2_14, n12_13, n13_2, e14, trivial⟩
              · exact key M [7,0,1,10] [11,2,13,14] [1,1,10,0] [2,14,2,13] (by decide) ⟨n7_1, n0_1, e1, n10_0, trivial⟩ ⟨n11_2, n2_14, n13_2, e14, trivial⟩
            · rcases c14 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [7,0,1,9,10] [11,2,14] [1,1,9,10,0] [2,14,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, e14, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,3,4,14] [1,1,9,10,0] [2,14,4,2,3] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n3_4, n4_2, e14, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,4,14] [1,1,9,10,0] [2,14,2,4] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n4_2, e14, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,5,6,14] [1,1,9,10,0] [2,14,6,2,5] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n5_6, n6_2, e14, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,6,14] [1,1,9,10,0] [2,14,2,6] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n6_2, e14, trivial⟩
              · exact key M [7,2,8,14] [11,0,1,12] [8,14,2,7] [12,1,11,0] (by decide) ⟨n7_8, n2_14, n8_2, e14, trivial⟩ ⟨n11_12, n0_1, e1, n12_0, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,8,14] [1,1,9,10,0] [2,14,2,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n8_2, e14, trivial⟩
              · exact key M [7,2,8,9,14] [11,0,1,12] [8,14,2,2,9] [12,1,11,0] (by decide) ⟨n7_8, n2_14, n8_2, n9_2, e14, trivial⟩ ⟨n11_12, n0_1, e1, n12_0, trivial⟩
              · rcases c13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [7,1,9,10,12,13] [11,0,2,3,4] [1,9,10,12,13,1] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                · exact key M [7,0,1,2] [11,3,4,5,6,10,12,13,14] [1,1,2,0] [12,4,5,6,14,11,13,3,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n3_4, n4_5, n5_6, e6, n10_11, n12_13, e13, e14, trivial⟩
                · exact key M [7,0,1,2] [11,4,5,6,10,12,13,14] [1,1,2,0] [12,5,6,14,11,13,4,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n4_5, n5_6, e6, n10_11, n12_13, e13, e14, trivial⟩
                · exact key M [7,0,1,2] [11,5,6,10,12,13,14] [1,1,2,0] [12,6,14,11,13,5,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n5_6, e6, n10_11, n12_13, e13, e14, trivial⟩
                · exact key M [7,0,1,2] [11,6,10,12,13,14] [1,1,2,0] [12,14,11,13,6,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e6, n10_11, n12_13, e13, e14, trivial⟩
                · exact key M [7,1,9,10,12,13] [11,0,2,3,4] [1,9,10,12,13,7] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n12_13, e13, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
                · exact key M [7,0,1,9,10] [11,8,12,13] [1,1,9,10,0] [12,11,13,8] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, e8, n12_13, e13, trivial⟩
                · exact key M [7,0,1,2] [11,9,12,13] [1,1,2,0] [12,11,13,9] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, e9, n12_13, e13, trivial⟩
                · exact key M [7,1,2,14] [11,10,12,13] [1,2,14,1] [12,11,13,10] (by decide) ⟨n7_1, n1_2, n2_14, n14_1, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, trivial⟩
                · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                · exact key M [7,0,1,9,10] [11,12,13] [1,1,9,10,0] [12,13,12] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_12, n12_13, e13, trivial⟩
                · exact key M [7,0,1,2] [11,10,12,13,14] [1,1,2,0] [12,11,13,14,10] (by decide) ⟨n7_1, n0_1, n1_2, n2_0, trivial⟩ ⟨n11_12, n10_11, n12_13, e13, e14, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,14] [1,1,9,10,0] [2,14,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, e14, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,12,13,14] [1,1,9,10,0] [2,14,13,2,12] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n12_13, n13_2, e14, trivial⟩
              · exact key M [7,0,1,9,10] [11,2,13,14] [1,1,9,10,0] [2,14,2,13] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, n2_14, n13_2, e14, trivial⟩
            · exact key M [7,0,1,12] [11,2,10] [1,1,12,0] [2,10,11] (by decide) ⟨n7_1, n0_1, e1, n12_0, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
            · exact key M [7,0,1,13] [11,2,10] [1,1,13,0] [2,10,11] (by decide) ⟨n7_1, n0_1, e1, n13_0, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
            · exact key M [7,1,14] [11,2,10] [1,14,1] [2,10,11] (by decide) ⟨n7_1, e1, n14_1, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
          · exact key M [7,2,8,10,13] [11,0,1,9,12] [8,10,2,13,2] [12,1,9,11,0] (by decide) ⟨n7_8, e2, n8_2, e10, n13_2, trivial⟩ ⟨n11_12, n0_1, n1_9, e9, n12_0, trivial⟩
          · exact key M [7,1,9,10,14] [11,0,2,3,4] [1,9,10,14,1] [2,3,0,4,2] (by decide) ⟨n7_1, n1_9, n9_10, e10, n14_1, trivial⟩ ⟨n11_2, n0_3, n2_0, n3_4, n4_2, trivial⟩
        · exact key M [7,0,1,9,12] [11,2,10] [1,1,9,12,0] [2,10,11] (by decide) ⟨n7_1, n0_1, n1_9, e9, n12_0, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
        · exact key M [7,0,1,9,13] [11,2,10] [1,1,9,13,0] [2,10,11] (by decide) ⟨n7_1, n0_1, n1_9, e9, n13_0, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
        · exact key M [7,1,9,14] [11,2,10] [1,9,14,1] [2,10,11] (by decide) ⟨n7_1, n1_9, e9, n14_1, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
      · exact key M [7,0,1,9,10] [11,2] [1,1,9,10,0] [2,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,12,13] [1,1,9,10,0] [2,12,13,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n12_13, n13_2, trivial⟩
      · exact key M [7,0,1,9,10] [11,2,13] [1,1,9,10,0] [2,13,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n13_2, trivial⟩
  · exact key M [7,0,3,4,5,6,8,12] [11,1,2,14] [8,3,4,5,6,7,12,0] [2,2,14,1] (by decide) ⟨n7_8, n0_3, n3_4, n4_5, n5_6, n6_7, e8, n12_0, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
  · exact key M [7,0,3,4,5,6,8,13] [11,1,2,14] [8,3,4,5,6,7,13,0] [2,2,14,1] (by decide) ⟨n7_8, n0_3, n3_4, n4_5, n5_6, n6_7, e8, n13_0, trivial⟩ ⟨n11_2, n1_2, n2_14, n14_1, trivial⟩
  · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key M [7,0,3,4,5,6,8,14] [11,1,2] [8,3,4,5,6,7,14,0] [2,2,1] (by decide) ⟨n7_8, n0_3, n3_4, n4_5, n5_6, n6_7, e8, n14_0, trivial⟩ ⟨n11_2, n1_2, e2, trivial⟩
    · exact key M [7,0,1,9,10] [11,2,3,4] [1,1,9,10,0] [2,3,4,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n3_4, n4_2, trivial⟩
    · exact key M [7,0,1,9,10] [11,2,4] [1,1,9,10,0] [2,4,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n4_2, trivial⟩
    · exact key M [7,0,1,9,10] [11,2,5,6] [1,1,9,10,0] [2,5,6,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n5_6, n6_2, trivial⟩
    · exact key M [7,0,1,9,10] [11,2,6] [1,1,9,10,0] [2,6,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n6_2, trivial⟩
    · exact key M [7,2,8] [11,0,1,9,10,12] [8,7,2] [12,1,9,10,0,0] (by decide) ⟨n7_8, e2, n8_2, trivial⟩ ⟨n11_12, n0_1, n1_9, n9_10, n10_0, n12_0, trivial⟩
    · exact key M [7,0,1,9,10] [11,2,8] [1,1,9,10,0] [2,8,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n8_2, trivial⟩
    · exact key M [7,0,3,4,5,6,8,14] [11,2,9] [8,3,4,5,6,7,14,0] [2,9,2] (by decide) ⟨n7_8, n0_3, n3_4, n4_5, n5_6, n6_7, e8, n14_0, trivial⟩ ⟨n11_2, e2, n9_2, trivial⟩
    · exact key M [7,0,3,4,5,6,8,14] [11,2,10] [8,3,4,5,6,7,14,0] [2,10,11] (by decide) ⟨n7_8, n0_3, n3_4, n4_5, n5_6, n6_7, e8, n14_0, trivial⟩ ⟨n11_2, e2, n10_11, trivial⟩
    · exact key M [7,0,1,9,10] [11,2] [1,1,9,10,0] [2,11] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, trivial⟩
    · exact key M [7,0,1,9,10] [11,2,12,13] [1,1,9,10,0] [2,12,13,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n12_13, n13_2, trivial⟩
    · exact key M [7,0,1,9,10] [11,2,13] [1,1,9,10,0] [2,13,2] (by decide) ⟨n7_1, n0_1, n1_9, n9_10, n10_0, trivial⟩ ⟨n11_2, e2, n13_2, trivial⟩
