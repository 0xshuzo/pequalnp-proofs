import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28844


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
    (h : 3 ∈ LA ∧ 5 ∈ LB ∧ (∀ v ∈ LA, v ∉ LB) ∧ LA.length = sa.length ∧ LB.length = sb.length ∧
      (∀ w ∈ sa, w ∈ LA) ∧ (∀ w ∈ sb, w ∈ LB))
    (ha : Arcs M LA sa) (hb : Arcs M LB sb) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨h3, h5, hd, hla, hlb, hsa, hsb⟩ := h
  obtain ⟨p, hp0, hp1, hp2⟩ := walkA M LA 3 h3 (arcs_ok M LA LA sa ha hla hsa)
  obtain ⟨q, hq0, hq1, hq2⟩ := walkA M LB 5 h5 (arcs_ok M LB LB sb hb hlb hsb)
  refine ⟨p, q, hp0, hq0, fun i => ⟨hp1 i, hq1 i⟩, ?_⟩
  intro i j h
  exact hd _ (hp2 i) (h ▸ hq2 j)

end PEqualNP.Outside.L_lib_28844

set_option maxHeartbeats 20000000 in
open PEqualNP.Outside.L_lib_28844 in
theorem PEqualNP.Outside.L_lib_28844 : let N : List (List ℕ) := [[1, 2], [3, 7], [1, 4], [0, 10], [3, 6], [1, 11], [1, 3], [3, 8], [0, 9], [0, 3], [0, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen hM
  have n0_1 : 1 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 1 (by simp [N])
  have n0_2 : 2 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 2 (by simp [N])
  have n1_3 : 3 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 3 (by simp [N])
  have n1_7 : 7 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 7 (by simp [N])
  have n2_1 : 1 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 1 (by simp [N])
  have n2_4 : 4 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 4 (by simp [N])
  have n3_0 : 0 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 0 (by simp [N])
  have n3_10 : 10 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 10 (by simp [N])
  have n4_3 : 3 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 3 (by simp [N])
  have n4_6 : 6 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 6 (by simp [N])
  have n5_1 : 1 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 1 (by simp [N])
  have n5_11 : 11 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 11 (by simp [N])
  have n6_1 : 1 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 1 (by simp [N])
  have n6_3 : 3 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 3 (by simp [N])
  have n7_3 : 3 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 3 (by simp [N])
  have n7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have n8_0 : 0 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 0 (by simp [N])
  have n8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 9 (by simp [N])
  have n9_0 : 0 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 0 (by simp [N])
  have n9_3 : 3 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 3 (by simp [N])
  have n10_0 : 0 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 0 (by simp [N])
  have n10_5 : 5 ∈ M.getD 10 [] := (hM 10 (by norm_num)).1 5 (by simp [N])
  have n11_0 : 0 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 0 (by simp [N])
  have n11_1 : 1 ∈ M.getD 11 [] := (hM 11 (by norm_num)).1 1 (by simp [N])
  obtain ⟨w0, e0, x0⟩ := extra (M.getD 0 []) (N.getD 0 []) (by simp [N]) (hM 0 (by norm_num)).2.2
  have c0 : w0 = 3 ∨ w0 = 4 ∨ w0 = 5 ∨ w0 = 6 ∨ w0 = 7 ∨ w0 = 8 ∨ w0 = 9 ∨ w0 = 10 ∨ w0 = 11 := by
    have := (hM 0 (by norm_num)).2.1 w0 e0
    simp [N] at x0
    omega
  obtain ⟨w1, e1, x1⟩ := extra (M.getD 1 []) (N.getD 1 []) (by simp [N]) (hM 1 (by norm_num)).2.2
  have c1 : w1 = 0 ∨ w1 = 2 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 ∨ w1 = 11 := by
    have := (hM 1 (by norm_num)).2.1 w1 e1
    simp [N] at x1
    omega
  obtain ⟨w2, e2, x2⟩ := extra (M.getD 2 []) (N.getD 2 []) (by simp [N]) (hM 2 (by norm_num)).2.2
  have c2 : w2 = 0 ∨ w2 = 3 ∨ w2 = 5 ∨ w2 = 6 ∨ w2 = 7 ∨ w2 = 8 ∨ w2 = 9 ∨ w2 = 10 ∨ w2 = 11 := by
    have := (hM 2 (by norm_num)).2.1 w2 e2
    simp [N] at x2
    omega
  obtain ⟨w3, e3, x3⟩ := extra (M.getD 3 []) (N.getD 3 []) (by simp [N]) (hM 3 (by norm_num)).2.2
  have c3 : w3 = 1 ∨ w3 = 2 ∨ w3 = 4 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 11 := by
    have := (hM 3 (by norm_num)).2.1 w3 e3
    simp [N] at x3
    omega
  obtain ⟨w4, e4, x4⟩ := extra (M.getD 4 []) (N.getD 4 []) (by simp [N]) (hM 4 (by norm_num)).2.2
  have c4 : w4 = 0 ∨ w4 = 1 ∨ w4 = 2 ∨ w4 = 5 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 ∨ w4 = 10 ∨ w4 = 11 := by
    have := (hM 4 (by norm_num)).2.1 w4 e4
    simp [N] at x4
    omega
  obtain ⟨w5, e5, x5⟩ := extra (M.getD 5 []) (N.getD 5 []) (by simp [N]) (hM 5 (by norm_num)).2.2
  have c5 : w5 = 0 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 6 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 ∨ w5 = 10 := by
    have := (hM 5 (by norm_num)).2.1 w5 e5
    simp [N] at x5
    omega
  obtain ⟨w6, e6, x6⟩ := extra (M.getD 6 []) (N.getD 6 []) (by simp [N]) (hM 6 (by norm_num)).2.2
  have c6 : w6 = 0 ∨ w6 = 2 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 ∨ w6 = 11 := by
    have := (hM 6 (by norm_num)).2.1 w6 e6
    simp [N] at x6
    omega
  obtain ⟨w7, e7, x7⟩ := extra (M.getD 7 []) (N.getD 7 []) (by simp [N]) (hM 7 (by norm_num)).2.2
  have c7 : w7 = 0 ∨ w7 = 1 ∨ w7 = 2 ∨ w7 = 4 ∨ w7 = 5 ∨ w7 = 6 ∨ w7 = 9 ∨ w7 = 10 ∨ w7 = 11 := by
    have := (hM 7 (by norm_num)).2.1 w7 e7
    simp [N] at x7
    omega
  obtain ⟨w8, e8, x8⟩ := extra (M.getD 8 []) (N.getD 8 []) (by simp [N]) (hM 8 (by norm_num)).2.2
  have c8 : w8 = 1 ∨ w8 = 2 ∨ w8 = 3 ∨ w8 = 4 ∨ w8 = 5 ∨ w8 = 6 ∨ w8 = 7 ∨ w8 = 10 ∨ w8 = 11 := by
    have := (hM 8 (by norm_num)).2.1 w8 e8
    simp [N] at x8
    omega
  obtain ⟨w9, e9, x9⟩ := extra (M.getD 9 []) (N.getD 9 []) (by simp [N]) (hM 9 (by norm_num)).2.2
  have c9 : w9 = 1 ∨ w9 = 2 ∨ w9 = 4 ∨ w9 = 5 ∨ w9 = 6 ∨ w9 = 7 ∨ w9 = 8 ∨ w9 = 10 ∨ w9 = 11 := by
    have := (hM 9 (by norm_num)).2.1 w9 e9
    simp [N] at x9
    omega
  obtain ⟨w10, e10, x10⟩ := extra (M.getD 10 []) (N.getD 10 []) (by simp [N]) (hM 10 (by norm_num)).2.2
  have c10 : w10 = 1 ∨ w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 ∨ w10 = 11 := by
    have := (hM 10 (by norm_num)).2.1 w10 e10
    simp [N] at x10
    omega
  obtain ⟨w11, e11, x11⟩ := extra (M.getD 11 []) (N.getD 11 []) (by simp [N]) (hM 11 (by norm_num)).2.2
  have c11 : w11 = 2 ∨ w11 = 3 ∨ w11 = 4 ∨ w11 = 5 ∨ w11 = 6 ∨ w11 = 7 ∨ w11 = 8 ∨ w11 = 9 ∨ w11 = 10 := by
    have := (hM 11 (by norm_num)).2.1 w11 e11
    simp [N] at x11
    omega
  rcases c9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key M [3,0,2,4] [5,1,7,8,9] [0,2,4,3] [1,7,8,9,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, n8_9, e9, trivial⟩
  · rcases c8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key M [3,0,2,4] [5,1,7,8] [0,2,4,3] [1,7,8,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, e8, trivial⟩
    · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key M [3,0] [5,1,2,7,8] [0,3] [1,7,1,8,2] (by decide) ⟨n3_0, e0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, e8, trivial⟩
      · exact key M [3,0,4] [5,1,2,7,8] [0,4,3] [1,7,1,8,2] (by decide) ⟨n3_0, e0, n4_3, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, e8, trivial⟩
      · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [3,1,10] [5,0,11] [10,3,1] [11,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,1,2,10] [5,0,11] [10,3,1,2] [11,5,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,10] [5,0,11] [10,3] [11,5,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,4,10] [5,0,11] [10,3,4] [11,5,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,6,10] [5,0,11] [10,3,6] [11,5,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,7,10] [5,0,11] [10,3,7] [11,5,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,8,9,10] [5,0,11] [10,9,3,8] [11,5,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,9,10] [5,0,11] [10,3,9] [11,5,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1] [5,0,11] [1,3] [11,5,0] (by decide) ⟨e3, n1_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,1,2] [5,0,11] [2,3,1] [11,5,0] (by decide) ⟨e3, n1_3, n2_1, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,4] [5,0,11] [4,3] [11,5,0] (by decide) ⟨e3, n4_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1,7,8] [10,4,3,11,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,4,10,11] [5,0,1,7,8] [10,3,11,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1,7,8] [10,3,11,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,10,11] [5,1,4,6] [10,3,11,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,8,9,10,11] [5,0,1,7] [10,9,3,11,8] [1,1,7,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,8,9,10,11] [5,1,2,7] [10,9,3,11,8] [1,7,1,2] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
              · exact key M [3,8,9,10,11] [5,1,4,6,7] [10,9,3,11,8] [1,7,6,1,4] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
              · exact key M [3,2,4,8,10,11] [5,0,1,7,9] [10,4,3,2,11,8] [1,1,7,9,0] (by decide) ⟨n3_10, n2_4, n4_3, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
            · exact key M [3,9,10,11] [5,0,1,7,8] [10,3,11,9] [1,1,7,8,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
          · exact key M [3,6] [5,0,11] [6,3] [11,5,0] (by decide) ⟨e3, n6_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,7] [5,0,11] [7,3] [11,5,0] (by decide) ⟨e3, n7_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,8,9] [5,0,11] [8,9,3] [11,5,0] (by decide) ⟨e3, n8_9, n9_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,9] [5,0,11] [9,3] [11,5,0] (by decide) ⟨e3, n9_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,11] [5,0,1,7,8] [11,4,3,2] [1,1,7,8,0] (by decide) ⟨e3, n2_4, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,11] [5,0,1,7,8] [11,3] [1,1,7,8,0] (by decide) ⟨e3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,4,11] [5,0,1,7,8] [11,3,4] [1,1,7,8,0] (by decide) ⟨e3, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,11] [5,0,1,7,8] [11,3,6] [1,1,7,8,0] (by decide) ⟨e3, n6_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,11] [5,0,1] [11,3,7] [1,1,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,11] [5,1,2] [11,3,7] [1,2,1] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,11] [5,1,4,6] [11,3,7] [1,4,6,1] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,11] [5,0,1,8] [11,3,7] [1,1,8,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,7,11] [5,0,1,9] [11,3,7] [1,1,9,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,8,9,11] [5,0,1,7] [11,9,3,8] [1,1,7,0] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,8,9,11] [5,1,2,7] [11,9,3,8] [1,7,1,2] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
              · exact key M [3,8,9,11] [5,1,4,6,7] [11,9,3,8] [1,7,6,1,4] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
              · exact key M [3,2,4,8,11] [5,0,1,7,9] [11,4,3,2,8] [1,1,7,9,0] (by decide) ⟨e3, n2_4, n4_3, e8, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
            · exact key M [3,9,11] [5,0,1,7,8] [11,3,9] [1,1,7,8,0] (by decide) ⟨e3, n9_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
      · exact key M [3,0,6] [5,1,2,7,8] [0,6,3] [1,7,1,8,2] (by decide) ⟨n3_0, e0, n6_3, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, e8, trivial⟩
      · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,7,8,11] [10,3,1] [11,7,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,1,2,10] [5,0,7,8,11] [10,3,1,2] [11,7,8,0,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,10] [5,0,7,8,11] [10,3] [11,7,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,7,8,11] [10,3,4] [11,7,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,7,8,11] [10,3,6] [11,7,8,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,1] [10,3,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,8,9,10] [5,0,1] [10,9,3,8] [1,1,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,9,10] [5,0,7,8,11] [10,3,9] [11,7,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1] [10,4,3,11,2] [1,1,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,10,11] [5,0,1] [10,11,3] [1,1,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,4,10,11] [5,0,1] [10,3,11,4] [1,1,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1] [10,3,11,6] [1,1,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,8,9,10,11] [5,0,1] [10,9,3,11,8] [1,1,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,9,10,11] [5,0,1] [10,3,11,9] [1,1,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · exact key M [3,0,7] [5,1,2] [0,7,3] [1,2,1] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
        · exact key M [3,0,7] [5,1,4,6] [0,7,3] [1,4,6,1] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
        · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
        · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
        · exact key M [3,0,7] [5,1,2,8] [0,7,3] [1,8,1,2] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, e8, trivial⟩
        · exact key M [3,0,7] [5,1,2,9] [0,7,3] [1,9,1,2] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, e9, trivial⟩
        · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
        · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
      · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,8,11] [10,3,1] [11,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,1,2,10] [5,0,8,11] [10,3,1,2] [11,8,0,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,10] [5,0,8,11] [10,3] [11,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,8,11] [10,3,4] [11,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,8,11] [10,3,6] [11,8,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,8,11] [10,3,7] [11,8,0,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,8,9,10] [5,0,1,7] [10,9,3,8] [1,1,7,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
          · exact key M [3,9,10] [5,0,8,11] [10,3,9] [11,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1,7] [10,4,3,11,2] [1,1,7,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,10,11] [5,0,1,7] [10,11,3] [1,1,7,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,4,10,11] [5,0,1,7] [10,3,11,4] [1,1,7,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1,7] [10,3,11,6] [1,1,7,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,0,8] [5,1,2] [0,8,0] [1,2,1] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,0,8] [5,1,4,6] [0,8,0] [1,4,6,1] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,0,8] [5,1,2,9] [0,8,0] [1,9,1,2] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n2_1, e9, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · exact key M [3,8,9,10,11] [5,0,1,7] [10,9,3,11,8] [1,1,7,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,9,10,11] [5,0,1,7] [10,3,11,9] [1,1,7,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
        · exact key M [3,0,8] [5,1,2,7] [0,8,0] [1,7,1,2] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
        · exact key M [3,0,8] [5,1,4,6,7] [0,8,0] [1,7,6,1,4] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
        · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
        · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
        · exact key M [3,0,8] [5,1,2,7,9] [0,8,0] [1,7,1,9,2] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, e9, trivial⟩
        · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
        · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
      · exact key M [3,0,9] [5,1,2,7,8] [0,9,0] [1,7,1,8,2] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, e8, trivial⟩
      · exact key M [3,0,10] [5,1,2,7,8] [0,10,0] [1,7,1,8,2] (by decide) ⟨n3_0, e0, n10_0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, e8, trivial⟩
      · exact key M [3,0,11] [5,1,2,7,8] [0,11,0] [1,7,1,8,2] (by decide) ⟨n3_0, e0, n11_0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, e8, trivial⟩
    · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key M [3,0] [5,1,2,7,8,9] [0,3] [1,7,1,8,9,2] (by decide) ⟨n3_0, e0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, n8_9, e9, trivial⟩
      · exact key M [3,0,4] [5,1,2,7,8,9] [0,4,3] [1,7,1,8,9,2] (by decide) ⟨n3_0, e0, n4_3, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, n8_9, e9, trivial⟩
      · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [3,1,10] [5,0,11] [10,3,1] [11,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,1,2,10] [5,0,11] [10,3,1,2] [11,5,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,10] [5,0,11] [10,3] [11,5,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,4,10] [5,0,11] [10,3,4] [11,5,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,6,10] [5,0,11] [10,3,6] [11,5,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,7,10] [5,0,11] [10,3,7] [11,5,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,8,10] [5,0,11] [10,3,8] [11,5,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,9,10] [5,0,11] [10,3,9] [11,5,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1] [5,0,11] [1,3] [11,5,0] (by decide) ⟨e3, n1_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,1,2] [5,0,11] [2,3,1] [11,5,0] (by decide) ⟨e3, n1_3, n2_1, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,4] [5,0,11] [4,3] [11,5,0] (by decide) ⟨e3, n4_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1,7,8] [10,4,3,11,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,4,10,11] [5,0,1,7,8] [10,3,11,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1,7,8] [10,3,11,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,10,11] [5,1,4,6] [10,3,11,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,8,10,11] [5,0,1,7] [10,3,11,8] [1,1,7,0] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,8,10,11] [5,1,2,7] [10,3,11,8] [1,7,1,2] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
              · exact key M [3,8,10,11] [5,1,4,6,7] [10,3,11,8] [1,7,6,1,4] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
              · exact key M [3,8,10,11] [5,0,1,7,9] [10,3,11,8] [1,1,7,9,0] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
            · exact key M [3,9,10,11] [5,0,1,7,8] [10,3,11,9] [1,1,7,8,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
          · exact key M [3,6] [5,0,11] [6,3] [11,5,0] (by decide) ⟨e3, n6_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,7] [5,0,11] [7,3] [11,5,0] (by decide) ⟨e3, n7_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,8] [5,0,11] [8,3] [11,5,0] (by decide) ⟨e3, e8, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,9] [5,0,11] [9,3] [11,5,0] (by decide) ⟨e3, n9_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,11] [5,0,1,7,8] [11,4,3,2] [1,1,7,8,0] (by decide) ⟨e3, n2_4, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,11] [5,0,1,7,8] [11,3] [1,1,7,8,0] (by decide) ⟨e3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,4,11] [5,0,1,7,8] [11,3,4] [1,1,7,8,0] (by decide) ⟨e3, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,11] [5,0,1,7,8] [11,3,6] [1,1,7,8,0] (by decide) ⟨e3, n6_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,11] [5,0,1] [11,3,7] [1,1,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,11] [5,1,2] [11,3,7] [1,2,1] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,11] [5,1,4,6] [11,3,7] [1,4,6,1] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,11] [5,0,1,8] [11,3,7] [1,1,8,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,7,11] [5,0,1,9] [11,3,7] [1,1,9,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,8,11] [5,0,1,7] [11,3,8] [1,1,7,0] (by decide) ⟨e3, e8, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,8,11] [5,1,2,7] [11,3,8] [1,7,1,2] (by decide) ⟨e3, e8, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
              · exact key M [3,8,11] [5,1,4,6,7] [11,3,8] [1,7,6,1,4] (by decide) ⟨e3, e8, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
              · exact key M [3,8,11] [5,0,1,7,9] [11,3,8] [1,1,7,9,0] (by decide) ⟨e3, e8, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
            · exact key M [3,9,11] [5,0,1,7,8] [11,3,9] [1,1,7,8,0] (by decide) ⟨e3, n9_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
      · exact key M [3,0,6] [5,1,2,7,8,9] [0,6,3] [1,7,1,8,9,2] (by decide) ⟨n3_0, e0, n6_3, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, n8_9, e9, trivial⟩
      · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,7,8,11] [10,3,1] [11,7,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,1,2,10] [5,0,7,8,11] [10,3,1,2] [11,7,8,0,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,10] [5,0,7,8,11] [10,3] [11,7,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,7,8,11] [10,3,4] [11,7,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,7,8,11] [10,3,6] [11,7,8,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,1] [10,3,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,8,10] [5,0,1] [10,3,8] [1,1,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,9,10] [5,0,7,8,11] [10,3,9] [11,7,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1] [10,4,3,11,2] [1,1,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,10,11] [5,0,1] [10,11,3] [1,1,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,4,10,11] [5,0,1] [10,3,11,4] [1,1,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1] [10,3,11,6] [1,1,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,8,10,11] [5,0,1] [10,3,11,8] [1,1,0] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,9,10,11] [5,0,1] [10,3,11,9] [1,1,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · exact key M [3,0,7] [5,1,2] [0,7,3] [1,2,1] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
        · exact key M [3,0,7] [5,1,4,6] [0,7,3] [1,4,6,1] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
        · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
        · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
        · exact key M [3,0,7] [5,1,2,8,9] [0,7,3] [1,8,1,9,2] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, n8_9, e9, trivial⟩
        · exact key M [3,0,7] [5,1,2,9] [0,7,3] [1,9,1,2] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, e9, trivial⟩
        · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
        · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
      · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,8,11] [10,3,1] [11,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,1,2,10] [5,0,8,11] [10,3,1,2] [11,8,0,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,10] [5,0,8,11] [10,3] [11,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,8,11] [10,3,4] [11,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,8,11] [10,3,6] [11,8,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,8,11] [10,3,7] [11,8,0,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,8,10] [5,0,1,7] [10,3,8] [1,1,7,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
          · exact key M [3,9,10] [5,0,8,11] [10,3,9] [11,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1,7] [10,4,3,11,2] [1,1,7,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,10,11] [5,0,1,7] [10,11,3] [1,1,7,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,4,10,11] [5,0,1,7] [10,3,11,4] [1,1,7,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1,7] [10,3,11,6] [1,1,7,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,0,8] [5,1,2] [0,8,0] [1,2,1] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,0,8] [5,1,4,6] [0,8,0] [1,4,6,1] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,0,8] [5,1,2,9] [0,8,0] [1,9,1,2] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n2_1, e9, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · exact key M [3,8,10,11] [5,0,1,7] [10,3,11,8] [1,1,7,0] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,9,10,11] [5,0,1,7] [10,3,11,9] [1,1,7,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
        · exact key M [3,0,8] [5,1,2,7] [0,8,0] [1,7,1,2] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
        · exact key M [3,0,8] [5,1,4,6,7] [0,8,0] [1,7,6,1,4] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
        · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
        · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
        · exact key M [3,0,8] [5,1,2,7,9] [0,8,0] [1,7,1,9,2] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, e9, trivial⟩
        · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
        · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
      · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [3,1,10] [5,0,9,11] [10,3,1] [11,9,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
        · exact key M [3,1,2,10] [5,0,9,11] [10,3,1,2] [11,9,0,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
        · exact key M [3,10] [5,0,9,11] [10,3] [11,9,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
        · exact key M [3,4,10] [5,0,9,11] [10,3,4] [11,9,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
        · exact key M [3,6,10] [5,0,9,11] [10,3,6] [11,9,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
        · exact key M [3,7,10] [5,0,9,11] [10,3,7] [11,9,0,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
        · exact key M [3,8,10] [5,0,9,11] [10,3,8] [11,9,0,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
        · exact key M [3,9,10] [5,0,1,7,8] [10,3,9] [1,1,7,8,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
        · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1] [5,0,9,11] [1,3] [11,9,0,0] (by decide) ⟨e3, n1_3, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
          · exact key M [3,1,2] [5,0,9,11] [2,3,1] [11,9,0,0] (by decide) ⟨e3, n1_3, n2_1, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
          · exact key M [3,4] [5,0,9,11] [4,3] [11,9,0,0] (by decide) ⟨e3, n4_3, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
          · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,2,4,10,11] [5,0,1,7] [10,4,3,11,2] [1,1,7,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,10,11] [5,0,1,7] [10,11,3] [1,1,7,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,4,10,11] [5,0,1,7] [10,3,11,4] [1,1,7,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
              · exact key M [3,6,10,11] [5,0,1,7] [10,3,11,6] [1,1,7,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
                · exact key M [3,0,9] [5,1,2] [0,9,0] [1,2,1] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                · exact key M [3,0,9] [5,1,4,6] [0,9,0] [1,4,6,1] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
                · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
                · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
                · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
                · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
                · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
                · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
              · exact key M [3,8,10,11] [5,0,1,7] [10,3,11,8] [1,1,7,0] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,9,10,11] [5,0,1,7] [10,3,11,9] [1,1,7,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
            · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
            · exact key M [3,0,9] [5,1,2,7] [0,9,0] [1,7,1,2] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
            · exact key M [3,0,9] [5,1,4,6,7] [0,9,0] [1,7,6,1,4] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
            · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
            · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
            · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,2,4,10,11] [5,0,1,7,8] [10,4,3,11,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,4,10,11] [5,0,1,7,8] [10,3,11,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
              · exact key M [3,6,10,11] [5,0,1,7,8] [10,3,11,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
                · exact key M [3,0,9] [5,1,2] [0,9,0] [1,2,1] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                · exact key M [3,0,9] [5,1,4,6] [0,9,0] [1,4,6,1] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
                · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
                · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
                · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
                · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
                · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
                · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
              · exact key M [3,8,10,11] [5,0,1,7,9] [10,3,11,8] [1,1,7,9,0] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
              · exact key M [3,9,10,11] [5,0,1,7,8] [10,3,11,9] [1,1,7,8,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
            · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
            · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
          · exact key M [3,6] [5,0,9,11] [6,3] [11,9,0,0] (by decide) ⟨e3, n6_3, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
          · exact key M [3,7] [5,0,9,11] [7,3] [11,9,0,0] (by decide) ⟨e3, n7_3, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
          · exact key M [3,8] [5,0,9,11] [8,3] [11,9,0,0] (by decide) ⟨e3, e8, trivial⟩ ⟨n5_11, e0, n9_0, n11_0, trivial⟩
          · exact key M [3,9] [5,0,1,7,8] [9,3] [1,1,7,8,0] (by decide) ⟨e3, n9_3, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,2,4,11] [5,0,1,7] [11,4,3,2] [1,1,7,0] (by decide) ⟨e3, n2_4, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,11] [5,0,1,7] [11,3] [1,1,7,0] (by decide) ⟨e3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,4,11] [5,0,1,7] [11,3,4] [1,1,7,0] (by decide) ⟨e3, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
              · exact key M [3,6,11] [5,0,1,7] [11,3,6] [1,1,7,0] (by decide) ⟨e3, n6_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [3,7,11] [5,0,1] [11,3,7] [1,1,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
                · exact key M [3,0,9] [5,1,2] [0,9,0] [1,2,1] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                · exact key M [3,0,9] [5,1,4,6] [0,9,0] [1,4,6,1] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
                · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
                · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
                · exact key M [3,7,11] [5,0,1,8] [11,3,7] [1,1,8,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
                · exact key M [3,7,11] [5,0,1,9] [11,3,7] [1,1,9,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
                · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
                · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
              · exact key M [3,8,11] [5,0,1,7] [11,3,8] [1,1,7,0] (by decide) ⟨e3, e8, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,9,11] [5,0,1,7] [11,3,9] [1,1,7,0] (by decide) ⟨e3, n9_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
            · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
            · exact key M [3,0,9] [5,1,2,7] [0,9,0] [1,7,1,2] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
            · exact key M [3,0,9] [5,1,4,6,7] [0,9,0] [1,7,6,1,4] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
            · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
            · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
            · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,2,4,11] [5,0,1,7,8] [11,4,3,2] [1,1,7,8,0] (by decide) ⟨e3, n2_4, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,11] [5,0,1,7,8] [11,3] [1,1,7,8,0] (by decide) ⟨e3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,4,11] [5,0,1,7,8] [11,3,4] [1,1,7,8,0] (by decide) ⟨e3, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
              · exact key M [3,6,11] [5,0,1,7,8] [11,3,6] [1,1,7,8,0] (by decide) ⟨e3, n6_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [3,7,11] [5,0,1] [11,3,7] [1,1,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
                · exact key M [3,0,9] [5,1,2] [0,9,0] [1,2,1] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                · exact key M [3,0,9] [5,1,4,6] [0,9,0] [1,4,6,1] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
                · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
                · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
                · exact key M [3,7,11] [5,0,1,8] [11,3,7] [1,1,8,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
                · exact key M [3,7,11] [5,0,1,9] [11,3,7] [1,1,9,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
                · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
                · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
              · exact key M [3,8,11] [5,0,1,7,9] [11,3,8] [1,1,7,9,0] (by decide) ⟨e3, e8, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
              · exact key M [3,9,11] [5,0,1,7,8] [11,3,9] [1,1,7,8,0] (by decide) ⟨e3, n9_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
            · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
            · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
      · exact key M [3,0,10] [5,1,2,7,8,9] [0,10,0] [1,7,1,8,9,2] (by decide) ⟨n3_0, e0, n10_0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, n8_9, e9, trivial⟩
      · exact key M [3,0,11] [5,1,2,7,8,9] [0,11,0] [1,7,1,8,9,2] (by decide) ⟨n3_0, e0, n11_0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, n8_9, e9, trivial⟩
    · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key M [3,0] [5,1,2,7,8,9] [0,3] [1,7,1,8,9,2] (by decide) ⟨n3_0, e0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, n8_9, e9, trivial⟩
      · exact key M [3,0,4] [5,1,2,7,8,9] [0,4,3] [1,7,1,8,9,2] (by decide) ⟨n3_0, e0, n4_3, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, n8_9, e9, trivial⟩
      · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [3,1,10] [5,0,11] [10,3,1] [11,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,2,4,10] [5,0,11] [10,4,3,2] [11,5,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,10] [5,0,11] [10,3] [11,5,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,4,10] [5,0,11] [10,3,4] [11,5,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,6,10] [5,0,11] [10,3,6] [11,5,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,7,10] [5,0,11] [10,3,7] [11,5,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,8,9,10] [5,0,11] [10,9,3,8] [11,5,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,9,10] [5,0,11] [10,3,9] [11,5,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1] [5,0,11] [1,3] [11,5,0] (by decide) ⟨e3, n1_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,2,4] [5,0,11] [2,4,3] [11,5,0] (by decide) ⟨e3, n2_4, n4_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,4] [5,0,11] [4,3] [11,5,0] (by decide) ⟨e3, n4_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1,7,8] [10,4,3,11,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,4,10,11] [5,0,1,7,8] [10,3,11,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1,7,8] [10,3,11,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,10,11] [5,1,4,6] [10,3,11,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,8,9,10,11] [5,0,1,7] [10,9,3,11,8] [1,1,7,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,8,9,10,11] [5,1,2,7] [10,9,3,11,8] [1,7,1,2] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
              · exact key M [3,8,9,10,11] [5,1,4,6,7] [10,9,3,11,8] [1,7,6,1,4] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
              · exact key M [3,4,8,10,11] [5,0,1,7,9] [10,3,4,11,8] [1,1,7,9,0] (by decide) ⟨n3_10, n4_3, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
            · exact key M [3,9,10,11] [5,0,1,7,8] [10,3,11,9] [1,1,7,8,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
          · exact key M [3,6] [5,0,11] [6,3] [11,5,0] (by decide) ⟨e3, n6_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,7] [5,0,11] [7,3] [11,5,0] (by decide) ⟨e3, n7_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,8,9] [5,0,11] [8,9,3] [11,5,0] (by decide) ⟨e3, n8_9, n9_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,9] [5,0,11] [9,3] [11,5,0] (by decide) ⟨e3, n9_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,11] [5,0,1,7,8] [11,4,3,2] [1,1,7,8,0] (by decide) ⟨e3, n2_4, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,11] [5,0,1,7,8] [11,3] [1,1,7,8,0] (by decide) ⟨e3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,4,11] [5,0,1,7,8] [11,3,4] [1,1,7,8,0] (by decide) ⟨e3, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,11] [5,0,1,7,8] [11,3,6] [1,1,7,8,0] (by decide) ⟨e3, n6_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,11] [5,0,1] [11,3,7] [1,1,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,11] [5,1,2] [11,3,7] [1,2,1] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,11] [5,1,4,6] [11,3,7] [1,4,6,1] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,11] [5,0,1,8] [11,3,7] [1,1,8,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,7,11] [5,0,1,9] [11,3,7] [1,1,9,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,8,9,11] [5,0,1,7] [11,9,3,8] [1,1,7,0] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,8,9,11] [5,1,2,7] [11,9,3,8] [1,7,1,2] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
              · exact key M [3,8,9,11] [5,1,4,6,7] [11,9,3,8] [1,7,6,1,4] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
              · exact key M [3,4,8,11] [5,0,1,7,9] [11,3,4,8] [1,1,7,9,0] (by decide) ⟨e3, n4_3, e8, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
            · exact key M [3,9,11] [5,0,1,7,8] [11,3,9] [1,1,7,8,0] (by decide) ⟨e3, n9_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
      · exact key M [3,0,6] [5,1,2,7,8,9] [0,6,3] [1,7,1,8,9,2] (by decide) ⟨n3_0, e0, n6_3, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, n8_9, e9, trivial⟩
      · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,7,8,11] [10,3,1] [11,7,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,1,2,10] [5,0,7,8,11] [10,3,1,2] [11,7,8,0,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,10] [5,0,7,8,11] [10,3] [11,7,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,7,8,11] [10,3,4] [11,7,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,7,8,11] [10,3,6] [11,7,8,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,1] [10,3,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,8,9,10] [5,0,1] [10,9,3,8] [1,1,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,9,10] [5,0,7,8,11] [10,3,9] [11,7,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1] [10,4,3,11,2] [1,1,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,10,11] [5,0,1] [10,11,3] [1,1,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,4,10,11] [5,0,1] [10,3,11,4] [1,1,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1] [10,3,11,6] [1,1,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,8,9,10,11] [5,0,1] [10,9,3,11,8] [1,1,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,9,10,11] [5,0,1] [10,3,11,9] [1,1,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · exact key M [3,0,7] [5,1,2] [0,7,3] [1,2,1] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
        · exact key M [3,0,7] [5,1,4,6] [0,7,3] [1,4,6,1] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
        · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
        · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
        · exact key M [3,0,7] [5,1,2,8,9] [0,7,3] [1,8,1,9,2] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, n8_9, e9, trivial⟩
        · exact key M [3,0,7] [5,1,2,9] [0,7,3] [1,9,1,2] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, e9, trivial⟩
        · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
        · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
      · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,8,11] [10,3,1] [11,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,1,2,10] [5,0,8,11] [10,3,1,2] [11,8,0,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,10] [5,0,8,11] [10,3] [11,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,8,11] [10,3,4] [11,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,8,11] [10,3,6] [11,8,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,8,11] [10,3,7] [11,8,0,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,8,9,10] [5,0,1,7] [10,9,3,8] [1,1,7,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
          · exact key M [3,9,10] [5,0,8,11] [10,3,9] [11,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1,7] [10,4,3,11,2] [1,1,7,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,10,11] [5,0,1,7] [10,11,3] [1,1,7,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,4,10,11] [5,0,1,7] [10,3,11,4] [1,1,7,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1,7] [10,3,11,6] [1,1,7,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,0,8] [5,1,2] [0,8,0] [1,2,1] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,0,8] [5,1,4,6] [0,8,0] [1,4,6,1] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,0,8] [5,1,2,9] [0,8,0] [1,9,1,2] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n2_1, e9, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · exact key M [3,8,9,10,11] [5,0,1,7] [10,9,3,11,8] [1,1,7,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,9,10,11] [5,0,1,7] [10,3,11,9] [1,1,7,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
        · exact key M [3,0,8] [5,1,2,7] [0,8,0] [1,7,1,2] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
        · exact key M [3,0,8] [5,1,4,6,7] [0,8,0] [1,7,6,1,4] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
        · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
        · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
        · exact key M [3,0,8] [5,1,2,7,9] [0,8,0] [1,7,1,9,2] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, e9, trivial⟩
        · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
        · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
      · exact key M [3,0,9] [5,1,4,6,7,8] [0,9,0] [1,7,6,1,8,4] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, n7_8, e8, trivial⟩
      · exact key M [3,0,10] [5,1,2,7,8,9] [0,10,0] [1,7,1,8,9,2] (by decide) ⟨n3_0, e0, n10_0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, n8_9, e9, trivial⟩
      · exact key M [3,0,11] [5,1,2,7,8,9] [0,11,0] [1,7,1,8,9,2] (by decide) ⟨n3_0, e0, n11_0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, n8_9, e9, trivial⟩
    · exact key M [3,0,2,4] [5,1,7,8] [0,2,4,3] [1,7,8,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, e8, trivial⟩
    · exact key M [3,0,2,4] [5,1,6,7,8] [0,2,4,3] [1,7,1,8,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, n7_8, e8, trivial⟩
    · exact key M [3,0,2,4] [5,1,7,8] [0,2,4,3] [1,7,8,7] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, e8, trivial⟩
    · exact key M [3,0,2,4] [5,1,7,8,10] [0,2,4,3] [1,7,8,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, e8, n10_5, trivial⟩
    · exact key M [3,0,2,4] [5,1,7,8,11] [0,2,4,3] [1,7,8,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, e8, n11_1, trivial⟩
  · rcases c8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key M [3,0,2,4] [5,1,7,8] [0,2,4,3] [1,7,8,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, e8, trivial⟩
    · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key M [3,0] [5,1,2,7,8] [0,3] [1,7,1,8,2] (by decide) ⟨n3_0, e0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, e8, trivial⟩
      · exact key M [3,0,4] [5,1,2,7,8] [0,4,3] [1,7,1,8,2] (by decide) ⟨n3_0, e0, n4_3, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, e8, trivial⟩
      · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [3,1,10] [5,0,11] [10,3,1] [11,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,1,2,10] [5,0,11] [10,3,1,2] [11,5,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,10] [5,0,11] [10,3] [11,5,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,4,10] [5,0,11] [10,3,4] [11,5,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,6,10] [5,0,11] [10,3,6] [11,5,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,7,10] [5,0,11] [10,3,7] [11,5,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,8,9,10] [5,0,11] [10,9,3,8] [11,5,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · exact key M [3,9,10] [5,0,11] [10,3,9] [11,5,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
        · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1] [5,0,11] [1,3] [11,5,0] (by decide) ⟨e3, n1_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,1,2] [5,0,11] [2,3,1] [11,5,0] (by decide) ⟨e3, n1_3, n2_1, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,4] [5,0,11] [4,3] [11,5,0] (by decide) ⟨e3, n4_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1,7,8] [10,4,3,11,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,4,10,11] [5,0,1,7,8] [10,3,11,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1,7,8] [10,3,11,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,10,11] [5,1,4,6] [10,3,11,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,8,9,10,11] [5,0,1,7] [10,9,3,11,8] [1,1,7,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,8,9,10,11] [5,1,2,7] [10,9,3,11,8] [1,7,1,2] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
              · exact key M [3,8,9,10,11] [5,1,4,6,7] [10,9,3,11,8] [1,7,6,1,4] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
              · exact key M [3,2,4,8,10,11] [5,0,1,7,9] [10,4,3,2,11,8] [1,1,7,9,0] (by decide) ⟨n3_10, n2_4, n4_3, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
            · exact key M [3,9,10,11] [5,0,1,7,8] [10,3,11,9] [1,1,7,8,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
          · exact key M [3,6] [5,0,11] [6,3] [11,5,0] (by decide) ⟨e3, n6_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,7] [5,0,11] [7,3] [11,5,0] (by decide) ⟨e3, n7_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,8,9] [5,0,11] [8,9,3] [11,5,0] (by decide) ⟨e3, n8_9, n9_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,9] [5,0,11] [9,3] [11,5,0] (by decide) ⟨e3, n9_3, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,11] [5,0,1,7,8] [11,4,3,2] [1,1,7,8,0] (by decide) ⟨e3, n2_4, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,11] [5,0,1,7,8] [11,3] [1,1,7,8,0] (by decide) ⟨e3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,4,11] [5,0,1,7,8] [11,3,4] [1,1,7,8,0] (by decide) ⟨e3, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,11] [5,0,1,7,8] [11,3,6] [1,1,7,8,0] (by decide) ⟨e3, n6_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,11] [5,0,1] [11,3,7] [1,1,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,11] [5,1,2] [11,3,7] [1,2,1] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,11] [5,1,4,6] [11,3,7] [1,4,6,1] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,11] [5,0,1,8] [11,3,7] [1,1,8,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,7,11] [5,0,1,9] [11,3,7] [1,1,9,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,8,9,11] [5,0,1,7] [11,9,3,8] [1,1,7,0] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,8,9,11] [5,1,2,7] [11,9,3,8] [1,7,1,2] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
              · exact key M [3,8,9,11] [5,1,4,6,7] [11,9,3,8] [1,7,6,1,4] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
              · exact key M [3,2,4,8,11] [5,0,1,7,9] [11,4,3,2,8] [1,1,7,9,0] (by decide) ⟨e3, n2_4, n4_3, e8, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
            · exact key M [3,9,11] [5,0,1,7,8] [11,3,9] [1,1,7,8,0] (by decide) ⟨e3, n9_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
      · exact key M [3,0,6] [5,1,2,7,8] [0,6,3] [1,7,1,8,2] (by decide) ⟨n3_0, e0, n6_3, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, e8, trivial⟩
      · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,7,8,11] [10,3,1] [11,7,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,1,2,10] [5,0,7,8,11] [10,3,1,2] [11,7,8,0,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,10] [5,0,7,8,11] [10,3] [11,7,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,7,8,11] [10,3,4] [11,7,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,7,8,11] [10,3,6] [11,7,8,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,1] [10,3,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,8,9,10] [5,0,1] [10,9,3,8] [1,1,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,9,10] [5,0,7,8,11] [10,3,9] [11,7,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1] [10,4,3,11,2] [1,1,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,10,11] [5,0,1] [10,11,3] [1,1,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,4,10,11] [5,0,1] [10,3,11,4] [1,1,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1] [10,3,11,6] [1,1,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,8,9,10,11] [5,0,1] [10,9,3,11,8] [1,1,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,9,10,11] [5,0,1] [10,3,11,9] [1,1,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · exact key M [3,0,7] [5,1,2] [0,7,3] [1,2,1] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
        · exact key M [3,0,7] [5,1,4,6] [0,7,3] [1,4,6,1] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
        · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
        · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
        · exact key M [3,0,7] [5,1,2,8] [0,7,3] [1,8,1,2] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, e8, trivial⟩
        · exact key M [3,0,7] [5,1,4,6,9] [0,7,3] [1,9,6,1,4] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, e9, trivial⟩
        · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
        · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
      · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,8,11] [10,3,1] [11,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,1,2,10] [5,0,8,11] [10,3,1,2] [11,8,0,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,10] [5,0,8,11] [10,3] [11,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,8,11] [10,3,4] [11,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,8,11] [10,3,6] [11,8,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,8,11] [10,3,7] [11,8,0,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · exact key M [3,8,9,10] [5,0,1,7] [10,9,3,8] [1,1,7,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
          · exact key M [3,9,10] [5,0,8,11] [10,3,9] [11,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n8_0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1,7] [10,4,3,11,2] [1,1,7,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,10,11] [5,0,1,7] [10,11,3] [1,1,7,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,4,10,11] [5,0,1,7] [10,3,11,4] [1,1,7,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1,7] [10,3,11,6] [1,1,7,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,0,8] [5,1,2] [0,8,0] [1,2,1] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,0,8] [5,1,4,6] [0,8,0] [1,4,6,1] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,0,8] [5,1,4,6,9] [0,8,0] [1,9,6,1,4] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, e9, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · exact key M [3,8,9,10,11] [5,0,1,7] [10,9,3,11,8] [1,1,7,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,9,10,11] [5,0,1,7] [10,3,11,9] [1,1,7,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
        · exact key M [3,0,8] [5,1,2,7] [0,8,0] [1,7,1,2] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
        · exact key M [3,0,8] [5,1,4,6,7] [0,8,0] [1,7,6,1,4] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
        · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
        · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
        · exact key M [3,0,8] [5,1,4,6,7,9] [0,8,0] [1,7,6,1,9,4] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, e9, trivial⟩
        · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
        · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
      · exact key M [3,0,9] [5,1,2,7,8] [0,9,0] [1,7,1,8,2] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, e8, trivial⟩
      · exact key M [3,0,10] [5,1,2,7,8] [0,10,0] [1,7,1,8,2] (by decide) ⟨n3_0, e0, n10_0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, e8, trivial⟩
      · exact key M [3,0,11] [5,1,2,7,8] [0,11,0] [1,7,1,8,2] (by decide) ⟨n3_0, e0, n11_0, trivial⟩ ⟨n5_1, n1_7, n2_1, n7_8, e8, trivial⟩
    · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,2,11] [10,3,1] [11,2,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · exact key M [3,0,2] [5,1,4,6,7,8,9] [0,2,3] [1,7,6,1,8,9,4] (by decide) ⟨n3_0, n0_2, e2, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, n7_8, n8_9, e9, trivial⟩
          · exact key M [3,1,10] [5,0,2,11] [10,3,1] [11,2,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,1,10] [5,0,2,4,11] [10,3,1] [11,2,4,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,0,2,6] [5,1,4,7,8,9] [0,2,6,3] [1,7,1,8,9,4] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, n7_8, n8_9, e9, trivial⟩
            · exact key M [3,1,10] [5,0,2,4,11] [10,3,1] [11,2,4,2,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,1,10] [5,0,2,4,11] [10,3,1] [11,2,4,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,1,10] [5,0,2,4,7,11] [10,3,1] [11,2,4,7,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, e7, n11_0, trivial⟩
            · exact key M [3,1,10] [5,0,2,4,8,11] [10,3,1] [11,2,4,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n8_0, n11_0, trivial⟩
            · exact key M [3,1,10] [5,0,2,4,9,11] [10,3,1] [11,2,4,9,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n9_0, n11_0, trivial⟩
            · exact key M [3,0,2,6] [5,1,4,7,8,9,10] [0,2,6,3] [1,7,10,8,9,4,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, n7_8, n8_9, e9, n10_5, trivial⟩
            · exact key M [3,1,10] [5,0,2,4,11] [10,3,1] [11,2,4,11,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · exact key M [3,1,10] [5,0,2,7,11] [10,3,1] [11,2,7,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, e7, n11_0, trivial⟩
          · exact key M [3,1,10] [5,0,2,8,11] [10,3,1] [11,2,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · exact key M [3,1,10] [5,0,2,9,11] [10,3,1] [11,2,9,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n9_0, n11_0, trivial⟩
          · exact key M [3,0,2,10] [5,1,4,6,7,8,9] [0,2,10,0] [1,7,6,1,8,9,4] (by decide) ⟨n3_0, n0_2, e2, n10_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, n7_8, n8_9, e9, trivial⟩
          · exact key M [3,1,10] [5,0,2,11] [10,3,1] [11,2,11,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
        · exact key M [3,2,4,10] [5,0,1,7] [10,4,3,2] [1,1,7,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
        · exact key M [3,10] [5,0,1,7] [10,3] [1,1,7,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
        · exact key M [3,4,10] [5,0,1,7] [10,3,4] [1,1,7,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
        · exact key M [3,6,10] [5,0,1,7] [10,3,6] [1,1,7,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
        · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,7,10] [5,0,1] [10,3,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,7,10] [5,1,2] [10,3,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
          · exact key M [3,7,10] [5,1,4,6] [10,3,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
          · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
          · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
          · exact key M [3,7,10] [5,0,1,8] [10,3,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
          · exact key M [3,7,10] [5,0,1,9] [10,3,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
          · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
          · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
        · exact key M [3,8,10] [5,0,1,7] [10,3,8] [1,1,7,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
        · exact key M [3,9,10] [5,0,1,7] [10,3,9] [1,1,7,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
        · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,2,4,10,11] [5,0,1,7] [10,4,3,11,2] [1,1,7,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
          · exact key M [3,10,11] [5,0,1,7] [10,11,3] [1,1,7,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
          · exact key M [3,4,10,11] [5,0,1,7] [10,3,11,4] [1,1,7,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
          · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
          · exact key M [3,6,10,11] [5,0,1,7] [10,3,11,6] [1,1,7,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
          · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
            · exact key M [3,7,10,11] [5,1,4,6] [10,3,11,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
            · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
            · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
            · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
            · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
            · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
            · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
          · exact key M [3,8,10,11] [5,0,1,7] [10,3,11,8] [1,1,7,0] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
          · exact key M [3,9,10,11] [5,0,1,7] [10,3,11,9] [1,1,7,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
          · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
      · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
      · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [3,0] [5,1,2,7] [0,3] [1,7,1,2] (by decide) ⟨n3_0, e0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
        · exact key M [3,0,4] [5,1,2,7] [0,4,3] [1,7,1,2] (by decide) ⟨n3_0, e0, n4_3, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,11] [10,3,1] [11,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,1,2,10] [5,0,11] [10,3,1,2] [11,5,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,10] [5,0,11] [10,3] [11,5,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,11] [10,3,4] [11,5,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,11] [10,3,6] [11,5,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,11] [10,3,7] [11,5,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,8,10] [5,0,11] [10,3,8] [11,5,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · exact key M [3,9,10] [5,0,11] [10,3,9] [11,5,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1,7,8] [10,4,3,11,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,10,11] [5,1,2,7] [10,11,3] [1,7,1,2] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
            · exact key M [3,4,10,11] [5,1,2,7] [10,3,11,4] [1,7,1,2] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,1,2,7] [10,3,11,6] [1,7,1,2] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,10,11] [5,1,4,6] [10,3,11,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · exact key M [3,8,10,11] [5,1,2,7] [10,3,11,8] [1,7,1,2] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
            · exact key M [3,9,10,11] [5,1,2,7] [10,3,11,9] [1,7,1,2] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · exact key M [3,0,6] [5,1,2,7] [0,6,3] [1,7,1,2] (by decide) ⟨n3_0, e0, n6_3, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
        · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,1,10] [5,0,7,8,11] [10,3,1] [11,7,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
            · exact key M [3,1,2,10] [5,0,7,8,11] [10,3,1,2] [11,7,8,0,0] (by decide) ⟨n3_10, n1_3, n2_1, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
            · exact key M [3,10] [5,0,7,8,11] [10,3] [11,7,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
            · exact key M [3,4,10] [5,0,7,8,11] [10,3,4] [11,7,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
            · exact key M [3,6,10] [5,0,7,8,11] [10,3,6] [11,7,8,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
            · exact key M [3,7,10] [5,0,1] [10,3,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,8,10] [5,0,1] [10,3,8] [1,1,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,9,10] [5,0,7,8,11] [10,3,9] [11,7,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n7_8, n8_0, n11_0, trivial⟩
            · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,2,4,10,11] [5,0,1] [10,4,3,11,2] [1,1,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,10,11] [5,0,1] [10,11,3] [1,1,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,4,10,11] [5,0,1] [10,3,11,4] [1,1,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
              · exact key M [3,6,10,11] [5,0,1] [10,3,11,6] [1,1,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,8,10,11] [5,0,1] [10,3,11,8] [1,1,0] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,9,10,11] [5,0,1] [10,3,11,9] [1,1,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
          · exact key M [3,0,7] [5,1,2] [0,7,3] [1,2,1] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
          · exact key M [3,0,7] [5,1,4,6] [0,7,3] [1,4,6,1] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
          · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
          · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
          · exact key M [3,0,7] [5,1,4,6,8,9] [0,7,3] [1,8,6,1,9,4] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, n8_9, e9, trivial⟩
          · exact key M [3,0,7] [5,1,4,6,9] [0,7,3] [1,9,6,1,4] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, e9, trivial⟩
          · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
          · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
        · exact key M [3,0,8] [5,1,2,7] [0,8,0] [1,7,1,2] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
        · exact key M [3,0,9] [5,1,2,7] [0,9,0] [1,7,1,2] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
        · exact key M [3,0,10] [5,1,2,7] [0,10,0] [1,7,1,2] (by decide) ⟨n3_0, e0, n10_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
        · exact key M [3,0,11] [5,1,2,7] [0,11,0] [1,7,1,2] (by decide) ⟨n3_0, e0, n11_0, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
      · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [3,0,2] [5,1,4,6,7] [0,2,0] [1,7,6,1,4] (by decide) ⟨n3_0, n0_2, e2, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
        · exact key M [3,0,2] [5,1,4,6,7] [0,2,3] [1,7,6,1,4] (by decide) ⟨n3_0, n0_2, e2, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,2,11] [10,3,1] [11,2,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · exact key M [3,2,4,10] [5,0,1,7,8] [10,4,3,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · exact key M [3,10] [5,0,2,11] [10,3] [11,2,5,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,2,11] [10,3,4] [11,2,5,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,2,11] [10,3,6] [11,2,5,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,2,11] [10,3,7] [11,2,5,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · exact key M [3,8,10] [5,0,2,11] [10,3,8] [11,2,5,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · exact key M [3,9,10] [5,0,2,11] [10,3,9] [11,2,5,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,0,1] [5,2,11] [0,1,3] [11,5,2] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e2, e11, trivial⟩
            · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,4,10,11] [5,0,1,7,8] [10,3,11,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1,7,8] [10,3,11,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,10,11] [5,1,4,6] [10,3,11,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · exact key M [3,8,10,11] [5,1,4,6,7] [10,3,11,8] [1,7,6,1,4] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
            · exact key M [3,9,10,11] [5,0,1,7,8] [10,3,11,9] [1,1,7,8,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,1,10] [5,0,2,4,11] [10,3,1] [11,2,4,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,2,4,10] [5,0,1,7,8] [10,4,3,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,10] [5,0,2,4,11] [10,3] [11,2,4,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,4,10] [5,0,1,7,8] [10,3,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,6,10] [5,0,2,4,11] [10,3,6] [11,2,4,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,7,10] [5,0,2,4,11] [10,3,7] [11,2,4,0,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,8,10] [5,0,2,4,11] [10,3,8] [11,2,4,0,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,9,10] [5,0,2,4,11] [10,3,9] [11,2,4,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,2,4,10,11] [5,0,1,7,8] [10,4,3,11,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,4,10,11] [5,0,1,7,8] [10,3,11,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
              · exact key M [3,6,10,11] [5,0,1,7,8] [10,3,11,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
                · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                · exact key M [3,7,10,11] [5,1,4,6] [10,3,11,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
                · exact key M [3,0,2,6] [5,1] [0,2,6,3] [1,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, e1, trivial⟩
                · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
                · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
                · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
                · exact key M [3,0,2,6] [5,1,10] [0,2,6,3] [1,10,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
                · exact key M [3,0,2,6] [5,1,11] [0,2,6,3] [1,11,1] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
              · exact key M [3,8,10,11] [5,1,4,6,7] [10,3,11,8] [1,7,6,1,4] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
              · exact key M [3,9,10,11] [5,0,1,7,8] [10,3,11,9] [1,1,7,8,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
          · exact key M [3,0,2,6] [5,1,4,7] [0,2,6,3] [1,7,1,4] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, e7, trivial⟩
          · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,1,10] [5,0,2,4,11] [10,3,1] [11,2,4,2,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,2,6,10] [5,0,1,7,8] [10,6,3,2] [1,1,7,8,0] (by decide) ⟨n3_10, e2, n6_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,10] [5,0,2,4,11] [10,3] [11,2,4,2,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,4,10] [5,0,1,7,8] [10,3,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,6,10] [5,0,1,7,8] [10,3,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,7,10] [5,0,2,4,11] [10,3,7] [11,2,4,2,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,8,10] [5,0,2,4,11] [10,3,8] [11,2,4,2,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,9,10] [5,0,2,4,11] [10,3,9] [11,2,4,2,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,0,1] [5,2,4,11] [0,1,3] [11,4,2,2] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n2_4, e4, e11, trivial⟩
              · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,0,1] [5,2,4,11] [0,1,3] [11,4,2,4] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n2_4, e4, e11, trivial⟩
              · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
              · exact key M [3,6,10,11] [5,0,1,7,8] [10,3,11,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,0,1] [5,2,4,7,11] [0,1,3] [11,4,2,4,7] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n2_4, e4, e7, e11, trivial⟩
              · exact key M [3,0,1] [5,2,4,8,9,11] [0,1,3] [11,4,2,9,4,8] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n2_4, e4, n8_9, e9, e11, trivial⟩
              · exact key M [3,0,1] [5,2,4,9,11] [0,1,3] [11,4,2,4,9] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n2_4, e4, e9, e11, trivial⟩
              · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
          · exact key M [3,0,2,6] [5,1,4,7] [0,2,6,3] [1,7,5,4] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, e7, trivial⟩
          · exact key M [3,0,2,6] [5,1,4,7] [0,2,6,3] [1,7,7,4] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, e7, trivial⟩
          · exact key M [3,0,2,6] [5,1,4,7,8,9] [0,2,6,3] [1,7,8,8,9,4] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, n7_8, n8_9, e9, trivial⟩
          · exact key M [3,0,2,6] [5,1,4,7,9] [0,2,6,3] [1,7,9,4,4] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, e7, e9, trivial⟩
          · exact key M [3,0,2,6] [5,1,4,7,10] [0,2,6,3] [1,7,10,4,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, e7, n10_5, trivial⟩
          · exact key M [3,0,2,6] [5,1,4,7,11] [0,2,6,3] [1,7,11,4,1] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, e7, n11_1, trivial⟩
        · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,1,10] [5,0,2,7,8,11] [10,3,1] [11,2,7,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n7_8, n8_0, n11_0, trivial⟩
            · exact key M [3,2,7,10] [5,0,1] [10,7,3,2] [1,1,0] (by decide) ⟨n3_10, e2, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,10] [5,0,2,7,8,11] [10,3] [11,2,7,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, n0_2, e2, n7_8, n8_0, n11_0, trivial⟩
            · exact key M [3,4,10] [5,0,2,7,8,11] [10,3,4] [11,2,7,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n7_8, n8_0, n11_0, trivial⟩
            · exact key M [3,6,10] [5,0,1] [10,3,6] [1,1,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,7,10] [5,0,1] [10,3,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,8,10] [5,0,1] [10,3,8] [1,1,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,9,10] [5,0,2,7,8,11] [10,3,9] [11,2,7,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n7_8, n8_0, n11_0, trivial⟩
            · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,2,7,10,11] [5,0,1] [10,7,3,11,2] [1,1,0] (by decide) ⟨n3_10, e2, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,10,11] [5,0,1] [10,11,3] [1,1,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,4,10,11] [5,0,1] [10,3,11,4] [1,1,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
              · exact key M [3,6,10,11] [5,0,1] [10,3,11,6] [1,1,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,8,10,11] [5,0,1] [10,3,11,8] [1,1,0] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,9,10,11] [5,0,1] [10,3,11,9] [1,1,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
          · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,0] [5,1,2] [0,3] [1,2,1] (by decide) ⟨n3_0, e0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
            · exact key M [3,0,4] [5,1,2] [0,4,3] [1,2,1] (by decide) ⟨n3_0, e0, n4_3, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
            · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,1,10] [5,0,11] [10,3,1] [11,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
              · exact key M [3,2,7,10] [5,0,11] [10,7,3,2] [11,5,0] (by decide) ⟨n3_10, e2, n7_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
              · exact key M [3,10] [5,0,11] [10,3] [11,5,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
              · exact key M [3,4,10] [5,0,11] [10,3,4] [11,5,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
              · exact key M [3,6,10] [5,0,11] [10,3,6] [11,5,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
              · exact key M [3,7,10] [5,0,11] [10,3,7] [11,5,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
              · exact key M [3,8,10] [5,0,11] [10,3,8] [11,5,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
              · exact key M [3,9,10] [5,0,11] [10,3,9] [11,5,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
              · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [3,2,4,10,11] [5,0,1,7,8] [10,4,3,11,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                · exact key M [3,10,11] [5,1,2] [10,11,3] [1,2,1] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                · exact key M [3,4,10,11] [5,1,2] [10,3,11,4] [1,2,1] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
                · exact key M [3,6,10,11] [5,1,2] [10,3,11,6] [1,2,1] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                · exact key M [3,8,10,11] [5,1,2] [10,3,11,8] [1,2,1] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                · exact key M [3,9,10,11] [5,1,2] [10,3,11,9] [1,2,1] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
            · exact key M [3,0,6] [5,1,2] [0,6,3] [1,2,1] (by decide) ⟨n3_0, e0, n6_3, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
            · exact key M [3,0,7] [5,1,2] [0,7,3] [1,2,1] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
            · exact key M [3,0,8] [5,1,2] [0,8,0] [1,2,1] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
            · exact key M [3,0,9] [5,1,2] [0,9,0] [1,2,1] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
            · exact key M [3,0,10] [5,1,2] [0,10,0] [1,2,1] (by decide) ⟨n3_0, e0, n10_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
            · exact key M [3,0,11] [5,1,2] [0,11,0] [1,2,1] (by decide) ⟨n3_0, e0, n11_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
          · exact key M [3,0,2,7] [5,1,4,6] [0,2,7,3] [1,4,6,1] (by decide) ⟨n3_0, n0_2, e2, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
          · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
          · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
          · exact key M [3,0,2,7] [5,1,4,6,8,9] [0,2,7,3] [1,8,6,1,9,4] (by decide) ⟨n3_0, n0_2, e2, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, n8_9, e9, trivial⟩
          · exact key M [3,0,2,7] [5,1,4,6,9] [0,2,7,3] [1,9,6,1,4] (by decide) ⟨n3_0, n0_2, e2, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, e9, trivial⟩
          · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
          · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
        · exact key M [3,0,2,8] [5,1,4,6,7] [0,2,8,0] [1,7,6,1,4] (by decide) ⟨n3_0, n0_2, e2, n8_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
        · exact key M [3,0,2,9] [5,1,4,6,7] [0,2,9,0] [1,7,6,1,4] (by decide) ⟨n3_0, n0_2, e2, n9_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
        · exact key M [3,0,2,10] [5,1,4,6,7] [0,2,10,0] [1,7,6,1,4] (by decide) ⟨n3_0, n0_2, e2, n10_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
        · exact key M [3,0,2,11] [5,1,4,6,7] [0,2,11,0] [1,7,6,1,4] (by decide) ⟨n3_0, n0_2, e2, n11_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
      · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
      · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
      · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,2,11] [10,3,1] [11,2,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · exact key M [3,0,2] [5,1,4,6,7,9] [0,2,3] [1,7,6,1,9,4] (by decide) ⟨n3_0, n0_2, e2, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, e9, trivial⟩
          · exact key M [3,1,10] [5,0,2,11] [10,3,1] [11,2,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,1,10] [5,0,2,4,11] [10,3,1] [11,2,4,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,0,2,6] [5,1,4,7,9] [0,2,6,3] [1,7,1,9,4] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, e7, e9, trivial⟩
            · exact key M [3,1,10] [5,0,2,4,11] [10,3,1] [11,2,4,2,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,1,10] [5,0,2,4,11] [10,3,1] [11,2,4,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,1,10] [5,0,2,4,7,8,11] [10,3,1] [11,2,4,7,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n7_8, n8_0, n11_0, trivial⟩
            · exact key M [3,1,10] [5,0,2,4,8,11] [10,3,1] [11,2,4,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n8_0, n11_0, trivial⟩
            · exact key M [3,1,10] [5,0,2,4,9,11] [10,3,1] [11,2,4,9,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n9_0, n11_0, trivial⟩
            · exact key M [3,0,2,6] [5,1,4,7,9,10] [0,2,6,3] [1,7,10,9,4,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, e7, e9, n10_5, trivial⟩
            · exact key M [3,1,10] [5,0,2,4,11] [10,3,1] [11,2,4,11,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · exact key M [3,1,10] [5,0,2,7,8,11] [10,3,1] [11,2,7,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,1,10] [5,0,2,8,11] [10,3,1] [11,2,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · exact key M [3,1,10] [5,0,2,9,11] [10,3,1] [11,2,9,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n9_0, n11_0, trivial⟩
          · exact key M [3,0,2,10] [5,1,4,6,7,9] [0,2,10,0] [1,7,6,1,9,4] (by decide) ⟨n3_0, n0_2, e2, n10_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, e9, trivial⟩
          · exact key M [3,1,10] [5,0,2,11] [10,3,1] [11,2,11,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
        · exact key M [3,2,4,10] [5,0,1,7,8] [10,4,3,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
        · exact key M [3,10] [5,0,1,7,8] [10,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
        · exact key M [3,4,10] [5,0,1,7,8] [10,3,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
        · exact key M [3,6,10] [5,0,1,7,8] [10,3,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
        · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,7,10] [5,0,1] [10,3,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,7,10] [5,1,2] [10,3,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
          · exact key M [3,7,10] [5,1,4,6] [10,3,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
          · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
          · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
          · exact key M [3,7,10] [5,0,1,8] [10,3,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
          · exact key M [3,7,10] [5,0,1,9] [10,3,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
          · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
          · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
        · exact key M [3,8,10] [5,0,1,7,9] [10,3,8] [1,1,7,9,0] (by decide) ⟨n3_10, e8, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
        · exact key M [3,9,10] [5,0,1,7,8] [10,3,9] [1,1,7,8,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
        · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,2,4,10,11] [5,0,1,7,8] [10,4,3,11,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · exact key M [3,4,10,11] [5,0,1,7,8] [10,3,11,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
          · exact key M [3,6,10,11] [5,0,1,7,8] [10,3,11,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
            · exact key M [3,7,10,11] [5,1,4,6] [10,3,11,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
            · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
            · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
            · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
            · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
            · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
            · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
          · exact key M [3,8,10,11] [5,0,1,7,9] [10,3,11,8] [1,1,7,9,0] (by decide) ⟨n3_10, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
          · exact key M [3,9,10,11] [5,0,1,7,8] [10,3,11,9] [1,1,7,8,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
      · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
      · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
    · rcases c2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key M [3,0,2] [5,1,4,6,7,8] [0,2,0] [1,7,6,1,8,4] (by decide) ⟨n3_0, n0_2, e2, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, n7_8, e8, trivial⟩
      · exact key M [3,0,2] [5,1,4,6,7,8] [0,2,3] [1,7,6,1,8,4] (by decide) ⟨n3_0, n0_2, e2, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, n7_8, e8, trivial⟩
      · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key M [3,1,10] [5,0,2,11] [10,3,1] [11,2,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
        · exact key M [3,2,4,10] [5,0,1,7,8] [10,4,3,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
        · exact key M [3,10] [5,0,2,11] [10,3] [11,2,5,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
        · exact key M [3,4,10] [5,0,2,11] [10,3,4] [11,2,5,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
        · exact key M [3,6,10] [5,0,2,11] [10,3,6] [11,2,5,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
        · exact key M [3,7,10] [5,0,2,11] [10,3,7] [11,2,5,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
        · exact key M [3,8,9,10] [5,0,2,11] [10,9,3,8] [11,2,5,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
        · exact key M [3,9,10] [5,0,2,11] [10,3,9] [11,2,5,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
        · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1] [5,0,2,11] [1,3] [11,2,5,0] (by decide) ⟨e3, n1_3, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · exact key M [3,2,4] [5,0,1,7,8] [2,4,3] [1,1,7,8,0] (by decide) ⟨e3, n2_4, n4_3, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · exact key M [3,4] [5,0,2,11] [4,3] [11,2,5,0] (by decide) ⟨e3, n4_3, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,0,1] [5,2,11] [0,1,3] [11,5,2] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e2, e11, trivial⟩
            · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,4,10,11] [5,0,1,7,8] [10,3,11,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1,7,8] [10,3,11,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,10,11] [5,1,4,6] [10,3,11,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,8,9,10,11] [5,0,1,7] [10,9,3,11,8] [1,1,7,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,8,9,10,11] [5,1,2,7] [10,9,3,11,8] [1,7,1,2] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
              · exact key M [3,8,9,10,11] [5,1,4,6,7] [10,9,3,11,8] [1,7,6,1,4] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
              · exact key M [3,4,8,10,11] [5,0,1,7,9] [10,3,4,11,8] [1,1,7,9,0] (by decide) ⟨n3_10, n4_3, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
            · exact key M [3,9,10,11] [5,0,1,7,8] [10,3,11,9] [1,1,7,8,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
          · exact key M [3,6] [5,0,2,11] [6,3] [11,2,5,0] (by decide) ⟨e3, n6_3, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · exact key M [3,7] [5,0,2,11] [7,3] [11,2,5,0] (by decide) ⟨e3, n7_3, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · exact key M [3,8,9] [5,0,2,11] [8,9,3] [11,2,5,0] (by decide) ⟨e3, n8_9, n9_3, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · exact key M [3,9] [5,0,2,11] [9,3] [11,2,5,0] (by decide) ⟨e3, n9_3, trivial⟩ ⟨n5_11, n0_2, e2, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,0,1] [5,2,11] [0,1,3] [11,5,2] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e2, e11, trivial⟩
            · exact key M [3,11] [5,0,1,7,8] [11,3] [1,1,7,8,0] (by decide) ⟨e3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,4,11] [5,0,1,7,8] [11,3,4] [1,1,7,8,0] (by decide) ⟨e3, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,11] [5,0,1,7,8] [11,3,6] [1,1,7,8,0] (by decide) ⟨e3, n6_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,11] [5,0,1] [11,3,7] [1,1,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,11] [5,1,2] [11,3,7] [1,2,1] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,11] [5,1,4,6] [11,3,7] [1,4,6,1] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,11] [5,0,1,8] [11,3,7] [1,1,8,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,7,11] [5,0,1,9] [11,3,7] [1,1,9,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,8,9,11] [5,0,1,7] [11,9,3,8] [1,1,7,0] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,8,9,11] [5,1,2,7] [11,9,3,8] [1,7,1,2] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
              · exact key M [3,8,9,11] [5,1,4,6,7] [11,9,3,8] [1,7,6,1,4] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
              · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
              · exact key M [3,4,8,11] [5,0,1,7,9] [11,3,4,8] [1,1,7,9,0] (by decide) ⟨e3, n4_3, e8, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
            · exact key M [3,9,11] [5,0,1,7,8] [11,3,9] [1,1,7,8,0] (by decide) ⟨e3, n9_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
      · rcases c4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,2,4,11] [10,3,1] [11,2,4,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · exact key M [3,2,4,10] [5,0,1,7,8] [10,4,3,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · exact key M [3,10] [5,0,2,4,11] [10,3] [11,2,4,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,1,7,8] [10,3,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · exact key M [3,6,10] [5,0,2,4,11] [10,3,6] [11,2,4,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,2,4,11] [10,3,7] [11,2,4,0,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · exact key M [3,8,9,10] [5,0,2,4,11] [10,9,3,8] [11,2,4,0,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · exact key M [3,9,10] [5,0,2,4,11] [10,3,9] [11,2,4,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · rcases c3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,1] [5,0,2,4,11] [1,3] [11,2,4,0,0] (by decide) ⟨e3, n1_3, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,2,4] [5,0,1,7,8] [2,4,3] [1,1,7,8,0] (by decide) ⟨e3, n2_4, n4_3, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,4] [5,0,1,7,8] [4,3] [1,1,7,8,0] (by decide) ⟨e3, n4_3, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,1,10,11] [5,0,2,4] [10,3,11,1] [0,2,4,0] (by decide) ⟨n3_10, n1_3, e10, n11_1, trivial⟩ ⟨e5, n0_2, n2_4, e4, trivial⟩
              · exact key M [3,1,10,11] [5,0,2,4] [10,3,11,1] [2,2,4,0] (by decide) ⟨n3_10, n1_3, e10, n11_1, trivial⟩ ⟨e5, n0_2, n2_4, e4, trivial⟩
              · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [3,2,4,10,11] [5,0,1,7,8] [10,4,3,11,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                · exact key M [3,4,10,11] [5,0,1,7,8] [10,3,11,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
                · exact key M [3,6,10,11] [5,0,1,7,8] [10,3,11,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
                  · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                  · exact key M [3,7,10,11] [5,1,4,6] [10,3,11,7] [1,4,6,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
                  · exact key M [3,0,2,6] [5,1] [0,2,6,3] [1,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, e1, trivial⟩
                  · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
                  · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
                  · exact key M [3,7,10,11] [5,0,1,9] [10,3,11,7] [1,1,9,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
                  · exact key M [3,0,2,6] [5,1,10] [0,2,6,3] [1,10,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
                  · exact key M [3,0,2,6] [5,1,11] [0,2,6,3] [1,11,1] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
                · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [3,4,8,10,11] [5,0,1,7] [10,3,4,11,8] [1,1,7,0] (by decide) ⟨n3_10, n4_3, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
                  · exact key M [3,0,2,6] [5,1,7] [0,2,6,3] [1,7,1] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
                  · exact key M [3,4,8,10,11] [5,1,2,7] [10,3,4,11,8] [1,7,1,2] (by decide) ⟨n3_10, n4_3, e8, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
                  · exact key M [3,8,9,10,11] [5,1,4,6,7] [10,9,3,11,8] [1,7,6,1,4] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
                  · exact key M [3,0,2,6] [5,1,7] [0,2,6,3] [1,7,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
                  · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
                  · exact key M [3,4,8,10,11] [5,0,1,7,9] [10,3,4,11,8] [1,1,7,9,0] (by decide) ⟨n3_10, n4_3, e8, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
                  · exact key M [3,0,2,6] [5,1,7,10] [0,2,6,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
                  · exact key M [3,0,2,6] [5,1,7,11] [0,2,6,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
                · exact key M [3,9,10,11] [5,0,1,7,8] [10,3,11,9] [1,1,7,8,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
              · exact key M [3,1,10,11] [5,0,2,4] [10,3,11,1] [4,2,4,0] (by decide) ⟨n3_10, n1_3, e10, n11_1, trivial⟩ ⟨e5, n0_2, n2_4, e4, trivial⟩
              · rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [3,1,10,11] [5,0,2,6] [10,3,11,1] [6,2,6,0] (by decide) ⟨n3_10, n1_3, e10, n11_1, trivial⟩ ⟨e5, n0_2, e2, e6, trivial⟩
                · exact key M [3,0,1] [5,2,6] [0,1,3] [6,6,2] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨e5, e2, e6, trivial⟩
                · exact key M [3,0,1] [5,4,6] [0,1,3] [6,6,4] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨e5, n4_6, e6, trivial⟩
                · exact key M [3,0,2,4] [5,6] [0,2,4,3] [6,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨e5, e6, trivial⟩
                · exact key M [3,0,1] [5,4,6,7,8] [0,1,3] [6,6,7,8,4] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨e5, n4_6, e6, n7_8, e8, trivial⟩
                · exact key M [3,0,1] [5,4,6,8] [0,1,3] [6,6,8,4] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨e5, n4_6, e6, e8, trivial⟩
                · exact key M [3,0,1] [5,4,6,9] [0,1,3] [6,6,9,4] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨e5, n4_6, e6, e9, trivial⟩
                · exact key M [3,0,2,4] [5,6,10] [0,2,4,3] [6,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨e5, e6, n10_5, trivial⟩
                · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [3,0,1] [5,2,6,11] [0,1,3] [11,6,11,2] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e2, e6, e11, trivial⟩
                  · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                  · exact key M [3,0,1] [5,4,6,11] [0,1,3] [11,6,11,4] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n4_6, e6, e11, trivial⟩
                  · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
                  · exact key M [3,0,2,4] [5,6,11] [0,2,4,3] [11,11,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_11, e6, e11, trivial⟩
                  · exact key M [3,0,1] [5,4,6,7,8,11] [0,1,3] [11,6,11,8,4,7] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n4_6, e6, n7_8, e8, e11, trivial⟩
                  · exact key M [3,0,1] [5,4,6,8,11] [0,1,3] [11,6,11,4,8] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n4_6, e6, e8, e11, trivial⟩
                  · exact key M [3,0,1] [5,4,6,9,11] [0,1,3] [11,6,11,4,9] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n4_6, e6, e9, e11, trivial⟩
                  · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
              · exact key M [3,1,10,11] [5,0,2,4,7,8] [10,3,11,1] [7,2,4,0,8,0] (by decide) ⟨n3_10, n1_3, e10, n11_1, trivial⟩ ⟨e5, n0_2, n2_4, e4, n7_8, n8_0, trivial⟩
              · exact key M [3,1,10,11] [5,0,2,4,8] [10,3,11,1] [8,2,4,0,0] (by decide) ⟨n3_10, n1_3, e10, n11_1, trivial⟩ ⟨e5, n0_2, n2_4, e4, n8_0, trivial⟩
              · exact key M [3,1,10,11] [5,0,2,4,9] [10,3,11,1] [9,2,4,0,0] (by decide) ⟨n3_10, n1_3, e10, n11_1, trivial⟩ ⟨e5, n0_2, n2_4, e4, n9_0, trivial⟩
              · exact key M [3,0,1] [5,10] [0,1,3] [10,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨e5, n10_5, trivial⟩
            · exact key M [3,6] [5,0,2,4,11] [6,3] [11,2,4,0,0] (by decide) ⟨e3, n6_3, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,7] [5,0,2,4,11] [7,3] [11,2,4,0,0] (by decide) ⟨e3, n7_3, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,8,9] [5,0,2,4,11] [8,9,3] [11,2,4,0,0] (by decide) ⟨e3, n8_9, n9_3, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · exact key M [3,9] [5,0,2,4,11] [9,3] [11,2,4,0,0] (by decide) ⟨e3, n9_3, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
            · rcases c5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,1,11] [5,0,2,4] [11,3,1] [0,2,4,0] (by decide) ⟨e3, n1_3, n11_1, trivial⟩ ⟨e5, n0_2, n2_4, e4, trivial⟩
              · exact key M [3,1,11] [5,0,2,4] [11,3,1] [2,2,4,0] (by decide) ⟨e3, n1_3, n11_1, trivial⟩ ⟨e5, n0_2, n2_4, e4, trivial⟩
              · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [3,2,4,11] [5,0,1,7,8] [11,4,3,2] [1,1,7,8,0] (by decide) ⟨e3, n2_4, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                · exact key M [3,11] [5,0,1,7,8] [11,3] [1,1,7,8,0] (by decide) ⟨e3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                · exact key M [3,4,11] [5,0,1,7,8] [11,3,4] [1,1,7,8,0] (by decide) ⟨e3, n4_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
                · exact key M [3,6,11] [5,0,1,7,8] [11,3,6] [1,1,7,8,0] (by decide) ⟨e3, n6_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [3,7,11] [5,0,1] [11,3,7] [1,1,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
                  · exact key M [3,7,11] [5,1,2] [11,3,7] [1,2,1] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
                  · exact key M [3,7,11] [5,1,4,6] [11,3,7] [1,4,6,1] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
                  · exact key M [3,0,2,6] [5,1] [0,2,6,3] [1,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, e1, trivial⟩
                  · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
                  · exact key M [3,7,11] [5,0,1,8] [11,3,7] [1,1,8,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
                  · exact key M [3,7,11] [5,0,1,9] [11,3,7] [1,1,9,0] (by decide) ⟨e3, n7_3, e11, trivial⟩ ⟨n5_1, n0_1, e1, n9_0, trivial⟩
                  · exact key M [3,0,2,6] [5,1,10] [0,2,6,3] [1,10,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
                  · exact key M [3,0,2,6] [5,1,11] [0,2,6,3] [1,11,1] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
                · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [3,4,8,11] [5,0,1,7] [11,3,4,8] [1,1,7,0] (by decide) ⟨e3, n4_3, e8, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
                  · exact key M [3,0,2,6] [5,1,7] [0,2,6,3] [1,7,1] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
                  · exact key M [3,4,8,11] [5,1,2,7] [11,3,4,8] [1,7,1,2] (by decide) ⟨e3, n4_3, e8, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
                  · exact key M [3,8,9,11] [5,1,4,6,7] [11,9,3,8] [1,7,6,1,4] (by decide) ⟨e3, n8_9, n9_3, e11, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
                  · exact key M [3,0,2,6] [5,1,7] [0,2,6,3] [1,7,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
                  · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
                  · exact key M [3,4,8,11] [5,0,1,7,9] [11,3,4,8] [1,1,7,9,0] (by decide) ⟨e3, n4_3, e8, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, n9_0, trivial⟩
                  · exact key M [3,0,2,6] [5,1,7,10] [0,2,6,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
                  · exact key M [3,0,2,6] [5,1,7,11] [0,2,6,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
                · exact key M [3,9,11] [5,0,1,7,8] [11,3,9] [1,1,7,8,0] (by decide) ⟨e3, n9_3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
              · exact key M [3,1,11] [5,0,2,4] [11,3,1] [4,2,4,0] (by decide) ⟨e3, n1_3, n11_1, trivial⟩ ⟨e5, n0_2, n2_4, e4, trivial⟩
              · rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key M [3,1,11] [5,0,2,6] [11,3,1] [6,2,6,0] (by decide) ⟨e3, n1_3, n11_1, trivial⟩ ⟨e5, n0_2, e2, e6, trivial⟩
                · exact key M [3,0,1] [5,2,6] [0,1,3] [6,6,2] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨e5, e2, e6, trivial⟩
                · exact key M [3,0,1] [5,4,6] [0,1,3] [6,6,4] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨e5, n4_6, e6, trivial⟩
                · exact key M [3,0,2,4] [5,6] [0,2,4,3] [6,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨e5, e6, trivial⟩
                · exact key M [3,0,1] [5,4,6,7,8] [0,1,3] [6,6,7,8,4] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨e5, n4_6, e6, n7_8, e8, trivial⟩
                · exact key M [3,0,1] [5,4,6,8] [0,1,3] [6,6,8,4] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨e5, n4_6, e6, e8, trivial⟩
                · exact key M [3,0,1] [5,4,6,9] [0,1,3] [6,6,9,4] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨e5, n4_6, e6, e9, trivial⟩
                · exact key M [3,0,2,4] [5,6,10] [0,2,4,3] [6,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨e5, e6, n10_5, trivial⟩
                · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key M [3,0,1] [5,2,6,11] [0,1,3] [11,6,11,2] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e2, e6, e11, trivial⟩
                  · exact key M [3,11] [5,0,1,7,8] [11,3] [1,1,7,8,0] (by decide) ⟨e3, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
                  · exact key M [3,0,1] [5,4,6,11] [0,1,3] [11,6,11,4] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n4_6, e6, e11, trivial⟩
                  · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
                  · exact key M [3,0,2,4] [5,6,11] [0,2,4,3] [11,11,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_11, e6, e11, trivial⟩
                  · exact key M [3,0,1] [5,4,6,7,8,11] [0,1,3] [11,6,11,8,4,7] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n4_6, e6, n7_8, e8, e11, trivial⟩
                  · exact key M [3,0,1] [5,4,6,8,11] [0,1,3] [11,6,11,4,8] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n4_6, e6, e8, e11, trivial⟩
                  · exact key M [3,0,1] [5,4,6,9,11] [0,1,3] [11,6,11,4,9] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n4_6, e6, e9, e11, trivial⟩
                  · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
              · exact key M [3,1,11] [5,0,2,4,7,8] [11,3,1] [7,2,4,0,8,0] (by decide) ⟨e3, n1_3, n11_1, trivial⟩ ⟨e5, n0_2, n2_4, e4, n7_8, n8_0, trivial⟩
              · exact key M [3,1,11] [5,0,2,4,8] [11,3,1] [8,2,4,0,0] (by decide) ⟨e3, n1_3, n11_1, trivial⟩ ⟨e5, n0_2, n2_4, e4, n8_0, trivial⟩
              · exact key M [3,1,11] [5,0,2,4,9] [11,3,1] [9,2,4,0,0] (by decide) ⟨e3, n1_3, n11_1, trivial⟩ ⟨e5, n0_2, n2_4, e4, n9_0, trivial⟩
              · exact key M [3,0,1] [5,10] [0,1,3] [10,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨e5, n10_5, trivial⟩
        · exact key M [3,0,2,6] [5,1,4,7,8] [0,2,6,3] [1,7,1,8,4] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, n7_8, e8, trivial⟩
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,2,4,11] [10,3,1] [11,2,4,2,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · exact key M [3,2,6,10] [5,0,1,7,8] [10,6,3,2] [1,1,7,8,0] (by decide) ⟨n3_10, e2, n6_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · exact key M [3,10] [5,0,2,4,11] [10,3] [11,2,4,2,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,1,7,8] [10,3,4] [1,1,7,8,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · exact key M [3,6,10] [5,0,2,4,11] [10,3,6] [11,2,4,2,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,2,4,11] [10,3,7] [11,2,4,2,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · exact key M [3,8,9,10] [5,0,2,4,11] [10,9,3,8] [11,2,4,2,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · exact key M [3,9,10] [5,0,2,4,11] [10,3,9] [11,2,4,2,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, n2_4, e4, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,0,1] [5,2,4,11] [0,1,3] [11,4,2,2] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n2_4, e4, e11, trivial⟩
            · exact key M [3,10,11] [5,0,1,7,8] [10,11,3] [1,1,7,8,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,2,4,11] [0,1,3] [11,4,2,4] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n2_4, e4, e11, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1,7,8] [10,3,11,6] [1,1,7,8,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,0,1] [5,2,4,7,8,11] [0,1,3] [11,4,2,8,4,7] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n2_4, e4, n7_8, e8, e11, trivial⟩
            · exact key M [3,0,1] [5,2,4,8,11] [0,1,3] [11,4,2,4,8] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n2_4, e4, e8, e11, trivial⟩
            · exact key M [3,0,1] [5,2,4,9,11] [0,1,3] [11,4,2,4,9] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n2_4, e4, e9, e11, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · exact key M [3,0,2,6] [5,1,4,7,8] [0,2,6,3] [1,7,5,8,4] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, n7_8, e8, trivial⟩
        · exact key M [3,0,2,6] [5,1,4,7,8] [0,2,6,3] [1,7,7,8,4] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, n7_8, e8, trivial⟩
        · exact key M [3,0,2,6] [5,1,4,7,8] [0,2,6,3] [1,7,8,8,4] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, n7_8, e8, trivial⟩
        · exact key M [3,0,2,6] [5,1,4,7,8,9] [0,2,6,3] [1,7,9,8,9,4] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, n7_8, n8_9, e9, trivial⟩
        · exact key M [3,0,2,6] [5,1,4,7,8,10] [0,2,6,3] [1,7,10,8,4,5] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, n7_8, e8, n10_5, trivial⟩
        · exact key M [3,0,2,6] [5,1,4,7,8,11] [0,2,6,3] [1,7,11,8,4,1] (by decide) ⟨n3_0, n0_2, e2, n6_3, trivial⟩ ⟨n5_1, n1_7, e4, n7_8, e8, n11_1, trivial⟩
      · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,2,7,8,11] [10,3,1] [11,2,7,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,2,7,10] [5,0,1] [10,7,3,2] [1,1,0] (by decide) ⟨n3_10, e2, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,10] [5,0,2,7,8,11] [10,3] [11,2,7,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, n0_2, e2, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,2,7,8,11] [10,3,4] [11,2,7,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n7_8, n8_0, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,1] [10,3,6] [1,1,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,7,10] [5,0,1] [10,3,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,8,9,10] [5,0,1] [10,9,3,8] [1,1,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
          · exact key M [3,9,10] [5,0,2,7,8,11] [10,3,9] [11,2,7,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n7_8, n8_0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,7,10,11] [5,0,1] [10,7,3,11,2] [1,1,0] (by decide) ⟨n3_10, e2, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,10,11] [5,0,1] [10,11,3] [1,1,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,4,10,11] [5,0,1] [10,3,11,4] [1,1,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1] [10,3,11,6] [1,1,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,8,9,10,11] [5,0,1] [10,9,3,11,8] [1,1,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,9,10,11] [5,0,1] [10,3,11,9] [1,1,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · rcases c0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,0] [5,1,2] [0,3] [1,2,1] (by decide) ⟨n3_0, e0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
          · exact key M [3,0,4] [5,1,2] [0,4,3] [1,2,1] (by decide) ⟨n3_0, e0, n4_3, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
          · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,1,10] [5,0,11] [10,3,1] [11,5,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
            · exact key M [3,2,7,10] [5,0,11] [10,7,3,2] [11,5,0] (by decide) ⟨n3_10, e2, n7_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
            · exact key M [3,10] [5,0,11] [10,3] [11,5,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
            · exact key M [3,4,10] [5,0,11] [10,3,4] [11,5,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
            · exact key M [3,6,10] [5,0,11] [10,3,6] [11,5,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
            · exact key M [3,7,10] [5,0,11] [10,3,7] [11,5,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
            · exact key M [3,8,9,10] [5,0,11] [10,9,3,8] [11,5,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
            · exact key M [3,9,10] [5,0,11] [10,3,9] [11,5,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, e0, n11_0, trivial⟩
            · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,2,4,10,11] [5,0,1,7,8] [10,4,3,11,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
              · exact key M [3,10,11] [5,1,2] [10,11,3] [1,2,1] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,4,10,11] [5,1,2] [10,3,11,4] [1,2,1] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
              · exact key M [3,6,10,11] [5,1,2] [10,3,11,6] [1,2,1] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,8,9,10,11] [5,1,2] [10,9,3,11,8] [1,2,1] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,9,10,11] [5,1,2] [10,3,11,9] [1,2,1] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
          · exact key M [3,0,6] [5,1,2] [0,6,3] [1,2,1] (by decide) ⟨n3_0, e0, n6_3, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
          · exact key M [3,0,7] [5,1,2] [0,7,3] [1,2,1] (by decide) ⟨n3_0, e0, n7_3, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
          · exact key M [3,0,8] [5,1,2] [0,8,0] [1,2,1] (by decide) ⟨n3_0, e0, n8_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
          · exact key M [3,0,9] [5,1,2] [0,9,0] [1,2,1] (by decide) ⟨n3_0, e0, n9_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
          · exact key M [3,0,10] [5,1,2] [0,10,0] [1,2,1] (by decide) ⟨n3_0, e0, n10_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
          · exact key M [3,0,11] [5,1,2] [0,11,0] [1,2,1] (by decide) ⟨n3_0, e0, n11_0, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
        · exact key M [3,0,2,7] [5,1,4,6] [0,2,7,3] [1,4,6,1] (by decide) ⟨n3_0, n0_2, e2, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
        · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
        · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
        · exact key M [3,0,2,7] [5,1,4,6,8] [0,2,7,3] [1,8,6,1,4] (by decide) ⟨n3_0, n0_2, e2, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, e8, trivial⟩
        · exact key M [3,0,2,7] [5,1,4,6,9] [0,2,7,3] [1,9,6,1,4] (by decide) ⟨n3_0, n0_2, e2, n7_3, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, e9, trivial⟩
        · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
        · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
      · rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,2,8,11] [10,3,1] [11,2,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · exact key M [3,2,8,9,10] [5,0,1,7] [10,8,9,3,2] [1,1,7,0] (by decide) ⟨n3_10, e2, n8_9, n9_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
          · exact key M [3,10] [5,0,2,8,11] [10,3] [11,2,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,2,8,11] [10,3,4] [11,2,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,2,8,11] [10,3,6] [11,2,8,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,2,8,11] [10,3,7] [11,2,8,0,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · exact key M [3,8,9,10] [5,0,1,7] [10,9,3,8] [1,1,7,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
          · exact key M [3,9,10] [5,0,2,8,11] [10,3,9] [11,2,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,8,9,10,11] [5,0,1,7] [10,8,9,3,11,2] [1,1,7,0] (by decide) ⟨n3_10, e2, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,10,11] [5,0,1,7] [10,11,3] [1,1,7,0] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,4,10,11] [5,0,1,7] [10,3,11,4] [1,1,7,0] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,0,1,7] [10,3,11,6] [1,1,7,0] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,0,2,8] [5,1,4,6] [0,2,8,0] [1,4,6,1] (by decide) ⟨n3_0, n0_2, e2, n8_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,0,2,8] [5,1,4,6,9] [0,2,8,0] [1,9,6,1,4] (by decide) ⟨n3_0, n0_2, e2, n8_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, e9, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · exact key M [3,8,9,10,11] [5,0,1,7] [10,9,3,11,8] [1,1,7,0] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,9,10,11] [5,0,1,7] [10,3,11,9] [1,1,7,0] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, e7, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
        · rcases c10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key M [3,1,10] [5,0,2,8,11] [10,3,1] [11,2,8,0,0] (by decide) ⟨n3_10, n1_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · exact key M [3,2,4,10] [5,0,1,7,8] [10,4,3,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
          · exact key M [3,10] [5,0,2,8,11] [10,3] [11,2,8,0,0] (by decide) ⟨n3_10, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · exact key M [3,4,10] [5,0,2,8,11] [10,3,4] [11,2,8,0,0] (by decide) ⟨n3_10, n4_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · exact key M [3,6,10] [5,0,2,8,11] [10,3,6] [11,2,8,0,0] (by decide) ⟨n3_10, n6_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · exact key M [3,7,10] [5,0,2,8,11] [10,3,7] [11,2,8,0,0] (by decide) ⟨n3_10, n7_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · exact key M [3,8,9,10] [5,1,2,7] [10,9,3,8] [1,7,1,2] (by decide) ⟨n3_10, n8_9, n9_3, e10, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
          · exact key M [3,9,10] [5,0,2,8,11] [10,3,9] [11,2,8,0,0] (by decide) ⟨n3_10, n9_3, e10, trivial⟩ ⟨n5_11, n0_2, e2, n8_0, n11_0, trivial⟩
          · rcases c11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key M [3,2,4,10,11] [5,0,1,7,8] [10,4,3,11,2] [1,1,7,8,0] (by decide) ⟨n3_10, n2_4, n4_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, n1_7, n7_8, n8_0, trivial⟩
            · exact key M [3,10,11] [5,1,2,7] [10,11,3] [1,7,1,2] (by decide) ⟨n3_10, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
            · exact key M [3,4,10,11] [5,1,2,7] [10,3,11,4] [1,7,1,2] (by decide) ⟨n3_10, n4_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
            · exact key M [3,0,1] [5,11] [0,1,3] [11,5] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, e11, trivial⟩
            · exact key M [3,6,10,11] [5,1,2,7] [10,3,11,6] [1,7,1,2] (by decide) ⟨n3_10, n6_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
            · rcases c1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key M [3,7,10,11] [5,0,1] [10,3,11,7] [1,1,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, trivial⟩
              · exact key M [3,7,10,11] [5,1,2] [10,3,11,7] [1,2,1] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, e1, n2_1, trivial⟩
              · exact key M [3,0,2,8] [5,1,4,6] [0,2,8,0] [1,4,6,1] (by decide) ⟨n3_0, n0_2, e2, n8_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, trivial⟩
              · exact key M [3,0,2,4] [5,1] [0,2,4,3] [1,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, trivial⟩
              · exact key M [3,0,2,4] [5,1,6] [0,2,4,3] [1,6,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n6_1, trivial⟩
              · exact key M [3,7,10,11] [5,0,1,8] [10,3,11,7] [1,1,8,0] (by decide) ⟨n3_10, n7_3, e10, e11, trivial⟩ ⟨n5_1, n0_1, e1, n8_0, trivial⟩
              · exact key M [3,0,2,8] [5,1,4,6,9] [0,2,8,0] [1,9,6,1,4] (by decide) ⟨n3_0, n0_2, e2, n8_0, trivial⟩ ⟨n5_1, e1, n4_6, n6_1, e9, trivial⟩
              · exact key M [3,0,2,4] [5,1,10] [0,2,4,3] [1,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n10_5, trivial⟩
              · exact key M [3,0,2,4] [5,1,11] [0,2,4,3] [1,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, e1, n11_1, trivial⟩
            · exact key M [3,8,9,10,11] [5,1,2,7] [10,9,3,11,8] [1,7,1,2] (by decide) ⟨n3_10, n8_9, n9_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
            · exact key M [3,9,10,11] [5,1,2,7] [10,3,11,9] [1,7,1,2] (by decide) ⟨n3_10, n9_3, e10, e11, trivial⟩ ⟨n5_1, n1_7, n2_1, e7, trivial⟩
            · exact key M [3,0,1] [5,10,11] [0,1,3] [11,5,10] (by decide) ⟨n3_0, n0_1, n1_3, trivial⟩ ⟨n5_11, n10_5, e11, trivial⟩
        · exact key M [3,0,2,8] [5,1,4,6,7] [0,2,8,0] [1,7,6,1,4] (by decide) ⟨n3_0, n0_2, e2, n8_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, trivial⟩
        · exact key M [3,0,2,4] [5,1,7] [0,2,4,3] [1,7,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, trivial⟩
        · exact key M [3,0,2,4] [5,1,6,7] [0,2,4,3] [1,7,1,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, e7, trivial⟩
        · exact key M [3,0,2,8] [5,1,4,6,7,9] [0,2,8,0] [1,7,6,1,9,4] (by decide) ⟨n3_0, n0_2, e2, n8_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, e7, e9, trivial⟩
        · exact key M [3,0,2,4] [5,1,7,10] [0,2,4,3] [1,7,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n10_5, trivial⟩
        · exact key M [3,0,2,4] [5,1,7,11] [0,2,4,3] [1,7,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, e7, n11_1, trivial⟩
      · exact key M [3,0,2,9] [5,1,4,6,7,8] [0,2,9,0] [1,7,6,1,8,4] (by decide) ⟨n3_0, n0_2, e2, n9_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, n7_8, e8, trivial⟩
      · exact key M [3,0,2,10] [5,1,4,6,7,8] [0,2,10,0] [1,7,6,1,8,4] (by decide) ⟨n3_0, n0_2, e2, n10_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, n7_8, e8, trivial⟩
      · exact key M [3,0,2,11] [5,1,4,6,7,8] [0,2,11,0] [1,7,6,1,8,4] (by decide) ⟨n3_0, n0_2, e2, n11_0, trivial⟩ ⟨n5_1, n1_7, n4_6, n6_1, n7_8, e8, trivial⟩
    · exact key M [3,0,2,4] [5,1,7,8] [0,2,4,3] [1,7,8,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, e8, trivial⟩
    · exact key M [3,0,2,4] [5,1,6,7,8] [0,2,4,3] [1,7,1,8,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, n7_8, e8, trivial⟩
    · exact key M [3,0,2,4] [5,1,7,8] [0,2,4,3] [1,7,8,7] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, e8, trivial⟩
    · exact key M [3,0,2,4] [5,1,7,8,10] [0,2,4,3] [1,7,8,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, e8, n10_5, trivial⟩
    · exact key M [3,0,2,4] [5,1,7,8,11] [0,2,4,3] [1,7,8,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, e8, n11_1, trivial⟩
  · exact key M [3,0,2,4] [5,1,7,8,9] [0,2,4,3] [1,7,8,9,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, n8_9, e9, trivial⟩
  · exact key M [3,0,2,4] [5,1,6,7,8,9] [0,2,4,3] [1,7,1,8,9,6] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n6_1, n7_8, n8_9, e9, trivial⟩
  · exact key M [3,0,2,4] [5,1,7,8,9] [0,2,4,3] [1,7,8,9,7] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, n8_9, e9, trivial⟩
  · exact key M [3,0,2,4] [5,1,7,8,9] [0,2,4,3] [1,7,8,9,8] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, n8_9, e9, trivial⟩
  · exact key M [3,0,2,4] [5,1,7,8,9,10] [0,2,4,3] [1,7,8,9,10,5] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, n8_9, e9, n10_5, trivial⟩
  · exact key M [3,0,2,4] [5,1,7,8,9,11] [0,2,4,3] [1,7,8,9,11,1] (by decide) ⟨n3_0, n0_2, n2_4, n4_3, trivial⟩ ⟨n5_1, n1_7, n7_8, n8_9, e9, n11_1, trivial⟩
