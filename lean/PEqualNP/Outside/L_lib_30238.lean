import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30238

abbrev V := Fin 13
def base : List (List ℕ) :=
  [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6]]
def mem (S : ℕ) (i : V) : Bool := S.testBit i.val

def initial (i j : V) : Bool :=
  decide (i ≠ j ∧ (j.val ∉ base.getD i.val [] ∨ 3 ≤ (base.getD i.val []).toFinset.card))

def closed (S : ℕ) (D : V → V → Bool) : Bool :=
  decide (∀ i : V, mem S i = true →
    (∃ j : V, j.val ∈ base.getD i.val [] ∧ mem S j = true) ∨ ∀ j : V, D i j = true → mem S j = true)

inductive Tree where
  | leaf (A B : ℕ)
  | fork (v : V) (X : ℕ) (no yes : Tree)

def restrict (D : V → V → Bool) (v : V) (X : ℕ) (b : Bool) (i j : V) : Bool :=
  D i j && (i != v || (mem X j == b))

def valid : Tree → (V → V → Bool) → Bool
  | .leaf A B, D => mem A 1 && mem B 9 &&
      decide (∀ i : V, ¬ (mem A i = true ∧ mem B i = true)) && closed A D && closed B D
  | .fork v X l r, D => valid l (restrict D v X false) && valid r (restrict D v X true)

theorem sound (t : Tree) (e : V → V) (D : V → V → Bool)
    (hd : ∀ i, D i (e i) = true) (ht : valid t D = true) :
    ∃ A B : ℕ, mem A 1 = true ∧ mem B 9 = true ∧
      (∀ i : V, ¬ (mem A i = true ∧ mem B i = true)) ∧
      (∀ i : V, ∃ j : V, (j.val ∈ base.getD i.val [] ∨ j = e i) ∧ (mem A i = true → mem A j = true)) ∧
      (∀ i : V, ∃ j : V, (j.val ∈ base.getD i.val [] ∨ j = e i) ∧ (mem B i = true → mem B j = true)) := by
  induction t generalizing D with
  | leaf A B =>
    simp only [valid, Bool.and_eq_true] at ht
    obtain ⟨⟨⟨⟨ha, hb⟩, hdis⟩, hA⟩, hB⟩ := ht
    have key : ∀ S, closed S D = true → ∀ i : V, ∃ j : V,
        (j.val ∈ base.getD i.val [] ∨ j = e i) ∧ (mem S i = true → mem S j = true) := by
      intro S hS i
      have hS' := of_decide_eq_true hS
      by_cases hi : mem S i = true
      · rcases hS' i hi with ⟨j, hj, hm⟩ | hall
        · exact ⟨j, Or.inl hj, fun _ => hm⟩
        · exact ⟨e i, Or.inr rfl, fun _ => hall _ (hd i)⟩
      · exact ⟨e i, Or.inr rfl, fun h => absurd h hi⟩
    exact ⟨A, B, ha, hb, of_decide_eq_true hdis, key A hA, key B hB⟩
  | fork v X l r il ir =>
    simp only [valid, Bool.and_eq_true] at ht
    by_cases h : mem X (e v) = true
    · refine ir _ (fun i => ?_) ht.2
      by_cases hi : i = v
      · subst hi
        simp [restrict, hd, h]
      · simp [restrict, hd, hi]
    · refine il _ (fun i => ?_) ht.1
      by_cases hi : i = v
      · subst hi
        simp [restrict, hd, h]
      · simp [restrict, hd, hi]

set_option maxRecDepth 100000 in
def cert : Tree :=
  (.fork 8 6825 (.fork 0 6696 (.fork 1 1488 (.fork 6 1940 (.fork 4 1927 (.fork 10 903 (.fork 2 899 (.fork 12 2600 (.fork 5 2568 (.fork 1 33 (.fork 12 386 (.fork 3 1536 (.fork 11 520 (.fork 4 8 (.fork 0 6 (.fork 0 16 (.fork 0 64 (.fork 2 112 (.fork 1 8 (.fork 3 389 (.fork 6 8 (.fork 12 4 (.fork 3 96 (.fork 1 2048 (.fork 5 1429 (.fork 9 5585 (.fork 11 1477 (.fork 6 2080 (.fork 10 2080 (.fork 4 2048 (.leaf 5138 3053) (.leaf 5190 2584)) (.leaf 3110 4696)) (.leaf 4355 3836)) (.fork 11 69 (.leaf 4162 3981) (.leaf 5170 3021))) (.leaf 2094 6097)) (.leaf 4162 4029)) (.fork 11 451 (.fork 5 386 (.fork 10 4128 (.fork 11 5120 (.fork 9 5617 (.fork 5 1041 (.fork 2 2048 (.leaf 2146 4997) (.leaf 2054 6137)) (.leaf 6214 1593)) (.leaf 2062 6129)) (.fork 5 21 (.fork 9 3121 (.fork 11 1024 (.leaf 6214 1593) (.leaf 3138 5053)) (.leaf 4174 3633)) (.leaf 7234 957))) (.leaf 2130 6053)) (.leaf 2466 5725)) (.leaf 2499 5692))) (.leaf 7186 1005)) (.leaf 6182 2009)) (.leaf 6439 1624)) (.leaf 6242 1933)) (.leaf 90 7077)) (.fork 11 5121 (.fork 9 5169 (.fork 2 16 (.leaf 102 7705) (.leaf 86 7721)) (.leaf 2510 5681)) (.leaf 118 7689))) (.fork 3 97 (.fork 9 97 (.fork 11 65 (.fork 4 4096 (.fork 9 7184 (.fork 2 4192 (.fork 10 4192 (.fork 5 1430 (.fork 11 134 (.fork 6 4136 (.fork 1 8 (.leaf 7490 701) (.leaf 90 8101)) (.fork 1 8 (.leaf 7490 701) (.leaf 90 8101))) (.leaf 3206 4729)) (.fork 5 22 (.leaf 3494 4697) (.fork 11 134 (.fork 5 2 (.fork 1 8 (.leaf 7490 701) (.leaf 90 8101)) (.leaf 3110 4697)) (.leaf 3206 4729)))) (.leaf 5222 2584)) (.leaf 4198 3608)) (.fork 3 6 (.fork 9 1040 (.fork 2 4192 (.fork 10 4192 (.fork 5 1430 (.fork 11 134 (.fork 6 4136 (.fork 1 8 (.leaf 7490 701) (.leaf 90 8101)) (.fork 1 8 (.leaf 7490 701) (.leaf 90 8101))) (.leaf 3206 4729)) (.fork 5 22 (.leaf 3494 4697) (.fork 11 134 (.fork 1 8 (.fork 3 128 (.fork 5 2 (.leaf 7490 701) (.leaf 3110 4697)) (.leaf 1166 6769)) (.leaf 90 8101)) (.leaf 3206 4729)))) (.leaf 5222 2584)) (.leaf 4198 3608)) (.leaf 4558 3600)) (.leaf 14 8177))) (.leaf 5142 2665)) (.leaf 5174 2633)) (.leaf 7190 609)) (.leaf 7190 617))) (.fork 2 96 (.fork 10 96 (.fork 12 1028 (.fork 1 8 (.fork 3 485 (.fork 5 16 (.fork 6 8 (.fork 1 2048 (.fork 11 1477 (.fork 5 1413 (.fork 9 5585 (.fork 6 2080 (.fork 4 2048 (.leaf 4114 4077) (.leaf 4162 3997)) (.leaf 4355 3836)) (.leaf 2094 6097)) (.leaf 4162 4029)) (.leaf 4146 4045)) (.fork 11 451 (.fork 5 387 (.fork 9 4177 (.fork 10 2048 (.leaf 2146 6021) (.leaf 3110 4697)) (.leaf 3118 4689)) (.fork 5 3 (.leaf 2466 5725) (.fork 6 4128 (.fork 9 3440 (.fork 5 1 (.leaf 2082 6109) (.leaf 7238 569)) (.leaf 4239 3952)) (.fork 5 1 (.leaf 2082 6109) (.leaf 7238 569))))) (.leaf 2499 5692))) (.leaf 7463 600)) (.leaf 7623 568)) (.leaf 6162 2029)) (.leaf 90 8101)) (.leaf 7206 601)) (.leaf 1126 6681)) (.leaf 102 7705))) (.fork 0 2 (.fork 1 8 (.fork 3 389 (.fork 6 8 (.fork 1 2048 (.fork 5 1429 (.fork 9 5585 (.fork 11 1413 (.fork 2 2080 (.fork 6 2080 (.fork 3 4160 (.fork 10 2080 (.fork 11 4160 (.fork 9 2080 (.fork 4 2048 (.fork 12 1040 (.fork 2 4096 (.fork 8 1088 (.fork 10 64 (.leaf 5126 3065) (.leaf 1094 7097)) (.fork 8 64 (.leaf 86 8105) (.leaf 5142 3049))) (.leaf 4102 4089)) (.leaf 5138 3053)) (.leaf 5190 2584)) (.fork 9 32 (.leaf 1070 6736) (.leaf 3086 4720))) (.leaf 1078 6728)) (.leaf 3110 4696)) (.leaf 1078 4680)) (.leaf 4355 3836)) (.leaf 2086 6105)) (.leaf 4162 3981)) (.leaf 2094 6097)) (.leaf 4162 4029)) (.fork 11 451 (.fork 5 386 (.fork 2 4128 (.fork 3 4128 (.fork 10 4128 (.fork 11 5120 (.fork 9 5617 (.fork 2 2048 (.fork 5 1040 (.fork 8 1040 (.fork 12 1040 (.fork 3 64 (.fork 4 4096 (.fork 10 64 (.leaf 3078 5113) (.leaf 1094 2584)) (.leaf 5142 3049)) (.leaf 5174 969)) (.fork 12 16 (.leaf 86 7720) (.leaf 3142 4664))) (.fork 12 1040 (.fork 8 16 (.leaf 86 8105) (.leaf 3142 5049)) (.fork 8 16 (.leaf 86 8105) (.leaf 3142 5049)))) (.fork 8 1040 (.fork 12 1040 (.fork 5 16 (.leaf 86 3624) (.leaf 3142 568)) (.fork 5 16 (.leaf 86 3624) (.leaf 3142 568))) (.fork 12 1040 (.fork 5 16 (.leaf 86 3624) (.leaf 3142 568)) (.fork 5 16 (.leaf 86 3624) (.leaf 3142 568))))) (.leaf 2054 6137)) (.leaf 2062 6129)) (.fork 5 21 (.fork 9 3120 (.fork 2 80 (.fork 11 1024 (.leaf 6214 1592) (.leaf 3138 5053)) (.leaf 86 3624)) (.leaf 78 3632)) (.leaf 7234 957))) (.leaf 2130 6053)) (.leaf 2130 6061)) (.leaf 2130 5029)) (.leaf 2466 5725)) (.leaf 2499 5692))) (.leaf 6435 1756)) (.leaf 6242 1933)) (.fork 3 483 (.fork 11 451 (.fork 2 6176 (.fork 5 1410 (.fork 10 6176 (.fork 8 1040 (.fork 9 481 (.fork 11 5120 (.fork 9 5136 (.fork 6 2080 (.fork 12 1040 (.fork 4 2048 (.leaf 5142 3049) (.leaf 1094 2584)) (.fork 4 2048 (.leaf 5142 3049) (.leaf 1094 2584))) (.fork 12 1040 (.fork 4 2048 (.leaf 5142 3049) (.leaf 1094 2584)) (.fork 4 2048 (.leaf 5142 3049) (.leaf 1094 2584)))) (.leaf 2062 6129)) (.fork 12 1040 (.fork 9 3088 (.fork 4 2048 (.leaf 5142 3049) (.leaf 1094 2584)) (.leaf 4110 4081)) (.fork 2 16 (.leaf 70 7736) (.leaf 7242 949)))) (.leaf 7190 993)) (.fork 11 5120 (.fork 9 5617 (.fork 6 2080 (.fork 12 1040 (.fork 4 2048 (.leaf 2154 6037) (.leaf 1094 2584)) (.fork 4 2048 (.leaf 2154 6037) (.leaf 1094 2584))) (.fork 12 1040 (.fork 4 2048 (.leaf 5142 2664) (.leaf 1094 2584)) (.fork 4 2048 (.leaf 5142 2664) (.leaf 1094 2584)))) (.leaf 2062 6129)) (.fork 12 1040 (.fork 9 3569 (.fork 2 16 (.leaf 70 8121) (.leaf 7242 949)) (.leaf 4110 4081)) (.fork 2 16 (.leaf 70 8121) (.leaf 7242 949))))) (.leaf 90 8101)) (.leaf 3498 4693)) (.leaf 90 7077)) (.leaf 2507 5684)) (.leaf 491 7700))) (.fork 1 8 (.fork 3 389 (.fork 6 8 (.fork 1 2048 (.fork 5 1429 (.fork 9 5585 (.fork 11 1413 (.fork 2 2080 (.fork 6 2080 (.fork 3 4160 (.fork 10 2080 (.fork 11 4160 (.fork 9 2080 (.fork 4 2048 (.fork 12 1040 (.fork 2 4096 (.fork 8 1088 (.fork 10 64 (.leaf 5126 3065) (.leaf 1094 7097)) (.fork 8 64 (.leaf 86 8105) (.leaf 5142 3049))) (.leaf 4102 4089)) (.leaf 5138 3053)) (.leaf 5190 2584)) (.fork 9 32 (.leaf 1070 6736) (.leaf 3086 4720))) (.leaf 1078 6728)) (.leaf 3110 4696)) (.leaf 1078 4680)) (.leaf 4099 4092)) (.leaf 2086 6105)) (.leaf 4162 3981)) (.leaf 2094 6097)) (.leaf 4162 4029)) (.fork 11 451 (.fork 5 386 (.fork 2 4128 (.fork 3 4128 (.fork 10 4128 (.fork 11 5120 (.fork 9 5617 (.fork 2 2048 (.fork 5 1040 (.fork 8 1040 (.fork 12 1040 (.fork 3 64 (.fork 4 4096 (.fork 10 64 (.leaf 3078 5113) (.leaf 1094 2584)) (.leaf 5142 3049)) (.leaf 5174 969)) (.fork 12 16 (.leaf 86 7720) (.leaf 3142 4664))) (.fork 12 1040 (.fork 8 16 (.leaf 86 8105) (.leaf 3142 5049)) (.fork 8 16 (.leaf 86 8105) (.leaf 3142 5049)))) (.fork 8 1040 (.fork 12 1040 (.fork 5 16 (.leaf 86 3624) (.leaf 3142 568)) (.fork 5 16 (.leaf 86 3624) (.leaf 3142 568))) (.fork 12 1040 (.fork 5 16 (.leaf 86 3624) (.leaf 3142 568)) (.fork 5 16 (.leaf 86 3624) (.leaf 3142 568))))) (.leaf 2054 6137)) (.leaf 2062 6129)) (.fork 5 21 (.fork 9 3120 (.fork 2 80 (.fork 11 1024 (.leaf 6214 1592) (.leaf 3138 5053)) (.leaf 86 3624)) (.leaf 78 3632)) (.leaf 7234 957))) (.leaf 2130 6053)) (.leaf 2130 6061)) (.leaf 2130 5029)) (.fork 5 2 (.fork 2 4128 (.fork 3 4128 (.fork 10 4128 (.fork 11 5120 (.fork 9 5617 (.fork 5 128 (.leaf 2338 5853) (.leaf 2210 5981)) (.leaf 2062 6129)) (.leaf 7234 957)) (.leaf 2130 6053)) (.leaf 2130 6061)) (.leaf 2130 5029)) (.leaf 2082 6109))) (.leaf 2499 5692))) (.leaf 6179 2012)) (.leaf 6242 1933)) (.fork 3 483 (.fork 11 451 (.fork 2 6176 (.fork 5 1410 (.fork 10 6176 (.fork 8 1040 (.fork 9 481 (.fork 11 5120 (.fork 9 5136 (.fork 6 2080 (.fork 12 1040 (.fork 4 2048 (.leaf 5142 3049) (.leaf 1094 2584)) (.fork 4 2048 (.leaf 5142 3049) (.leaf 1094 2584))) (.fork 12 1040 (.fork 4 2048 (.leaf 5142 3049) (.leaf 1094 2584)) (.fork 4 2048 (.leaf 5142 3049) (.leaf 1094 2584)))) (.leaf 2062 6129)) (.fork 12 1040 (.fork 9 3088 (.fork 4 2048 (.leaf 5142 3049) (.leaf 1094 2584)) (.leaf 4110 4081)) (.fork 2 16 (.leaf 70 7736) (.leaf 7242 949)))) (.leaf 7190 993)) (.fork 11 5120 (.fork 9 5617 (.fork 6 2080 (.fork 12 1040 (.fork 4 2048 (.leaf 2154 6037) (.leaf 1094 2584)) (.fork 4 2048 (.leaf 2154 6037) (.leaf 1094 2584))) (.fork 12 1040 (.fork 4 2048 (.leaf 5142 2664) (.leaf 1094 2584)) (.fork 4 2048 (.leaf 5142 2664) (.leaf 1094 2584)))) (.leaf 2062 6129)) (.fork 12 1040 (.fork 9 3569 (.fork 2 16 (.leaf 70 8121) (.leaf 7242 949)) (.leaf 4110 4081)) (.fork 2 16 (.leaf 70 8121) (.leaf 7242 949))))) (.leaf 90 8101)) (.fork 5 130 (.leaf 3370 4821) (.leaf 2218 5973))) (.leaf 90 7077)) (.leaf 2507 5684)) (.leaf 491 7700))))) (.leaf 7270 536)) (.leaf 1110 2568)) (.leaf 6262 1544)) (.fork 0 1108 (.fork 12 2 (.fork 3 1536 (.fork 11 520 (.fork 12 128 (.leaf 6442 1749) (.leaf 6314 1877)) (.leaf 1110 2568)) (.leaf 6262 1544)) (.leaf 6186 2005)) (.leaf 6570 1621))) (.fork 11 1932 (.fork 3 1924 (.fork 12 1428 (.fork 9 1489 (.fork 2 6176 (.fork 4 2056 (.fork 6 2088 (.fork 5 1411 (.fork 0 1088 (.fork 3 4160 (.fork 8 1088 (.fork 10 96 (.leaf 7206 985) (.leaf 1126 7065)) (.fork 11 4160 (.fork 9 4128 (.fork 1 1 (.leaf 4130 4061) (.leaf 259 7932)) (.leaf 3343 4720)) (.leaf 1078 6728))) (.leaf 1078 4680)) (.fork 3 4160 (.fork 8 1088 (.fork 10 96 (.leaf 7206 985) (.leaf 1126 7065)) (.fork 11 4160 (.fork 9 4128 (.fork 0 64 (.leaf 86 7721) (.leaf 5142 2665)) (.leaf 3343 4720)) (.leaf 1078 6728))) (.leaf 1078 4680))) (.leaf 3499 4692)) (.leaf 5142 2664)) (.leaf 4387 3740)) (.leaf 6182 2009)) (.leaf 6190 2001)) (.fork 12 20 (.fork 12 128 (.leaf 227 7964) (.leaf 355 7836)) (.leaf 355 7836))) (.fork 12 1428 (.fork 9 1489 (.fork 3 132 (.leaf 4259 1804) (.leaf 4387 1676)) (.leaf 6190 2001)) (.fork 3 132 (.leaf 4259 1804) (.leaf 4387 1676)))) (.fork 11 140 (.leaf 4259 3852) (.leaf 4387 3724)))) (.leaf 1110 2600)) (.leaf 1110 6696)) (.fork 2 3 (.fork 1 9 (.leaf 6242 901) (.fork 0 1106 (.fork 12 2600 (.fork 5 2568 (.fork 2 128 (.leaf 6315 772) (.leaf 134 8057)) (.leaf 1110 2600)) (.leaf 1110 6696)) (.leaf 1115 900))) (.leaf 263 7800))) (.fork 10 7 (.fork 2 899 (.fork 1 9 (.leaf 6242 1925) (.fork 12 2600 (.fork 0 82 (.fork 5 2568 (.fork 10 128 (.leaf 6315 1796) (.leaf 1158 6776)) (.leaf 1110 2600)) (.leaf 91 1924)) (.leaf 1110 6696))) (.fork 1 9 (.leaf 6242 1925) (.fork 2 3 (.fork 0 1106 (.fork 12 2600 (.fork 5 2568 (.fork 2 128 (.leaf 6315 772) (.leaf 134 8057)) (.leaf 1110 2600)) (.leaf 1110 6696)) (.leaf 1115 900)) (.leaf 263 7800)))) (.leaf 1287 6776))) (.fork 4 7 (.fork 10 903 (.fork 2 899 (.fork 1 9 (.leaf 6242 1949) (.fork 12 2600 (.fork 4 384 (.leaf 6443 1684) (.leaf 1430 6760)) (.leaf 1110 6696))) (.fork 1 9 (.leaf 6242 1949) (.fork 2 3 (.fork 0 1106 (.fork 12 2600 (.fork 4 384 (.leaf 6443 1684) (.leaf 1430 6760)) (.leaf 1110 6696)) (.leaf 1115 900)) (.leaf 263 7800)))) (.fork 10 7 (.fork 2 899 (.fork 1 9 (.leaf 6242 1949) (.fork 12 2600 (.fork 4 384 (.leaf 6443 1684) (.leaf 1430 6760)) (.leaf 1110 6696))) (.fork 1 9 (.leaf 6242 1949) (.fork 2 3 (.fork 0 1106 (.fork 12 2600 (.fork 4 384 (.leaf 6443 1684) (.leaf 1430 6760)) (.leaf 1110 6696)) (.leaf 1115 900)) (.leaf 263 7800)))) (.leaf 1287 6776))) (.leaf 1303 6760))) (.fork 6 148 (.leaf 6315 1876) (.leaf 6443 1748))) (.fork 12 2604 (.fork 1 80 (.fork 5 2572 (.fork 2 642 (.fork 3 1540 (.fork 11 524 (.fork 1 128 (.leaf 1362 6829) (.leaf 130 8061)) (.leaf 1490 2572)) (.fork 11 524 (.fork 1 128 (.leaf 1362 6829) (.leaf 130 8061)) (.leaf 1490 2572))) (.fork 11 524 (.fork 1 128 (.leaf 1362 6829) (.leaf 130 8061)) (.leaf 1490 2572))) (.leaf 1490 2604)) (.leaf 82 8109)) (.leaf 1490 6700))) (.leaf 1110 6697)) (.leaf 1110 7081))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : valid cert initial = true := by decide +kernel

end PEqualNP.Outside.L_lib_30238

open PEqualNP.Outside.L_lib_30238 in
theorem PEqualNP.Outside.L_lib_30238 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  classical
  have extra (i : V) : ∃ j : V, j.val ∈ M.getD i.val [] ∧ initial i j = true := by
    obtain ⟨_, hn, hc⟩ := h i.val i.isLt
    by_cases hb3 : 3 ≤ (base.getD i.val []).toFinset.card
    · obtain ⟨w, hw⟩ : (M.getD i.val []).toFinset.Nonempty := Finset.card_pos.mp (by omega)
      rw [List.mem_toFinset] at hw
      obtain ⟨hlt, hwv⟩ := hn w hw
      exact ⟨⟨w, hlt⟩, hw, decide_eq_true ⟨fun eq => hwv (congrArg Fin.val eq.symm), Or.inr hb3⟩⟩
    · have ns : ¬ (M.getD i.val []).toFinset ⊆ (base.getD i.val []).toFinset := by
        intro hs
        have := Finset.card_le_card hs
        omega
      obtain ⟨w, hw, hx⟩ := Finset.not_subset.mp ns
      simp only [List.mem_toFinset] at hw hx
      obtain ⟨hlt, hne⟩ := hn w hw
      exact ⟨⟨w, hlt⟩, hw, decide_eq_true ⟨fun eq => hne (congrArg Fin.val eq.symm), Or.inl hx⟩⟩
  choose e hem hei using extra
  obtain ⟨A, B, ha, hb, hdis, hA, hB⟩ := sound cert e initial hei checked
  choose f hf hfA using hA
  choose g hg hgB using hB
  have edge (k : V → V) (hk : ∀ i, (k i).val ∈ base.getD i.val [] ∨ k i = e i) (i : V) :
      (k i).val ∈ M.getD i.val [] := by
    rcases hk i with hb' | he
    · exact (h i.val i.isLt).1 _ hb'
    · rw [he]
      exact hem i
  have stay (k : V → V) (S : ℕ) (hk : ∀ i, mem S i = true → mem S (k i) = true) (s : V)
      (hs : mem S s = true) (n : ℕ) : mem S (k^[n] s) = true := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hk _ ih
  refine ⟨fun n => (f^[n] 1).val, fun n => (g^[n] 9).val, rfl, rfl, ?_, ?_⟩
  · intro n
    dsimp only
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨edge f hf _, edge g hg _⟩
  · intro n m he
    have hx : f^[n] 1 = g^[m] 9 := Fin.ext he
    have hm := stay g B hgB _ hb m
    rw [← hx] at hm
    exact hdis _ ⟨stay f A hfA _ ha n, hm⟩
