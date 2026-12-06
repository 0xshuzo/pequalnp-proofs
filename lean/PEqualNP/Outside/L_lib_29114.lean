import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29114

def NN : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [0, 6], [0, 15], [0, 1]]

def D0 : List ℕ := [65404, 64505, 65507, 65479, 63439, 57247, 49086, 65149, 64763, 65017, 64499, 59359, 61343, 57278, 16382, 32764]

def gok (D : List ℕ) (X v : ℕ) : Bool :=
  (NN.getD v []).any (fun w => decide (w < 16) && X.testBit w) || (D.getD v 0 &&& X == D.getD v 0)

def sideOK (D : List ℕ) (X : ℕ) : Bool :=
  (List.range 16).all (fun v => !X.testBit v || gok D X v)

def leafOK (D : List ℕ) (A B : ℕ) : Bool :=
  A.testBit 7 && B.testBit 8 && (A &&& B == 0) && sideOK D A && sideOK D B

inductive T where
  | leaf (A B : ℕ)
  | empty (v : ℕ)
  | split (v X : ℕ) (l r : T)

def check : List ℕ → T → Bool
  | D, .leaf A B => leafOK D A B
  | D, .empty v => decide (v < 16) && D.getD v 0 == 0
  | D, .split v X l r =>
      check (D.set v (D.getD v 0 &&& X)) l &&
      check (D.set v (D.getD v 0 ^^^ (D.getD v 0 &&& X))) r

def Sep (M : List (List ℕ)) : Prop := ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def Inv (M : List (List ℕ)) (D : List ℕ) : Prop :=
  ∀ v, v < 16 → ∃ w, w < 16 ∧ (D.getD v 0).testBit w = true ∧ w ∈ M.getD v []

theorem walkP (M : List (List ℕ)) (P : ℕ → Prop) (a : ℕ) (ha : P a)
    (hA : ∀ v, P v → ∃ w, P w ∧ w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) ∧ ∀ i, P (p i) := by
  choose f hf1 hf2 using hA
  let g : {v // P v} → {v // P v} := fun x => ⟨f x.1 x.2, hf1 x.1 x.2⟩
  refine ⟨fun i => (g^[i] ⟨a, ha⟩).1, rfl, ?_, fun i => (g^[i] ⟨a, ha⟩).2⟩
  intro i
  show (g^[i+1] ⟨a, ha⟩).1 ∈ _
  rw [Function.iterate_succ_apply']
  exact hf2 _ _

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

theorem closed_of_side (M : List (List ℕ)) (D : List ℕ)
    (hN : ∀ v, v < 16 → ∀ w ∈ NN.getD v [], w ∈ M.getD v []) (hI : Inv M D) (X : ℕ)
    (h : sideOK D X = true) :
    ∀ v, (v < 16 ∧ X.testBit v = true) →
      ∃ w, (w < 16 ∧ X.testBit w = true) ∧ w ∈ M.getD v [] := by
  rintro v ⟨hv, hXv⟩
  simp only [sideOK, List.all_eq_true, List.mem_range] at h
  have hg := h v hv
  rw [hXv] at hg
  simp only [Bool.not_true, Bool.false_or, gok, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  rcases hg with ⟨w, hw, hw16, hwX⟩ | hall
  · exact ⟨w, ⟨hw16, hwX⟩, hN v hv w hw⟩
  · obtain ⟨w, hw16, hw, hwM⟩ := hI v hv
    refine ⟨w, ⟨hw16, ?_⟩, hwM⟩
    have := congrArg (fun m => Nat.testBit m w) hall
    simp only [Nat.testBit_land, hw, Bool.true_and] at this
    exact this

theorem getD_set' (D : List ℕ) (v u : ℕ) (l : ℕ) (hu : u ≠ v) :
    (D.set v l).getD u 0 = D.getD u 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [ite_eq_right (Ne.symm hu)]

theorem getD_set_self (D : List ℕ) (v : ℕ) (l : ℕ) (hv : v < D.length) :
    (D.set v l).getD v 0 = l := by
  simp [List.getD_eq_getElem?_getD, hv]

theorem inv_split (M : List (List ℕ)) (D : List ℕ) (hI : Inv M D) (v X : ℕ) :
    Inv M (D.set v (D.getD v 0 &&& X)) ∨
    Inv M (D.set v (D.getD v 0 ^^^ (D.getD v 0 &&& X))) := by
  by_cases hv : v < 16
  · obtain ⟨w, hw16, hw, hwM⟩ := hI v hv
    have hlen : v < D.length := by
      by_contra hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hw
      simp at hw
    by_cases hx : X.testBit w = true
    · left
      intro u hu
      by_cases huv : u = v
      · subst huv
        rw [getD_set_self D u _ hlen]
        exact ⟨w, hw16, by rw [Nat.testBit_land, hw, hx]; rfl, hwM⟩
      · rw [getD_set' D v u _ huv]; exact hI u hu
    · right
      have hx' : X.testBit w = false := by simpa using hx
      intro u hu
      by_cases huv : u = v
      · subst huv
        rw [getD_set_self D u _ hlen]
        exact ⟨w, hw16, by rw [Nat.testBit_xor, Nat.testBit_land, hw, hx']; rfl, hwM⟩
      · rw [getD_set' D v u _ huv]; exact hI u hu
  · left
    intro u hu
    have huv : u ≠ v := by omega
    rw [getD_set' D v u _ huv]; exact hI u hu

theorem sound (M : List (List ℕ))
    (hN : ∀ v, v < 16 → ∀ w ∈ NN.getD v [], w ∈ M.getD v []) :
    ∀ (t : T) (D : List ℕ), check D t = true → Inv M D → Sep M
  | .leaf A B, D, h, hI => by
      simp only [check, leafOK, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨h0, h20⟩, hd⟩, hA⟩, hB⟩ := h
      have cA := closed_of_side M D hN hI A hA
      have cB := closed_of_side M D hN hI B hB
      obtain ⟨p, hp0, hp1, hp2⟩ :=
        walkP M (fun v => v < 16 ∧ A.testBit v = true) 7 ⟨by norm_num, h0⟩ (fun v hv => cA v hv)
      obtain ⟨q, hq0, hq1, hq2⟩ :=
        walkP M (fun v => v < 16 ∧ B.testBit v = true) 8 ⟨by norm_num, h20⟩ (fun v hv => cB v hv)
      refine ⟨p, q, hp0, hq0, fun i => ⟨hp1 i, hq1 i⟩, ?_⟩
      intro i j hij
      have h1 := (hp2 i).2
      have h2 := (hq2 j).2
      rw [hij] at h1
      have := congrArg (fun m => Nat.testBit m (q j)) hd
      simp [h1, h2] at this
  | .empty v, D, h, hI => by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨w, -, hw, -⟩ := hI v h.1
      rw [h.2, Nat.zero_testBit] at hw
      cases hw
  | .split v X l r, D, h, hI => by
      simp only [check, Bool.and_eq_true] at h
      rcases inv_split M D hI v X with h1 | h1
      · exact sound M hN l _ h.1 h1
      · exact sound M hN r _ h.2 h1

theorem nn_len : ∀ v, v < 16 → (NN.getD v []).length = 2 := by decide +kernel

theorem d0ok_b : (List.range 16).all (fun v => (List.range 16).all (fun w =>
    w == v || (NN.getD v []).contains w || (D0.getD v 0).testBit w)) = true := by decide +kernel

theorem d0ok (v : ℕ) (hv : v < 16) (w : ℕ) (hw : w < 16) (hne : w ≠ v) (hn : w ∉ NN.getD v []) :
    (D0.getD v 0).testBit w = true := by
  have h := d0ok_b
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h v hv w hw
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h'
  rcases h' with (h1 | h1) | h1
  · exact absurd h1 hne
  · exact absurd h1 hn
  · exact h1

theorem inv0 (M : List (List ℕ))
    (hcard : ∀ v, v < 16 → 3 ≤ (M.getD v []).toFinset.card)
    (hrange : ∀ v, v < 16 → ∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) : Inv M D0 := by
  intro v hv
  obtain ⟨w, hwM, hwN⟩ := extra (M.getD v []) (NN.getD v []) (nn_len v hv) (hcard v hv)
  obtain ⟨h16, hne⟩ := hrange v hv w hwM
  exact ⟨w, h16, d0ok v hv w h16 hne hwN, hwM⟩

theorem split_ok (D D1 D2 : List ℕ) (v x : ℕ) (l r : T)
    (h1 : D.set v (D.getD v 0 &&& x) = D1)
    (h2 : D.set v (D.getD v 0 ^^^ (D.getD v 0 &&& x)) = D2)
    (hl : check D1 l = true) (hr : check D2 r = true) : check D (.split v x l r) = true := by
  simp only [check, h1, h2, hl, hr, Bool.and_self]

def D1 : List ℕ := [65404, 64505, 65507, 65479, 63439, 57247, 49086, 65149, 64763, 256, 64499, 59359, 61343, 57278, 16382, 32764]
def c1 : T :=
(.leaf 255 768)
theorem ok1 : check D1 c1 = true := by decide +kernel

def D3 : List ℕ := [65404, 64505, 768, 65479, 63439, 57247, 49086, 65149, 64763, 64761, 64499, 59359, 61343, 57278, 16382, 32764]
def c3 : T :=
(.leaf 1275 772)
theorem ok3 : check D3 c3 = true := by decide +kernel

def D5 : List ℕ := [65404, 64505, 64739, 65479, 63439, 57247, 49086, 65149, 64763, 64761, 64499, 59359, 2836, 57278, 16382, 32764]
def c5 : T :=
(.leaf 1259 6932)
theorem ok5 : check D5 c5 = true := by decide +kernel

def D7 : List ℕ := [65404, 64505, 64739, 65479, 63439, 57247, 49086, 65149, 64763, 64761, 64499, 788, 58507, 57278, 16382, 32764]
def c7 : T :=
(.leaf 1259 2836)
theorem ok7 : check D7 c7 = true := by decide +kernel

def D9 : List ℕ := [65404, 64505, 64739, 65479, 772, 57247, 49086, 65149, 64763, 64761, 64499, 58571, 58507, 57278, 16382, 32764]
def c9 : T :=
(.leaf 1259 788)
theorem ok9 : check D9 c9 = true := by decide +kernel

def D11 : List ℕ := [65404, 64505, 64739, 65479, 62667, 57247, 49086, 65149, 64763, 64761, 64499, 58571, 58507, 57278, 16382, 23380]
def c11 : T :=
(.leaf 9387 56148)
theorem ok11 : check D11 c11 = true := by decide +kernel

def D13 : List ℕ := [65404, 64505, 64739, 65479, 62667, 57247, 49086, 65149, 64763, 64761, 64499, 58571, 58507, 57278, 6996, 9384]
def c13 : T :=
(.leaf 9387 23380)
theorem ok13 : check D13 c13 = true := by decide +kernel

def D15 : List ℕ := [65404, 64505, 64739, 65479, 62667, 57247, 6932, 65149, 64763, 64761, 64499, 58571, 58507, 57278, 9386, 9384]
def c15 : T :=
(.leaf 9387 6996)
theorem ok15 : check D15 c15 = true := by decide +kernel

def D17 : List ℕ := [65404, 128, 64739, 65479, 62667, 57247, 42154, 65149, 64763, 64761, 64499, 58571, 58507, 57278, 9386, 9384]
def c17 : T :=
(.leaf 130 65405)
theorem ok17 : check D17 c17 = true := by decide +kernel

def D19 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 8193, 64763, 64761, 64499, 58571, 58507, 57278, 9386, 9384]
def c19 : T :=
(.leaf 8321 57214)
theorem ok19 : check D19 c19 = true := by decide +kernel

def D21 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 1064, 64763, 64761, 64499, 58571, 58507, 57278, 9386, 9384]
def c21 : T :=
(.leaf 9385 56150)
theorem ok21 : check D21 c21 = true := by decide +kernel

def D23 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 55892, 64763, 1024, 64499, 58571, 58507, 57278, 9386, 9384]
def c23 : T :=
(.split 10 1792
(.leaf 255 1792)
(.split 3 1800
(.leaf 247 1800)
(.split 13 10024
(.leaf 6359 10024)
(.split 5 1832
(.leaf 6359 1832)
(.split 0 10025
(.leaf 55510 10025)
(.split 13 9898
(.leaf 9386 56149)
(.split 5 1706
(.leaf 1194 64341)
(.split 3 1674
(.leaf 1162 64373)
(.split 3 780
(.leaf 64755 780)
(.split 5 820
(.leaf 64715 820)
(.split 10 1666
(.leaf 1154 64381)
(.split 1 642
(.leaf 642 64893)
(.split 7 193
(.leaf 193 65342)
(.split 7 9897
(.leaf 9897 55638)
(.split 1 770
(.leaf 55541 770)
(.split 2 1796
(.leaf 63739 1796)
(.split 4 1816
(.leaf 63719 1816)
(.split 5 3880
(.leaf 61655 3880)
(.split 1 771
(.leaf 64764 771)
(.split 1 835
(.leaf 64700 835)
(.split 15 55508
(.leaf 55508 10027)
(.split 13 59176
(.leaf 6359 59176)
(.split 12 6295
(.leaf 6295 59240)
(.split 11 2199
(.leaf 2199 63336)
(.split 4 151
(.leaf 151 65384)
(.split 2 135
(.leaf 135 65400)
(.split 12 15124
(.leaf 1259 15124)
(.split 3 50891
(.leaf 50379 15156)
(.split 6 884
(.leaf 64651 884)
(.split 10 50883
(.leaf 50371 15164)
(.split 1 49859
(.leaf 49282 16188)
(.split 7 49345
(.leaf 49281 16190)
(.split 5 50986
(.leaf 6357 50986)
(.split 3 59210
(.leaf 6325 59210)
(.split 15 57096
(.leaf 247 57096)
(.split 12 7944
(.leaf 247 7944)
(.split 14 24392
(.leaf 8375 24392)
(.split 6 8008
(.leaf 8375 8008)
(.split 0 10089
(.leaf 55446 10089)
(.split 6 10088
(.leaf 55446 10088)
(.split 0 26409
(.leaf 39126 26409)
(.split 15 64276
(.leaf 1259 64276)
(.split 11 10391
(.leaf 10391 55144)
(.split 4 8343
(.leaf 8343 57192)
(.split 0 12073
(.leaf 53462 12073)
(.split 13 12072
(.leaf 53462 12072)
(.split 2 8327
(.leaf 8327 57208)
(.split 12 39701
(.leaf 25834 39701)
(.split 0 32521
(.leaf 33014 32521)
(.split 6 42856
(.leaf 22679 42856)
(.leaf 1258 64277)))))))))))))))))))))))))))))))))))))))))))))))))))
theorem ok23 : check D23 c23 = true := by decide +kernel

def D25 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 55892, 64763, 8192, 64499, 58571, 58507, 57278, 9386, 9384]
def c25 : T :=
(.split 13 8960
(.leaf 255 8960)
(.split 0 8961
(.leaf 49406 8961)
(.split 13 8992
(.leaf 6367 8992)
(.split 0 8993
(.leaf 55518 8993)
(.split 13 10024
(.leaf 6359 10024)
(.split 0 10025
(.leaf 55510 10025)
(.split 13 9898
(.leaf 9386 56149)
(.split 5 1706
(.leaf 1706 63829)
(.split 3 1674
(.leaf 1674 63861)
(.split 10 1666
(.leaf 1666 63869)
(.split 1 642
(.leaf 642 64893)
(.split 7 193
(.leaf 193 65342)
(.split 7 8833
(.leaf 8833 56702)
(.split 3 1802
(.leaf 55541 1802)
(.split 10 1794
(.leaf 55541 1794)
(.split 3 780
(.leaf 64755 780)
(.split 5 820
(.leaf 64715 820)
(.split 6 9024
(.leaf 55487 9024)
(.split 0 25345
(.leaf 34046 25345)
(.split 13 26282
(.leaf 25770 39765)
(.split 1 770
(.leaf 55541 770)
(.split 2 1796
(.leaf 63739 1796)
(.split 1 771
(.leaf 64764 771)
(.split 1 835
(.leaf 64700 835)
(.split 15 55508
(.leaf 55508 10027)
(.split 13 59176
(.leaf 6359 59176)
(.split 12 6295
(.leaf 6295 59240)
(.split 11 2199
(.leaf 2199 63336)
(.split 4 151
(.leaf 151 65384)
(.split 2 135
(.leaf 135 65400)
(.split 12 15124
(.leaf 1259 15124)
(.split 0 9057
(.leaf 56478 9057)
(.split 6 9056
(.leaf 56478 9056)
(.split 12 39701
(.leaf 25834 39701)
(.split 3 50891
(.leaf 50379 15156)
(.split 10 50883
(.leaf 50371 15164)
(.split 1 49859
(.leaf 49282 16188)
(.split 7 49345
(.leaf 49281 16190)
(.split 5 50986
(.leaf 6357 50986)
(.split 15 58176
(.leaf 6335 58176)
(.split 14 25408
(.leaf 6335 25408)
(.split 0 41729
(.leaf 17662 41729)
(.split 12 31509
(.leaf 34026 31509)
(.split 15 58208
(.leaf 7326 58208)
(.split 14 25440
(.leaf 7326 25440)
(.split 13 65288
(.leaf 247 65288)
(.split 0 16137
(.leaf 49398 16137)
(.split 3 59208
(.leaf 6327 59208)
(.leaf 7306 58229)))))))))))))))))))))))))))))))))))))))))))))))))
theorem ok25 : check D25 c25 = true := by decide +kernel

def D27 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 55892, 1024, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c27 : T :=
(.split 10 1280
(.leaf 255 1280)
(.split 3 1288
(.leaf 247 1288)
(.split 13 9512
(.leaf 6359 9512)
(.split 5 1320
(.leaf 6359 1320)
(.split 0 9513
(.leaf 55510 9513)
(.split 13 9386
(.leaf 9386 56149)
(.split 5 1194
(.leaf 1194 64341)
(.split 3 1162
(.leaf 1162 64373)
(.split 3 268
(.leaf 65267 268)
(.split 5 308
(.leaf 65227 308)
(.split 10 1154
(.leaf 1154 64381)
(.split 15 56020
(.leaf 56020 9515)
(.split 13 58664
(.leaf 6359 58664)
(.split 12 6807
(.leaf 6295 58728)
(.split 11 2711
(.leaf 2199 62824)
(.split 4 663
(.leaf 151 64872)
(.split 2 647
(.leaf 135 64888)
(.split 12 15124
(.leaf 1259 15124)
(.split 3 50379
(.leaf 50379 15156)
(.split 6 372
(.leaf 65163 372)
(.split 10 50371
(.leaf 50371 15164)
(.split 1 643
(.leaf 643 64892)
(.split 1 49347
(.leaf 49346 16188)
(.split 7 49345
(.leaf 49345 16190)
(.split 5 50474
(.leaf 6869 50474)
(.split 3 58698
(.leaf 6837 58698)
(.split 13 8500
(.leaf 7883 8500)
(.split 0 8501
(.leaf 57034 8501)
(.split 0 8565
(.leaf 56970 8565)
(.split 6 8564
(.leaf 56970 8564)
(.split 0 24885
(.leaf 40650 24885)
(.split 12 39701
(.leaf 25834 39701)
(.split 10 58690
(.leaf 6837 58690)
(.split 14 23252
(.leaf 23252 42283)
(.split 6 6868
(.leaf 6868 58667)
(.split 12 31381
(.leaf 23189 42346)
(.split 9 16136
(.leaf 247 16136)
(.split 3 7432
(.leaf 247 7432)
(.split 2 58087
(.leaf 57574 7448)
(.split 0 63861
(.leaf 1674 63861)
(.split 9 8961
(.leaf 49406 8961)
(.split 9 33537
(.leaf 25854 33537)
(.split 9 25345
(.leaf 34046 25345)
(.split 9 8993
(.leaf 55518 8993)
(.split 9 58209
(.leaf 7326 58209)
(.split 9 9017
(.leaf 56518 9017)
(.split 11 11029
(.leaf 50410 11029)
(.split 2 13093
(.leaf 52442 13093)
(.split 4 8981
(.leaf 50410 8981)
(.split 2 11045
(.leaf 54490 11045)
(.split 11 35605
(.leaf 25834 35605)
(.split 4 33557
(.leaf 25834 33557)
(.split 11 27413
(.leaf 34026 27413)
(.split 4 25365
(.leaf 34026 25365)
(.split 15 63860
(.leaf 1674 63860)
(.split 14 31092
(.leaf 1674 31092)
(.split 13 14644
(.leaf 1674 14644)
(.split 5 6452
(.leaf 1674 6452)
(.split 10 64755
(.leaf 7411 8972)
(.split 15 63868
(.leaf 1666 63868)
(.split 14 31100
(.leaf 1666 31100)
(.split 6 14716
(.leaf 1666 14716)
(.split 12 6428
(.leaf 1666 6428)
(.split 11 2332
(.leaf 1666 2332)
(.split 4 284
(.leaf 1666 284)
(.split 1 64251
(.leaf 14523 51012)
(.split 7 64765
(.leaf 6389 59146)
(.leaf 640 64895))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem ok27 : check D27 c27 = true := by decide +kernel

def D29 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 55892, 8192, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c29 : T :=
(.split 13 8448
(.leaf 255 8448)
(.split 0 8449
(.leaf 49406 8449)
(.split 13 8480
(.leaf 6367 8480)
(.split 0 8481
(.leaf 55518 8481)
(.split 13 9512
(.leaf 6359 9512)
(.split 0 9513
(.leaf 55510 9513)
(.split 13 9386
(.leaf 9386 56149)
(.split 5 1194
(.leaf 1194 64341)
(.split 3 1162
(.leaf 1162 64373)
(.split 10 1154
(.leaf 1154 64381)
(.split 15 56020
(.leaf 56020 9515)
(.split 13 58664
(.leaf 6359 58664)
(.split 12 6807
(.leaf 6295 58728)
(.split 11 2711
(.leaf 2199 62824)
(.split 4 663
(.leaf 151 64872)
(.split 2 647
(.leaf 135 64888)
(.split 12 15124
(.leaf 1259 15124)
(.split 0 8545
(.leaf 56478 8545)
(.split 6 8544
(.leaf 56478 8544)
(.split 0 24833
(.leaf 34046 24833)
(.split 12 39701
(.leaf 25834 39701)
(.split 3 50379
(.leaf 50379 15156)
(.split 10 50371
(.leaf 50371 15164)
(.split 1 643
(.leaf 643 64892)
(.split 1 49347
(.leaf 49346 16188)
(.split 7 49345
(.leaf 49345 16190)
(.split 14 23252
(.leaf 23252 42283)
(.split 6 6868
(.leaf 6868 58667)
(.split 12 23189
(.leaf 23189 42346)
(.split 0 57697
(.leaf 7326 57697)
(.split 15 57696
(.leaf 7326 57696)
(.split 14 24928
(.leaf 7326 24928)
(.split 5 50346
(.leaf 50346 15189)
(.split 3 58570
(.leaf 25802 39733)
(.split 10 58562
(.leaf 58562 6973)
(.split 1 57587
(.leaf 8371 57164)
(.split 1 8451
(.leaf 57084 8451)
(.split 2 1796
(.leaf 6395 1796)
(.split 4 1812
(.leaf 6379 1812)
(.split 7 57585
(.leaf 241 57102)
(.split 11 10496
(.split 13 10496
(.leaf 255 10496)
(.split 0 10497
(.leaf 49406 10497)
(.split 13 10512
(.leaf 239 10512)
(.split 0 10513
(.leaf 49390 10513)
(.split 9 55144
(.leaf 10391 55144)
(.split 4 1178
(.leaf 1178 64357)
(.split 13 11028
(.leaf 1259 11028)
(.split 4 50911
(.leaf 49374 14624)
(.split 3 50895
(.leaf 654 14640)
(.leaf 247 64776))))))))))
(.split 0 12577
(.leaf 52446 12577)
(.split 13 12576
(.leaf 52446 12576)
(.split 11 43797
(.leaf 17642 43797)
(.split 11 27413
(.leaf 34026 27413)
(.split 3 54410
(.leaf 5258 60277)
(.split 10 54467
(.leaf 5315 11068)
(.split 1 12963
(.leaf 12451 53084)
(.split 7 12449
(.leaf 12449 53086)
(.split 0 8961
(.split 9 8961
(.leaf 49406 8961)
(.split 9 41729
(.leaf 17662 41729)
(.split 9 25345
(.leaf 34046 25345)
(.split 9 8993
(.leaf 55518 8993)
(.split 9 58209
(.leaf 7326 58209)
(.split 9 45857
(.leaf 19678 45857)
(.split 9 10025
(.leaf 55510 10025)
(.split 2 41733
(.leaf 17658 41733)
(.split 2 25349
(.leaf 34042 25349)
(.split 2 58213
(.leaf 7322 58213)
(.split 13 58680
(.leaf 6343 58680)
(.split 9 10041
(.leaf 55494 10041)
(.split 5 50362
(.leaf 1210 64325)
(.split 2 45861
(.leaf 19674 45861)
(.split 5 2727
(.leaf 2727 62808)
(.split 5 2853
(.leaf 62682 2853)
(.split 3 60744
(.leaf 4278 60744)
(.split 13 14640
(.leaf 654 14640)
(.split 4 58712
(.leaf 6310 58712)
(.leaf 5274 60261))))))))))))))))))))
(.split 13 59050
(.leaf 9898 55637)
(.split 5 50858
(.leaf 1706 63829)
(.split 3 54922
(.leaf 1674 63861)
(.split 10 50818
(.leaf 1666 63869)
(.split 0 63809
(.split 5 50878
(.leaf 190 63809)
(.split 4 55006
(.leaf 53470 10529)
(.split 9 6945
(.leaf 57566 6945)
(.split 9 39713
(.leaf 25822 39713)
(.split 9 23329
(.leaf 42206 23329)
(.split 13 8464
(.leaf 239 8464)
(.split 3 54990
(.leaf 142 64881)
(.leaf 49398 15625))))))))
(.split 4 41749
(.leaf 17642 41749)
(.split 13 10528
(.leaf 20703 10528)
(.split 4 25365
(.leaf 34026 25365)
(.split 3 56970
(.leaf 7306 58229)
(.split 10 65267
(.leaf 3315 780)
(.split 1 64243
(.leaf 2275 55052)
(.split 12 16148
(.leaf 235 16148)
(.leaf 6812 58723)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem ok29 : check D29 c29 = true := by decide +kernel

def D31 : List ℕ := [8960, 64377, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c31 : T :=
(.split 9 8961
(.leaf 49406 8961)
(.split 9 8993
(.leaf 55518 8993)
(.split 9 10025
(.leaf 55510 10025)
(.split 2 8965
(.leaf 50426 8965)
(.split 2 8997
(.leaf 56538 8997)
(.split 9 9017
(.leaf 56518 9017)
(.split 12 15125
(.leaf 50410 15125)
(.split 9 9057
(.leaf 56478 9057)
(.split 2 9061
(.leaf 56474 9061)
(.split 11 11029
(.leaf 50410 11029)
(.split 9 13089
(.leaf 52446 13089)
(.split 2 13093
(.leaf 52442 13093)
(.split 4 8981
(.leaf 50410 8981)
(.split 9 11041
(.leaf 54494 11041)
(.split 2 11045
(.leaf 54490 11045)
(.split 5 50346
(.leaf 50346 15189)
(.split 3 56458
(.leaf 56458 9077)
(.split 3 56522
(.leaf 50378 15157)
(.split 10 50306
(.leaf 50306 15229)
(.split 10 56562
(.leaf 56562 8973)
(.split 1 55538
(.leaf 55538 9997)
(.split 0 8449
(.split 8 8449
(.leaf 49406 8449)
(.split 8 8481
(.leaf 55518 8481)
(.split 8 8545
(.leaf 56478 8545)
(.split 8 12577
(.leaf 52446 12577)
(.split 8 10529
(.leaf 54494 10529)
(.split 8 9513
(.leaf 55510 9513)
(.split 8 14713
(.leaf 50310 14713)
(.split 5 50858
(.leaf 1706 63829)
(.split 3 56970
(.leaf 1674 63861)
(.split 10 50818
(.leaf 1666 63869)
(.split 1 49794
(.leaf 642 64893)
(.split 0 33537
(.split 9 33537
(.leaf 25854 33537)
(.split 8 33025
(.leaf 25854 33025)
(.split 9 17153
(.leaf 42238 17153)
(.split 8 16641
(.leaf 42238 16641)
(.split 2 33541
(.leaf 25850 33541)
(.split 2 17157
(.leaf 42234 17157)
(.split 12 39701
(.leaf 25834 39701)
(.split 11 35605
(.leaf 25834 35605)
(.split 4 33557
(.leaf 25834 33557)
(.split 12 23317
(.leaf 42218 23317)
(.split 11 19221
(.leaf 42218 19221)
(.split 4 17173
(.leaf 42218 17173)
(.split 13 59050
(.leaf 59050 6485)
(.split 3 50891
(.leaf 1163 15156)
(.split 3 59082
(.leaf 58570 6965)
(.split 10 65267
(.leaf 9347 780)
(.split 1 64243
(.leaf 8323 1804)
(.split 8 1282
(.leaf 56021 1282)
(.split 7 63741
(.leaf 55509 1794)
(.leaf 640 64895))))))))))))))))))))
(.split 9 42753
(.split 14 23806
(.leaf 17662 41729)
(.split 6 7422
(.leaf 1278 58113)
(.split 5 7358
(.leaf 6334 59201)
(.split 12 7326
(.leaf 7326 58209)
(.split 11 3230
(.leaf 3230 62305)
(.split 4 1182
(.leaf 1182 64353)
(.split 3 1166
(.leaf 142 65393)
(.split 2 1158
(.leaf 1158 64377)
(.split 5 34475
(.leaf 1195 31572)
(.split 15 49952
(.leaf 6367 49952)
(.split 15 50984
(.leaf 6359 50984)
(.split 3 65227
(.leaf 9355 6964)
(.split 10 65267
(.leaf 9347 6972)
(.split 1 64243
(.leaf 8323 7996)
(.split 8 1322
(.leaf 56021 1322)
(.split 7 63741
(.leaf 55509 1834)
(.leaf 33409 32126)))))))))))))))))
(.split 8 42241
(.split 14 24318
(.leaf 17662 41217)
(.split 6 7934
(.leaf 1278 57601)
(.split 5 7870
(.leaf 6334 58689)
(.split 12 7838
(.leaf 7326 57697)
(.split 11 3742
(.leaf 3230 61793)
(.split 4 1694
(.leaf 1182 63841)
(.split 3 1678
(.leaf 142 64881)
(.split 2 1670
(.leaf 1158 63865)
(.split 5 34475
(.leaf 1195 31572)
(.split 15 49440
(.leaf 6367 49440)
(.split 15 50472
(.leaf 6359 50472)
(.split 3 65227
(.leaf 9355 6964)
(.split 10 65267
(.leaf 9347 6972)
(.split 1 64243
(.leaf 8323 7996)
(.split 7 63741
(.leaf 55509 1834)
(.leaf 765 56578))))))))))))))))
(.split 6 40190
(.split 9 25345
(.leaf 34046 25345)
(.split 8 24833
(.leaf 34046 24833)
(.split 2 25349
(.leaf 34042 25349)
(.split 12 31509
(.leaf 34026 31509)
(.split 11 27413
(.leaf 34026 27413)
(.split 4 25365
(.leaf 34026 25365)
(.split 7 640
(.leaf 640 64895)
(.split 13 10026
(.leaf 55509 10026)
(.split 5 1834
(.leaf 55509 1834)
(.split 3 1802
(.leaf 55509 1802)
(.split 10 1794
(.leaf 55509 1794)
(.split 15 56188
(.leaf 9347 56188)
(.split 14 23420
(.leaf 9347 23420)
(.split 6 7036
(.leaf 9347 7036)
(.split 5 6972
(.leaf 9347 6972)
(.split 15 64340
(.leaf 1195 64340)
(.leaf 56532 9003)))))))))))))))))
(.split 5 50859
(.leaf 1195 15188)
(.split 3 56971
(.leaf 1163 15220)
(.split 3 59083
(.leaf 9355 6964)
(.split 10 65267
(.leaf 9347 6972)
(.split 1 64243
(.leaf 8323 7996)
(.split 8 1282
(.leaf 56021 1282)
(.split 7 63741
(.leaf 55509 1794)
(.leaf 17025 48510)))))))))))))))))))))))
(.split 9 33537
(.leaf 25854 33537)
(.split 9 17153
(.leaf 42238 17153)
(.split 2 33541
(.leaf 25850 33541)
(.split 2 17157
(.leaf 42234 17157)
(.split 12 39701
(.leaf 25834 39701)
(.split 11 35605
(.leaf 25834 35605)
(.split 4 33557
(.leaf 25834 33557)
(.split 12 23317
(.leaf 42218 23317)
(.split 11 19221
(.leaf 42218 19221)
(.split 4 17173
(.leaf 42218 17173)
(.split 13 58538
(.leaf 58538 6997)
(.split 3 50379
(.leaf 1163 15156)
(.split 3 58570
(.leaf 58570 6965)
(.split 10 50371
(.leaf 1155 15164)
(.split 10 64755
(.leaf 9347 780)
(.split 1 49347
(.leaf 131 16188)
(.split 1 63731
(.leaf 8323 1804)
(.split 7 63741
(.leaf 55509 1794)
(.leaf 640 64895)))))))))))))))))))))))))))))))))))))))))
theorem ok31 : check D31 c31 = true := by decide +kernel

def D33 : List ℕ := [56444, 512, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c33 : T :=
(.leaf 642 64893)
theorem ok33 : check D33 c33 = true := by decide +kernel

def D36 : List ℕ := [32768, 63865, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 32769, 64499, 58571, 58507, 57278, 9386, 9384]
def c36 : T :=
(.leaf 25854 33537)
theorem ok36 : check D36 c36 = true := by decide +kernel

def D38 : List ℕ := [32768, 63865, 64739, 65479, 62667, 57247, 42154, 55892, 32769, 22776, 64499, 58571, 58507, 57278, 9386, 9384]
def c38 : T :=
(.leaf 25854 33025)
theorem ok38 : check D38 c38 = true := by decide +kernel

def D40 : List ℕ := [32768, 63865, 32769, 65479, 62667, 57247, 42154, 55892, 22778, 22776, 64499, 58571, 58507, 57278, 9386, 9384]
def c40 : T :=
(.leaf 25850 33541)
theorem ok40 : check D40 c40 = true := by decide +kernel

def D42 : List ℕ := [32768, 63865, 31970, 65479, 62667, 57247, 42154, 55892, 22778, 22776, 64499, 58571, 32769, 57278, 9386, 9384]
def c42 : T :=
(.leaf 25834 39701)
theorem ok42 : check D42 c42 = true := by decide +kernel

def D44 : List ℕ := [32768, 63865, 31970, 65479, 62667, 57247, 42154, 55892, 22778, 22776, 64499, 32769, 25738, 57278, 9386, 9384]
def c44 : T :=
(.leaf 25834 35605)
theorem ok44 : check D44 c44 = true := by decide +kernel

def D46 : List ℕ := [32768, 63865, 31970, 65479, 32769, 57247, 42154, 55892, 22778, 22776, 64499, 25802, 25738, 57278, 9386, 9384]
def c46 : T :=
(.leaf 25834 33557)
theorem ok46 : check D46 c46 = true := by decide +kernel

def D48 : List ℕ := [32768, 63865, 31970, 65479, 29898, 57247, 42154, 55892, 22778, 22776, 64499, 25802, 25738, 18090, 9386, 9384]
def c48 : T :=
(.leaf 26282 39253)
theorem ok48 : check D48 c48 = true := by decide +kernel

def D50 : List ℕ := [32768, 63865, 31970, 65479, 29898, 1674, 42154, 55892, 22778, 22776, 64499, 25802, 25738, 39188, 9386, 9384]
def c50 : T :=
(.leaf 1706 63829)
theorem ok50 : check D50 c50 = true := by decide +kernel

def D52 : List ℕ := [32768, 63865, 31970, 1666, 29898, 55573, 42154, 55892, 22778, 22776, 64499, 25802, 25738, 39188, 9386, 9384]
def c52 : T :=
(.leaf 1674 63861)
theorem ok52 : check D52 c52 = true := by decide +kernel

def D54 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 42154, 55892, 22778, 22776, 642, 25802, 25738, 39188, 9386, 9384]
def c54 : T :=
(.leaf 1666 63869)
theorem ok54 : check D54 c54 = true := by decide +kernel

def D56 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 42154, 16448, 22778, 22776, 63857, 25802, 25738, 39188, 9386, 9384]
def c56 : T :=
(.leaf 16577 48958)
theorem ok56 : check D56 c56 = true := by decide +kernel

def D59 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 9386, 39444, 22778, 16384, 63857, 25802, 25738, 39188, 9386, 9384]
def c59 : T :=
(.leaf 9470 49921)
theorem ok59 : check D59 c59 = true := by decide +kernel

def D61 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 9386, 39444, 16384, 6392, 63857, 25802, 25738, 39188, 9386, 9384]
def c61 : T :=
(.leaf 9470 49409)
theorem ok61 : check D61 c61 = true := by decide +kernel

def D63 : List ℕ := [32768, 63865, 16384, 63813, 29898, 55573, 9386, 39444, 6394, 6392, 63857, 25802, 25738, 39188, 9386, 9384]
def c63 : T :=
(.leaf 9466 49925)
theorem ok63 : check D63 c63 = true := by decide +kernel

def D65 : List ℕ := [32768, 63865, 15586, 63813, 29898, 55573, 9386, 39444, 6394, 6392, 63857, 25802, 16384, 39188, 9386, 9384]
def c65 : T :=
(.leaf 9450 56085)
theorem ok65 : check D65 c65 = true := by decide +kernel

def D67 : List ℕ := [32768, 63865, 15586, 63813, 29898, 55573, 9386, 39444, 6394, 6392, 63857, 16384, 9354, 39188, 9386, 9384]
def c67 : T :=
(.leaf 9450 51989)
theorem ok67 : check D67 c67 = true := by decide +kernel

def D69 : List ℕ := [32768, 63865, 15586, 63813, 16384, 55573, 9386, 39444, 6394, 6392, 63857, 9418, 9354, 39188, 9386, 9384]
def c69 : T :=
(.leaf 9450 49941)
theorem ok69 : check D69 c69 = true := by decide +kernel

def D71 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 39444, 6394, 6208, 63857, 9418, 9354, 39188, 9386, 9384]
def c71 : T :=
(.split 13 25790
(.leaf 8382 56129)
(.split 5 1214
(.leaf 190 64321)
(.split 4 1182
(.leaf 1182 64353)
(.split 3 1166
(.leaf 142 65393)
(.split 2 1158
(.leaf 1158 64377)
(.split 5 3754
(.leaf 3242 62293)
(.split 10 57152
(.split 15 57152
(.leaf 8383 57152)
(.split 7 8381
(.leaf 8373 57154)
(.split 13 9534
(.leaf 39617 9534)
(.split 5 1342
(.leaf 39617 1342)
(.split 3 1294
(.leaf 39617 1294)
(.split 15 56000
(.leaf 56000 9535)
(.split 10 18115
(.leaf 17603 47932)
(.split 1 643
(.leaf 131 65404)
(.split 1 17091
(.leaf 16579 48956)
(.split 10 24384
(.split 14 24384
(.leaf 8383 24384)
(.split 6 8000
(.leaf 8383 8000)
(.split 9 7936
(.split 12 7936
(.leaf 255 7936)
(.split 4 17623
(.leaf 215 65320)
(.split 2 17607
(.leaf 199 65336)
(.split 12 65280
(.split 15 65280
(.leaf 255 65280)
(.split 13 16128
(.leaf 255 16128)
(.split 14 17662
(.leaf 16638 48897)
(.split 6 1278
(.leaf 254 65281)
(.split 8 8512
(.leaf 53439 8512)
(.split 5 33983
(.leaf 32959 32576)
(.split 5 50367
(.leaf 16575 16192)
(.split 9 54049
(.leaf 11486 54049)
(.leaf 12439 53096)))))))))
(.split 8 57697
(.leaf 6302 57697)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 7818
(.leaf 7306 58229)
(.split 5 7984
(.leaf 57551 7984)
(.split 6 16192
(.leaf 49343 16192)
(.split 11 60181
(.leaf 1258 60181)
(.split 4 58133
(.leaf 1258 58133)
(.split 9 60257
(.leaf 4254 60257)
(.split 13 27838
(.leaf 10430 54081)
(.split 15 62240
(.leaf 3295 62240)
(.split 13 13088
(.leaf 3295 13088)
(.split 14 19678
(.leaf 19678 45857)
(.split 6 3294
(.leaf 3294 62241)
(.split 11 60575
(.leaf 3230 62305)
(.leaf 2263 63272)))))))))))))))))))
(.split 13 31934
(.leaf 14526 49985)
(.split 6 9024
(.leaf 53439 9024)
(.split 5 7358
(.leaf 4286 58177)
(.split 15 50016
(.leaf 15519 50016)
(.split 14 17248
(.leaf 15519 17248)
(.split 6 864
(.leaf 15519 864)
(.split 8 57633
(.leaf 6366 57633)
(.split 12 7326
(.leaf 7326 58209)
(.leaf 1258 64277))))))))))))
(.split 14 31612
(.leaf 33922 31612)
(.split 5 17598
(.leaf 17598 47937)
(.split 8 41249
(.leaf 23774 41249)
(.split 9 37665
(.leaf 27870 37665)
(.split 8 37153
(.leaf 27870 37153)
(.split 3 17550
(.leaf 17550 47985)
(.split 8 41257
(.leaf 23766 41257)
(.split 2 41733
(.leaf 17658 41733)
(.split 2 41765
(.leaf 23770 41765)
(.split 8 41273
(.leaf 23750 41273)
(.split 2 37669
(.leaf 27866 37669)
(.split 12 47893
(.leaf 17642 47893)
(.split 9 58209
(.leaf 7326 58209)
(.split 11 43777
(.leaf 17662 43777)
(.split 8 57697
(.leaf 7326 57697)
(.split 5 35617
(.leaf 29918 35617)
(.leaf 33922 6972)))))))))))))))))))))))))))
(.split 3 780
(.leaf 9395 780)
(.split 5 820
(.leaf 64715 820)
(.split 9 54081
(.split 13 27838
(.leaf 10430 54081)
(.split 11 3230
(.leaf 3230 62305)
(.split 6 11092
(.leaf 54443 11092)
(.split 2 58117
(.leaf 1274 58117)
(.split 12 64277
(.leaf 1258 64277)
(.split 9 58209
(.leaf 7326 58209)
(.split 8 57697
(.leaf 7326 57697)
(.split 5 4896
(.leaf 10463 4896)
(.split 6 11486
(.leaf 11486 54049)
(.split 11 60575
(.leaf 10399 4960)
(.split 15 62240
(.leaf 2271 62240)
(.split 13 13088
(.leaf 2271 13088)
(.split 14 19678
(.leaf 19678 45857)
(.split 4 58527
(.leaf 8351 7008)
(.split 3 58511
(.leaf 57487 7024)
(.split 15 57160
(.leaf 8375 57160)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 65163
(.leaf 7306 58229)
(.split 10 59011
(.leaf 9347 7036)
(.split 1 57987
(.leaf 57475 8060)
(.split 8 17739
(.leaf 47796 17739)
(.split 7 22733
(.leaf 14501 51018)
(.leaf 45744 19791)))))))))))))))))))))))
(.split 12 64256
(.split 15 64256
(.leaf 255 64256)
(.split 13 15104
(.leaf 255 15104)
(.split 14 17662
(.leaf 17662 47873)
(.split 6 1278
(.leaf 1278 64257)
(.split 11 11072
(.leaf 53439 11072)
(.split 8 8512
(.leaf 53439 8512)
(.split 5 33983
(.leaf 32959 31552)
(.split 5 50367
(.leaf 16575 15168)
(.split 8 61793
(.leaf 3230 61793)
(.split 4 58591
(.leaf 8414 56097)
(.split 15 60192
(.leaf 4319 60192)
(.split 3 33935
(.leaf 32911 31600)
(.split 3 58575
(.leaf 24782 39729)
(.split 15 65288
(.leaf 247 65288)
(.split 2 58567
(.leaf 8390 57145)
(.split 2 62309
(.leaf 3226 62309)
(.split 3 3722
(.leaf 3210 62325)
(.split 10 34435
(.leaf 1155 31612)
(.split 10 59075
(.leaf 9347 6972)
(.split 1 33411
(.leaf 32899 32636)
(.split 1 58051
(.leaf 24770 40765)
(.split 8 9515
(.leaf 56020 9515)
(.split 7 22733
(.leaf 6341 59194)
(.leaf 51952 13583))))))))))))))))))))))))
(.split 8 57697
(.leaf 7326 57697)
(.split 4 5278
(.leaf 5278 60257)
(.split 5 6944
(.leaf 8415 6944)
(.split 6 15168
(.leaf 49343 15168)
(.split 11 60161
(.leaf 1278 60161)
(.split 6 13534
(.leaf 9438 56097)
(.split 4 62623
(.leaf 8351 7008)
(.split 15 64288
(.leaf 223 64288)
(.split 13 15136
(.leaf 223 15136)
(.split 14 21726
(.leaf 17630 47905)
(.split 3 62607
(.leaf 62607 2928)
(.split 15 57160
(.leaf 8375 57160)
(.split 2 58503
(.leaf 8327 8056)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 65163
(.leaf 7306 58229)
(.split 10 59011
(.leaf 9347 7036)
(.split 1 57987
(.leaf 57475 8060)
(.split 8 17739
(.leaf 47796 17739)
(.split 7 22733
(.leaf 14501 51034)
(.leaf 43696 21839)))))))))))))))))))))))))))))))
theorem ok71 : check D71 c71 = true := by decide +kernel

def D73 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 39444, 6208, 184, 63857, 9418, 9354, 39188, 9386, 9384]
def c73 : T :=
(.split 13 26302
(.leaf 8382 55617)
(.split 5 1726
(.leaf 190 63809)
(.split 4 1694
(.leaf 1182 63841)
(.split 3 1678
(.leaf 142 64881)
(.split 2 1670
(.leaf 1158 63865)
(.split 5 3754
(.leaf 3242 62293)
(.split 10 56640
(.split 15 56640
(.leaf 8383 56640)
(.split 7 8381
(.leaf 8373 57154)
(.split 7 8893
(.leaf 8893 56642)
(.split 3 1806
(.leaf 39137 1806)
(.split 5 820
(.leaf 64715 820)
(.split 10 1794
(.leaf 39137 1794)
(.split 13 9020
(.leaf 56514 9020)
(.split 1 770
(.leaf 39137 770)
(.split 1 771
(.leaf 63720 771)
(.split 4 18263
(.leaf 47272 18263)
(.split 2 18247
(.leaf 47272 18247)
(.split 10 18243
(.leaf 47272 18243)
(.split 1 17219
(.leaf 47272 17219)
(.split 15 56512
(.leaf 55488 10047)
(.split 10 23872
(.split 14 23872
(.leaf 8383 23872)
(.split 6 7488
(.leaf 8383 7488)
(.split 13 58172
(.leaf 7363 58172)
(.split 8 49473
(.leaf 14526 49473)
(.split 12 15616
(.leaf 255 15616)
(.split 9 58209
(.leaf 6302 58209)
(.split 3 50895
(.leaf 49359 15664)
(.leaf 15498 50037))))))))
(.split 14 31612
(.leaf 33922 31612)
(.split 5 18110
(.leaf 17598 47425)
(.split 9 41761
(.leaf 23774 41761)
(.split 8 37153
(.leaf 27870 37153)
(.split 15 51552
(.leaf 13471 51552)
(.split 6 2400
(.leaf 13471 2400)
(.split 13 30366
(.leaf 13470 51553)
(.split 3 18062
(.leaf 17550 47473)
(.split 9 41769
(.leaf 23766 41769)
(.split 2 41733
(.leaf 17658 41733)
(.split 2 41765
(.leaf 23770 41765)
(.split 9 41785
(.leaf 23750 41785)
(.split 12 47877
(.leaf 17658 47877)
(.split 8 57697
(.leaf 7326 57697)
(.split 11 43265
(.leaf 17662 43265)
(.split 5 35105
(.leaf 29918 35105)
(.leaf 33922 6972))))))))))))))))))))))))))))))))
(.split 3 780
(.leaf 9395 780)
(.split 5 820
(.leaf 64715 820)
(.split 8 53569
(.split 13 28350
(.leaf 10430 53569)
(.split 11 3742
(.leaf 3230 61793)
(.split 6 11092
(.leaf 54443 11092)
(.split 2 58117
(.leaf 1274 58117)
(.split 12 64277
(.leaf 1258 64277)
(.split 9 58209
(.leaf 7326 58209)
(.split 8 57697
(.leaf 7326 57697)
(.split 5 4384
(.leaf 10463 4384)
(.split 6 11998
(.leaf 11486 53537)
(.split 11 61087
(.leaf 10399 4448)
(.split 15 61728
(.leaf 2271 61728)
(.split 13 12576
(.leaf 2271 12576)
(.split 14 20190
(.leaf 19678 45345)
(.split 4 59039
(.leaf 8351 6496)
(.split 3 59023
(.leaf 57487 6512)
(.split 15 56648
(.leaf 8375 56648)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 65163
(.leaf 7306 58229)
(.split 10 59011
(.leaf 9347 7036)
(.split 1 57987
(.leaf 57475 8060)
(.split 7 22733
(.leaf 14501 51018)
(.leaf 41652 23883))))))))))))))))))))))
(.split 12 63744
(.split 15 63744
(.leaf 255 63744)
(.split 13 14592
(.leaf 255 14592)
(.split 14 18174
(.leaf 17662 47361)
(.split 6 1790
(.leaf 1278 63745)
(.split 11 10560
(.leaf 53439 10560)
(.split 5 34495
(.leaf 32959 31040)
(.split 5 50879
(.leaf 16575 14656)
(.split 9 62305
(.leaf 3230 62305)
(.split 4 59103
(.leaf 8414 55585)
(.split 15 59680
(.leaf 4319 59680)
(.split 3 34447
(.leaf 32911 31088)
(.split 3 59087
(.leaf 24782 39217)
(.split 15 64776
(.leaf 247 64776)
(.split 2 59079
(.leaf 8390 56633)
(.split 2 62309
(.leaf 3226 62309)
(.split 3 3722
(.leaf 3210 62325)
(.split 10 34435
(.leaf 1155 31612)
(.split 10 59075
(.leaf 9347 6972)
(.split 1 33411
(.leaf 32899 32636)
(.split 1 58051
(.leaf 24770 40765)
(.split 7 22733
(.leaf 6341 59194)
(.leaf 49908 15627))))))))))))))))))))))
(.split 9 58209
(.leaf 7326 58209)
(.split 4 5790
(.leaf 5278 59745)
(.split 5 6432
(.leaf 8415 6432)
(.split 6 14656
(.leaf 49343 14656)
(.split 11 59649
(.leaf 1278 59649)
(.split 6 14046
(.leaf 9438 55585)
(.split 4 63135
(.leaf 8351 6496)
(.split 15 63776
(.leaf 223 63776)
(.split 13 14624
(.leaf 223 14624)
(.split 14 22238
(.leaf 17630 47393)
(.split 3 63119
(.leaf 62607 2416)
(.split 15 56648
(.leaf 8375 56648)
(.split 2 59015
(.leaf 8327 7544)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 65163
(.leaf 7306 58229)
(.split 10 59011
(.leaf 9347 7036)
(.split 1 57987
(.leaf 57475 8060)
(.split 7 22733
(.leaf 14501 51034)
(.leaf 41652 23883))))))))))))))))))))))))))))))
theorem ok73 : check D73 c73 = true := by decide +kernel

def D75 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 39444, 186, 32, 63857, 9418, 9354, 39188, 9386, 9384]
def c75 : T :=
(.split 13 8992
(.leaf 6367 8992)
(.split 5 800
(.leaf 6367 800)
(.split 14 23774
(.leaf 23774 41761)
(.split 6 7390
(.leaf 7390 58145)
(.split 15 50016
(.leaf 15519 50016)
(.split 14 17248
(.leaf 15519 17248)
(.split 5 33569
(.leaf 30942 33569)
(.split 6 864
(.leaf 15519 864)
(.split 5 49953
(.leaf 14558 49953)
(.split 13 31902
(.leaf 15518 50017)
(.split 15 58144
(.leaf 6367 58144)
(.split 12 7326
(.leaf 7326 58209)
(.split 5 54049
(.leaf 11486 54049)
(.split 11 3230
(.leaf 3230 62305)
(.split 5 52001
(.leaf 13534 52001)
(.split 4 1182
(.leaf 1182 64353)
(.split 3 33935
(.leaf 32911 31600)
(.split 3 50319
(.leaf 16527 15216)
(.split 8 64841
(.leaf 182 64841)
(.split 15 59176
(.leaf 6359 59176)
(.split 2 1158
(.leaf 1158 64377)
(.split 3 65227
(.leaf 15562 49973)
(.split 10 65267
(.leaf 64755 780)
(.split 1 64243
(.leaf 63731 1804)
(.split 8 25931
(.leaf 39604 25931)
(.split 8 9515
(.leaf 56020 9515)
(.split 7 63741
(.leaf 39092 26443)
(.leaf 737 64798))))))))))))))))))))))))))))
theorem ok75 : check D75 c75 = true := by decide +kernel

def D77 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 39444, 32, 152, 63857, 9418, 9354, 39188, 9386, 9384]
def c77 : T :=
(.split 13 8480
(.leaf 6367 8480)
(.split 5 288
(.leaf 6367 288)
(.split 14 24286
(.leaf 23774 41249)
(.split 6 7902
(.leaf 7390 57633)
(.split 15 49504
(.leaf 15519 49504)
(.split 14 16736
(.leaf 15519 16736)
(.split 5 33057
(.leaf 30942 33057)
(.split 6 352
(.leaf 15519 352)
(.split 5 49441
(.leaf 14558 49441)
(.split 13 32414
(.leaf 15518 49505)
(.split 15 57632
(.leaf 6367 57632)
(.split 12 7838
(.leaf 7326 57697)
(.split 5 53537
(.leaf 11486 53537)
(.split 11 3742
(.leaf 3230 61793)
(.split 5 51489
(.leaf 13534 51489)
(.split 4 1694
(.leaf 1182 63841)
(.split 3 34447
(.leaf 32911 31088)
(.split 3 50831
(.leaf 16527 14704)
(.split 9 65353
(.leaf 182 65353)
(.split 15 58664
(.leaf 6359 58664)
(.leaf 56020 9515)))))))))))))))))))))
theorem ok77 : check D77 c77 = true := by decide +kernel

def D79 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 39444, 154, 16, 63857, 9418, 9354, 39188, 9386, 9384]
def c79 : T :=
(.split 13 25774
(.leaf 8366 56145)
(.split 5 1198
(.leaf 174 64337)
(.split 3 1166
(.leaf 142 65393)
(.split 4 792
(.leaf 15591 792)
(.split 2 1158
(.leaf 1158 64377)
(.split 4 1816
(.leaf 14567 1816)
(.split 4 1690
(.leaf 1178 64357)
(.split 5 3246
(.leaf 2222 62289)
(.split 10 7952
(.split 12 7952
(.leaf 239 7952)
(.split 15 57168
(.leaf 8367 57168)
(.split 14 24400
(.leaf 8367 24400)
(.split 6 8016
(.leaf 8367 8016)
(.split 7 8365
(.leaf 8365 57170)
(.split 3 1294
(.leaf 39665 1294)
(.split 5 816
(.leaf 63695 816)
(.split 13 9518
(.leaf 39633 9518)
(.split 2 17735
(.leaf 47800 17735)
(.split 15 56016
(.leaf 56016 9519)
(.split 1 643
(.leaf 131 65404)
(.split 1 17091
(.leaf 16579 48956)
(.split 12 65296
(.split 15 65296
(.leaf 239 65296)
(.split 13 16144
(.leaf 239 16144)
(.split 14 17646
(.leaf 16622 48913)
(.split 6 1262
(.leaf 238 65297)
(.split 11 11088
(.leaf 53423 11088)
(.split 4 9040
(.leaf 53423 9040)
(.split 5 33967
(.leaf 32943 32592)
(.split 5 50351
(.leaf 16559 16208)
(.split 3 35983
(.leaf 35983 29552)
(.split 3 60623
(.leaf 24782 40753)
(.split 15 60208
(.leaf 4303 60208)
(.split 8 64776
(.leaf 247 64776)
(.split 2 17639
(.leaf 231 65304)
(.leaf 14471 51064))))))))))))))
(.split 3 7310
(.leaf 6286 58225)
(.split 5 7984
(.leaf 57551 7984)
(.split 6 16208
(.leaf 49327 16208)
(.split 11 60177
(.leaf 238 60177)
(.split 4 58129
(.leaf 238 58129)
(.split 13 27822
(.leaf 10414 54097)
(.split 2 58117
(.leaf 1274 58117)
(.split 2 58213
(.leaf 7322 58213)
(.split 13 59192
(.leaf 6343 59192)
(.split 11 52049
(.leaf 12462 52049)
(.split 4 50001
(.leaf 12462 50001)
(.split 3 52431
(.leaf 49359 16176)
(.leaf 12430 52081))))))))))))))))))))))))))
(.split 12 6940
(.leaf 58595 6940)
(.split 11 2844
(.leaf 58595 2844)
(.split 3 780
(.leaf 58595 780)
(.split 5 816
(.leaf 63695 816)
(.split 12 64272
(.split 15 64272
(.leaf 239 64272)
(.split 13 15120
(.leaf 239 15120)
(.split 14 17646
(.leaf 17646 47889)
(.split 6 1262
(.leaf 1262 64273)
(.split 11 11088
(.leaf 53423 11088)
(.split 4 9040
(.leaf 53423 9040)
(.split 5 33967
(.leaf 32943 31568)
(.split 5 50351
(.leaf 16559 15184)
(.split 3 35983
(.leaf 35983 29552)
(.split 3 60623
(.leaf 24782 39729)
(.split 15 60208
(.leaf 4303 60208)
(.split 8 61801
(.leaf 3222 61801)
(.split 2 60615
(.leaf 11462 54073)
(.leaf 3226 62309))))))))))))))
(.split 3 7310
(.leaf 7310 58225)
(.split 5 6960
(.leaf 57551 6960)
(.split 6 15184
(.leaf 49327 15184)
(.split 11 60177
(.leaf 1262 60177)
(.split 4 58129
(.leaf 1262 58129)
(.split 13 27822
(.leaf 10414 54097)
(.split 8 57705
(.leaf 7318 57705)
(.split 2 7302
(.leaf 7302 58233)
(.leaf 7322 58213)))))))))))))))))))))))
theorem ok79 : check D79 c79 = true := by decide +kernel

def D81 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 512, 154, 136, 63857, 9418, 9354, 39188, 9386, 9384]
def c81 : T :=
(.leaf 8873 56662)
theorem ok81 : check D81 c81 = true := by decide +kernel

def D83 : List ℕ := [32768, 63865, 15586, 256, 13514, 55573, 9386, 38932, 154, 136, 63857, 9418, 9354, 39188, 9386, 9384]
def c83 : T :=
(.leaf 39157 1802)
theorem ok83 : check D83 c83 = true := by decide +kernel

def D85 : List ℕ := [32768, 63865, 15586, 63557, 13514, 55573, 9386, 38932, 154, 136, 256, 9418, 9354, 39188, 9386, 9384]
def c85 : T :=
(.leaf 39157 1794)
theorem ok85 : check D85 c85 = true := by decide +kernel

def D87 : List ℕ := [32768, 63865, 15586, 4, 13514, 55573, 9386, 38932, 154, 136, 63601, 9418, 9354, 39188, 9386, 9384]
def c87 : T :=
(.leaf 64755 780)
theorem ok87 : check D87 c87 = true := by decide +kernel

def D89 : List ℕ := [32768, 63865, 15586, 63553, 13514, 276, 9386, 38932, 154, 136, 63601, 9418, 9354, 39188, 9386, 9384]
def c89 : T :=
(.leaf 64715 820)
theorem ok89 : check D89 c89 = true := by decide +kernel

def D91 : List ℕ := [32768, 256, 15586, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 39188, 9386, 9384]
def c91 : T :=
(.leaf 39157 770)
theorem ok91 : check D91 c91 = true := by decide +kernel

def D93 : List ℕ := [32768, 63609, 1024, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 39188, 9386, 9384]
def c93 : T :=
(.leaf 63739 1796)
theorem ok93 : check D93 c93 = true := by decide +kernel

def D95 : List ℕ := [32768, 1, 14562, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 39188, 9386, 9384]
def c95 : T :=
(.leaf 64764 771)
theorem ok95 : check D95 c95 = true := by decide +kernel

def D97 : List ℕ := [32768, 63608, 14562, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 256, 9386, 9384]
def c97 : T :=
(.leaf 39125 10026)
theorem ok97 : check D97 c97 = true := by decide +kernel

def D99 : List ℕ := [32768, 16448, 14562, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 38932, 9386, 9384]
def c99 : T :=
(.leaf 48316 17219)
theorem ok99 : check D99 c99 = true := by decide +kernel

def D101 : List ℕ := [32768, 47160, 14562, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 38932, 9386, 128]
def c101 : T :=
(.leaf 55508 10027)
theorem ok101 : check D101 c101 = true := by decide +kernel

def D103 : List ℕ := [32768, 47160, 14562, 63553, 13514, 55297, 9386, 38932, 16, 136, 63601, 9418, 9354, 38932, 9386, 9256]
def c103 : T :=
(.split 13 26286
(.leaf 8366 55633)
(.split 4 1304
(.leaf 14567 1304)
(.split 2 1670
(.leaf 134 64889)
(.split 2 17095
(.leaf 199 64824)
(.split 4 1690
(.leaf 1178 64357)
(.split 5 3758
(.leaf 2222 61777)
(.split 10 7440
(.split 12 7440
(.leaf 239 7440)
(.split 15 56656
(.leaf 8367 56656)
(.split 14 23888
(.leaf 8367 23888)
(.split 6 7504
(.leaf 8367 7504)
(.split 13 58156
(.leaf 7379 58156)
(.split 12 15632
(.leaf 239 15632)
(.split 3 50895
(.leaf 49359 15664)
(.split 15 49520
(.leaf 14479 49520)
(.split 14 16752
(.leaf 14479 16752)
(.split 6 368
(.leaf 14479 368)
(.split 5 49457
(.leaf 14542 49457)
(.split 11 59729
(.leaf 4270 59729)
(.split 4 57681
(.leaf 4270 57681)
(.split 13 28334
(.leaf 10414 53585)
(.split 13 32398
(.leaf 14478 49521)
(.split 3 7822
(.leaf 6286 57713)
(.leaf 8335 7472)))))))))))))))))
(.split 12 6940
(.leaf 58595 6940)
(.split 11 2844
(.leaf 58595 2844)
(.split 12 63760
(.split 15 63760
(.leaf 239 63760)
(.split 13 14608
(.leaf 239 14608)
(.split 14 18158
(.leaf 17646 47377)
(.split 6 1774
(.leaf 1262 63761)
(.split 11 10576
(.leaf 53423 10576)
(.split 4 8528
(.leaf 53423 8528)
(.split 5 34479
(.leaf 32943 31056)
(.split 5 50863
(.leaf 16559 14672)
(.split 3 36495
(.leaf 35983 29040)
(.split 3 61135
(.leaf 24782 39217)
(.split 15 59696
(.leaf 4303 59696)
(.split 9 65288
(.leaf 247 65288)
(.split 2 17127
(.leaf 231 64792)
(.leaf 14471 50552))))))))))))))
(.split 3 7822
(.leaf 7310 57713)
(.split 5 6448
(.leaf 57551 6448)
(.split 6 14672
(.leaf 49327 14672)
(.split 11 59665
(.leaf 1262 59665)
(.split 4 57617
(.leaf 1262 57617)
(.split 13 28334
(.leaf 10414 53585)
(.split 9 58217
(.leaf 7318 58217)
(.split 2 7814
(.leaf 7302 57721)
(.leaf 7322 58213)))))))))))))))))))
theorem ok103 : check D103 c103 = true := by decide +kernel

def D105 : List ℕ := [32768, 47160, 14562, 63553, 13514, 55297, 9386, 38932, 138, 8, 63601, 9418, 9354, 38932, 9386, 9256]
def c105 : T :=
(.split 13 59176
(.leaf 6359 59176)
(.split 3 51017
(.leaf 14518 51017)
(.split 14 23766
(.leaf 23766 41769)
(.split 6 7382
(.leaf 7382 58153)
(.split 12 15510
(.leaf 15510 50025)
(.split 13 16136
(.leaf 247 16136)
(.split 3 7944
(.leaf 247 7944)
(.split 14 23798
(.leaf 16630 48905)
(.split 6 7414
(.leaf 246 65289)
(.leaf 55479 10056))))))))))
theorem ok105 : check D105 c105 = true := by decide +kernel

def D107 : List ℕ := [32768, 47160, 14562, 63553, 13514, 55297, 9386, 38932, 8, 128, 63601, 9418, 9354, 38932, 9386, 9256]
def c107 : T :=
(.split 13 58664
(.leaf 6359 58664)
(.split 3 50505
(.leaf 14518 50505)
(.split 14 24278
(.leaf 23766 41257)
(.split 6 7894
(.leaf 7382 57641)
(.split 12 16022
(.leaf 15510 49513)
(.split 13 15624
(.leaf 247 15624)
(.split 3 7432
(.leaf 247 7432)
(.split 14 24310
(.leaf 16630 48393)
(.split 6 7926
(.leaf 246 64777)
(.leaf 55479 9544))))))))))
theorem ok107 : check D107 c107 = true := by decide +kernel

def D109 : List ℕ := [32768, 47160, 8192, 63553, 13514, 55297, 9386, 38932, 130, 128, 63601, 9418, 9354, 38932, 9386, 9256]
def c109 : T :=
(.split 13 8964
(.leaf 1275 8964)
(.split 14 24314
(.leaf 17658 41733)
(.split 6 7930
(.leaf 1274 58117)
(.leaf 56507 9028))))
theorem ok109 : check D109 c109 = true := by decide +kernel

def D111 : List ℕ := [32768, 47160, 6208, 63553, 13514, 55297, 9386, 38932, 130, 128, 63601, 9418, 9354, 38932, 9386, 9256]
def c111 : T :=
(.split 13 26298
(.leaf 9402 56133)
(.split 4 1690
(.leaf 1178 64357)
(.split 5 3754
(.leaf 3242 62293)
(.split 7 9913
(.leaf 8369 57158)
(.split 2 54085
(.split 13 28346
(.leaf 11450 54085)
(.split 11 3738
(.leaf 3226 62309)
(.split 6 11092
(.leaf 54443 11092)
(.split 12 64277
(.leaf 1258 64277)
(.split 2 58213
(.leaf 7322 58213)
(.split 5 4900
(.leaf 11483 4900)
(.split 6 11994
(.leaf 11482 54053)
(.split 11 61083
(.leaf 11419 4964)
(.split 15 62244
(.leaf 3291 62244)
(.split 13 13092
(.leaf 3291 13092)
(.split 14 20186
(.leaf 19674 45861)
(.split 4 59035
(.leaf 9371 7012)
(.split 3 65163
(.leaf 64651 884)
(.split 10 59011
(.leaf 58499 7036)
(.split 1 15027
(.leaf 14515 51020)
(.split 12 7940
(.leaf 33018 7940)
(.split 1 57987
(.leaf 32898 32636)
(.split 15 57156
(.leaf 8379 57156)
(.split 10 16051
(.leaf 15539 49996)
(.leaf 1219 64316))))))))))))))))))))
(.split 12 64260
(.split 15 64260
(.leaf 1275 64260)
(.split 13 15108
(.leaf 1275 15108)
(.split 14 18170
(.leaf 17658 47877)
(.split 6 1786
(.leaf 1274 64261)
(.split 11 11076
(.leaf 54459 11076)
(.split 5 34491
(.leaf 33979 31556)
(.split 5 50875
(.leaf 17595 15172)
(.split 4 59099
(.leaf 9434 56101)
(.split 15 60196
(.leaf 5339 60196)
(.split 3 36491
(.leaf 35979 29556)
(.split 3 61131
(.leaf 25802 39733)
(.split 10 34435
(.leaf 33923 31612)
(.split 10 59075
(.leaf 25794 39741)
(.split 1 19187
(.leaf 2291 63244)
(.split 11 3860
(.leaf 45194 3860)
(.split 1 23235
(.leaf 4291 61244)
(.split 1 14979
(.leaf 8323 57212)
(.split 1 33411
(.leaf 32898 32636)
(.split 15 65284
(.leaf 251 65284)
(.split 10 20211
(.leaf 3315 62220)
(.leaf 5315 60220)))))))))))))))))))))
(.split 4 5786
(.leaf 5274 60261)
(.split 5 6948
(.leaf 9435 6948)
(.split 6 15172
(.leaf 50363 15172)
(.split 11 60165
(.leaf 1274 60165)
(.split 6 14042
(.leaf 9434 56101)
(.split 4 63131
(.leaf 9371 7012)
(.split 15 64292
(.leaf 1243 64292)
(.split 13 15140
(.leaf 1243 15140)
(.split 14 22234
(.leaf 17626 47909)
(.split 3 65163
(.leaf 64651 884)
(.split 10 59011
(.leaf 58499 7036)
(.split 1 15027
(.leaf 14515 51020)
(.split 12 7940
(.leaf 33018 7940)
(.split 11 3844
(.leaf 33018 3844)
(.split 1 57987
(.leaf 32898 32636)
(.split 15 57156
(.leaf 8379 57156)
(.split 10 16051
(.leaf 15539 49996)
(.leaf 1219 64316))))))))))))))))))))))))
theorem ok111 : check D111 c111 = true := by decide +kernel

def D112 : List ℕ := [32768, 47160, 162, 63553, 13514, 55297, 9386, 38932, 130, 128, 63601, 9418, 9354, 38932, 9386, 9256]
def c112 : T :=
(.split 2 8996
(.split 13 8996
(.leaf 7387 8996)
(.split 14 24282
(.leaf 23770 41765)
(.split 6 7898
(.leaf 7386 58149)
(.split 15 50020
(.leaf 15515 50020)
(.split 14 17252
(.leaf 15515 17252)
(.split 5 33573
(.leaf 31962 33573)
(.split 6 868
(.leaf 15515 868)
(.split 5 49957
(.leaf 15578 49957)
(.split 13 32410
(.leaf 15514 50021)
(.split 15 58148
(.leaf 7387 58148)
(.split 12 7834
(.leaf 7322 58213)
(.split 5 54053
(.leaf 11482 54053)
(.leaf 13530 52005)))))))))))))
(.split 12 64276
(.split 15 64276
(.leaf 1259 64276)
(.split 13 15124
(.leaf 1259 15124)
(.split 14 18154
(.leaf 17642 47893)
(.split 6 1770
(.leaf 1258 64277)
(.split 4 9044
(.leaf 56491 9044)
(.split 5 34475
(.leaf 33963 31572)
(.split 5 50859
(.leaf 17579 15188)
(.split 3 34443
(.leaf 33931 31604)
(.split 3 59083
(.leaf 25802 39733)
(.split 15 58164
(.leaf 7371 58164)
(.split 10 34435
(.leaf 33923 31612)
(.split 10 59075
(.leaf 25794 39741)
(.split 1 17139
(.leaf 243 65292)
(.split 4 1812
(.leaf 47242 1812)
(.split 1 23235
(.leaf 6339 59196)
(.split 11 3860
(.leaf 41130 3860)
(.split 1 14979
(.leaf 8323 57212)
(.split 1 33411
(.leaf 32898 32636)
(.split 15 65300
(.leaf 235 65300)
(.split 10 18163
(.leaf 1267 64268)
(.leaf 7363 58172)))))))))))))))))))))
(.split 3 7818
(.leaf 7306 58229)
(.split 5 6964
(.leaf 58571 6964)
(.split 6 15188
(.leaf 50347 15188)
(.split 11 60181
(.leaf 1258 60181)
(.split 4 58133
(.leaf 1258 58133)
(.split 4 54101
(.split 13 28330
(.leaf 11434 54101)
(.split 7 10913
(.leaf 10401 55134)
(.split 11 52053
(.split 13 30378
(.leaf 13482 52053)
(.split 1 23235
(.leaf 6339 59196)
(.split 7 12961
(.leaf 12449 53086)
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 6 7028
(.leaf 9355 7028)
(.split 3 32458
(.leaf 9418 56117)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33003 7956)
(.split 14 24404
(.leaf 41130 24404)
(.split 6 8020
(.leaf 41130 8020)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 22741
(.leaf 6357 59178)
(.leaf 42152 23383))))))))))))
(.split 13 15156
(.leaf 50378 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33003 7956)
(.split 14 24404
(.leaf 41130 24404)
(.split 6 8020
(.leaf 41130 8020)
(.split 7 14517
(.leaf 8373 57162)
(.leaf 42152 23383)))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 18090
(.leaf 17578 47957)
(.split 3 24266
(.leaf 17610 47925)
(.split 6 7028
(.leaf 42123 7028)
(.split 3 32458
(.leaf 9418 56117)
(.split 13 15156
(.leaf 33931 15156)
(.leaf 42152 23383))))))))))))
(.split 4 50005
(.split 13 32426
(.leaf 13482 50005)
(.split 1 23235
(.leaf 6339 59196)
(.split 7 15009
(.leaf 12449 51038)
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 6 7028
(.leaf 9355 7028)
(.split 3 32458
(.leaf 9418 56117)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33003 7956)
(.split 11 3860
(.leaf 33003 3860)
(.split 14 24404
(.leaf 41130 24404)
(.split 6 8020
(.leaf 41130 8020)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 22741
(.leaf 6357 59178)
(.leaf 42152 23383)))))))))))))
(.split 13 15156
(.leaf 50378 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33003 7956)
(.split 11 3860
(.leaf 33003 3860)
(.split 14 24404
(.leaf 41130 24404)
(.split 6 8020
(.leaf 41130 8020)
(.split 7 14517
(.leaf 8373 57162)
(.leaf 42152 23383))))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 18090
(.leaf 17578 47957)
(.split 3 24266
(.leaf 17610 47925)
(.split 6 7028
(.leaf 42123 7028)
(.split 3 32458
(.leaf 9418 56117)
(.split 13 15156
(.leaf 33931 15156)
(.leaf 42152 23383))))))))))))
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 6 7028
(.leaf 9355 7028)
(.split 3 32458
(.leaf 9418 56117)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33003 7956)
(.split 11 3860
(.leaf 33003 3860)
(.split 14 24404
(.leaf 41130 24404)
(.split 6 8020
(.leaf 41130 8020)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 22741
(.leaf 4309 61226)
(.leaf 42152 23383)))))))))))))
(.split 13 15156
(.leaf 50378 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33003 7956)
(.split 11 3860
(.leaf 33003 3860)
(.split 14 24404
(.leaf 41130 24404)
(.split 6 8020
(.leaf 41130 8020)
(.split 7 14517
(.leaf 12469 51018)
(.leaf 42152 23383))))))))))))
(.split 7 14549
(.leaf 4309 53034)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 18090
(.leaf 17578 47957)
(.split 3 24266
(.leaf 17610 47925)
(.split 6 7028
(.leaf 42123 7028)
(.split 3 32458
(.leaf 9418 56117)
(.split 13 15156
(.leaf 33931 15156)
(.leaf 42152 23383)))))))))))))
(.split 11 52053
(.split 13 30378
(.leaf 13482 52053)
(.split 1 21187
(.leaf 4291 61244)
(.split 7 12961
(.leaf 12449 53086)
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 6 7028
(.leaf 9355 7028)
(.split 3 32458
(.leaf 9418 56117)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33003 7956)
(.split 4 1812
(.leaf 33003 1812)
(.split 14 24404
(.leaf 41130 24404)
(.split 6 8020
(.leaf 41130 8020)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 22741
(.leaf 6357 59178)
(.leaf 42152 23383)))))))))))))
(.split 13 15156
(.leaf 50378 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33003 7956)
(.split 4 1812
(.leaf 33003 1812)
(.split 14 24404
(.leaf 41130 24404)
(.split 6 8020
(.leaf 41130 8020)
(.split 7 14517
(.leaf 10421 55114)
(.leaf 42152 23383))))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 18090
(.leaf 17578 47957)
(.split 3 24266
(.leaf 17610 47925)
(.split 6 7028
(.leaf 42123 7028)
(.split 3 32458
(.leaf 9418 56117)
(.split 13 15156
(.leaf 33931 15156)
(.leaf 42152 23383))))))))))))
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 6 7028
(.leaf 9355 7028)
(.split 3 32458
(.leaf 9418 56117)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33003 7956)
(.split 11 3860
(.leaf 33003 3860)
(.split 4 1812
(.leaf 33003 1812)
(.split 14 24404
(.leaf 41130 24404)
(.split 6 8020
(.leaf 41130 8020)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 22741
(.leaf 6357 59178)
(.leaf 42152 23383))))))))))))))
(.split 13 15156
(.leaf 50378 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33003 7956)
(.split 11 3860
(.leaf 33003 3860)
(.split 4 1812
(.leaf 33003 1812)
(.split 14 24404
(.leaf 41130 24404)
(.split 6 8020
(.leaf 41130 8020)
(.split 7 14517
(.leaf 14517 51018)
(.leaf 42152 23383)))))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 18090
(.leaf 17578 47957)
(.split 3 24266
(.leaf 17610 47925)
(.split 6 7028
(.leaf 42123 7028)
(.split 3 32458
(.leaf 9418 56117)
(.split 13 15156
(.leaf 33931 15156)
(.leaf 42152 23383))))))))))))))))))
theorem ok112 : check D112 c112 = true := by decide +kernel

def D110 : List ℕ := [32768, 47160, 6370, 63553, 13514, 55297, 9386, 38932, 130, 128, 63601, 9418, 9354, 38932, 9386, 9256]
def c110 : T := .split 2 56133 c111 c112
theorem ok110 : check D110 c110 = true :=
  split_ok D110 D111 D112 2 56133 c111 c112 (by decide +kernel) (by decide +kernel) ok111 ok112

def D108 : List ℕ := [32768, 47160, 14562, 63553, 13514, 55297, 9386, 38932, 130, 128, 63601, 9418, 9354, 38932, 9386, 9256]
def c108 : T := .split 2 8964 c109 c110
theorem ok108 : check D108 c108 = true :=
  split_ok D108 D109 D110 2 8964 c109 c110 (by decide +kernel) (by decide +kernel) ok109 ok110

def D106 : List ℕ := [32768, 47160, 14562, 63553, 13514, 55297, 9386, 38932, 138, 128, 63601, 9418, 9354, 38932, 9386, 9256]
def c106 : T := .split 8 58664 c107 c108
theorem ok106 : check D106 c106 = true :=
  split_ok D106 D107 D108 8 58664 c107 c108 (by decide +kernel) (by decide +kernel) ok107 ok108

def D104 : List ℕ := [32768, 47160, 14562, 63553, 13514, 55297, 9386, 38932, 138, 136, 63601, 9418, 9354, 38932, 9386, 9256]
def c104 : T := .split 9 59176 c105 c106
theorem ok104 : check D104 c104 = true :=
  split_ok D104 D105 D106 9 59176 c105 c106 (by decide +kernel) (by decide +kernel) ok105 ok106

def D102 : List ℕ := [32768, 47160, 14562, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 38932, 9386, 9256]
def c102 : T := .split 8 55633 c103 c104
theorem ok102 : check D102 c102 = true :=
  split_ok D102 D103 D104 8 55633 c103 c104 (by decide +kernel) (by decide +kernel) ok103 ok104

def D100 : List ℕ := [32768, 47160, 14562, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 38932, 9386, 9384]
def c100 : T := .split 15 55508 c101 c102
theorem ok100 : check D100 c100 = true :=
  split_ok D100 D101 D102 15 55508 c101 c102 (by decide +kernel) (by decide +kernel) ok101 ok102

def D98 : List ℕ := [32768, 63608, 14562, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 38932, 9386, 9384]
def c98 : T := .split 1 17219 c99 c100
theorem ok98 : check D98 c98 = true :=
  split_ok D98 D99 D100 1 17219 c99 c100 (by decide +kernel) (by decide +kernel) ok99 ok100

def D96 : List ℕ := [32768, 63608, 14562, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 39188, 9386, 9384]
def c96 : T := .split 13 10026 c97 c98
theorem ok96 : check D96 c96 = true :=
  split_ok D96 D97 D98 13 10026 c97 c98 (by decide +kernel) (by decide +kernel) ok97 ok98

def D94 : List ℕ := [32768, 63609, 14562, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 39188, 9386, 9384]
def c94 : T := .split 1 771 c95 c96
theorem ok94 : check D94 c94 = true :=
  split_ok D94 D95 D96 1 771 c95 c96 (by decide +kernel) (by decide +kernel) ok95 ok96

def D92 : List ℕ := [32768, 63609, 15586, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 39188, 9386, 9384]
def c92 : T := .split 2 1796 c93 c94
theorem ok92 : check D92 c92 = true :=
  split_ok D92 D93 D94 2 1796 c93 c94 (by decide +kernel) (by decide +kernel) ok93 ok94

def D90 : List ℕ := [32768, 63865, 15586, 63553, 13514, 55297, 9386, 38932, 154, 136, 63601, 9418, 9354, 39188, 9386, 9384]
def c90 : T := .split 1 770 c91 c92
theorem ok90 : check D90 c90 = true :=
  split_ok D90 D91 D92 1 770 c91 c92 (by decide +kernel) (by decide +kernel) ok91 ok92

def D88 : List ℕ := [32768, 63865, 15586, 63553, 13514, 55573, 9386, 38932, 154, 136, 63601, 9418, 9354, 39188, 9386, 9384]
def c88 : T := .split 5 820 c89 c90
theorem ok88 : check D88 c88 = true :=
  split_ok D88 D89 D90 5 820 c89 c90 (by decide +kernel) (by decide +kernel) ok89 ok90

def D86 : List ℕ := [32768, 63865, 15586, 63557, 13514, 55573, 9386, 38932, 154, 136, 63601, 9418, 9354, 39188, 9386, 9384]
def c86 : T := .split 3 780 c87 c88
theorem ok86 : check D86 c86 = true :=
  split_ok D86 D87 D88 3 780 c87 c88 (by decide +kernel) (by decide +kernel) ok87 ok88

def D84 : List ℕ := [32768, 63865, 15586, 63557, 13514, 55573, 9386, 38932, 154, 136, 63857, 9418, 9354, 39188, 9386, 9384]
def c84 : T := .split 10 1794 c85 c86
theorem ok84 : check D84 c84 = true :=
  split_ok D84 D85 D86 10 1794 c85 c86 (by decide +kernel) (by decide +kernel) ok85 ok86

def D82 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 38932, 154, 136, 63857, 9418, 9354, 39188, 9386, 9384]
def c82 : T := .split 3 1802 c83 c84
theorem ok82 : check D82 c82 = true :=
  split_ok D82 D83 D84 3 1802 c83 c84 (by decide +kernel) (by decide +kernel) ok83 ok84

def D80 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 39444, 154, 136, 63857, 9418, 9354, 39188, 9386, 9384]
def c80 : T := .split 7 9897 c81 c82
theorem ok80 : check D80 c80 = true :=
  split_ok D80 D81 D82 7 9897 c81 c82 (by decide +kernel) (by decide +kernel) ok81 ok82

def D78 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 39444, 154, 152, 63857, 9418, 9354, 39188, 9386, 9384]
def c78 : T := .split 9 56145 c79 c80
theorem ok78 : check D78 c78 = true :=
  split_ok D78 D79 D80 9 56145 c79 c80 (by decide +kernel) (by decide +kernel) ok79 ok80

def D76 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 39444, 186, 152, 63857, 9418, 9354, 39188, 9386, 9384]
def c76 : T := .split 8 8480 c77 c78
theorem ok76 : check D76 c76 = true :=
  split_ok D76 D77 D78 8 8480 c77 c78 (by decide +kernel) (by decide +kernel) ok77 ok78

def D74 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 39444, 186, 184, 63857, 9418, 9354, 39188, 9386, 9384]
def c74 : T := .split 9 8992 c75 c76
theorem ok74 : check D74 c74 = true :=
  split_ok D74 D75 D76 9 8992 c75 c76 (by decide +kernel) (by decide +kernel) ok75 ok76

def D72 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 39444, 6394, 184, 63857, 9418, 9354, 39188, 9386, 9384]
def c72 : T := .split 8 55617 c73 c74
theorem ok72 : check D72 c72 = true :=
  split_ok D72 D73 D74 8 55617 c73 c74 (by decide +kernel) (by decide +kernel) ok73 ok74

def D70 : List ℕ := [32768, 63865, 15586, 63813, 13514, 55573, 9386, 39444, 6394, 6392, 63857, 9418, 9354, 39188, 9386, 9384]
def c70 : T := .split 9 56129 c71 c72
theorem ok70 : check D70 c70 = true :=
  split_ok D70 D71 D72 9 56129 c71 c72 (by decide +kernel) (by decide +kernel) ok71 ok72

def D68 : List ℕ := [32768, 63865, 15586, 63813, 29898, 55573, 9386, 39444, 6394, 6392, 63857, 9418, 9354, 39188, 9386, 9384]
def c68 : T := .split 4 49941 c69 c70
theorem ok68 : check D68 c68 = true :=
  split_ok D68 D69 D70 4 49941 c69 c70 (by decide +kernel) (by decide +kernel) ok69 ok70

def D66 : List ℕ := [32768, 63865, 15586, 63813, 29898, 55573, 9386, 39444, 6394, 6392, 63857, 25802, 9354, 39188, 9386, 9384]
def c66 : T := .split 11 51989 c67 c68
theorem ok66 : check D66 c66 = true :=
  split_ok D66 D67 D68 11 51989 c67 c68 (by decide +kernel) (by decide +kernel) ok67 ok68

def D64 : List ℕ := [32768, 63865, 15586, 63813, 29898, 55573, 9386, 39444, 6394, 6392, 63857, 25802, 25738, 39188, 9386, 9384]
def c64 : T := .split 12 56085 c65 c66
theorem ok64 : check D64 c64 = true :=
  split_ok D64 D65 D66 12 56085 c65 c66 (by decide +kernel) (by decide +kernel) ok65 ok66

def D62 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 9386, 39444, 6394, 6392, 63857, 25802, 25738, 39188, 9386, 9384]
def c62 : T := .split 2 49925 c63 c64
theorem ok62 : check D62 c62 = true :=
  split_ok D62 D63 D64 2 49925 c63 c64 (by decide +kernel) (by decide +kernel) ok63 ok64

def D60 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 9386, 39444, 22778, 6392, 63857, 25802, 25738, 39188, 9386, 9384]
def c60 : T := .split 8 49409 c61 c62
theorem ok60 : check D60 c60 = true :=
  split_ok D60 D61 D62 8 49409 c61 c62 (by decide +kernel) (by decide +kernel) ok61 ok62

def D58 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 9386, 39444, 22778, 22776, 63857, 25802, 25738, 39188, 9386, 9384]
def c58 : T := .split 9 49921 c59 c60
theorem ok58 : check D58 c58 = true :=
  split_ok D58 D59 D60 9 49921 c59 c60 (by decide +kernel) (by decide +kernel) ok59 ok60

def D114 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 39444, 22778, 22592, 63857, 25802, 25738, 39188, 9386, 9384]
def c114 : T :=
(.split 13 9406
(.leaf 8382 56129)
(.split 5 1214
(.leaf 190 64321)
(.split 4 1182
(.leaf 1182 64353)
(.split 3 1166
(.leaf 142 65393)
(.split 2 1158
(.leaf 1158 64377)
(.split 5 3754
(.leaf 3242 62293)
(.split 10 57152
(.split 15 57152
(.leaf 8383 57152)
(.split 7 8381
(.leaf 8373 57154)
(.split 13 9534
(.leaf 56001 9534)
(.split 5 1342
(.leaf 56001 1342)
(.split 3 1294
(.leaf 56001 1294)
(.split 15 56000
(.leaf 56000 9535)
(.split 10 18115
(.leaf 17603 47932)
(.split 1 643
(.leaf 131 65404)
(.split 1 17091
(.leaf 16579 48956)
(.split 10 24384
(.split 14 24384
(.leaf 8383 24384)
(.split 9 7936
(.split 12 7936
(.leaf 255 7936)
(.split 4 17623
(.leaf 16599 48936)
(.split 2 17607
(.leaf 16583 48952)
(.split 12 65280
(.split 15 65280
(.leaf 255 65280)
(.split 8 34152
(.leaf 30871 34152)
(.split 9 36712
(.leaf 28823 36712)
(.split 13 27838
(.leaf 10430 54081)
(.split 5 4896
(.leaf 27871 4896)
(.split 11 3230
(.leaf 3230 62305)
(.split 5 38696
(.leaf 26839 38696)
(.split 11 19671
(.leaf 18647 46888)
(.leaf 10391 55144)))))))))
(.split 8 57697
(.leaf 6302 57697)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 7818
(.leaf 7306 58229)
(.split 5 7984
(.leaf 57551 7984)
(.split 9 54081
(.split 13 27838
(.leaf 10430 54081)
(.split 11 3230
(.leaf 3230 62305)
(.split 11 19671
(.leaf 18647 46888)
(.split 15 54112
(.leaf 10399 54112)
(.split 14 21344
(.leaf 10399 21344)
(.split 5 37665
(.leaf 26846 37665)
(.split 15 48960
(.leaf 16575 48960)
(.leaf 10391 55144))))))))
(.split 15 52064
(.leaf 12447 52064)
(.split 14 19296
(.leaf 12447 19296)
(.split 5 35617
(.leaf 28894 35617)
(.split 15 48960
(.leaf 16575 48960)
(.leaf 12503 53032))))))))))))))
(.split 13 15550
(.leaf 14526 49985)
(.split 5 7358
(.leaf 4286 58177)
(.split 12 7326
(.leaf 7326 58209)
(.split 11 3230
(.leaf 3230 62305)
(.split 9 59176
(.leaf 6359 59176)
(.split 15 33632
(.leaf 30879 33632)
(.split 8 58664
(.leaf 6359 58664)
(.split 15 34664
(.leaf 30871 34664)
(.leaf 1259 64276)))))))))))
(.split 14 31612
(.leaf 33922 31612)
(.split 8 41249
(.leaf 23774 41249)
(.split 8 41257
(.leaf 23766 41257)
(.split 2 41733
(.leaf 17658 41733)
(.split 2 41765
(.leaf 23770 41765)
(.split 8 41273
(.leaf 23750 41273)
(.split 12 47893
(.leaf 17642 47893)
(.split 9 41825
(.leaf 23710 41825)
(.split 8 41313
(.leaf 23710 41313)
(.split 4 1239
(.leaf 215 65320)
(.split 2 1223
(.leaf 199 65336)
(.split 11 43797
(.leaf 17642 43797)
(.split 9 45857
(.leaf 19678 45857)
(.split 8 45345
(.leaf 19678 45345)
(.split 2 45861
(.leaf 19674 45861)
(.split 4 41749
(.leaf 17642 41749)
(.split 9 43809
(.leaf 21726 43809)
(.split 13 15550
(.leaf 14526 51009)
(.leaf 6359 59176)))))))))))))))))))))))))))))
(.split 3 780
(.leaf 9395 780)
(.split 5 820
(.leaf 64715 820)
(.split 9 54081
(.split 13 11454
(.leaf 10430 54081)
(.split 11 3230
(.leaf 3230 62305)
(.split 5 5802
(.leaf 5290 60245)
(.split 9 49985
(.split 13 15550
(.leaf 12478 49985)
(.split 12 7326
(.leaf 7326 58209)
(.split 15 64276
(.leaf 1259 64276)
(.split 7 22741
(.leaf 6357 59178)
(.split 13 15678
(.leaf 49857 15678)
(.split 12 14615
(.leaf 50920 14615)
(.split 11 10519
(.leaf 50920 10519)
(.split 4 8471
(.leaf 50920 8471)
(.split 2 8455
(.leaf 50920 8455)
(.split 15 56000
(.leaf 49856 15679)
(.split 9 59176
(.leaf 6359 59176)
(.leaf 22679 42856))))))))))))
(.split 12 64256
(.split 15 64256
(.leaf 255 64256)
(.split 7 30869
(.leaf 30869 34666)
(.split 11 26903
(.leaf 38632 26903)
(.split 15 62240
(.leaf 2271 62240)
(.split 13 13088
(.leaf 2271 13088)
(.leaf 46760 18775))))))
(.split 8 57697
(.leaf 7326 57697)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 7818
(.leaf 7306 58229)
(.split 7 9401
(.leaf 8369 57158)
(.split 5 3263
(.split 15 64320
(.leaf 191 64320)
(.split 14 31552
(.leaf 191 31552)
(.split 14 27870
(.leaf 27870 37665)
(.split 11 44191
(.leaf 10399 21344)
(.split 15 45856
(.leaf 18655 45856)
(.split 13 13088
(.leaf 18655 13088)
(.split 4 42143
(.leaf 8351 23392)
(.split 3 42127
(.leaf 41103 23408)
(.split 15 57160
(.leaf 8375 57160)
(.split 10 42627
(.leaf 9347 23420)
(.split 1 41603
(.leaf 41091 24444)
(.split 8 17739
(.leaf 47780 17739)
(.split 8 25915
(.leaf 39620 25915)
(.split 7 22733
(.leaf 14501 51018)
(.leaf 45728 19807)))))))))))))))
(.split 7 14549
(.leaf 6341 51002)
(.split 11 18711
(.leaf 46824 18711)
(.split 15 54048
(.leaf 10463 54048)
(.split 15 55080
(.leaf 10455 55080)
(.split 4 17695
(.leaf 45792 17695)
(.split 3 17679
(.leaf 45792 17679)
(.split 15 53920
(.leaf 53920 11615)
(.split 5 19647
(.leaf 16575 47936)
(.split 14 31552
(.leaf 32958 31552)
(.split 14 27870
(.leaf 27870 37665)
(.split 11 19679
(.leaf 2271 62240)
(.leaf 10399 21344))))))))))))))))))))))
(.split 12 64256
(.split 15 64256
(.leaf 255 64256)
(.split 7 30869
(.leaf 30869 34666)
(.split 4 28951
(.leaf 36584 28951)
(.split 15 64288
(.leaf 223 64288)
(.split 13 15136
(.leaf 223 15136)
(.leaf 44712 20823))))))
(.split 8 57697
(.leaf 7326 57697)
(.split 4 5278
(.leaf 5278 60257)
(.split 5 6944
(.leaf 24799 6944)
(.split 3 5262
(.leaf 5262 60273)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 7818
(.leaf 7306 58229)
(.split 7 9401
(.leaf 8369 57158)
(.split 11 11008
(.split 13 11008
(.leaf 255 11008)
(.split 14 21758
(.leaf 17662 43777)
(.split 5 33983
(.leaf 32959 31552)
(.split 15 47936
(.leaf 16575 47936)
(.split 3 38031
(.leaf 32911 31600)
(.split 10 34435
(.leaf 1155 31612)
(.split 1 33411
(.leaf 32899 32636)
(.split 7 14549
(.leaf 6341 51002)
(.split 4 24855
(.leaf 36584 24855)
(.leaf 48808 16727))))))))))
(.split 8 53569
(.split 13 28350
(.leaf 10430 53569)
(.split 15 45344
(.leaf 19679 45344)
(.split 13 12576
(.leaf 19679 12576)
(.split 14 20190
(.leaf 19678 45345)
(.split 11 3742
(.leaf 3230 61793)
(.split 3 38031
(.leaf 32911 31600)
(.split 15 46376
(.leaf 18647 46376)
(.split 10 34435
(.leaf 1155 31612)
(.split 1 33411
(.leaf 32899 32636)
(.split 7 22741
(.leaf 6341 59194)
(.leaf 51924 13611)))))))))))
(.split 11 52033
(.split 13 13502
(.leaf 12478 52033)
(.split 7 12449
(.leaf 12449 53086)
(.split 11 60160
(.split 15 60160
(.leaf 255 60160)
(.split 7 26773
(.leaf 18581 46954)
(.split 4 24855
(.leaf 36584 24855)
(.split 15 64288
(.leaf 223 64288)
(.split 13 15136
(.leaf 223 15136)
(.leaf 44712 20823))))))
(.split 5 1215
(.split 15 64320
(.leaf 191 64320)
(.split 14 31552
(.leaf 191 31552)
(.split 14 29918
(.leaf 25822 39713)
(.split 4 46239
(.leaf 8351 23392)
(.split 15 47904
(.leaf 16607 47904)
(.split 13 15136
(.leaf 16607 15136)
(.split 3 46223
(.leaf 41103 23408)
(.split 15 57160
(.leaf 8375 57160)
(.split 10 42627
(.leaf 9347 23420)
(.split 1 41603
(.leaf 41091 24444)
(.split 8 13619
(.leaf 51916 13619)
(.split 8 21835
(.leaf 43700 21835)
(.split 7 22733
(.leaf 18637 46898)
(.leaf 43680 21855))))))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 4 16663
(.leaf 44776 16663)
(.split 15 56096
(.leaf 8415 56096)
(.split 15 57128
(.leaf 8407 57128)
(.split 3 17679
(.leaf 43744 17679)
(.split 15 55968
(.leaf 51872 13663)
(.split 5 17599
(.leaf 16575 47936)
(.split 14 31552
(.leaf 32958 31552)
(.split 14 29918
(.leaf 25822 39713)
(.split 4 21727
(.leaf 223 64288)
(.leaf 8351 23392)))))))))))))))
(.split 2 62309
(.leaf 3226 62309)
(.split 5 1215
(.split 15 64320
(.leaf 191 64320)
(.split 14 31552
(.leaf 191 31552)
(.split 14 29918
(.leaf 25822 39713)
(.split 4 46239
(.leaf 8351 23392)
(.split 15 47904
(.leaf 16607 47904)
(.split 13 15136
(.leaf 16607 15136)
(.split 3 46223
(.leaf 41103 23408)
(.split 15 57160
(.leaf 8375 57160)
(.split 10 42627
(.leaf 9347 23420)
(.split 1 41603
(.leaf 41091 24444)
(.split 8 17755
(.leaf 47780 17755)
(.split 7 22733
(.leaf 14501 51034)
(.leaf 43680 21855)))))))))))))
(.split 7 14549
(.leaf 6341 51002)
(.split 4 16663
(.leaf 44776 16663)
(.split 15 56096
(.leaf 8415 56096)
(.split 15 57128
(.leaf 8407 57128)
(.split 3 17679
(.leaf 43744 17679)
(.split 15 55968
(.leaf 51872 13663)
(.split 5 17599
(.leaf 16575 47936)
(.split 14 31552
(.leaf 32958 31552)
(.split 14 29918
(.leaf 25822 39713)
(.split 4 17631
(.leaf 223 64288)
(.leaf 8351 23392))))))))))))))))))))))))))))))))))
theorem ok114 : check D114 c114 = true := by decide +kernel

def D116 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 39444, 22592, 184, 63857, 25802, 25738, 39188, 9386, 9384]
def c116 : T :=
(.split 13 9918
(.leaf 8382 55617)
(.split 5 1726
(.leaf 190 63809)
(.split 4 1694
(.leaf 1182 63841)
(.split 3 1678
(.leaf 142 64881)
(.split 2 1670
(.leaf 1158 63865)
(.split 5 3754
(.leaf 3242 62293)
(.split 10 56640
(.split 15 56640
(.leaf 8383 56640)
(.split 7 8381
(.leaf 8373 57154)
(.split 2 17671
(.leaf 47864 17671)
(.split 7 8893
(.leaf 8893 56642)
(.split 3 1806
(.leaf 39137 1806)
(.split 5 820
(.leaf 64715 820)
(.split 10 1794
(.leaf 39137 1794)
(.split 13 9020
(.leaf 56514 9020)
(.split 1 770
(.leaf 39137 770)
(.split 4 18199
(.leaf 47336 18199)
(.split 10 18179
(.leaf 47336 18179)
(.split 1 17155
(.leaf 47336 17155)
(.split 4 18263
(.leaf 47272 18263)
(.split 2 18247
(.leaf 47272 18247)
(.split 10 18243
(.leaf 47272 18243)
(.split 1 17219
(.leaf 47272 17219)
(.split 15 56512
(.leaf 39104 26431)
(.split 10 23872
(.split 14 23872
(.leaf 8383 23872)
(.split 13 58172
(.leaf 7363 58172)
(.split 8 49473
(.leaf 14526 49473)
(.split 12 15616
(.leaf 255 15616)
(.split 3 50895
(.leaf 49359 15664)
(.split 12 15624
(.leaf 247 15624)
(.leaf 23683 41852)))))))
(.split 14 31612
(.leaf 33922 31612)
(.split 9 41761
(.leaf 23774 41761)
(.split 9 41769
(.leaf 23766 41769)
(.split 2 41733
(.leaf 17658 41733)
(.split 2 41765
(.leaf 23770 41765)
(.split 9 41785
(.leaf 23750 41785)
(.split 12 47877
(.leaf 17658 47877)
(.split 8 41313
(.leaf 23710 41313)
(.split 5 18106
(.leaf 17594 47941)
(.split 8 37153
(.leaf 27870 37153)
(.split 2 37669
(.leaf 27866 37669)
(.split 11 43781
(.leaf 17658 43781)
(.split 5 35621
(.leaf 29914 35621)
(.leaf 33922 6972))))))))))))))))))))))))))))))))
(.split 3 780
(.leaf 9395 780)
(.split 5 820
(.leaf 64715 820)
(.split 8 53569
(.split 13 11966
(.leaf 10430 53569)
(.split 11 3742
(.leaf 3230 61793)
(.split 5 5802
(.leaf 5290 60245)
(.split 8 49473
(.split 13 16062
(.leaf 12478 49473)
(.split 12 7838
(.leaf 7326 57697)
(.split 15 64276
(.leaf 1259 64276)
(.split 7 22741
(.leaf 6357 59178)
(.split 2 30983
(.leaf 34552 30983)
(.split 15 33636
(.leaf 31899 33636)
(.split 9 34536
(.leaf 34536 30999)
(.split 15 65304
(.leaf 231 65304)
(.leaf 39632 25903)))))))))
(.split 12 63744
(.split 15 63744
(.leaf 255 63744)
(.split 7 30869
(.leaf 30869 34666)
(.split 1 30979
(.leaf 34556 30979)
(.split 1 30995
(.leaf 34540 30995)
(.split 2 30983
(.leaf 34552 30983)
(.split 15 64792
(.leaf 231 64792)
(.leaf 33508 32027)))))))
(.split 9 58209
(.leaf 7326 58209)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 7818
(.leaf 7306 58229)
(.split 7 9913
(.leaf 8889 56646)
(.split 1 770
(.leaf 39141 770)
(.split 1 17155
(.leaf 48364 17155)
(.split 13 10042
(.leaf 39109 10042)
(.split 1 17219
(.leaf 48300 17219)
(.split 15 55492
(.leaf 39108 26427)
(.split 11 19159
(.leaf 18647 46376)
(.split 15 53600
(.leaf 10399 53600)
(.split 14 20832
(.leaf 10399 20832)
(.split 5 37153
(.leaf 27870 37153)
(.split 15 47424
(.leaf 16575 47424)
(.leaf 10391 54632))))))))))))))))))))
(.split 12 63744
(.split 15 63744
(.leaf 255 63744)
(.split 7 30869
(.leaf 30869 34666)
(.split 1 30979
(.leaf 34556 30979)
(.split 1 30995
(.leaf 34540 30995)
(.split 11 3860
(.leaf 33002 3860)
(.split 2 30983
(.leaf 34552 30983)
(.split 15 64792
(.leaf 231 64792)
(.leaf 33508 32027))))))))
(.split 9 58209
(.leaf 7326 58209)
(.split 4 5790
(.leaf 5278 59745)
(.split 5 6432
(.leaf 24799 6432)
(.split 3 5774
(.leaf 5262 59761)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 7818
(.leaf 7306 58229)
(.split 7 9913
(.leaf 8889 56646)
(.split 1 770
(.leaf 39141 770)
(.split 1 17155
(.leaf 48364 17155)
(.split 13 10042
(.leaf 39109 10042)
(.split 1 17219
(.leaf 48300 17219)
(.split 15 55492
(.leaf 39108 26427)
(.split 4 17111
(.leaf 16599 48424)
(.split 15 55648
(.leaf 8351 55648)
(.split 14 22880
(.leaf 8351 22880)
(.split 5 39201
(.leaf 25822 39201)
(.split 15 47424
(.leaf 16575 47424)
(.leaf 8343 56680)))))))))))))))))))))))))))))
theorem ok116 : check D116 c116 = true := by decide +kernel

def D118 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 39444, 186, 32, 63857, 25802, 25738, 39188, 9386, 9384]
def c118 : T :=
(.split 13 8992
(.leaf 6367 8992)
(.split 5 800
(.leaf 6367 800)
(.split 14 23774
(.leaf 23774 41761)
(.split 15 33632
(.leaf 31903 33632)
(.split 12 7326
(.leaf 7326 58209)
(.split 5 4896
(.leaf 27871 4896)
(.split 11 3230
(.leaf 3230 62305)
(.split 5 2848
(.leaf 29919 2848)
(.split 4 1182
(.leaf 1182 64353)
(.split 3 33935
(.leaf 32911 31600)
(.split 15 34664
(.leaf 30871 34664)
(.split 2 1158
(.leaf 1158 64377)
(.split 15 64276
(.leaf 1259 64276)
(.split 10 34435
(.leaf 33923 31612)
(.split 1 33411
(.leaf 32899 32636)
(.split 8 25899
(.leaf 39636 25899)
(.split 7 55508
(.leaf 39124 26411)
(.leaf 737 64798))))))))))))))))))
theorem ok118 : check D118 c118 = true := by decide +kernel

def D120 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 39444, 32, 152, 63857, 25802, 25738, 39188, 9386, 9384]
def c120 : T :=
(.split 13 8480
(.leaf 6367 8480)
(.split 5 288
(.leaf 6367 288)
(.split 14 24286
(.leaf 23774 41249)
(.split 15 33120
(.leaf 31903 33120)
(.split 12 7838
(.leaf 7326 57697)
(.split 5 4384
(.leaf 27871 4384)
(.split 11 3742
(.leaf 3230 61793)
(.split 5 2336
(.leaf 29919 2336)
(.split 4 1694
(.leaf 1182 63841)
(.split 3 34447
(.leaf 32911 31088)
(.split 15 34152
(.leaf 30871 34152)
(.leaf 64148 1387))))))))))))
theorem ok120 : check D120 c120 = true := by decide +kernel

def D122 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 39444, 154, 16, 63857, 25802, 25738, 39188, 9386, 9384]
def c122 : T :=
(.split 13 25774
(.leaf 8366 56145)
(.split 5 1198
(.leaf 174 64337)
(.split 3 1166
(.leaf 142 65393)
(.split 4 792
(.leaf 31975 792)
(.split 2 1158
(.leaf 1158 64377)
(.split 4 1816
(.leaf 30951 1816)
(.split 4 1690
(.leaf 1178 64357)
(.split 5 3246
(.leaf 2222 62289)
(.split 10 7952
(.split 12 7952
(.leaf 239 7952)
(.split 15 57168
(.leaf 8367 57168)
(.split 14 24400
(.leaf 8367 24400)
(.split 7 8365
(.leaf 8365 57170)
(.split 3 1294
(.leaf 39665 1294)
(.split 5 816
(.leaf 63695 816)
(.split 2 17671
(.leaf 47864 17671)
(.split 13 9518
(.leaf 39633 9518)
(.split 2 17735
(.leaf 47800 17735)
(.split 15 56016
(.leaf 39632 25903)
(.split 1 643
(.leaf 131 65404)
(.split 1 17091
(.leaf 16579 48956)
(.split 12 65296
(.split 15 65296
(.leaf 239 65296)
(.split 8 34152
(.leaf 30871 34152)
(.split 2 31879
(.leaf 30855 34680)
(.split 15 65304
(.leaf 231 65304)
(.leaf 31899 33636)))))
(.split 3 7310
(.leaf 6286 58225)
(.split 5 7984
(.leaf 57551 7984)
(.split 2 58213
(.leaf 7322 58213)
(.split 13 59192
(.leaf 6343 59192)
(.split 4 50001
(.leaf 14510 50001)
(.split 3 50383
(.leaf 49359 16176)
(.leaf 14478 50033))))))))))))))))))))
(.split 12 6940
(.leaf 58595 6940)
(.split 11 2844
(.leaf 58595 2844)
(.split 3 780
(.leaf 58595 780)
(.split 5 816
(.leaf 63695 816)
(.split 12 64272
(.split 15 64272
(.leaf 239 64272)
(.split 7 30869
(.leaf 30869 34666)
(.split 2 30983
(.leaf 34552 30983)
(.split 15 65304
(.leaf 231 65304)
(.split 11 3864
(.leaf 231 3864)
(.split 15 33636
(.leaf 31899 33636)
(.leaf 39632 25903)))))))
(.split 3 7310
(.leaf 7310 58225)
(.split 5 6960
(.leaf 57551 6960)
(.split 8 57705
(.leaf 7318 57705)
(.split 2 7302
(.leaf 7302 58233)
(.leaf 7322 58213)))))))))))))))))))
theorem ok122 : check D122 c122 = true := by decide +kernel

def D124 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 512, 154, 136, 63857, 25802, 25738, 39188, 9386, 9384]
def c124 : T :=
(.leaf 8873 56662)
theorem ok124 : check D124 c124 = true := by decide +kernel

def D126 : List ℕ := [32768, 63865, 31970, 256, 29898, 55573, 32768, 38932, 154, 136, 63857, 25802, 25738, 39188, 9386, 9384]
def c126 : T :=
(.leaf 39157 1802)
theorem ok126 : check D126 c126 = true := by decide +kernel

def D128 : List ℕ := [32768, 63865, 31970, 63557, 29898, 55573, 32768, 38932, 154, 136, 256, 25802, 25738, 39188, 9386, 9384]
def c128 : T :=
(.leaf 39157 1794)
theorem ok128 : check D128 c128 = true := by decide +kernel

def D130 : List ℕ := [32768, 63865, 31970, 4, 29898, 55573, 32768, 38932, 154, 136, 63601, 25802, 25738, 39188, 9386, 9384]
def c130 : T :=
(.leaf 64755 780)
theorem ok130 : check D130 c130 = true := by decide +kernel

def D132 : List ℕ := [32768, 63865, 31970, 63553, 29898, 276, 32768, 38932, 154, 136, 63601, 25802, 25738, 39188, 9386, 9384]
def c132 : T :=
(.leaf 64715 820)
theorem ok132 : check D132 c132 = true := by decide +kernel

def D134 : List ℕ := [32768, 256, 31970, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 39188, 9386, 9384]
def c134 : T :=
(.leaf 39157 770)
theorem ok134 : check D134 c134 = true := by decide +kernel

def D136 : List ℕ := [32768, 63609, 1024, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 39188, 9386, 9384]
def c136 : T :=
(.leaf 63739 1796)
theorem ok136 : check D136 c136 = true := by decide +kernel

def D138 : List ℕ := [32768, 16385, 30946, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 39188, 9386, 9384]
def c138 : T :=
(.leaf 48380 17155)
theorem ok138 : check D138 c138 = true := by decide +kernel

def D140 : List ℕ := [32768, 47224, 30946, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 256, 9386, 9384]
def c140 : T :=
(.leaf 39125 10026)
theorem ok140 : check D140 c140 = true := by decide +kernel

def D142 : List ℕ := [32768, 64, 30946, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 38932, 9386, 9384]
def c142 : T :=
(.leaf 48316 17219)
theorem ok142 : check D142 c142 = true := by decide +kernel

def D144 : List ℕ := [32768, 47160, 30946, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 38932, 9386, 128]
def c144 : T :=
(.leaf 39124 26411)
theorem ok144 : check D144 c144 = true := by decide +kernel

def D146 : List ℕ := [32768, 47160, 30946, 63553, 29898, 55297, 32768, 38932, 16, 136, 63601, 25802, 25738, 38932, 9386, 9256]
def c146 : T :=
(.split 13 26286
(.leaf 8366 55633)
(.split 4 1304
(.leaf 30951 1304)
(.split 2 1670
(.leaf 134 64889)
(.split 2 17095
(.leaf 16583 48440)
(.split 4 1690
(.leaf 1178 64357)
(.split 5 3758
(.leaf 2222 61777)
(.split 10 7440
(.split 12 7440
(.leaf 239 7440)
(.split 15 56656
(.leaf 8367 56656)
(.split 14 23888
(.leaf 8367 23888)
(.split 13 58156
(.leaf 7379 58156)
(.split 12 15632
(.leaf 239 15632)
(.split 3 50895
(.leaf 49359 15664)
(.split 15 33136
(.leaf 30863 33136)
(.split 14 24274
(.leaf 23762 41773)
(.split 12 16018
(.leaf 7314 58221)
(.split 2 1767
(.leaf 231 64792)
(.split 12 24211
(.leaf 23699 41836)
(.split 14 16752
(.leaf 14479 16752)
(.split 5 33073
(.leaf 30926 33073)
(.split 13 32398
(.leaf 14478 49521)
(.split 11 10512
(.leaf 239 10512)
(.split 4 8464
(.leaf 239 8464)
(.split 3 7822
(.leaf 6286 57713)
(.leaf 23731 41804))))))))))))))))))
(.split 12 6940
(.leaf 58595 6940)
(.split 11 2844
(.leaf 58595 2844)
(.split 12 63760
(.split 15 63760
(.leaf 239 63760)
(.split 9 34664
(.leaf 30871 34664)
(.split 2 31367
(.leaf 30855 34168)
(.split 15 64792
(.leaf 231 64792)
(.leaf 31899 33636)))))
(.split 3 7822
(.leaf 7310 57713)
(.split 5 6448
(.leaf 57551 6448)
(.split 9 58217
(.leaf 7318 58217)
(.split 2 7814
(.leaf 7302 57721)
(.leaf 7322 58213)))))))))))))))
theorem ok146 : check D146 c146 = true := by decide +kernel

def D148 : List ℕ := [32768, 47160, 30946, 63553, 29898, 55297, 32768, 38932, 138, 8, 63601, 25802, 25738, 38932, 9386, 9256]
def c148 : T :=
(.split 13 59176
(.leaf 6359 59176)
(.split 3 51017
(.leaf 14518 51017)
(.split 14 23766
(.leaf 23766 41769)
(.split 12 15510
(.leaf 15510 50025)
(.split 12 22679
(.leaf 22679 42856)
(.split 13 16136
(.leaf 247 16136)
(.split 3 7944
(.leaf 247 7944)
(.split 14 23798
(.leaf 16630 48905)
(.split 5 40119
(.leaf 39095 26440)
(.split 15 48968
(.leaf 16567 48968)
(.leaf 6359 50984)))))))))))
theorem ok148 : check D148 c148 = true := by decide +kernel

def D150 : List ℕ := [32768, 47160, 30946, 63553, 29898, 55297, 32768, 38932, 8, 128, 63601, 25802, 25738, 38932, 9386, 9256]
def c150 : T :=
(.split 13 58664
(.leaf 6359 58664)
(.split 3 50505
(.leaf 14518 50505)
(.split 14 24278
(.leaf 23766 41257)
(.split 12 16022
(.leaf 15510 49513)
(.split 12 23191
(.leaf 22679 42344)
(.split 13 15624
(.leaf 247 15624)
(.split 3 7432
(.leaf 247 7432)
(.split 14 24310
(.leaf 16630 48393)
(.split 5 40631
(.leaf 39095 25928)
(.split 15 48456
(.leaf 16567 48456)
(.leaf 6359 50472)))))))))))
theorem ok150 : check D150 c150 = true := by decide +kernel

def D152 : List ℕ := [32768, 47160, 8192, 63553, 29898, 55297, 32768, 38932, 130, 128, 63601, 25802, 25738, 38932, 9386, 9256]
def c152 : T :=
(.split 13 8964
(.leaf 1275 8964)
(.split 14 24314
(.leaf 17658 41733)
(.split 5 40635
(.leaf 40123 25412)
(.split 15 47940
(.leaf 17595 47940)
(.split 12 7834
(.leaf 7322 58213)
(.split 13 31492
(.leaf 1275 31492)
(.split 11 3738
(.leaf 3226 62309)
(.split 4 1690
(.leaf 1178 64357)
(.split 13 31508
(.leaf 1259 31508)
(.split 15 58148
(.leaf 7387 58148)
(.split 3 34443
(.leaf 33931 31604)
(.split 10 34435
(.leaf 33923 31612)
(.split 1 23251
(.leaf 6355 59180)
(.split 1 739
(.leaf 227 65308)
(.split 1 8835
(.leaf 8323 57212)
(.split 1 33411
(.leaf 32898 32636)
(.split 15 65284
(.leaf 251 65284)
(.split 10 24275
(.leaf 23763 41772)
(.leaf 9379 56156)))))))))))))))))))
theorem ok152 : check D152 c152 = true := by decide +kernel

def D154 : List ℕ := [32768, 47160, 22592, 63553, 29898, 55297, 32768, 38932, 130, 128, 63601, 25802, 25738, 38932, 9386, 9256]
def c154 : T :=
(.split 13 9914
(.leaf 9402 56133)
(.split 4 1690
(.leaf 1178 64357)
(.split 5 3754
(.leaf 3242 62293)
(.split 7 9913
(.leaf 8369 57158)
(.split 2 54085
(.split 13 11962
(.leaf 11450 54085)
(.split 11 3738
(.leaf 3226 62309)
(.split 5 5802
(.leaf 5290 60245)
(.split 7 11961
(.leaf 10401 55110)
(.split 2 49989
(.split 13 16058
(.leaf 13498 49989)
(.split 12 7834
(.leaf 7322 58213)
(.split 15 64276
(.leaf 1259 64276)
(.split 14 18244
(.leaf 47291 18244)
(.split 1 23251
(.leaf 6355 59180)
(.split 1 8835
(.leaf 8323 57212)
(.split 7 30869
(.leaf 30869 34666)
(.leaf 34024 31511))))))))
(.split 12 64260
(.split 15 64260
(.leaf 1275 64260)
(.split 1 31379
(.leaf 30867 34668)
(.split 14 24404
(.leaf 41131 24404)
(.split 7 30869
(.leaf 28805 36730)
(.leaf 34024 31511)))))
(.split 3 7818
(.leaf 7306 58229)
(.split 5 3771
(.split 15 64324
(.leaf 1211 64324)
(.split 14 31556
(.leaf 1211 31556)
(.split 14 28378
(.leaf 27866 37669)
(.split 11 44699
(.leaf 11419 21348)
(.split 15 45860
(.leaf 19675 45860)
(.split 13 13092
(.leaf 19675 13092)
(.split 4 42651
(.leaf 9371 23396)
(.split 3 48779
(.leaf 42123 23412)
(.split 10 42627
(.leaf 42115 23420)
(.split 1 15027
(.leaf 14515 51020)
(.split 12 7940
(.leaf 33018 7940)
(.split 1 41603
(.leaf 32898 32636)
(.split 15 57156
(.leaf 8379 57156)
(.split 10 16051
(.leaf 15539 49996)
(.leaf 17603 47932)))))))))))))))
(.split 7 14549
(.leaf 4293 53050)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 20154
(.leaf 17594 47941)
(.leaf 27866 37669))))))))))))
(.split 12 64260
(.split 15 64260
(.leaf 1275 64260)
(.split 1 31379
(.leaf 30867 34668)
(.split 11 3860
(.leaf 33002 3860)
(.split 14 24404
(.leaf 41131 24404)
(.split 7 30869
(.leaf 30853 34682)
(.leaf 34024 31511))))))
(.split 4 5786
(.leaf 5274 60261)
(.split 5 6948
(.leaf 25819 6948)
(.split 3 7818
(.leaf 7306 58229)
(.split 11 11012
(.split 13 11012
(.leaf 1275 11012)
(.split 14 22266
(.leaf 17658 43781)
(.split 5 34491
(.leaf 33979 31556)
(.split 15 47940
(.leaf 17595 47940)
(.split 3 40587
(.leaf 33931 31604)
(.split 10 34435
(.leaf 33923 31612)
(.split 1 15059
(.leaf 14547 50988)
(.split 12 7956
(.leaf 33002 7956)
(.split 1 33411
(.leaf 32898 32636)
(.split 15 57172
(.leaf 8363 57172)
(.split 10 16083
(.leaf 15571 49964)
(.split 15 47964
(.leaf 17571 47964)
(.split 4 18139
(.leaf 17627 47908)
(.leaf 9371 56164))))))))))))))
(.split 11 52037
(.split 13 14010
(.leaf 13498 52037)
(.split 1 21187
(.leaf 4291 61244)
(.split 7 12961
(.leaf 12449 53086)
(.split 11 60164
(.split 15 60164
(.leaf 1275 60164)
(.split 1 27283
(.leaf 26771 38764)
(.split 12 7956
(.leaf 33002 7956)
(.split 14 20244
(.leaf 33002 20244)
(.split 7 26773
(.leaf 18565 46970)
(.leaf 34024 27415))))))
(.split 5 1723
(.split 15 64324
(.leaf 1211 64324)
(.split 14 31556
(.leaf 1211 31556)
(.split 14 30426
(.leaf 25818 39717)
(.split 4 46747
(.leaf 9371 23396)
(.split 15 47908
(.leaf 17627 47908)
(.split 13 15140
(.leaf 17627 15140)
(.split 3 48779
(.leaf 42123 23412)
(.split 10 42627
(.leaf 42115 23420)
(.split 1 15027
(.leaf 10419 55116)
(.split 12 7940
(.leaf 33018 7940)
(.split 1 41603
(.leaf 32898 32636)
(.split 15 57156
(.leaf 8379 57156)
(.split 10 16051
(.leaf 15539 49996)
(.leaf 17603 47932))))))))))))))
(.split 7 14549
(.leaf 6341 51002)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 18106
(.leaf 17594 47941)
(.leaf 25818 39717)))))))))
(.split 5 1723
(.split 15 64324
(.leaf 1211 64324)
(.split 14 31556
(.leaf 1211 31556)
(.split 14 30426
(.leaf 25818 39717)
(.split 4 46747
(.leaf 9371 23396)
(.split 15 47908
(.leaf 17627 47908)
(.split 13 15140
(.leaf 17627 15140)
(.split 3 48779
(.leaf 42123 23412)
(.split 10 42627
(.leaf 42115 23420)
(.split 1 15027
(.leaf 14515 51020)
(.split 12 7940
(.leaf 33018 7940)
(.split 11 3844
(.leaf 33018 3844)
(.split 1 41603
(.leaf 32898 32636)
(.split 15 57156
(.leaf 8379 57156)
(.split 10 16051
(.leaf 15539 49996)
(.leaf 17603 47932)))))))))))))))
(.split 7 14549
(.leaf 6341 51002)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 18106
(.leaf 17594 47941)
(.leaf 25818 39717))))))))))))))))
theorem ok154 : check D154 c154 = true := by decide +kernel

def D155 : List ℕ := [32768, 47160, 162, 63553, 29898, 55297, 32768, 38932, 130, 128, 63601, 25802, 25738, 38932, 9386, 9256]
def c155 : T :=
(.split 2 8996
(.split 13 8996
(.leaf 7387 8996)
(.split 14 24282
(.leaf 23770 41765)
(.split 15 33636
(.leaf 31899 33636)
(.split 12 7834
(.leaf 7322 58213)
(.split 5 4900
(.leaf 27867 4900)
(.split 11 3738
(.leaf 3226 62309)
(.split 5 2852
(.leaf 29915 2852)
(.split 4 1690
(.leaf 1178 64357)
(.split 15 64276
(.leaf 1259 64276)
(.split 3 34443
(.leaf 33931 31604)
(.split 10 34435
(.leaf 33923 31612)
(.split 1 31379
(.leaf 30867 34668)
(.split 1 739
(.leaf 227 65308)
(.split 1 33411
(.leaf 32898 32636)
(.split 15 34660
(.leaf 30875 34660)
(.split 10 32403
(.leaf 31891 33644)
(.leaf 1251 64284)))))))))))))))))
(.split 12 64276
(.split 15 64276
(.leaf 1259 64276)
(.split 1 31379
(.leaf 30867 34668)
(.split 11 3860
(.leaf 33002 3860)
(.split 4 1812
(.leaf 33002 1812)
(.split 14 24404
(.leaf 41131 24404)
(.split 7 30869
(.leaf 30869 34666)
(.leaf 34024 31511)))))))
(.split 3 7818
(.leaf 7306 58229)
(.split 5 6964
(.leaf 58571 6964)
(.split 11 11028
(.split 13 11028
(.leaf 1259 11028)
(.split 14 22250
(.leaf 17642 43797)
(.split 5 34475
(.leaf 33963 31572)
(.split 15 47956
(.leaf 17579 47956)
(.split 3 40587
(.leaf 33931 31604)
(.split 10 34435
(.leaf 33923 31612)
(.split 1 15059
(.leaf 14547 50988)
(.split 12 7956
(.leaf 33002 7956)
(.split 4 1812
(.leaf 33002 1812)
(.split 1 33411
(.leaf 32898 32636)
(.split 15 57172
(.leaf 8363 57172)
(.split 10 16083
(.leaf 15571 49964)
(.split 15 47964
(.leaf 17571 47964)
(.split 3 18123
(.leaf 17611 47924)
(.leaf 9355 56180)))))))))))))))
(.split 4 8980
(.split 13 8980
(.leaf 1259 8980)
(.split 14 24298
(.leaf 17642 41749)
(.split 5 34475
(.leaf 33963 31572)
(.split 15 47956
(.leaf 17579 47956)
(.split 3 40587
(.leaf 33931 31604)
(.split 10 34435
(.leaf 33923 31612)
(.split 1 15059
(.leaf 14547 50988)
(.split 12 7956
(.leaf 33002 7956)
(.split 11 3860
(.leaf 33002 3860)
(.split 1 33411
(.leaf 32898 32636)
(.split 15 57172
(.leaf 8363 57172)
(.split 10 16083
(.leaf 15571 49964)
(.split 15 47964
(.leaf 17571 47964)
(.split 3 18123
(.leaf 17611 47924)
(.leaf 9355 56180)))))))))))))))
(.split 4 54101
(.split 13 11946
(.leaf 11434 54101)
(.split 7 10913
(.leaf 10401 55134)
(.split 11 52053
(.split 13 13994
(.leaf 13482 52053)
(.split 1 23235
(.leaf 6339 59196)
(.split 7 12961
(.leaf 12449 53086)
(.split 11 60180
(.split 15 60180
(.leaf 1259 60180)
(.split 1 27283
(.leaf 26771 38764)
(.split 12 7956
(.leaf 33002 7956)
(.split 14 20244
(.leaf 33002 20244)
(.split 7 26773
(.leaf 18581 46954)
(.leaf 34024 27415))))))
(.split 4 58132
(.split 15 58132
(.leaf 1259 58132)
(.split 1 25235
(.leaf 24723 40812)
(.split 12 7956
(.leaf 33002 7956)
(.split 14 18196
(.leaf 33002 18196)
(.split 7 24725
(.leaf 16533 49002)
(.leaf 34024 25367))))))
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 3 32458
(.leaf 25802 39733)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33002 7956)
(.split 14 24404
(.leaf 41130 24404)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 22741
(.leaf 6357 59178)
(.leaf 42152 23383))))))))))
(.split 13 15156
(.leaf 50378 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33002 7956)
(.split 14 24404
(.leaf 41130 24404)
(.split 7 14517
(.leaf 8373 57162)
(.leaf 42152 23383))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 18090
(.leaf 17578 47957)
(.split 3 24266
(.leaf 17610 47925)
(.split 3 32458
(.leaf 25802 39733)
(.split 13 15156
(.leaf 33931 15156)
(.leaf 42152 23383)))))))))))))
(.split 4 50005
(.split 13 16042
(.leaf 13482 50005)
(.split 1 23235
(.leaf 6339 59196)
(.split 7 15009
(.leaf 12449 51038)
(.split 4 58132
(.split 15 58132
(.leaf 1259 58132)
(.split 1 25235
(.leaf 24723 40812)
(.split 12 7956
(.leaf 33002 7956)
(.split 11 3860
(.leaf 33002 3860)
(.split 14 18196
(.leaf 33002 18196)
(.split 7 24725
(.leaf 16533 49002)
(.leaf 34024 25367)))))))
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 3 32458
(.leaf 25802 39733)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33002 7956)
(.split 11 3860
(.leaf 33002 3860)
(.split 14 24404
(.leaf 41130 24404)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 22741
(.leaf 6357 59178)
(.leaf 42152 23383)))))))))))
(.split 13 15156
(.leaf 50378 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33002 7956)
(.split 11 3860
(.leaf 33002 3860)
(.split 14 24404
(.leaf 41130 24404)
(.split 7 14517
(.leaf 8373 57162)
(.leaf 42152 23383)))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 18090
(.leaf 17578 47957)
(.split 3 24266
(.leaf 17610 47925)
(.split 3 32458
(.leaf 25802 39733)
(.split 13 15156
(.leaf 33931 15156)
(.leaf 42152 23383))))))))))))
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 3 32458
(.leaf 25802 39733)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33002 7956)
(.split 11 3860
(.leaf 33002 3860)
(.split 14 24404
(.leaf 41130 24404)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 22741
(.leaf 4309 61226)
(.leaf 42152 23383)))))))))))
(.split 13 15156
(.leaf 50378 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33002 7956)
(.split 11 3860
(.leaf 33002 3860)
(.split 14 24404
(.leaf 41130 24404)
(.split 7 14517
(.leaf 12469 51018)
(.leaf 42152 23383)))))))))))
(.split 7 14549
(.leaf 4309 53034)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 18090
(.leaf 17578 47957)
(.split 3 24266
(.leaf 17610 47925)
(.split 3 32458
(.leaf 25802 39733)
(.split 13 15156
(.leaf 33931 15156)
(.leaf 42152 23383))))))))))))
(.split 11 52053
(.split 13 13994
(.leaf 13482 52053)
(.split 1 21187
(.leaf 4291 61244)
(.split 7 12961
(.leaf 12449 53086)
(.split 11 60180
(.split 15 60180
(.leaf 1259 60180)
(.split 1 27283
(.leaf 26771 38764)
(.split 12 7956
(.leaf 33002 7956)
(.split 14 20244
(.leaf 33002 20244)
(.split 4 1812
(.leaf 33002 1812)
(.split 7 26773
(.leaf 18581 46954)
(.leaf 34024 27415)))))))
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 3 32458
(.leaf 25802 39733)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33002 7956)
(.split 4 1812
(.leaf 33002 1812)
(.split 14 24404
(.leaf 41130 24404)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 22741
(.leaf 6357 59178)
(.leaf 42152 23383)))))))))))
(.split 13 15156
(.leaf 50378 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33002 7956)
(.split 4 1812
(.leaf 33002 1812)
(.split 14 24404
(.leaf 41130 24404)
(.split 7 14517
(.leaf 10421 55114)
(.leaf 42152 23383)))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 18090
(.leaf 17578 47957)
(.split 3 24266
(.leaf 17610 47925)
(.split 3 32458
(.leaf 25802 39733)
(.split 13 15156
(.leaf 33931 15156)
(.leaf 42152 23383))))))))))))
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 3 32458
(.leaf 25802 39733)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33002 7956)
(.split 11 3860
(.leaf 33002 3860)
(.split 4 1812
(.leaf 33002 1812)
(.split 14 24404
(.leaf 41130 24404)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 22741
(.leaf 6357 59178)
(.leaf 42152 23383))))))))))))
(.split 13 15156
(.leaf 50378 15156)
(.split 1 23251
(.leaf 6355 59180)
(.split 12 7956
(.leaf 33002 7956)
(.split 11 3860
(.leaf 33002 3860)
(.split 4 1812
(.leaf 33002 1812)
(.split 14 24404
(.leaf 41130 24404)
(.split 7 14517
(.leaf 14517 51018)
(.leaf 42152 23383))))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 14 32638
(.leaf 32897 32638)
(.split 5 18090
(.leaf 17578 47957)
(.split 3 24266
(.leaf 17610 47925)
(.split 3 32458
(.leaf 25802 39733)
(.split 13 15156
(.leaf 33931 15156)
(.leaf 42152 23383))))))))))))))))
theorem ok155 : check D155 c155 = true := by decide +kernel

def D153 : List ℕ := [32768, 47160, 22754, 63553, 29898, 55297, 32768, 38932, 130, 128, 63601, 25802, 25738, 38932, 9386, 9256]
def c153 : T := .split 2 56133 c154 c155
theorem ok153 : check D153 c153 = true :=
  split_ok D153 D154 D155 2 56133 c154 c155 (by decide +kernel) (by decide +kernel) ok154 ok155

def D151 : List ℕ := [32768, 47160, 30946, 63553, 29898, 55297, 32768, 38932, 130, 128, 63601, 25802, 25738, 38932, 9386, 9256]
def c151 : T := .split 2 8964 c152 c153
theorem ok151 : check D151 c151 = true :=
  split_ok D151 D152 D153 2 8964 c152 c153 (by decide +kernel) (by decide +kernel) ok152 ok153

def D149 : List ℕ := [32768, 47160, 30946, 63553, 29898, 55297, 32768, 38932, 138, 128, 63601, 25802, 25738, 38932, 9386, 9256]
def c149 : T := .split 8 58664 c150 c151
theorem ok149 : check D149 c149 = true :=
  split_ok D149 D150 D151 8 58664 c150 c151 (by decide +kernel) (by decide +kernel) ok150 ok151

def D147 : List ℕ := [32768, 47160, 30946, 63553, 29898, 55297, 32768, 38932, 138, 136, 63601, 25802, 25738, 38932, 9386, 9256]
def c147 : T := .split 9 59176 c148 c149
theorem ok147 : check D147 c147 = true :=
  split_ok D147 D148 D149 9 59176 c148 c149 (by decide +kernel) (by decide +kernel) ok148 ok149

def D145 : List ℕ := [32768, 47160, 30946, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 38932, 9386, 9256]
def c145 : T := .split 8 55633 c146 c147
theorem ok145 : check D145 c145 = true :=
  split_ok D145 D146 D147 8 55633 c146 c147 (by decide +kernel) (by decide +kernel) ok146 ok147

def D143 : List ℕ := [32768, 47160, 30946, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 38932, 9386, 9384]
def c143 : T := .split 15 55508 c144 c145
theorem ok143 : check D143 c143 = true :=
  split_ok D143 D144 D145 15 55508 c144 c145 (by decide +kernel) (by decide +kernel) ok144 ok145

def D141 : List ℕ := [32768, 47224, 30946, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 38932, 9386, 9384]
def c141 : T := .split 1 17219 c142 c143
theorem ok141 : check D141 c141 = true :=
  split_ok D141 D142 D143 1 17219 c142 c143 (by decide +kernel) (by decide +kernel) ok142 ok143

def D139 : List ℕ := [32768, 47224, 30946, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 39188, 9386, 9384]
def c139 : T := .split 13 10026 c140 c141
theorem ok139 : check D139 c139 = true :=
  split_ok D139 D140 D141 13 10026 c140 c141 (by decide +kernel) (by decide +kernel) ok140 ok141

def D137 : List ℕ := [32768, 63609, 30946, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 39188, 9386, 9384]
def c137 : T := .split 1 17155 c138 c139
theorem ok137 : check D137 c137 = true :=
  split_ok D137 D138 D139 1 17155 c138 c139 (by decide +kernel) (by decide +kernel) ok138 ok139

def D135 : List ℕ := [32768, 63609, 31970, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 39188, 9386, 9384]
def c135 : T := .split 2 1796 c136 c137
theorem ok135 : check D135 c135 = true :=
  split_ok D135 D136 D137 2 1796 c136 c137 (by decide +kernel) (by decide +kernel) ok136 ok137

def D133 : List ℕ := [32768, 63865, 31970, 63553, 29898, 55297, 32768, 38932, 154, 136, 63601, 25802, 25738, 39188, 9386, 9384]
def c133 : T := .split 1 770 c134 c135
theorem ok133 : check D133 c133 = true :=
  split_ok D133 D134 D135 1 770 c134 c135 (by decide +kernel) (by decide +kernel) ok134 ok135

def D131 : List ℕ := [32768, 63865, 31970, 63553, 29898, 55573, 32768, 38932, 154, 136, 63601, 25802, 25738, 39188, 9386, 9384]
def c131 : T := .split 5 820 c132 c133
theorem ok131 : check D131 c131 = true :=
  split_ok D131 D132 D133 5 820 c132 c133 (by decide +kernel) (by decide +kernel) ok132 ok133

def D129 : List ℕ := [32768, 63865, 31970, 63557, 29898, 55573, 32768, 38932, 154, 136, 63601, 25802, 25738, 39188, 9386, 9384]
def c129 : T := .split 3 780 c130 c131
theorem ok129 : check D129 c129 = true :=
  split_ok D129 D130 D131 3 780 c130 c131 (by decide +kernel) (by decide +kernel) ok130 ok131

def D127 : List ℕ := [32768, 63865, 31970, 63557, 29898, 55573, 32768, 38932, 154, 136, 63857, 25802, 25738, 39188, 9386, 9384]
def c127 : T := .split 10 1794 c128 c129
theorem ok127 : check D127 c127 = true :=
  split_ok D127 D128 D129 10 1794 c128 c129 (by decide +kernel) (by decide +kernel) ok128 ok129

def D125 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 38932, 154, 136, 63857, 25802, 25738, 39188, 9386, 9384]
def c125 : T := .split 3 1802 c126 c127
theorem ok125 : check D125 c125 = true :=
  split_ok D125 D126 D127 3 1802 c126 c127 (by decide +kernel) (by decide +kernel) ok126 ok127

def D123 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 39444, 154, 136, 63857, 25802, 25738, 39188, 9386, 9384]
def c123 : T := .split 7 9897 c124 c125
theorem ok123 : check D123 c123 = true :=
  split_ok D123 D124 D125 7 9897 c124 c125 (by decide +kernel) (by decide +kernel) ok124 ok125

def D121 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 39444, 154, 152, 63857, 25802, 25738, 39188, 9386, 9384]
def c121 : T := .split 9 56145 c122 c123
theorem ok121 : check D121 c121 = true :=
  split_ok D121 D122 D123 9 56145 c122 c123 (by decide +kernel) (by decide +kernel) ok122 ok123

def D119 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 39444, 186, 152, 63857, 25802, 25738, 39188, 9386, 9384]
def c119 : T := .split 8 8480 c120 c121
theorem ok119 : check D119 c119 = true :=
  split_ok D119 D120 D121 8 8480 c120 c121 (by decide +kernel) (by decide +kernel) ok120 ok121

def D117 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 39444, 186, 184, 63857, 25802, 25738, 39188, 9386, 9384]
def c117 : T := .split 9 8992 c118 c119
theorem ok117 : check D117 c117 = true :=
  split_ok D117 D118 D119 9 8992 c118 c119 (by decide +kernel) (by decide +kernel) ok118 ok119

def D115 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 39444, 22778, 184, 63857, 25802, 25738, 39188, 9386, 9384]
def c115 : T := .split 8 55617 c116 c117
theorem ok115 : check D115 c115 = true :=
  split_ok D115 D116 D117 8 55617 c116 c117 (by decide +kernel) (by decide +kernel) ok116 ok117

def D113 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 32768, 39444, 22778, 22776, 63857, 25802, 25738, 39188, 9386, 9384]
def c113 : T := .split 9 56129 c114 c115
theorem ok113 : check D113 c113 = true :=
  split_ok D113 D114 D115 9 56129 c114 c115 (by decide +kernel) (by decide +kernel) ok114 ok115

def D57 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 42154, 39444, 22778, 22776, 63857, 25802, 25738, 39188, 9386, 9384]
def c57 : T := .split 6 15614 c58 c113
theorem ok57 : check D57 c57 = true :=
  split_ok D57 D58 D113 6 15614 c58 c113 (by decide +kernel) (by decide +kernel) ok58 ok113

def D55 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 42154, 55892, 22778, 22776, 63857, 25802, 25738, 39188, 9386, 9384]
def c55 : T := .split 7 16577 c56 c57
theorem ok55 : check D55 c55 = true :=
  split_ok D55 D56 D57 7 16577 c56 c57 (by decide +kernel) (by decide +kernel) ok56 ok57

def D53 : List ℕ := [32768, 63865, 31970, 63813, 29898, 55573, 42154, 55892, 22778, 22776, 64499, 25802, 25738, 39188, 9386, 9384]
def c53 : T := .split 10 1666 c54 c55
theorem ok53 : check D53 c53 = true :=
  split_ok D53 D54 D55 10 1666 c54 c55 (by decide +kernel) (by decide +kernel) ok54 ok55

def D51 : List ℕ := [32768, 63865, 31970, 65479, 29898, 55573, 42154, 55892, 22778, 22776, 64499, 25802, 25738, 39188, 9386, 9384]
def c51 : T := .split 3 1674 c52 c53
theorem ok51 : check D51 c51 = true :=
  split_ok D51 D52 D53 3 1674 c52 c53 (by decide +kernel) (by decide +kernel) ok52 ok53

def D49 : List ℕ := [32768, 63865, 31970, 65479, 29898, 57247, 42154, 55892, 22778, 22776, 64499, 25802, 25738, 39188, 9386, 9384]
def c49 : T := .split 5 1706 c50 c51
theorem ok49 : check D49 c49 = true :=
  split_ok D49 D50 D51 5 1706 c50 c51 (by decide +kernel) (by decide +kernel) ok50 ok51

def D47 : List ℕ := [32768, 63865, 31970, 65479, 29898, 57247, 42154, 55892, 22778, 22776, 64499, 25802, 25738, 57278, 9386, 9384]
def c47 : T := .split 13 26282 c48 c49
theorem ok47 : check D47 c47 = true :=
  split_ok D47 D48 D49 13 26282 c48 c49 (by decide +kernel) (by decide +kernel) ok48 ok49

def D45 : List ℕ := [32768, 63865, 31970, 65479, 62667, 57247, 42154, 55892, 22778, 22776, 64499, 25802, 25738, 57278, 9386, 9384]
def c45 : T := .split 4 33557 c46 c47
theorem ok45 : check D45 c45 = true :=
  split_ok D45 D46 D47 4 33557 c46 c47 (by decide +kernel) (by decide +kernel) ok46 ok47

def D43 : List ℕ := [32768, 63865, 31970, 65479, 62667, 57247, 42154, 55892, 22778, 22776, 64499, 58571, 25738, 57278, 9386, 9384]
def c43 : T := .split 11 35605 c44 c45
theorem ok43 : check D43 c43 = true :=
  split_ok D43 D44 D45 11 35605 c44 c45 (by decide +kernel) (by decide +kernel) ok44 ok45

def D41 : List ℕ := [32768, 63865, 31970, 65479, 62667, 57247, 42154, 55892, 22778, 22776, 64499, 58571, 58507, 57278, 9386, 9384]
def c41 : T := .split 12 39701 c42 c43
theorem ok41 : check D41 c41 = true :=
  split_ok D41 D42 D43 12 39701 c42 c43 (by decide +kernel) (by decide +kernel) ok42 ok43

def D39 : List ℕ := [32768, 63865, 64739, 65479, 62667, 57247, 42154, 55892, 22778, 22776, 64499, 58571, 58507, 57278, 9386, 9384]
def c39 : T := .split 2 33541 c40 c41
theorem ok39 : check D39 c39 = true :=
  split_ok D39 D40 D41 2 33541 c40 c41 (by decide +kernel) (by decide +kernel) ok40 ok41

def D37 : List ℕ := [32768, 63865, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 22776, 64499, 58571, 58507, 57278, 9386, 9384]
def c37 : T := .split 8 33025 c38 c39
theorem ok37 : check D37 c37 = true :=
  split_ok D37 D38 D39 8 33025 c38 c39 (by decide +kernel) (by decide +kernel) ok38 ok39

def D35 : List ℕ := [32768, 63865, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c35 : T := .split 9 33537 c36 c37
theorem ok35 : check D35 c35 = true :=
  split_ok D35 D36 D37 9 33537 c36 c37 (by decide +kernel) (by decide +kernel) ok36 ok37

def D157 : List ℕ := [23676, 32768, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c157 : T :=
(.leaf 32898 32637)
theorem ok157 : check D157 c157 = true := by decide +kernel

def D160 : List ℕ := [16384, 31097, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 16385, 64499, 58571, 58507, 57278, 9386, 9384]
def c160 : T :=
(.leaf 42238 17153)
theorem ok160 : check D160 c160 = true := by decide +kernel

def D162 : List ℕ := [16384, 31097, 64739, 65479, 62667, 57247, 42154, 55892, 16385, 39160, 64499, 58571, 58507, 57278, 9386, 9384]
def c162 : T :=
(.leaf 42238 16641)
theorem ok162 : check D162 c162 = true := by decide +kernel

def D164 : List ℕ := [16384, 31097, 16385, 65479, 62667, 57247, 42154, 55892, 39162, 39160, 64499, 58571, 58507, 57278, 9386, 9384]
def c164 : T :=
(.leaf 42234 17157)
theorem ok164 : check D164 c164 = true := by decide +kernel

def D166 : List ℕ := [16384, 31097, 48354, 65479, 62667, 57247, 42154, 55892, 39162, 39160, 64499, 58571, 16385, 57278, 9386, 9384]
def c166 : T :=
(.leaf 42218 23317)
theorem ok166 : check D166 c166 = true := by decide +kernel

def D168 : List ℕ := [16384, 31097, 48354, 65479, 62667, 57247, 42154, 55892, 39162, 39160, 64499, 16385, 42122, 57278, 9386, 9384]
def c168 : T :=
(.leaf 42218 19221)
theorem ok168 : check D168 c168 = true := by decide +kernel

def D170 : List ℕ := [16384, 31097, 48354, 65479, 16385, 57247, 42154, 55892, 39162, 39160, 64499, 42186, 42122, 57278, 9386, 9384]
def c170 : T :=
(.leaf 42218 17173)
theorem ok170 : check D170 c170 = true := by decide +kernel

def D172 : List ℕ := [16384, 31097, 48354, 65479, 46282, 57247, 42154, 55892, 39162, 39160, 64499, 42186, 42122, 34474, 9386, 9384]
def c172 : T :=
(.leaf 42666 22869)
theorem ok172 : check D172 c172 = true := by decide +kernel

def D174 : List ℕ := [16384, 31097, 48354, 65479, 46282, 34442, 42154, 55892, 39162, 39160, 64499, 42186, 42122, 22804, 9386, 9384]
def c174 : T :=
(.leaf 34474 31061)
theorem ok174 : check D174 c174 = true := by decide +kernel

def D176 : List ℕ := [16384, 31097, 48354, 34434, 46282, 22805, 42154, 55892, 39162, 39160, 64499, 42186, 42122, 22804, 9386, 9384]
def c176 : T :=
(.leaf 34442 31093)
theorem ok176 : check D176 c176 = true := by decide +kernel

def D178 : List ℕ := [16384, 31097, 48354, 31045, 46282, 22805, 42154, 55892, 39162, 39160, 33410, 42186, 42122, 22804, 9386, 9384]
def c178 : T :=
(.leaf 34434 31101)
theorem ok178 : check D178 c178 = true := by decide +kernel

def D180 : List ℕ := [16384, 31097, 48354, 31045, 46282, 22805, 42154, 64, 39162, 39160, 31089, 42186, 42122, 22804, 9386, 9384]
def c180 : T :=
(.leaf 193 65342)
theorem ok180 : check D180 c180 = true := by decide +kernel

def D183 : List ℕ := [16384, 31097, 48354, 31045, 46282, 22805, 9386, 55828, 39162, 32768, 31089, 42186, 42122, 22804, 9386, 9384]
def c183 : T :=
(.leaf 9470 49921)
theorem ok183 : check D183 c183 = true := by decide +kernel

def D185 : List ℕ := [16384, 31097, 48354, 31045, 46282, 22805, 9386, 55828, 32768, 6392, 31089, 42186, 42122, 22804, 9386, 9384]
def c185 : T :=
(.leaf 9470 49409)
theorem ok185 : check D185 c185 = true := by decide +kernel

def D187 : List ℕ := [16384, 31097, 32768, 31045, 46282, 22805, 9386, 55828, 6394, 6392, 31089, 42186, 42122, 22804, 9386, 9384]
def c187 : T :=
(.leaf 9466 49925)
theorem ok187 : check D187 c187 = true := by decide +kernel

def D189 : List ℕ := [16384, 31097, 15586, 31045, 46282, 22805, 9386, 55828, 6394, 6392, 31089, 42186, 32768, 22804, 9386, 9384]
def c189 : T :=
(.leaf 9450 56085)
theorem ok189 : check D189 c189 = true := by decide +kernel

def D191 : List ℕ := [16384, 31097, 15586, 31045, 46282, 22805, 9386, 55828, 6394, 6392, 31089, 32768, 9354, 22804, 9386, 9384]
def c191 : T :=
(.leaf 9450 51989)
theorem ok191 : check D191 c191 = true := by decide +kernel

def D193 : List ℕ := [16384, 31097, 15586, 31045, 32768, 22805, 9386, 55828, 6394, 6392, 31089, 9418, 9354, 22804, 9386, 9384]
def c193 : T :=
(.leaf 9450 49941)
theorem ok193 : check D193 c193 = true := by decide +kernel

def D195 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 55828, 6394, 6208, 31089, 9418, 9354, 22804, 9386, 9384]
def c195 : T :=
(.split 13 42174
(.leaf 8382 56129)
(.split 5 33982
(.leaf 190 64321)
(.split 4 33950
(.leaf 1182 64353)
(.split 3 33934
(.leaf 142 65393)
(.split 2 33926
(.leaf 1158 64377)
(.split 5 36522
(.leaf 3242 62293)
(.split 10 57152
(.split 15 57152
(.leaf 8383 57152)
(.split 14 24384
(.leaf 8383 24384)
(.split 7 8381
(.leaf 8373 57154)
(.split 13 9534
(.leaf 56001 9534)
(.split 5 1342
(.leaf 56001 1342)
(.split 3 1294
(.leaf 56001 1294)
(.split 15 56000
(.leaf 56000 9535)
(.split 10 1731
(.leaf 1219 64316)
(.split 1 643
(.leaf 131 65404)
(.split 1 707
(.leaf 195 65340)
(.split 6 8000
(.split 10 8000
(.leaf 8383 8000)
(.split 8 57633
(.leaf 7390 57633)
(.split 9 54049
(.leaf 11486 54049)
(.split 8 53537
(.leaf 11486 53537)
(.split 3 8008
(.leaf 8375 8008)
(.split 8 57609
(.leaf 1270 57609)
(.split 4 57495
(.leaf 8343 8040)
(.split 9 60193
(.leaf 5342 60193)
(.split 13 48318
(.leaf 14526 51009)
(.split 5 40126
(.leaf 4286 59201)
(.split 15 50016
(.leaf 15519 50016)
(.split 14 17248
(.leaf 15519 17248)
(.split 12 40094
(.leaf 7326 58209)
(.leaf 14487 1896))))))))))))))
(.split 9 57089
(.split 12 57089
(.leaf 8446 57089)
(.split 4 1239
(.leaf 215 65320)
(.split 2 1223
(.leaf 199 65336)
(.split 12 65280
(.split 15 65280
(.leaf 255 65280)
(.split 14 32512
(.leaf 255 32512)
(.split 13 15104
(.leaf 255 15104)
(.split 6 34046
(.leaf 254 65281)
(.split 8 8512
(.leaf 20671 8512)
(.split 5 50367
(.leaf 16575 15168)
(.split 9 54049
(.leaf 11486 54049)
(.leaf 12439 53096))))))))
(.split 8 57697
(.leaf 6302 57697)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 40586
(.leaf 7306 58229)
(.split 5 6960
(.leaf 24783 6960)
(.split 6 15168
(.leaf 16575 15168)
(.split 11 60181
(.leaf 1258 60181)
(.split 4 58133
(.leaf 1258 58133)
(.split 9 60257
(.leaf 4254 60257)
(.split 13 44222
(.leaf 10430 54081)
(.split 15 62240
(.leaf 3295 62240)
(.split 14 29472
(.leaf 3295 29472)
(.split 13 13088
(.leaf 3295 13088)
(.split 6 36062
(.leaf 3294 62241)
(.split 11 60575
(.leaf 3230 62305)
(.leaf 2263 63272)))))))))))))))))))
(.split 13 48318
(.leaf 14526 49985)
(.split 6 9024
(.leaf 20671 9024)
(.split 5 40126
(.leaf 4286 58177)
(.split 15 50016
(.leaf 15519 50016)
(.split 14 17248
(.leaf 15519 17248)
(.split 6 864
(.leaf 15519 864)
(.split 8 57633
(.leaf 6366 57633)
(.split 12 40094
(.leaf 7326 58209)
(.leaf 1258 64277)))))))))))))))))))))
(.split 3 780
(.leaf 9395 780)
(.split 5 820
(.leaf 31947 820)
(.split 9 54081
(.split 13 44222
(.leaf 10430 54081)
(.split 11 35998
(.leaf 3230 62305)
(.split 6 11092
(.leaf 21675 11092)
(.split 2 58117
(.leaf 1274 58117)
(.split 12 64277
(.leaf 1258 64277)
(.split 9 58209
(.leaf 7326 58209)
(.split 8 57697
(.leaf 7326 57697)
(.split 5 4896
(.leaf 10463 4896)
(.split 6 44254
(.leaf 11486 54049)
(.split 11 60575
(.leaf 10399 4960)
(.split 15 62240
(.leaf 2271 62240)
(.split 14 29472
(.leaf 2271 29472)
(.split 13 13088
(.leaf 2271 13088)
(.split 4 58527
(.leaf 8351 7008)
(.split 3 58511
(.leaf 24719 7024)
(.split 15 57160
(.leaf 8375 57160)
(.split 14 24392
(.leaf 8375 24392)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 65163
(.leaf 7306 58229)
(.split 10 59011
(.leaf 9347 7036)
(.split 1 57987
(.leaf 24707 8060)
(.split 8 1355
(.leaf 64180 1355)
(.split 7 6349
(.leaf 14501 51018)
(.leaf 62128 3407))))))))))))))))))))))))
(.split 12 64256
(.split 15 64256
(.leaf 255 64256)
(.split 14 31488
(.leaf 255 31488)
(.split 13 15104
(.leaf 255 15104)
(.split 6 34046
(.leaf 1278 64257)
(.split 11 11072
(.leaf 20671 11072)
(.split 8 8512
(.leaf 20671 8512)
(.split 5 50367
(.leaf 16575 15168)
(.split 8 61793
(.leaf 3230 61793)
(.split 4 58591
(.leaf 8414 56097)
(.split 15 60192
(.leaf 4319 60192)
(.split 14 27424
(.leaf 4319 27424)
(.split 3 50319
(.leaf 16527 15216)
(.split 3 58575
(.leaf 8398 56113)
(.split 15 65288
(.leaf 247 65288)
(.split 14 32520
(.leaf 247 32520)
(.split 2 58567
(.leaf 8390 57145)
(.split 2 62309
(.leaf 3226 62309)
(.split 3 36490
(.leaf 3210 62325)
(.split 10 50819
(.leaf 1155 15228)
(.split 10 59075
(.leaf 9347 6972)
(.split 1 49795
(.leaf 16515 16252)
(.split 1 58051
(.leaf 8386 57149)
(.split 8 9515
(.leaf 56020 9515)
(.split 7 6349
(.leaf 6341 59194)
(.leaf 51952 13583)))))))))))))))))))))))))
(.split 8 57697
(.leaf 7326 57697)
(.split 4 38046
(.leaf 5278 60257)
(.split 5 6944
(.leaf 8415 6944)
(.split 6 15168
(.leaf 16575 15168)
(.split 11 60161
(.leaf 1278 60161)
(.split 6 46302
(.leaf 9438 56097)
(.split 4 62623
(.leaf 8351 7008)
(.split 15 64288
(.leaf 223 64288)
(.split 14 31520
(.leaf 223 31520)
(.split 13 15136
(.leaf 223 15136)
(.split 3 62607
(.leaf 29839 2928)
(.split 15 57160
(.leaf 8375 57160)
(.split 14 24392
(.leaf 8375 24392)
(.split 2 58503
(.leaf 8327 8056)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 65163
(.leaf 7306 58229)
(.split 10 59011
(.leaf 9347 7036)
(.split 1 57987
(.leaf 24707 8060)
(.split 8 1355
(.leaf 64180 1355)
(.split 7 6349
(.leaf 14501 51034)
(.leaf 60080 5455))))))))))))))))))))))))))))))))
theorem ok195 : check D195 c195 = true := by decide +kernel

def D197 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 55828, 6208, 184, 31089, 9418, 9354, 22804, 9386, 9384]
def c197 : T :=
(.split 13 42686
(.leaf 8382 55617)
(.split 5 34494
(.leaf 190 63809)
(.split 4 34462
(.leaf 1182 63841)
(.split 3 34446
(.leaf 142 64881)
(.split 2 34438
(.leaf 1158 63865)
(.split 5 36522
(.leaf 3242 62293)
(.split 10 56640
(.split 15 56640
(.leaf 8383 56640)
(.split 14 23872
(.leaf 8383 23872)
(.split 7 8381
(.leaf 8373 57154)
(.split 7 8893
(.leaf 8893 56642)
(.split 3 1806
(.leaf 55521 1806)
(.split 5 820
(.leaf 31947 820)
(.split 10 1794
(.leaf 55521 1794)
(.split 13 9020
(.leaf 23747 9020)
(.split 1 770
(.leaf 55521 770)
(.split 1 771
(.leaf 63720 771)
(.split 4 1879
(.leaf 63656 1879)
(.split 2 1863
(.leaf 63656 1863)
(.split 10 1859
(.leaf 63656 1859)
(.split 1 835
(.leaf 63656 835)
(.split 15 56512
(.leaf 55488 10047)
(.split 6 7488
(.split 10 7488
(.leaf 8383 7488)
(.split 9 58145
(.leaf 7390 58145)
(.split 8 53537
(.leaf 11486 53537)
(.split 15 51552
(.leaf 13471 51552)
(.split 14 18784
(.leaf 13471 18784)
(.split 13 46750
(.leaf 13470 51553)
(.split 3 7496
(.leaf 8375 7496)
(.split 9 58121
(.leaf 1270 58121)
(.split 12 62103
(.leaf 12439 3432)
(.split 8 57697
(.leaf 7326 57697)
(.split 11 59649
(.leaf 1278 59649)
(.split 5 51489
(.leaf 13534 51489)
(.leaf 24719 6448)))))))))))))
(.split 8 56577
(.split 12 56577
(.leaf 8446 56577)
(.split 12 64768
(.split 15 64768
(.leaf 255 64768)
(.split 14 32000
(.leaf 255 32000)
(.split 13 14592
(.leaf 255 14592)
(.split 6 34558
(.leaf 254 64769)
(.split 5 50879
(.leaf 16575 14656)
(.split 9 54049
(.leaf 11486 54049)
(.split 8 53537
(.leaf 11486 53537)
(.leaf 12439 52584))))))))
(.split 9 58209
(.leaf 6302 58209)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 40586
(.leaf 7306 58229)
(.split 5 6448
(.leaf 24783 6448)
(.split 6 14656
(.leaf 16575 14656)
(.split 11 60181
(.leaf 1258 60181)
(.split 4 58133
(.leaf 1258 58133)
(.split 8 59745
(.leaf 4254 59745)
(.split 13 44734
(.leaf 10430 53569)
(.split 15 61728
(.leaf 3295 61728)
(.split 14 28960
(.leaf 3295 28960)
(.split 13 12576
(.leaf 3295 12576)
(.split 6 36574
(.leaf 3294 61729)
(.split 11 61087
(.leaf 3230 61793)
(.leaf 2263 62760)))))))))))))))))
(.split 13 48830
(.leaf 14526 49473)
(.split 6 8512
(.leaf 20671 8512)
(.split 5 40638
(.leaf 4286 57665)
(.split 15 49504
(.leaf 15519 49504)
(.split 14 16736
(.leaf 15519 16736)
(.split 6 352
(.leaf 15519 352)
(.split 9 58145
(.leaf 6366 58145)
(.split 12 40606
(.leaf 7326 57697)
(.leaf 1258 64277))))))))))))))))))))))))))
(.split 3 780
(.leaf 9395 780)
(.split 5 820
(.leaf 31947 820)
(.split 8 53569
(.split 13 44734
(.leaf 10430 53569)
(.split 11 36510
(.leaf 3230 61793)
(.split 6 11092
(.leaf 21675 11092)
(.split 2 58117
(.leaf 1274 58117)
(.split 12 64277
(.leaf 1258 64277)
(.split 9 58209
(.leaf 7326 58209)
(.split 8 57697
(.leaf 7326 57697)
(.split 5 4384
(.leaf 10463 4384)
(.split 6 44766
(.leaf 11486 53537)
(.split 11 61087
(.leaf 10399 4448)
(.split 15 61728
(.leaf 2271 61728)
(.split 14 28960
(.leaf 2271 28960)
(.split 13 12576
(.leaf 2271 12576)
(.split 4 59039
(.leaf 8351 6496)
(.split 3 59023
(.leaf 24719 6512)
(.split 15 56648
(.leaf 8375 56648)
(.split 14 23880
(.leaf 8375 23880)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 65163
(.leaf 7306 58229)
(.split 10 59011
(.leaf 9347 7036)
(.split 1 57987
(.leaf 24707 8060)
(.split 7 6349
(.leaf 14501 51018)
(.leaf 58036 7499)))))))))))))))))))))))
(.split 12 63744
(.split 15 63744
(.leaf 255 63744)
(.split 14 30976
(.leaf 255 30976)
(.split 13 14592
(.leaf 255 14592)
(.split 6 34558
(.leaf 1278 63745)
(.split 11 10560
(.leaf 20671 10560)
(.split 5 50879
(.leaf 16575 14656)
(.split 9 62305
(.leaf 3230 62305)
(.split 4 59103
(.leaf 8414 55585)
(.split 15 59680
(.leaf 4319 59680)
(.split 14 26912
(.leaf 4319 26912)
(.split 3 50831
(.leaf 16527 14704)
(.split 3 59087
(.leaf 8398 55601)
(.split 15 64776
(.leaf 247 64776)
(.split 14 32008
(.leaf 247 32008)
(.split 2 59079
(.leaf 8390 56633)
(.split 2 62309
(.leaf 3226 62309)
(.split 3 36490
(.leaf 3210 62325)
(.split 10 50819
(.leaf 1155 15228)
(.split 10 59075
(.leaf 9347 6972)
(.split 1 49795
(.leaf 16515 16252)
(.split 1 58051
(.leaf 8386 57149)
(.split 7 6349
(.leaf 6341 59194)
(.leaf 49908 15627)))))))))))))))))))))))
(.split 9 58209
(.leaf 7326 58209)
(.split 4 38558
(.leaf 5278 59745)
(.split 5 6432
(.leaf 8415 6432)
(.split 6 14656
(.leaf 16575 14656)
(.split 11 59649
(.leaf 1278 59649)
(.split 6 46814
(.leaf 9438 55585)
(.split 4 63135
(.leaf 8351 6496)
(.split 15 63776
(.leaf 223 63776)
(.split 14 31008
(.leaf 223 31008)
(.split 13 14624
(.leaf 223 14624)
(.split 3 63119
(.leaf 29839 2416)
(.split 15 56648
(.leaf 8375 56648)
(.split 14 23880
(.leaf 8375 23880)
(.split 2 59015
(.leaf 8327 7544)
(.split 2 58213
(.leaf 7322 58213)
(.split 3 65163
(.leaf 7306 58229)
(.split 10 59011
(.leaf 9347 7036)
(.split 1 57987
(.leaf 24707 8060)
(.split 7 6349
(.leaf 14501 51034)
(.leaf 58036 7499)))))))))))))))))))))))))))))))
theorem ok197 : check D197 c197 = true := by decide +kernel

def D199 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 55828, 186, 32, 31089, 9418, 9354, 22804, 9386, 9384]
def c199 : T :=
(.split 13 8992
(.leaf 6367 8992)
(.split 5 800
(.leaf 6367 800)
(.split 6 40158
(.leaf 7390 58145)
(.split 15 50016
(.leaf 15519 50016)
(.split 14 17248
(.leaf 15519 17248)
(.split 6 864
(.leaf 15519 864)
(.split 5 49953
(.leaf 14558 49953)
(.split 13 48286
(.leaf 15518 50017)
(.split 15 58144
(.leaf 6367 58144)
(.split 14 25376
(.leaf 6367 25376)
(.split 12 40094
(.leaf 7326 58209)
(.split 5 54049
(.leaf 11486 54049)
(.split 11 35998
(.leaf 3230 62305)
(.split 5 52001
(.leaf 13534 52001)
(.split 4 33950
(.leaf 1182 64353)
(.split 3 50319
(.leaf 16527 15216)
(.split 8 64841
(.leaf 182 64841)
(.split 15 59176
(.leaf 6359 59176)
(.split 14 26408
(.leaf 6359 26408)
(.split 2 33926
(.leaf 1158 64377)
(.split 3 65227
(.leaf 15562 49973)
(.split 10 65267
(.leaf 31987 780)
(.split 1 64243
(.leaf 30963 1804)
(.split 8 9547
(.leaf 55988 9547)
(.split 8 9515
(.leaf 56020 9515)
(.split 7 63741
(.leaf 55476 10059)
(.leaf 737 64798)))))))))))))))))))))))))))
theorem ok199 : check D199 c199 = true := by decide +kernel

def D201 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 55828, 32, 152, 31089, 9418, 9354, 22804, 9386, 9384]
def c201 : T :=
(.split 13 8480
(.leaf 6367 8480)
(.split 5 288
(.leaf 6367 288)
(.split 6 40670
(.leaf 7390 57633)
(.split 15 49504
(.leaf 15519 49504)
(.split 14 16736
(.leaf 15519 16736)
(.split 6 352
(.leaf 15519 352)
(.split 5 49441
(.leaf 14558 49441)
(.split 13 48798
(.leaf 15518 49505)
(.split 15 57632
(.leaf 6367 57632)
(.split 14 24864
(.leaf 6367 24864)
(.split 12 40606
(.leaf 7326 57697)
(.split 5 53537
(.leaf 11486 53537)
(.split 11 36510
(.leaf 3230 61793)
(.split 5 51489
(.leaf 13534 51489)
(.split 4 34462
(.leaf 1182 63841)
(.split 3 50831
(.leaf 16527 14704)
(.split 9 65353
(.leaf 182 65353)
(.split 15 58664
(.leaf 6359 58664)
(.leaf 56020 9515)))))))))))))))))))
theorem ok201 : check D201 c201 = true := by decide +kernel

def D203 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 55828, 154, 16, 31089, 9418, 9354, 22804, 9386, 9384]
def c203 : T :=
(.split 13 42158
(.leaf 8366 56145)
(.split 5 33966
(.leaf 174 64337)
(.split 3 33934
(.leaf 142 65393)
(.split 4 792
(.leaf 15591 792)
(.split 2 33926
(.leaf 1158 64377)
(.split 4 1816
(.leaf 14567 1816)
(.split 4 34458
(.leaf 1178 64357)
(.split 5 36014
(.leaf 2222 62289)
(.split 10 7952
(.split 12 7952
(.leaf 239 7952)
(.split 15 57168
(.leaf 8367 57168)
(.split 14 24400
(.leaf 8367 24400)
(.split 6 8016
(.leaf 8367 8016)
(.split 7 8365
(.leaf 8365 57170)
(.split 3 1294
(.leaf 56049 1294)
(.split 5 816
(.leaf 30927 816)
(.split 13 9518
(.leaf 56017 9518)
(.split 2 1351
(.leaf 64184 1351)
(.split 15 56016
(.leaf 56016 9519)
(.split 1 643
(.leaf 131 65404)
(.split 1 707
(.leaf 195 65340)
(.split 12 65296
(.split 15 65296
(.leaf 239 65296)
(.split 14 32528
(.leaf 239 32528)
(.split 13 16144
(.leaf 239 16144)
(.split 6 34030
(.leaf 238 65297)
(.split 11 11088
(.leaf 20655 11088)
(.split 4 9040
(.leaf 20655 9040)
(.split 5 50351
(.leaf 16559 16208)
(.split 3 52367
(.leaf 19599 13168)
(.split 3 60623
(.leaf 8398 57137)
(.split 15 60208
(.leaf 4303 60208)
(.split 14 27440
(.leaf 4303 27440)
(.split 8 64776
(.leaf 247 64776)
(.split 2 1255
(.leaf 231 65304)
(.leaf 14471 51064))))))))))))))
(.split 3 40078
(.leaf 6286 58225)
(.split 5 7984
(.leaf 24783 7984)
(.split 6 16208
(.leaf 16559 16208)
(.split 11 60177
(.leaf 238 60177)
(.split 4 58129
(.leaf 238 58129)
(.split 13 44206
(.leaf 10414 54097)
(.split 2 58117
(.leaf 1274 58117)
(.split 2 58213
(.leaf 7322 58213)
(.split 13 59192
(.leaf 6343 59192)
(.split 11 52049
(.leaf 12462 52049)
(.split 4 50001
(.leaf 12462 50001)
(.split 3 52431
(.leaf 16591 16176)
(.leaf 12430 52081))))))))))))))))))))))))))
(.split 12 6940
(.leaf 25827 6940)
(.split 11 2844
(.leaf 25827 2844)
(.split 3 780
(.leaf 25827 780)
(.split 5 816
(.leaf 30927 816)
(.split 12 64272
(.split 15 64272
(.leaf 239 64272)
(.split 14 31504
(.leaf 239 31504)
(.split 13 15120
(.leaf 239 15120)
(.split 6 34030
(.leaf 1262 64273)
(.split 11 11088
(.leaf 20655 11088)
(.split 4 9040
(.leaf 20655 9040)
(.split 5 50351
(.leaf 16559 15184)
(.split 3 52367
(.leaf 19599 13168)
(.split 3 60623
(.leaf 8398 56113)
(.split 15 60208
(.leaf 4303 60208)
(.split 14 27440
(.leaf 4303 27440)
(.split 8 61801
(.leaf 3222 61801)
(.split 2 60615
(.leaf 11462 54073)
(.leaf 3226 62309))))))))))))))
(.split 3 40078
(.leaf 7310 58225)
(.split 5 6960
(.leaf 24783 6960)
(.split 6 15184
(.leaf 16559 15184)
(.split 11 60177
(.leaf 1262 60177)
(.split 4 58129
(.leaf 1262 58129)
(.split 13 44206
(.leaf 10414 54097)
(.split 8 57705
(.leaf 7318 57705)
(.split 2 40070
(.leaf 7302 58233)
(.leaf 7322 58213)))))))))))))))))))))))
theorem ok203 : check D203 c203 = true := by decide +kernel

def D205 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 512, 154, 136, 31089, 9418, 9354, 22804, 9386, 9384]
def c205 : T :=
(.leaf 8873 56662)
theorem ok205 : check D205 c205 = true := by decide +kernel

def D207 : List ℕ := [16384, 31097, 15586, 256, 13514, 22805, 9386, 55316, 154, 136, 31089, 9418, 9354, 22804, 9386, 9384]
def c207 : T :=
(.leaf 55541 1802)
theorem ok207 : check D207 c207 = true := by decide +kernel

def D209 : List ℕ := [16384, 31097, 15586, 30789, 13514, 22805, 9386, 55316, 154, 136, 256, 9418, 9354, 22804, 9386, 9384]
def c209 : T :=
(.leaf 55541 1794)
theorem ok209 : check D209 c209 = true := by decide +kernel

def D211 : List ℕ := [16384, 31097, 15586, 4, 13514, 22805, 9386, 55316, 154, 136, 30833, 9418, 9354, 22804, 9386, 9384]
def c211 : T :=
(.leaf 31987 780)
theorem ok211 : check D211 c211 = true := by decide +kernel

def D213 : List ℕ := [16384, 31097, 15586, 30785, 13514, 276, 9386, 55316, 154, 136, 30833, 9418, 9354, 22804, 9386, 9384]
def c213 : T :=
(.leaf 31947 820)
theorem ok213 : check D213 c213 = true := by decide +kernel

def D215 : List ℕ := [16384, 256, 15586, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 22804, 9386, 9384]
def c215 : T :=
(.leaf 55541 770)
theorem ok215 : check D215 c215 = true := by decide +kernel

def D217 : List ℕ := [16384, 30841, 1024, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 22804, 9386, 9384]
def c217 : T :=
(.leaf 30971 1796)
theorem ok217 : check D217 c217 = true := by decide +kernel

def D219 : List ℕ := [16384, 1, 14562, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 22804, 9386, 9384]
def c219 : T :=
(.leaf 64764 771)
theorem ok219 : check D219 c219 = true := by decide +kernel

def D221 : List ℕ := [16384, 30840, 14562, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 256, 9386, 9384]
def c221 : T :=
(.leaf 55509 10026)
theorem ok221 : check D221 c221 = true := by decide +kernel

def D223 : List ℕ := [16384, 64, 14562, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 22548, 9386, 9384]
def c223 : T :=
(.leaf 64700 835)
theorem ok223 : check D223 c223 = true := by decide +kernel

def D225 : List ℕ := [16384, 30776, 14562, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 22548, 9386, 128]
def c225 : T :=
(.leaf 55508 10027)
theorem ok225 : check D225 c225 = true := by decide +kernel

def D227 : List ℕ := [16384, 30776, 14562, 30785, 13514, 22529, 9386, 55316, 16, 136, 30833, 9418, 9354, 22548, 9386, 9256]
def c227 : T :=
(.split 13 42670
(.leaf 8366 55633)
(.split 4 1304
(.leaf 14567 1304)
(.split 2 34438
(.leaf 134 64889)
(.split 2 711
(.leaf 199 64824)
(.split 4 34458
(.leaf 1178 64357)
(.split 5 36526
(.leaf 2222 61777)
(.split 10 7440
(.split 12 7440
(.leaf 239 7440)
(.split 15 56656
(.leaf 8367 56656)
(.split 14 23888
(.leaf 8367 23888)
(.split 6 7504
(.leaf 8367 7504)
(.split 13 58156
(.leaf 7379 58156)
(.split 12 15632
(.leaf 239 15632)
(.split 3 50895
(.leaf 16591 15664)
(.split 15 49520
(.leaf 14479 49520)
(.split 14 16752
(.leaf 14479 16752)
(.split 6 368
(.leaf 14479 368)
(.split 5 49457
(.leaf 14542 49457)
(.split 11 59729
(.leaf 4270 59729)
(.split 4 57681
(.leaf 4270 57681)
(.split 13 44718
(.leaf 10414 53585)
(.split 13 48782
(.leaf 14478 49521)
(.split 3 40590
(.leaf 6286 57713)
(.leaf 8335 7472)))))))))))))))))
(.split 12 6940
(.leaf 25827 6940)
(.split 11 2844
(.leaf 25827 2844)
(.split 12 63760
(.split 15 63760
(.leaf 239 63760)
(.split 14 30992
(.leaf 239 30992)
(.split 13 14608
(.leaf 239 14608)
(.split 6 34542
(.leaf 1262 63761)
(.split 11 10576
(.leaf 20655 10576)
(.split 4 8528
(.leaf 20655 8528)
(.split 5 50863
(.leaf 16559 14672)
(.split 3 52879
(.leaf 19599 12656)
(.split 3 61135
(.leaf 8398 55601)
(.split 15 59696
(.leaf 4303 59696)
(.split 14 26928
(.leaf 4303 26928)
(.split 9 65288
(.leaf 247 65288)
(.split 2 743
(.leaf 231 64792)
(.leaf 14471 50552))))))))))))))
(.split 3 40590
(.leaf 7310 57713)
(.split 5 6448
(.leaf 24783 6448)
(.split 6 14672
(.leaf 16559 14672)
(.split 11 59665
(.leaf 1262 59665)
(.split 4 57617
(.leaf 1262 57617)
(.split 13 44718
(.leaf 10414 53585)
(.split 9 58217
(.leaf 7318 58217)
(.split 2 40582
(.leaf 7302 57721)
(.leaf 7322 58213)))))))))))))))))))
theorem ok227 : check D227 c227 = true := by decide +kernel

def D229 : List ℕ := [16384, 30776, 14562, 30785, 13514, 22529, 9386, 55316, 138, 8, 30833, 9418, 9354, 22548, 9386, 9256]
def c229 : T :=
(.split 13 59176
(.leaf 6359 59176)
(.split 3 51017
(.leaf 14518 51017)
(.split 6 40150
(.leaf 7382 58153)
(.split 12 48278
(.leaf 15510 50025)
(.split 13 16136
(.leaf 247 16136)
(.split 3 7944
(.leaf 247 7944)
(.split 6 40182
(.leaf 246 65289)
(.leaf 22711 10056))))))))
theorem ok229 : check D229 c229 = true := by decide +kernel

def D231 : List ℕ := [16384, 30776, 14562, 30785, 13514, 22529, 9386, 55316, 8, 128, 30833, 9418, 9354, 22548, 9386, 9256]
def c231 : T :=
(.split 13 58664
(.leaf 6359 58664)
(.split 3 50505
(.leaf 14518 50505)
(.split 6 40662
(.leaf 7382 57641)
(.split 12 48790
(.leaf 15510 49513)
(.split 13 15624
(.leaf 247 15624)
(.split 3 7432
(.leaf 247 7432)
(.split 6 40694
(.leaf 246 64777)
(.leaf 22711 9544))))))))
theorem ok231 : check D231 c231 = true := by decide +kernel

def D233 : List ℕ := [16384, 30776, 8192, 30785, 13514, 22529, 9386, 55316, 130, 128, 30833, 9418, 9354, 22548, 9386, 9256]
def c233 : T :=
(.split 13 8964
(.leaf 1275 8964)
(.split 6 40698
(.leaf 1274 58117)
(.leaf 23739 9028)))
theorem ok233 : check D233 c233 = true := by decide +kernel

def D235 : List ℕ := [16384, 30776, 6208, 30785, 13514, 22529, 9386, 55316, 130, 128, 30833, 9418, 9354, 22548, 9386, 9256]
def c235 : T :=
(.split 13 42682
(.leaf 9402 56133)
(.split 4 34458
(.leaf 1178 64357)
(.split 5 36522
(.leaf 3242 62293)
(.split 7 9913
(.leaf 8369 57158)
(.split 2 54085
(.split 13 44730
(.leaf 11450 54085)
(.split 11 36506
(.leaf 3226 62309)
(.split 6 11092
(.leaf 21675 11092)
(.split 12 64277
(.leaf 1258 64277)
(.split 2 58213
(.leaf 7322 58213)
(.split 5 4900
(.leaf 11483 4900)
(.split 6 44762
(.leaf 11482 54053)
(.split 11 61083
(.leaf 11419 4964)
(.split 15 62244
(.leaf 3291 62244)
(.split 14 29476
(.leaf 3291 29476)
(.split 13 13092
(.leaf 3291 13092)
(.split 4 59035
(.leaf 9371 7012)
(.split 3 65163
(.leaf 31883 884)
(.split 10 59011
(.leaf 25731 7036)
(.split 1 15027
(.leaf 14515 51020)
(.split 12 7940
(.leaf 16635 7940)
(.split 1 57987
(.leaf 16515 49020)
(.split 15 57156
(.leaf 8379 57156)
(.split 10 16051
(.leaf 15539 49996)
(.leaf 1219 64316))))))))))))))))))))
(.split 12 64260
(.split 15 64260
(.leaf 1275 64260)
(.split 14 31492
(.leaf 1275 31492)
(.split 13 15108
(.leaf 1275 15108)
(.split 6 34554
(.leaf 1274 64261)
(.split 11 11076
(.leaf 21691 11076)
(.split 5 50875
(.leaf 17595 15172)
(.split 4 59099
(.leaf 9434 56101)
(.split 15 60196
(.leaf 5339 60196)
(.split 14 27428
(.leaf 5339 27428)
(.split 3 52875
(.leaf 19595 13172)
(.split 3 61131
(.leaf 9418 56117)
(.split 10 50819
(.leaf 17539 15228)
(.split 10 59075
(.leaf 9410 56125)
(.split 1 2803
(.leaf 2291 63244)
(.split 11 3860
(.leaf 28811 3860)
(.split 1 6851
(.leaf 4291 61244)
(.split 1 14979
(.leaf 8323 57212)
(.split 1 49795
(.leaf 16515 49020)
(.split 15 65284
(.leaf 251 65284)
(.split 10 3827
(.leaf 3315 62220)
(.leaf 5315 60220)))))))))))))))))))))
(.split 4 38554
(.leaf 5274 60261)
(.split 5 6948
(.leaf 9435 6948)
(.split 6 15172
(.leaf 17595 15172)
(.split 11 60165
(.leaf 1274 60165)
(.split 6 46810
(.leaf 9434 56101)
(.split 4 63131
(.leaf 9371 7012)
(.split 15 64292
(.leaf 1243 64292)
(.split 14 31524
(.leaf 1243 31524)
(.split 13 15140
(.leaf 1243 15140)
(.split 3 65163
(.leaf 31883 884)
(.split 10 59011
(.leaf 25731 7036)
(.split 1 15027
(.leaf 14515 51020)
(.split 12 7940
(.leaf 16635 7940)
(.split 11 3844
(.leaf 16635 3844)
(.split 1 57987
(.leaf 16515 49020)
(.split 15 57156
(.leaf 8379 57156)
(.split 10 16051
(.leaf 15539 49996)
(.leaf 1219 64316))))))))))))))))))))))))
theorem ok235 : check D235 c235 = true := by decide +kernel

def D236 : List ℕ := [16384, 30776, 162, 30785, 13514, 22529, 9386, 55316, 130, 128, 30833, 9418, 9354, 22548, 9386, 9256]
def c236 : T :=
(.split 2 8996
(.split 13 8996
(.leaf 7387 8996)
(.split 6 40666
(.leaf 7386 58149)
(.split 15 50020
(.leaf 15515 50020)
(.split 14 17252
(.leaf 15515 17252)
(.split 6 868
(.leaf 15515 868)
(.split 5 49957
(.leaf 15578 49957)
(.split 13 48794
(.leaf 15514 50021)
(.split 15 58148
(.leaf 7387 58148)
(.split 14 25380
(.leaf 7387 25380)
(.split 12 40602
(.leaf 7322 58213)
(.split 5 54053
(.leaf 11482 54053)
(.leaf 13530 52005))))))))))))
(.split 12 64276
(.split 15 64276
(.leaf 1259 64276)
(.split 14 31508
(.leaf 1259 31508)
(.split 13 15124
(.leaf 1259 15124)
(.split 6 34538
(.leaf 1258 64277)
(.split 4 9044
(.leaf 23723 9044)
(.split 5 50859
(.leaf 17579 15188)
(.split 3 50827
(.leaf 17547 15220)
(.split 3 59083
(.leaf 9418 56117)
(.split 15 58164
(.leaf 7371 58164)
(.split 14 25396
(.leaf 7371 25396)
(.split 10 50819
(.leaf 17539 15228)
(.split 10 59075
(.leaf 9410 56125)
(.split 1 755
(.leaf 243 65292)
(.split 4 1812
(.leaf 30859 1812)
(.split 1 6851
(.leaf 6339 59196)
(.split 11 3860
(.leaf 24747 3860)
(.split 1 14979
(.leaf 8323 57212)
(.split 1 49795
(.leaf 16515 49020)
(.split 15 65300
(.leaf 235 65300)
(.split 10 1779
(.leaf 1267 64268)
(.leaf 7363 58172)))))))))))))))))))))
(.split 3 40586
(.leaf 7306 58229)
(.split 5 6964
(.leaf 25803 6964)
(.split 6 15188
(.leaf 17579 15188)
(.split 11 60181
(.leaf 1258 60181)
(.split 4 58133
(.leaf 1258 58133)
(.split 4 54101
(.split 13 44714
(.leaf 11434 54101)
(.split 7 10913
(.leaf 10401 55134)
(.split 11 52053
(.split 13 46762
(.leaf 13482 52053)
(.split 1 6851
(.leaf 6339 59196)
(.split 7 12961
(.leaf 12449 53086)
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 6 7028
(.leaf 9355 7028)
(.split 3 48842
(.leaf 9418 56117)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 6867
(.leaf 6355 59180)
(.split 12 7956
(.leaf 16619 7956)
(.split 6 8020
(.leaf 24747 8020)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 6357
(.leaf 6357 59178)
(.leaf 58536 6999)))))))))))
(.split 13 15156
(.leaf 17611 15156)
(.split 1 6867
(.leaf 6355 59180)
(.split 12 7956
(.leaf 16619 7956)
(.split 6 8020
(.leaf 24747 8020)
(.split 7 14517
(.leaf 8373 57162)
(.leaf 58536 6999))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 6 16254
(.leaf 49281 16254)
(.split 3 40650
(.leaf 1226 64309)
(.split 3 48842
(.leaf 9418 56117)
(.split 13 15156
(.leaf 17547 15156)
(.leaf 58536 6999))))))))))
(.split 4 50005
(.split 13 48810
(.leaf 13482 50005)
(.split 1 6851
(.leaf 6339 59196)
(.split 7 15009
(.leaf 12449 51038)
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 6 7028
(.leaf 9355 7028)
(.split 3 48842
(.leaf 9418 56117)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 6867
(.leaf 6355 59180)
(.split 12 7956
(.leaf 16619 7956)
(.split 11 3860
(.leaf 16619 3860)
(.split 6 8020
(.leaf 24747 8020)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 6357
(.leaf 6357 59178)
(.leaf 58536 6999))))))))))))
(.split 13 15156
(.leaf 17611 15156)
(.split 1 6867
(.leaf 6355 59180)
(.split 12 7956
(.leaf 16619 7956)
(.split 11 3860
(.leaf 16619 3860)
(.split 6 8020
(.leaf 24747 8020)
(.split 7 14517
(.leaf 8373 57162)
(.leaf 58536 6999)))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 6 16254
(.leaf 49281 16254)
(.split 3 40650
(.leaf 1226 64309)
(.split 3 48842
(.leaf 9418 56117)
(.split 13 15156
(.leaf 17547 15156)
(.leaf 58536 6999))))))))))
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 6 7028
(.leaf 9355 7028)
(.split 3 48842
(.leaf 9418 56117)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 6867
(.leaf 6355 59180)
(.split 12 7956
(.leaf 16619 7956)
(.split 11 3860
(.leaf 16619 3860)
(.split 6 8020
(.leaf 24747 8020)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 6357
(.leaf 4309 61226)
(.leaf 58536 6999))))))))))))
(.split 13 15156
(.leaf 17611 15156)
(.split 1 6867
(.leaf 6355 59180)
(.split 12 7956
(.leaf 16619 7956)
(.split 11 3860
(.leaf 16619 3860)
(.split 6 8020
(.leaf 24747 8020)
(.split 7 14517
(.leaf 12469 51018)
(.leaf 58536 6999)))))))))))
(.split 7 14549
(.leaf 4309 53034)
(.split 6 16254
(.leaf 49281 16254)
(.split 3 40650
(.leaf 1226 64309)
(.split 3 48842
(.leaf 9418 56117)
(.split 13 15156
(.leaf 17547 15156)
(.leaf 58536 6999)))))))))))
(.split 11 52053
(.split 13 46762
(.leaf 13482 52053)
(.split 1 4803
(.leaf 4291 61244)
(.split 7 12961
(.leaf 12449 53086)
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 6 7028
(.leaf 9355 7028)
(.split 3 48842
(.leaf 9418 56117)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 6867
(.leaf 6355 59180)
(.split 12 7956
(.leaf 16619 7956)
(.split 4 1812
(.leaf 16619 1812)
(.split 6 8020
(.leaf 24747 8020)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 6357
(.leaf 6357 59178)
(.leaf 58536 6999))))))))))))
(.split 13 15156
(.leaf 17611 15156)
(.split 1 6867
(.leaf 6355 59180)
(.split 12 7956
(.leaf 16619 7956)
(.split 4 1812
(.leaf 16619 1812)
(.split 6 8020
(.leaf 24747 8020)
(.split 7 14517
(.leaf 10421 55114)
(.leaf 58536 6999)))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 6 16254
(.leaf 49281 16254)
(.split 3 40650
(.leaf 1226 64309)
(.split 3 48842
(.leaf 9418 56117)
(.split 13 15156
(.leaf 17547 15156)
(.leaf 58536 6999))))))))))
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 16011
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 6 7028
(.leaf 9355 7028)
(.split 3 48842
(.leaf 9418 56117)
(.split 13 15156
(.leaf 1163 15156)
(.split 1 6867
(.leaf 6355 59180)
(.split 12 7956
(.leaf 16619 7956)
(.split 11 3860
(.leaf 16619 3860)
(.split 4 1812
(.leaf 16619 1812)
(.split 6 8020
(.leaf 24747 8020)
(.split 1 8867
(.leaf 8355 57180)
(.split 7 6357
(.leaf 6357 59178)
(.leaf 58536 6999)))))))))))))
(.split 13 15156
(.leaf 17611 15156)
(.split 1 6867
(.leaf 6355 59180)
(.split 12 7956
(.leaf 16619 7956)
(.split 11 3860
(.leaf 16619 3860)
(.split 4 1812
(.leaf 16619 1812)
(.split 6 8020
(.leaf 24747 8020)
(.split 7 14517
(.leaf 14517 51018)
(.leaf 58536 6999))))))))))))
(.split 7 14549
(.leaf 6357 50986)
(.split 6 16254
(.leaf 49281 16254)
(.split 3 40650
(.leaf 1226 64309)
(.split 3 48842
(.leaf 9418 56117)
(.split 13 15156
(.leaf 17547 15156)
(.leaf 58536 6999))))))))))))))))
theorem ok236 : check D236 c236 = true := by decide +kernel

def D234 : List ℕ := [16384, 30776, 6370, 30785, 13514, 22529, 9386, 55316, 130, 128, 30833, 9418, 9354, 22548, 9386, 9256]
def c234 : T := .split 2 56133 c235 c236
theorem ok234 : check D234 c234 = true :=
  split_ok D234 D235 D236 2 56133 c235 c236 (by decide +kernel) (by decide +kernel) ok235 ok236

def D232 : List ℕ := [16384, 30776, 14562, 30785, 13514, 22529, 9386, 55316, 130, 128, 30833, 9418, 9354, 22548, 9386, 9256]
def c232 : T := .split 2 8964 c233 c234
theorem ok232 : check D232 c232 = true :=
  split_ok D232 D233 D234 2 8964 c233 c234 (by decide +kernel) (by decide +kernel) ok233 ok234

def D230 : List ℕ := [16384, 30776, 14562, 30785, 13514, 22529, 9386, 55316, 138, 128, 30833, 9418, 9354, 22548, 9386, 9256]
def c230 : T := .split 8 58664 c231 c232
theorem ok230 : check D230 c230 = true :=
  split_ok D230 D231 D232 8 58664 c231 c232 (by decide +kernel) (by decide +kernel) ok231 ok232

def D228 : List ℕ := [16384, 30776, 14562, 30785, 13514, 22529, 9386, 55316, 138, 136, 30833, 9418, 9354, 22548, 9386, 9256]
def c228 : T := .split 9 59176 c229 c230
theorem ok228 : check D228 c228 = true :=
  split_ok D228 D229 D230 9 59176 c229 c230 (by decide +kernel) (by decide +kernel) ok229 ok230

def D226 : List ℕ := [16384, 30776, 14562, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 22548, 9386, 9256]
def c226 : T := .split 8 55633 c227 c228
theorem ok226 : check D226 c226 = true :=
  split_ok D226 D227 D228 8 55633 c227 c228 (by decide +kernel) (by decide +kernel) ok227 ok228

def D224 : List ℕ := [16384, 30776, 14562, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 22548, 9386, 9384]
def c224 : T := .split 15 55508 c225 c226
theorem ok224 : check D224 c224 = true :=
  split_ok D224 D225 D226 15 55508 c225 c226 (by decide +kernel) (by decide +kernel) ok225 ok226

def D222 : List ℕ := [16384, 30840, 14562, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 22548, 9386, 9384]
def c222 : T := .split 1 835 c223 c224
theorem ok222 : check D222 c222 = true :=
  split_ok D222 D223 D224 1 835 c223 c224 (by decide +kernel) (by decide +kernel) ok223 ok224

def D220 : List ℕ := [16384, 30840, 14562, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 22804, 9386, 9384]
def c220 : T := .split 13 10026 c221 c222
theorem ok220 : check D220 c220 = true :=
  split_ok D220 D221 D222 13 10026 c221 c222 (by decide +kernel) (by decide +kernel) ok221 ok222

def D218 : List ℕ := [16384, 30841, 14562, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 22804, 9386, 9384]
def c218 : T := .split 1 771 c219 c220
theorem ok218 : check D218 c218 = true :=
  split_ok D218 D219 D220 1 771 c219 c220 (by decide +kernel) (by decide +kernel) ok219 ok220

def D216 : List ℕ := [16384, 30841, 15586, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 22804, 9386, 9384]
def c216 : T := .split 2 1796 c217 c218
theorem ok216 : check D216 c216 = true :=
  split_ok D216 D217 D218 2 1796 c217 c218 (by decide +kernel) (by decide +kernel) ok217 ok218

def D214 : List ℕ := [16384, 31097, 15586, 30785, 13514, 22529, 9386, 55316, 154, 136, 30833, 9418, 9354, 22804, 9386, 9384]
def c214 : T := .split 1 770 c215 c216
theorem ok214 : check D214 c214 = true :=
  split_ok D214 D215 D216 1 770 c215 c216 (by decide +kernel) (by decide +kernel) ok215 ok216

def D212 : List ℕ := [16384, 31097, 15586, 30785, 13514, 22805, 9386, 55316, 154, 136, 30833, 9418, 9354, 22804, 9386, 9384]
def c212 : T := .split 5 820 c213 c214
theorem ok212 : check D212 c212 = true :=
  split_ok D212 D213 D214 5 820 c213 c214 (by decide +kernel) (by decide +kernel) ok213 ok214

def D210 : List ℕ := [16384, 31097, 15586, 30789, 13514, 22805, 9386, 55316, 154, 136, 30833, 9418, 9354, 22804, 9386, 9384]
def c210 : T := .split 3 780 c211 c212
theorem ok210 : check D210 c210 = true :=
  split_ok D210 D211 D212 3 780 c211 c212 (by decide +kernel) (by decide +kernel) ok211 ok212

def D208 : List ℕ := [16384, 31097, 15586, 30789, 13514, 22805, 9386, 55316, 154, 136, 31089, 9418, 9354, 22804, 9386, 9384]
def c208 : T := .split 10 1794 c209 c210
theorem ok208 : check D208 c208 = true :=
  split_ok D208 D209 D210 10 1794 c209 c210 (by decide +kernel) (by decide +kernel) ok209 ok210

def D206 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 55316, 154, 136, 31089, 9418, 9354, 22804, 9386, 9384]
def c206 : T := .split 3 1802 c207 c208
theorem ok206 : check D206 c206 = true :=
  split_ok D206 D207 D208 3 1802 c207 c208 (by decide +kernel) (by decide +kernel) ok207 ok208

def D204 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 55828, 154, 136, 31089, 9418, 9354, 22804, 9386, 9384]
def c204 : T := .split 7 9897 c205 c206
theorem ok204 : check D204 c204 = true :=
  split_ok D204 D205 D206 7 9897 c205 c206 (by decide +kernel) (by decide +kernel) ok205 ok206

def D202 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 55828, 154, 152, 31089, 9418, 9354, 22804, 9386, 9384]
def c202 : T := .split 9 56145 c203 c204
theorem ok202 : check D202 c202 = true :=
  split_ok D202 D203 D204 9 56145 c203 c204 (by decide +kernel) (by decide +kernel) ok203 ok204

def D200 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 55828, 186, 152, 31089, 9418, 9354, 22804, 9386, 9384]
def c200 : T := .split 8 8480 c201 c202
theorem ok200 : check D200 c200 = true :=
  split_ok D200 D201 D202 8 8480 c201 c202 (by decide +kernel) (by decide +kernel) ok201 ok202

def D198 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 55828, 186, 184, 31089, 9418, 9354, 22804, 9386, 9384]
def c198 : T := .split 9 8992 c199 c200
theorem ok198 : check D198 c198 = true :=
  split_ok D198 D199 D200 9 8992 c199 c200 (by decide +kernel) (by decide +kernel) ok199 ok200

def D196 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 55828, 6394, 184, 31089, 9418, 9354, 22804, 9386, 9384]
def c196 : T := .split 8 55617 c197 c198
theorem ok196 : check D196 c196 = true :=
  split_ok D196 D197 D198 8 55617 c197 c198 (by decide +kernel) (by decide +kernel) ok197 ok198

def D194 : List ℕ := [16384, 31097, 15586, 31045, 13514, 22805, 9386, 55828, 6394, 6392, 31089, 9418, 9354, 22804, 9386, 9384]
def c194 : T := .split 9 56129 c195 c196
theorem ok194 : check D194 c194 = true :=
  split_ok D194 D195 D196 9 56129 c195 c196 (by decide +kernel) (by decide +kernel) ok195 ok196

def D192 : List ℕ := [16384, 31097, 15586, 31045, 46282, 22805, 9386, 55828, 6394, 6392, 31089, 9418, 9354, 22804, 9386, 9384]
def c192 : T := .split 4 49941 c193 c194
theorem ok192 : check D192 c192 = true :=
  split_ok D192 D193 D194 4 49941 c193 c194 (by decide +kernel) (by decide +kernel) ok193 ok194

def D190 : List ℕ := [16384, 31097, 15586, 31045, 46282, 22805, 9386, 55828, 6394, 6392, 31089, 42186, 9354, 22804, 9386, 9384]
def c190 : T := .split 11 51989 c191 c192
theorem ok190 : check D190 c190 = true :=
  split_ok D190 D191 D192 11 51989 c191 c192 (by decide +kernel) (by decide +kernel) ok191 ok192

def D188 : List ℕ := [16384, 31097, 15586, 31045, 46282, 22805, 9386, 55828, 6394, 6392, 31089, 42186, 42122, 22804, 9386, 9384]
def c188 : T := .split 12 56085 c189 c190
theorem ok188 : check D188 c188 = true :=
  split_ok D188 D189 D190 12 56085 c189 c190 (by decide +kernel) (by decide +kernel) ok189 ok190

def D186 : List ℕ := [16384, 31097, 48354, 31045, 46282, 22805, 9386, 55828, 6394, 6392, 31089, 42186, 42122, 22804, 9386, 9384]
def c186 : T := .split 2 49925 c187 c188
theorem ok186 : check D186 c186 = true :=
  split_ok D186 D187 D188 2 49925 c187 c188 (by decide +kernel) (by decide +kernel) ok187 ok188

def D184 : List ℕ := [16384, 31097, 48354, 31045, 46282, 22805, 9386, 55828, 39162, 6392, 31089, 42186, 42122, 22804, 9386, 9384]
def c184 : T := .split 8 49409 c185 c186
theorem ok184 : check D184 c184 = true :=
  split_ok D184 D185 D186 8 49409 c185 c186 (by decide +kernel) (by decide +kernel) ok185 ok186

def D182 : List ℕ := [16384, 31097, 48354, 31045, 46282, 22805, 9386, 55828, 39162, 39160, 31089, 42186, 42122, 22804, 9386, 9384]
def c182 : T := .split 9 49921 c183 c184
theorem ok182 : check D182 c182 = true :=
  split_ok D182 D183 D184 9 49921 c183 c184 (by decide +kernel) (by decide +kernel) ok183 ok184

def D237 : List ℕ := [16384, 31097, 48354, 31045, 46282, 22805, 32768, 55828, 39162, 39160, 31089, 42186, 42122, 22804, 9386, 9384]
def c237 : T :=
(.split 9 25377
(.leaf 39134 25377)
(.split 8 24865
(.leaf 39134 24865)
(.split 9 26409
(.leaf 39126 26409)
(.split 8 25897
(.leaf 39126 25897)
(.split 2 25349
(.leaf 34042 25349)
(.split 2 25381
(.leaf 40154 25381)
(.split 9 25401
(.leaf 40134 25401)
(.split 8 24889
(.leaf 40134 24889)
(.split 12 31509
(.leaf 34026 31509)
(.split 9 25441
(.leaf 40094 25441)
(.split 8 24929
(.leaf 40094 24929)
(.split 2 25445
(.leaf 40090 25445)
(.split 11 27413
(.leaf 34026 27413)
(.split 9 29473
(.leaf 36062 29473)
(.split 8 28961
(.leaf 36062 28961)
(.split 2 29477
(.leaf 36058 29477)
(.split 4 25365
(.leaf 34026 25365)
(.split 9 27425
(.leaf 38110 27425)
(.split 8 26913
(.leaf 38110 26913)
(.split 2 27429
(.leaf 38106 27429)
(.split 3 40650
(.leaf 40138 25397)
(.split 3 42698
(.leaf 42186 23349)
(.split 10 48882
(.leaf 48370 17165)
(.split 1 47858
(.leaf 47346 18189)
(.split 7 24705
(.leaf 16513 49022)
(.split 9 57153
(.split 13 15550
(.leaf 14526 51009)
(.split 15 58112
(.leaf 255 58112)
(.split 5 7358
(.leaf 6334 59201)
(.split 15 58144
(.leaf 6367 58144)
(.split 12 7326
(.leaf 7326 58209)
(.split 11 3230
(.leaf 3230 62305)
(.split 4 1182
(.leaf 1182 64353)
(.split 3 1166
(.leaf 142 65393)
(.split 15 59176
(.leaf 6359 59176)
(.split 2 1158
(.leaf 1158 64377)
(.split 8 25963
(.leaf 39572 25963)
(.split 7 47356
(.leaf 39060 26475)
(.leaf 33408 32127)))))))))))))
(.split 7 640
(.leaf 640 64895)
(.split 3 1802
(.leaf 39157 1802)
(.split 10 1794
(.leaf 39157 1794)
(.split 15 47996
(.leaf 17539 47996)
(.leaf 40148 25387)))))))))))))))))))))))))))))))
theorem ok237 : check D237 c237 = true := by decide +kernel

def D181 : List ℕ := [16384, 31097, 48354, 31045, 46282, 22805, 42154, 55828, 39162, 39160, 31089, 42186, 42122, 22804, 9386, 9384]
def c181 : T := .split 6 15614 c182 c237
theorem ok181 : check D181 c181 = true :=
  split_ok D181 D182 D237 6 15614 c182 c237 (by decide +kernel) (by decide +kernel) ok182 ok237

def D179 : List ℕ := [16384, 31097, 48354, 31045, 46282, 22805, 42154, 55892, 39162, 39160, 31089, 42186, 42122, 22804, 9386, 9384]
def c179 : T := .split 7 193 c180 c181
theorem ok179 : check D179 c179 = true :=
  split_ok D179 D180 D181 7 193 c180 c181 (by decide +kernel) (by decide +kernel) ok180 ok181

def D177 : List ℕ := [16384, 31097, 48354, 31045, 46282, 22805, 42154, 55892, 39162, 39160, 64499, 42186, 42122, 22804, 9386, 9384]
def c177 : T := .split 10 34434 c178 c179
theorem ok177 : check D177 c177 = true :=
  split_ok D177 D178 D179 10 34434 c178 c179 (by decide +kernel) (by decide +kernel) ok178 ok179

def D175 : List ℕ := [16384, 31097, 48354, 65479, 46282, 22805, 42154, 55892, 39162, 39160, 64499, 42186, 42122, 22804, 9386, 9384]
def c175 : T := .split 3 34442 c176 c177
theorem ok175 : check D175 c175 = true :=
  split_ok D175 D176 D177 3 34442 c176 c177 (by decide +kernel) (by decide +kernel) ok176 ok177

def D173 : List ℕ := [16384, 31097, 48354, 65479, 46282, 57247, 42154, 55892, 39162, 39160, 64499, 42186, 42122, 22804, 9386, 9384]
def c173 : T := .split 5 34474 c174 c175
theorem ok173 : check D173 c173 = true :=
  split_ok D173 D174 D175 5 34474 c174 c175 (by decide +kernel) (by decide +kernel) ok174 ok175

def D171 : List ℕ := [16384, 31097, 48354, 65479, 46282, 57247, 42154, 55892, 39162, 39160, 64499, 42186, 42122, 57278, 9386, 9384]
def c171 : T := .split 13 42666 c172 c173
theorem ok171 : check D171 c171 = true :=
  split_ok D171 D172 D173 13 42666 c172 c173 (by decide +kernel) (by decide +kernel) ok172 ok173

def D169 : List ℕ := [16384, 31097, 48354, 65479, 62667, 57247, 42154, 55892, 39162, 39160, 64499, 42186, 42122, 57278, 9386, 9384]
def c169 : T := .split 4 17173 c170 c171
theorem ok169 : check D169 c169 = true :=
  split_ok D169 D170 D171 4 17173 c170 c171 (by decide +kernel) (by decide +kernel) ok170 ok171

def D167 : List ℕ := [16384, 31097, 48354, 65479, 62667, 57247, 42154, 55892, 39162, 39160, 64499, 58571, 42122, 57278, 9386, 9384]
def c167 : T := .split 11 19221 c168 c169
theorem ok167 : check D167 c167 = true :=
  split_ok D167 D168 D169 11 19221 c168 c169 (by decide +kernel) (by decide +kernel) ok168 ok169

def D165 : List ℕ := [16384, 31097, 48354, 65479, 62667, 57247, 42154, 55892, 39162, 39160, 64499, 58571, 58507, 57278, 9386, 9384]
def c165 : T := .split 12 23317 c166 c167
theorem ok165 : check D165 c165 = true :=
  split_ok D165 D166 D167 12 23317 c166 c167 (by decide +kernel) (by decide +kernel) ok166 ok167

def D163 : List ℕ := [16384, 31097, 64739, 65479, 62667, 57247, 42154, 55892, 39162, 39160, 64499, 58571, 58507, 57278, 9386, 9384]
def c163 : T := .split 2 17157 c164 c165
theorem ok163 : check D163 c163 = true :=
  split_ok D163 D164 D165 2 17157 c164 c165 (by decide +kernel) (by decide +kernel) ok164 ok165

def D161 : List ℕ := [16384, 31097, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 39160, 64499, 58571, 58507, 57278, 9386, 9384]
def c161 : T := .split 8 16641 c162 c163
theorem ok161 : check D161 c161 = true :=
  split_ok D161 D162 D163 8 16641 c162 c163 (by decide +kernel) (by decide +kernel) ok162 ok163

def D159 : List ℕ := [16384, 31097, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c159 : T := .split 9 17153 c160 c161
theorem ok159 : check D159 c159 = true :=
  split_ok D159 D160 D161 9 17153 c160 c161 (by decide +kernel) (by decide +kernel) ok160 ok161

def D239 : List ℕ := [7292, 16384, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c239 : T :=
(.leaf 49282 16253)
theorem ok239 : check D239 c239 = true := by decide +kernel

def D241 : List ℕ := [7292, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 32, 64499, 58571, 58507, 57278, 9386, 9384]
def c241 : T :=
(.split 13 8992
(.leaf 6367 8992)
(.split 5 800
(.leaf 6367 800)
(.split 0 8993
(.leaf 55518 8993)
(.split 6 864
(.leaf 64671 864)
(.split 5 4896
(.leaf 60639 4896)
(.split 5 2848
(.leaf 62687 2848)
(.split 13 10024
(.leaf 6359 10024)
(.split 5 1832
(.leaf 6359 1832)
(.split 0 10025
(.leaf 55510 10025)
(.split 13 59050
(.leaf 58538 6997)
(.split 12 15124
(.leaf 1259 15124)
(.split 6 9056
(.leaf 56479 9056)
(.split 5 50858
(.leaf 50346 15189)
(.split 3 50891
(.leaf 50891 14644)
(.split 10 50883
(.leaf 50883 14652)
(.split 1 49859
(.leaf 195 16188)
(.split 7 49345
(.leaf 49345 16190)
(.split 7 8865
(.leaf 8865 56670)
(.split 3 50954
(.leaf 6389 50954)
(.split 5 816
(.leaf 14543 816)
(.split 10 50946
(.leaf 6389 50946)
(.split 3 780
(.leaf 15539 780)
(.split 5 820
(.leaf 15563 820)
(.split 0 817
(.leaf 63694 817)
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 0 821
(.leaf 64714 821)
(.split 4 50334
(.leaf 50334 15201)
(.split 2 50310
(.leaf 50310 15225)
(.split 1 49922
(.leaf 6389 49922)
(.split 1 8963
(.leaf 56572 8963)
(.split 3 59210
(.leaf 6325 59210)
(.split 13 9008
(.leaf 6351 9008)
(.split 13 9012
(.leaf 7371 9012)
(.split 4 50399
(.leaf 223 15136)
(.split 0 2849
(.leaf 61662 2849)
(.split 11 52382
(.leaf 52382 13153)
(.split 2 50375
(.leaf 199 16184)
(.split 10 59202
(.leaf 6325 59202)
(.split 15 55508
(.leaf 55508 10027)
(.split 12 14487
(.leaf 6295 59240)
(.split 0 9057
(.leaf 56478 9057)
(.split 11 52446
(.leaf 51422 13089)
(.leaf 10391 55144))))))))))))))))))))))))))))))))))))))))))))
theorem ok241 : check D241 c241 = true := by decide +kernel

def D243 : List ℕ := [7292, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 32, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c243 : T :=
(.split 13 8480
(.leaf 6367 8480)
(.split 5 288
(.leaf 6367 288)
(.split 0 8481
(.leaf 55518 8481)
(.split 6 352
(.leaf 64671 352)
(.split 5 4384
(.leaf 60639 4384)
(.split 5 2336
(.leaf 62687 2336)
(.split 13 9512
(.leaf 6359 9512)
(.split 5 1320
(.leaf 6359 1320)
(.split 0 9513
(.leaf 55510 9513)
(.split 13 59050
(.leaf 59050 6485)
(.split 12 15124
(.leaf 1259 15124)
(.split 6 8544
(.leaf 56479 8544)
(.split 5 50858
(.leaf 50858 14677)
(.split 3 50891
(.leaf 50891 14644)
(.split 10 50883
(.leaf 50883 14652)
(.split 1 49859
(.leaf 195 16188)
(.split 15 56020
(.leaf 56020 9515)
(.split 12 6807
(.leaf 6295 58728)
(.split 0 8545
(.leaf 56478 8545)
(.split 11 2711
(.leaf 2199 62824)
(.split 4 663
(.leaf 151 64872)
(.split 2 647
(.leaf 135 64888)
(.split 12 39701
(.leaf 25834 39701)
(.split 12 31509
(.leaf 34026 31509)
(.split 15 57696
(.leaf 7326 57696)
(.split 14 24928
(.leaf 7326 24928)
(.split 11 10903
(.leaf 10391 54632)
(.split 0 12577
(.leaf 52446 12577)
(.split 13 12576
(.leaf 52446 12576)
(.split 4 8855
(.leaf 8343 56680)
(.split 0 10529
(.leaf 54494 10529)
(.split 13 10528
(.leaf 54494 10528)
(.split 2 8839
(.leaf 8327 56696)
(.split 11 43797
(.leaf 17642 43797)
(.split 4 41749
(.leaf 17642 41749)
(.split 11 27413
(.leaf 34026 27413)
(.split 4 25365
(.leaf 34026 25365)
(.split 3 56970
(.leaf 7306 58229)
(.split 3 65226
(.leaf 25802 39733)
(.split 10 65267
(.leaf 15539 780)
(.split 1 64243
(.leaf 14515 51020)
(.split 1 8483
(.leaf 57052 8483)
(.split 2 1796
(.leaf 251 1796)
(.split 12 16148
(.leaf 235 16148)
(.split 15 58720
(.leaf 6302 58720)
(.leaf 56028 9507))))))))))))))))))))))))))))))))))))))))))))))
theorem ok243 : check D243 c243 = true := by decide +kernel

def D246 : List ℕ := [32, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 55515, 1, 64499, 58571, 58507, 57278, 9386, 9384]
def c246 : T :=
(.leaf 55518 8993)
theorem ok246 : check D246 c246 = true := by decide +kernel

def D248 : List ℕ := [32, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 1, 55512, 64499, 58571, 58507, 57278, 9386, 9384]
def c248 : T :=
(.leaf 55518 8481)
theorem ok248 : check D248 c248 = true := by decide +kernel

def D250 : List ℕ := [32, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 55514, 8, 64499, 58571, 58507, 57278, 9386, 9384]
def c250 : T :=
(.leaf 55510 10025)
theorem ok250 : check D250 c250 = true := by decide +kernel

def D252 : List ℕ := [32, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 8, 55504, 64499, 58571, 58507, 57278, 9386, 9384]
def c252 : T :=
(.leaf 55510 9513)
theorem ok252 : check D252 c252 = true := by decide +kernel

def D254 : List ℕ := [32, 14713, 8225, 65479, 62667, 57247, 42154, 55892, 55506, 55504, 64499, 58571, 58507, 57278, 9386, 9384]
def c254 : T :=
(.leaf 56538 8997)
theorem ok254 : check D254 c254 = true := by decide +kernel

def D256 : List ℕ := [32, 14713, 56514, 65479, 62667, 57247, 42154, 55892, 55506, 16, 64499, 58571, 58507, 57278, 9386, 9384]
def c256 : T :=
(.leaf 56518 9017)
theorem ok256 : check D256 c256 = true := by decide +kernel

def D258 : List ℕ := [32, 14713, 56514, 65479, 62667, 57247, 42154, 55892, 16, 55488, 64499, 58571, 58507, 57278, 9386, 9384]
def c258 : T :=
(.leaf 56518 8505)
theorem ok258 : check D258 c258 = true := by decide +kernel

def D260 : List ℕ := [32, 14713, 56514, 50818, 62667, 57247, 42154, 55892, 55490, 55488, 64499, 58571, 58507, 57278, 9386, 9384]
def c260 : T :=
(.leaf 50826 14709)
theorem ok260 : check D260 c260 = true := by decide +kernel

def D262 : List ℕ := [32, 14713, 56514, 6208, 62667, 57247, 42154, 55892, 55490, 55488, 64499, 58571, 58507, 57278, 9386, 9384]
def c262 : T :=
(.leaf 56522 9013)
theorem ok262 : check D262 c262 = true := by decide +kernel

def D264 : List ℕ := [32, 14713, 56514, 8453, 62667, 57247, 42154, 55892, 55490, 55488, 49794, 58571, 58507, 57278, 9386, 9384]
def c264 : T :=
(.leaf 50818 14717)
theorem ok264 : check D264 c264 = true := by decide +kernel

def D266 : List ℕ := [32, 14713, 56514, 8453, 62667, 57247, 42154, 55892, 55490, 55488, 6224, 58571, 58507, 57278, 9386, 9384]
def c266 : T :=
(.leaf 56530 9005)
theorem ok266 : check D266 c266 = true := by decide +kernel

def D268 : List ℕ := [32, 6224, 56514, 8453, 62667, 57247, 42154, 55892, 55490, 55488, 8481, 58571, 58507, 57278, 9386, 9384]
def c268 : T :=
(.leaf 55506 10029)
theorem ok268 : check D268 c268 = true := by decide +kernel

def D270 : List ℕ := [32, 8489, 56514, 8453, 62667, 57247, 42154, 55892, 55490, 32768, 8481, 58571, 58507, 57278, 9386, 9384]
def c270 : T :=
(.split 14 23774
(.leaf 23774 41761)
(.split 6 7390
(.leaf 7390 58145)
(.split 12 7326
(.leaf 7326 58209)
(.split 11 3230
(.leaf 3230 62305)
(.split 4 1182
(.leaf 1182 64353)
(.split 3 1166
(.leaf 142 65393)
(.split 2 1158
(.leaf 1158 64377)
(.split 3 34443
(.leaf 1163 31604)
(.split 10 34435
(.leaf 1155 31612)
(.split 1 33411
(.leaf 131 32636)
(.split 7 9401
(.leaf 8369 57158)
(.split 7 33409
(.leaf 33409 32126)
(.split 13 42786
(.leaf 22749 42786)
(.split 10 34562
(.leaf 22749 34562)
(.split 15 56156
(.leaf 9379 56156)
(.split 3 780
(.leaf 9379 780)
(.split 15 56176
(.leaf 8335 56176)
(.split 13 9358
(.leaf 8334 56177)
(.split 14 23412
(.leaf 9355 23412)
(.split 5 33569
(.leaf 30942 33569)
(.split 12 31902
(.leaf 30878 33633)
(.split 8 25952
(.leaf 39071 25952)
(.split 5 39729
(.leaf 24782 39729)
(.split 13 25742
(.leaf 24718 39793)
(.split 5 34601
(.leaf 30934 34601)
(.split 2 25444
(.leaf 40091 25444)
(.split 5 34475
(.leaf 1194 31572)
(.split 6 7028
(.leaf 9355 7028)
(.leaf 42186 23349)))))))))))))))))))))))))))))
theorem ok270 : check D270 c270 = true := by decide +kernel

def D271 : List ℕ := [32, 8489, 56514, 8453, 62667, 57247, 42154, 55892, 55490, 22720, 8481, 58571, 58507, 57278, 9386, 9384]
def c271 : T :=
(.split 8 42273
(.split 14 24286
(.leaf 23774 41249)
(.split 6 7902
(.leaf 7390 57633)
(.split 12 7838
(.leaf 7326 57697)
(.split 11 3742
(.leaf 3230 61793)
(.split 4 1694
(.leaf 1182 63841)
(.split 3 1678
(.leaf 142 64881)
(.split 2 1670
(.leaf 1158 63865)
(.split 3 34443
(.leaf 1163 31604)
(.split 10 34435
(.leaf 1155 31612)
(.split 1 33411
(.leaf 131 32636)
(.split 7 9401
(.leaf 8369 57158)
(.split 7 16513
(.leaf 16513 49022)
(.split 7 32897
(.leaf 32897 32638)
(.split 13 58658
(.leaf 6877 58658)
(.split 12 16030
(.leaf 15006 49505)
(.split 10 50434
(.leaf 6877 50434)
(.split 15 56156
(.leaf 9379 56156)
(.split 3 780
(.leaf 9379 780)
(.split 15 55664
(.leaf 8335 55664)
(.split 13 9870
(.leaf 8846 55665)
(.split 14 23412
(.leaf 9355 23412)
(.split 5 33057
(.leaf 30942 33057)
(.split 12 32414
(.leaf 30878 33121)
(.split 9 26464
(.leaf 39071 26464)
(.split 5 39217
(.leaf 24782 39217)
(.split 5 34089
(.leaf 30934 34089)
(.split 2 25444
(.leaf 40091 25444)
(.split 5 34475
(.leaf 1706 31060)
(.split 6 7028
(.leaf 9355 7028)
(.leaf 42186 23349))))))))))))))))))))))))))))))
(.split 6 40158
(.split 9 25377
(.leaf 40158 25377)
(.split 8 24865
(.leaf 40158 24865)
(.split 2 25381
(.leaf 40154 25381)
(.split 9 59233
(.split 12 56478
(.leaf 56478 9057)
(.split 15 50016
(.leaf 14495 50016)
(.split 14 17248
(.leaf 14495 17248)
(.split 11 52382
(.leaf 52382 13153)
(.split 4 50334
(.leaf 50334 15201)
(.split 3 50318
(.leaf 142 65393)
(.split 15 51048
(.leaf 14487 51048)
(.split 14 18280
(.leaf 14487 18280)
(.split 6 1896
(.leaf 14487 1896)
(.split 2 50310
(.leaf 33926 31609)
(.split 7 14485
(.leaf 14485 51050)
(.split 13 15678
(.leaf 49857 15678)
(.split 4 59034
(.leaf 59034 6501)
(.split 3 59018
(.leaf 59018 6517)
(.leaf 58048 1295)))))))))))))))
(.split 8 58721
(.split 12 56990
(.leaf 56478 8545)
(.split 15 49504
(.leaf 14495 49504)
(.split 14 16736
(.leaf 14495 16736)
(.split 11 52894
(.leaf 52382 12641)
(.split 4 50846
(.leaf 50334 14689)
(.split 3 50830
(.leaf 142 64881)
(.split 15 50536
(.leaf 14487 50536)
(.split 14 17768
(.leaf 14487 17768)
(.split 6 1384
(.leaf 14487 1384)
(.split 2 50822
(.leaf 33926 31097)
(.split 7 14485
(.leaf 14485 51050)
(.split 13 9534
(.leaf 56001 9534)
(.split 12 65182
(.leaf 64158 353)
(.split 15 57696
(.leaf 6303 57696)
(.leaf 56000 9535)))))))))))))))
(.split 5 4896
(.split 9 4896
(.leaf 60639 4896)
(.split 2 4900
(.leaf 60635 4900)
(.split 3 60619
(.leaf 9355 6964)
(.split 10 65267
(.leaf 9379 780)
(.split 1 64243
(.leaf 8355 1804)
(.split 8 1282
(.leaf 56021 1282)
(.split 7 63741
(.leaf 55509 1794)
(.leaf 2785 50446))))))))
(.split 9 63329
(.split 11 52382
(.leaf 52382 13153)
(.split 11 52446
(.leaf 51422 14113)
(.split 15 54112
(.leaf 10399 54112)
(.split 14 21344
(.leaf 10399 21344)
(.split 4 50334
(.leaf 50334 15201)
(.split 4 50398
(.leaf 49374 16161)
(.split 3 50318
(.leaf 142 65393)
(.split 15 55144
(.leaf 10391 55144)
(.split 14 22376
(.leaf 10391 22376)
(.split 6 5992
(.leaf 10391 5992)
(.split 5 5928
(.leaf 10391 5928)
(.split 2 50310
(.leaf 33926 31609)
(.split 2 50374
(.leaf 49350 16185)
(.split 7 10389
(.leaf 10389 55146)
(.split 13 11582
(.leaf 53953 11582)
(.split 5 3390
(.leaf 53953 3390)
(.split 3 1294
(.leaf 53953 1294)
(.split 5 3391
(.leaf 62144 3391)
(.split 11 3359
(.leaf 62144 3359)
(.split 5 37665
(.leaf 26846 37665)
(.split 5 21281
(.leaf 43230 21281)
(.split 15 64320
(.leaf 190 64320)
(.leaf 53952 11583)))))))))))))))))))))))
(.split 8 62817
(.split 11 52894
(.leaf 52382 12641)
(.split 11 52958
(.leaf 51422 13601)
(.split 15 53600
(.leaf 10399 53600)
(.split 14 20832
(.leaf 10399 20832)
(.split 4 50846
(.leaf 50334 14689)
(.split 4 50910
(.leaf 49374 15649)
(.split 3 50830
(.leaf 142 64881)
(.split 15 54632
(.leaf 10391 54632)
(.split 14 21864
(.leaf 10391 21864)
(.split 6 5480
(.leaf 10391 5480)
(.split 5 5416
(.leaf 10391 5416)
(.split 2 50822
(.leaf 33926 31097)
(.split 2 50886
(.leaf 49350 15673)
(.split 7 10389
(.leaf 10389 55146)
(.split 13 9534
(.leaf 56001 9534)
(.split 5 1342
(.leaf 56001 1342)
(.split 3 1294
(.leaf 56001 1294)
(.split 5 6448
(.leaf 8335 6448)
(.split 5 1343
(.leaf 64192 1343)
(.split 4 1311
(.leaf 64192 1311)
(.split 3 1295
(.leaf 64192 1295)
(.split 5 39217
(.leaf 24782 39217)
(.split 5 22833
(.leaf 41166 22833)
(.split 15 63808
(.leaf 190 63808)
(.leaf 56000 9535)))))))))))))))))))))))))
(.split 5 2848
(.split 9 2848
(.leaf 62687 2848)
(.split 8 2336
(.leaf 62687 2336)
(.split 2 2852
(.leaf 62683 2852)
(.split 3 63179
(.leaf 9355 6964)
(.split 10 65267
(.leaf 9379 780)
(.split 1 64243
(.leaf 8355 1804)
(.split 8 1282
(.leaf 56021 1282)
(.split 7 63741
(.leaf 55509 1794)
(.leaf 640 64895)))))))))
(.split 4 50334
(.split 9 15201
(.leaf 50334 15201)
(.split 8 14689
(.leaf 50334 14689)
(.split 2 15205
(.leaf 50330 15205)
(.split 7 640
(.leaf 640 64895)
(.split 13 10026
(.leaf 55509 10026)
(.split 5 1834
(.leaf 55509 1834)
(.split 3 1802
(.leaf 55509 1802)
(.split 10 1794
(.leaf 55509 1794)
(.split 15 56156
(.leaf 9379 56156)
(.split 14 23388
(.leaf 9379 23388)
(.split 6 7004
(.leaf 9379 7004)
(.split 12 6940
(.leaf 9379 6940)
(.split 11 2844
(.leaf 9379 2844)
(.split 4 796
(.leaf 9379 796)
(.split 3 780
(.leaf 9379 780)
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 5 6964
(.leaf 9355 6964)
(.split 1 770
(.leaf 55509 770)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 6 8020
(.leaf 8363 8020)
(.split 12 7956
(.leaf 8363 7956)
(.split 11 3860
(.leaf 8363 3860)
(.split 4 1812
(.leaf 8363 1812)
(.split 2 1796
(.leaf 8363 1796)
(.split 5 1835
(.leaf 63700 1835)
(.split 3 1803
(.leaf 63700 1803)
(.split 5 39733
(.leaf 25802 39733)
(.split 5 23349
(.leaf 42186 23349)
(.split 15 64340
(.leaf 1194 64340)
(.leaf 55508 10027))))))))))))))))))))))))))))))))
(.split 4 54494
(.split 9 12065
(.leaf 53470 12065)
(.split 8 11553
(.leaf 53470 11553)
(.split 2 11045
(.leaf 54490 11045)
(.split 7 640
(.leaf 640 64895)
(.split 13 10026
(.leaf 55509 10026)
(.split 5 1834
(.leaf 55509 1834)
(.split 3 1802
(.leaf 55509 1802)
(.split 10 1794
(.leaf 55509 1794)
(.split 15 56156
(.leaf 9379 56156)
(.split 14 23388
(.leaf 9379 23388)
(.split 6 7004
(.leaf 9379 7004)
(.split 12 6940
(.leaf 9379 6940)
(.split 11 2844
(.leaf 9379 2844)
(.split 3 780
(.leaf 9379 780)
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 5 6964
(.leaf 9355 6964)
(.split 1 770
(.leaf 55509 770)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 6 8020
(.leaf 8363 8020)
(.split 12 7956
(.leaf 8363 7956)
(.split 11 3860
(.leaf 8363 3860)
(.split 2 1796
(.leaf 8363 1796)
(.split 5 1835
(.leaf 63700 1835)
(.split 3 1803
(.leaf 63700 1803)
(.split 5 39733
(.leaf 25802 39733)
(.split 5 23349
(.leaf 42186 23349)
(.split 15 64340
(.leaf 1194 64340)
(.leaf 55508 10027))))))))))))))))))))))))))))))
(.split 7 8341
(.leaf 8341 57194)
(.split 13 9534
(.leaf 56001 9534)
(.split 5 1342
(.leaf 56001 1342)
(.split 3 1294
(.leaf 56001 1294)
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 2 1286
(.leaf 56001 1286)
(.split 4 279
(.leaf 65256 279)
(.split 13 8980
(.leaf 1259 8980)
(.split 15 57064
(.leaf 57064 8471)
(.split 13 58132
(.leaf 1259 58132)
(.split 5 1707
(.leaf 1195 64340)
(.split 3 1675
(.leaf 1163 64372)
(.split 5 39733
(.leaf 25802 39733)
(.leaf 42186 23349))))))))))))))))))))))))))
(.split 3 50827
(.leaf 1163 15220)
(.split 10 50819
(.leaf 1155 15228)
(.split 1 49795
(.leaf 131 16252)
(.split 7 49281
(.leaf 49281 16254)
(.split 6 864
(.split 9 864
(.leaf 64671 864)
(.split 8 352
(.leaf 64671 352)
(.split 2 868
(.leaf 64667 868)
(.split 3 65163
(.leaf 9355 7028)
(.split 10 65267
(.leaf 9379 780)
(.split 1 64243
(.leaf 8355 1804)
(.split 8 50434
(.leaf 6869 50434)
(.split 7 63741
(.leaf 6357 50946)
(.leaf 23265 34062)))))))))
(.split 5 50859
(.leaf 50859 14676)
(.split 3 59083
(.leaf 9355 6964)
(.split 10 65267
(.leaf 9379 780)
(.split 1 64243
(.leaf 8355 1804)
(.split 8 50434
(.leaf 6869 50434)
(.split 7 63741
(.leaf 6357 50946)
(.leaf 23233 34062))))))))))))))
theorem ok271 : check D271 c271 = true := by decide +kernel

def D269 : List ℕ := [32, 8489, 56514, 8453, 62667, 57247, 42154, 55892, 55490, 55488, 8481, 58571, 58507, 57278, 9386, 9384]
def c269 : T := .split 9 42785 c270 c271
theorem ok269 : check D269 c269 = true :=
  split_ok D269 D270 D271 9 42785 c270 c271 (by decide +kernel) (by decide +kernel) ok270 ok271

def D267 : List ℕ := [32, 14713, 56514, 8453, 62667, 57247, 42154, 55892, 55490, 55488, 8481, 58571, 58507, 57278, 9386, 9384]
def c267 : T := .split 1 56018 c268 c269
theorem ok267 : check D267 c267 = true :=
  split_ok D267 D268 D269 1 56018 c268 c269 (by decide +kernel) (by decide +kernel) ok268 ok269

def D265 : List ℕ := [32, 14713, 56514, 8453, 62667, 57247, 42154, 55892, 55490, 55488, 14705, 58571, 58507, 57278, 9386, 9384]
def c265 : T := .split 10 57042 c266 c267
theorem ok265 : check D265 c265 = true :=
  split_ok D265 D266 D267 10 57042 c266 c267 (by decide +kernel) (by decide +kernel) ok266 ok267

def D263 : List ℕ := [32, 14713, 56514, 8453, 62667, 57247, 42154, 55892, 55490, 55488, 64499, 58571, 58507, 57278, 9386, 9384]
def c263 : T := .split 10 50818 c264 c265
theorem ok263 : check D263 c263 = true :=
  split_ok D263 D264 D265 10 50818 c264 c265 (by decide +kernel) (by decide +kernel) ok264 ok265

def D261 : List ℕ := [32, 14713, 56514, 14661, 62667, 57247, 42154, 55892, 55490, 55488, 64499, 58571, 58507, 57278, 9386, 9384]
def c261 : T := .split 3 57034 c262 c263
theorem ok261 : check D261 c261 = true :=
  split_ok D261 D262 D263 3 57034 c262 c263 (by decide +kernel) (by decide +kernel) ok262 ok263

def D259 : List ℕ := [32, 14713, 56514, 65479, 62667, 57247, 42154, 55892, 55490, 55488, 64499, 58571, 58507, 57278, 9386, 9384]
def c259 : T := .split 3 50826 c260 c261
theorem ok259 : check D259 c259 = true :=
  split_ok D259 D260 D261 3 50826 c260 c261 (by decide +kernel) (by decide +kernel) ok260 ok261

def D257 : List ℕ := [32, 14713, 56514, 65479, 62667, 57247, 42154, 55892, 55506, 55488, 64499, 58571, 58507, 57278, 9386, 9384]
def c257 : T := .split 8 8505 c258 c259
theorem ok257 : check D257 c257 = true :=
  split_ok D257 D258 D259 8 8505 c258 c259 (by decide +kernel) (by decide +kernel) ok258 ok259

def D255 : List ℕ := [32, 14713, 56514, 65479, 62667, 57247, 42154, 55892, 55506, 55504, 64499, 58571, 58507, 57278, 9386, 9384]
def c255 : T := .split 9 9017 c256 c257
theorem ok255 : check D255 c255 = true :=
  split_ok D255 D256 D257 9 9017 c256 c257 (by decide +kernel) (by decide +kernel) ok256 ok257

def D253 : List ℕ := [32, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 55506, 55504, 64499, 58571, 58507, 57278, 9386, 9384]
def c253 : T := .split 2 8997 c254 c255
theorem ok253 : check D253 c253 = true :=
  split_ok D253 D254 D255 2 8997 c254 c255 (by decide +kernel) (by decide +kernel) ok254 ok255

def D251 : List ℕ := [32, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 55514, 55504, 64499, 58571, 58507, 57278, 9386, 9384]
def c251 : T := .split 8 9513 c252 c253
theorem ok251 : check D251 c251 = true :=
  split_ok D251 D252 D253 8 9513 c252 c253 (by decide +kernel) (by decide +kernel) ok252 ok253

def D249 : List ℕ := [32, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 55514, 55512, 64499, 58571, 58507, 57278, 9386, 9384]
def c249 : T := .split 9 10025 c250 c251
theorem ok249 : check D249 c249 = true :=
  split_ok D249 D250 D251 9 10025 c250 c251 (by decide +kernel) (by decide +kernel) ok250 ok251

def D247 : List ℕ := [32, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 55515, 55512, 64499, 58571, 58507, 57278, 9386, 9384]
def c247 : T := .split 8 8481 c248 c249
theorem ok247 : check D247 c247 = true :=
  split_ok D247 D248 D249 8 8481 c248 c249 (by decide +kernel) (by decide +kernel) ok248 ok249

def D245 : List ℕ := [32, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c245 : T := .split 9 8993 c246 c247
theorem ok245 : check D245 c245 = true :=
  split_ok D245 D246 D247 9 8993 c246 c247 (by decide +kernel) (by decide +kernel) ok246 ok247

def D274 : List ℕ := [7260, 14713, 64739, 65479, 62667, 57247, 32, 55892, 55515, 64, 64499, 58571, 58507, 57278, 9386, 9384]
def c274 : T :=
(.leaf 64671 864)
theorem ok274 : check D274 c274 = true := by decide +kernel

def D276 : List ℕ := [7260, 14713, 64739, 65479, 62667, 57247, 32, 55892, 64, 55449, 64499, 58571, 58507, 57278, 9386, 9384]
def c276 : T :=
(.leaf 64671 352)
theorem ok276 : check D276 c276 = true := by decide +kernel

def D278 : List ℕ := [7260, 14713, 96, 65479, 62667, 57247, 32, 55892, 55451, 55449, 64499, 58571, 58507, 57278, 9386, 9384]
def c278 : T :=
(.leaf 64667 868)
theorem ok278 : check D278 c278 = true := by decide +kernel

def D280 : List ℕ := [7260, 14713, 64643, 65155, 62667, 57247, 32, 55892, 55451, 55449, 64499, 58571, 58507, 57278, 9386, 9384]
def c280 : T :=
(.leaf 65163 372)
theorem ok280 : check D280 c280 = true := by decide +kernel

def D282 : List ℕ := [7260, 14713, 64643, 324, 62667, 57247, 32, 55892, 55451, 55449, 57987, 58571, 58507, 57278, 9386, 9384]
def c282 : T :=
(.leaf 59011 6524)
theorem ok282 : check D282 c282 = true := by decide +kernel

def D284 : List ℕ := [7260, 8193, 64643, 324, 62667, 57247, 32, 55892, 55451, 55449, 6512, 58571, 58507, 57278, 9386, 9384]
def c284 : T :=
(.leaf 8323 8060)
theorem ok284 : check D284 c284 = true := by decide +kernel

def D286 : List ℕ := [7260, 6520, 64643, 324, 62667, 57247, 32, 6160, 55451, 55449, 6512, 58571, 58507, 57278, 9386, 9384]
def c286 : T :=
(.leaf 14513 51022)
theorem ok286 : check D286 c286 = true := by decide +kernel

def D288 : List ℕ := [7260, 6520, 64643, 324, 62667, 57247, 32, 49152, 55451, 55449, 6512, 58571, 58507, 57278, 9386, 9384]
def c288 : T :=
(.leaf 49281 16254)
theorem ok288 : check D288 c288 = true := by decide +kernel

def D290 : List ℕ := [7260, 6520, 64643, 324, 62667, 4864, 32, 580, 55451, 55449, 6512, 58571, 58507, 57278, 9386, 9384]
def c290 : T :=
(.split 9 4896
(.leaf 60639 4896)
(.split 2 4900
(.leaf 60635 4900)
(.split 3 60619
(.leaf 1227 6964)
(.split 10 65267
(.leaf 7410 780)
(.split 1 64243
(.leaf 6386 1804)
(.split 8 58627
(.leaf 764 58627)
(.split 7 63741
(.leaf 252 59139)
(.split 8 56642
(.leaf 8893 56642)
(.split 8 56658
(.leaf 8877 56658)
(.split 2 1286
(.leaf 51961 1286)
(.split 9 64241
(.leaf 51953 1294)
(.leaf 8873 56662))))))))))))
theorem ok290 : check D290 c290 = true := by decide +kernel

def D291 : List ℕ := [7260, 6520, 64643, 324, 62667, 52383, 32, 580, 55451, 55449, 6512, 58571, 58507, 57278, 9386, 9384]
def c291 : T :=
(.split 9 13152
(.split 11 60575
(.leaf 60575 4960)
(.split 13 13088
(.leaf 2271 13088)
(.split 0 4929
(.leaf 60606 4929)
(.split 4 58527
(.leaf 58527 7008)
(.split 3 58511
(.leaf 142 16240)
(.split 15 57160
(.leaf 8375 57160)
(.split 14 24392
(.leaf 8375 24392)
(.split 13 14120
(.leaf 2263 14120)
(.split 0 5961
(.leaf 59574 5961)
(.split 5 5928
(.leaf 2263 5928)
(.split 2 58503
(.leaf 58503 7032)
(.split 12 64277
(.leaf 1258 64277)
(.split 13 59050
(.leaf 58538 6997)
(.split 5 50858
(.leaf 50346 15189)
(.split 15 62272
(.leaf 2239 62272)
(.split 14 29504
(.leaf 2239 29504)
(.split 3 54987
(.leaf 1227 15156)
(.split 12 7944
(.leaf 246 7944)
(.split 8 1288
(.leaf 246 1288)
(.split 8 9592
(.leaf 6278 9592)
(.split 10 65267
(.leaf 7410 780)
(.split 1 64243
(.leaf 6386 1804)
(.split 8 58627
(.leaf 764 58627)
(.split 7 63741
(.leaf 252 59139)
(.leaf 4832 58639)))))))))))))))))))))))))
(.split 8 12640
(.split 11 61087
(.leaf 60575 4448)
(.split 13 12576
(.leaf 2271 12576)
(.split 0 4417
(.leaf 61118 4417)
(.split 4 59039
(.leaf 58527 6496)
(.split 3 59023
(.leaf 142 15728)
(.split 15 56648
(.leaf 8375 56648)
(.split 14 23880
(.leaf 8375 23880)
(.split 13 13608
(.leaf 2263 13608)
(.split 0 5449
(.leaf 60086 5449)
(.split 5 5416
(.leaf 2263 5416)
(.split 2 59015
(.leaf 58503 6520)
(.split 12 64277
(.leaf 1258 64277)
(.split 13 59050
(.leaf 59050 6485)
(.split 5 50858
(.leaf 50346 15189)
(.split 15 61760
(.leaf 2239 61760)
(.split 14 28992
(.leaf 2239 28992)
(.split 3 54987
(.leaf 1227 15156)
(.split 9 1800
(.leaf 246 1800)
(.split 12 7432
(.leaf 246 7432)
(.split 9 10104
(.leaf 6278 10104)
(.split 10 65267
(.leaf 7410 780)
(.split 1 64243
(.leaf 6386 1804)
(.split 12 64771
(.leaf 764 64771)
(.split 15 51932
(.leaf 51932 13603)
(.split 9 59232
(.leaf 6302 59232)
(.split 14 19164
(.leaf 19164 46371)
(.split 7 63741
(.leaf 252 59139)
(.leaf 8893 56642))))))))))))))))))))))))))))
(.split 5 2848
(.split 9 2848
(.leaf 62687 2848)
(.split 8 2336
(.leaf 62687 2336)
(.split 2 2852
(.leaf 62683 2852)
(.split 9 2872
(.leaf 62663 2872)
(.split 8 2360
(.leaf 62663 2360)
(.split 3 63179
(.leaf 1227 6964)
(.split 10 65267
(.leaf 7410 780)
(.split 1 64243
(.leaf 6386 1804)
(.split 8 58627
(.leaf 764 58627)
(.split 7 63741
(.leaf 252 59139)
(.leaf 49793 15742)))))))))))
(.split 4 62623
(.split 9 2912
(.leaf 62623 2912)
(.split 8 2400
(.leaf 62623 2400)
(.split 2 2916
(.leaf 62619 2916)
(.split 3 64655
(.split 9 16240
(.leaf 142 16240)
(.split 8 15728
(.leaf 142 15728)
(.split 10 65267
(.leaf 7410 780)
(.split 1 64243
(.leaf 6386 1804)
(.split 8 50434
(.leaf 717 50434)
(.split 8 58627
(.leaf 748 58627)
(.split 7 63741
(.leaf 205 50946)
(.split 2 1286
(.leaf 49913 1286)
(.split 12 7446
(.leaf 49897 7446)
(.split 11 3350
(.leaf 49897 3350)
(.split 4 1302
(.leaf 49897 1302)
(.split 9 64241
(.leaf 49793 15742)
(.leaf 8873 56662)))))))))))))
(.split 7 14517
(.leaf 8373 57162)
(.split 2 1286
(.leaf 49913 1286)
(.split 3 1800
(.split 9 1800
(.leaf 246 1800)
(.leaf 49905 1294))
(.split 13 15156
(.leaf 1227 15156)
(.split 0 6997
(.leaf 58538 6997)
(.split 9 10025
(.leaf 55510 10025)
(.split 8 9513
(.leaf 55510 9513)
(.split 5 6964
(.leaf 1227 6964)
(.split 1 56018
(.leaf 55506 10029)
(.split 13 9518
(.leaf 56017 9518)
(.split 1 58018
(.leaf 57506 8029)
(.split 5 1326
(.leaf 56017 1326)
(.split 2 263
(.leaf 59128 263)
(.split 15 56016
(.leaf 56016 9519)
(.split 9 57160
(.split 15 57160
(.leaf 8375 57160)
(.split 13 58144
(.leaf 6367 58144)
(.leaf 8374 57161)))
(.split 2 50438
(.leaf 753 50438)
(.split 13 58670
(.leaf 6865 58670)
(.split 8 56649
(.leaf 8374 56649)
(.split 5 50478
(.leaf 6865 50478)
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 2 8455
(.leaf 50936 8455)
(.split 9 12089
(.leaf 53446 12089)
(.split 8 11577
(.leaf 53446 11577)
(.split 12 56606
(.leaf 705 56606)
(.split 10 65171
(.leaf 15507 876)
(.split 11 52510
(.leaf 705 52510)
(.split 4 50462
(.leaf 705 50462)
(.split 12 14615
(.leaf 50920 14615)
(.split 11 10519
(.leaf 50920 10519)
(.split 4 8471
(.leaf 50920 8471)
(.split 15 57032
(.leaf 50888 14647)
(.split 14 24264
(.leaf 18120 47415)
(.split 7 64129
(.leaf 640 64895)
(.split 10 50946
(.leaf 193 50946)
(.split 1 49922
(.leaf 193 49922)
(.split 0 57173
(.leaf 8362 57173)
(.split 10 59042
(.leaf 9378 56157)
(.leaf 50370 15165)))))))))))))))))))))))))))))))))))))))))))
(.split 9 15136
(.split 13 15136
(.leaf 223 15136)
(.split 0 6977
(.leaf 58558 6977)
(.split 3 62607
(.leaf 142 16240)
(.split 15 57160
(.leaf 8375 57160)
(.split 14 24392
(.leaf 8375 24392)
(.split 13 16168
(.leaf 215 16168)
(.split 0 8009
(.leaf 57526 8009)
(.split 5 7976
(.leaf 215 7976)
(.split 2 58503
(.leaf 58503 7032)
(.split 13 15140
(.leaf 1243 15140)
(.split 0 6981
(.leaf 58554 6981)
(.split 12 64273
(.leaf 238 64273)
(.split 11 60177
(.leaf 238 60177)
(.split 13 58542
(.leaf 57518 6993)
(.split 5 50350
(.leaf 49326 15185)
(.split 15 64320
(.leaf 191 64320)
(.split 14 31552
(.leaf 191 31552)
(.split 3 54479
(.leaf 207 15152)
(.split 12 7944
(.leaf 246 7944)
(.split 11 3848
(.leaf 246 3848)
(.split 8 1288
(.leaf 246 1288)
(.split 8 58745
(.leaf 6278 58745)
(.split 2 62599
(.leaf 4230 61305)
(.split 10 65267
(.leaf 7410 780)
(.split 1 64243
(.leaf 6386 1804)
(.split 8 50434
(.leaf 733 50434)
(.split 7 63741
(.leaf 221 50946)
(.leaf 2784 58639))))))))))))))))))))))))))))
(.split 8 14624
(.split 13 14624
(.leaf 223 14624)
(.split 0 6465
(.leaf 59070 6465)
(.split 3 63119
(.leaf 142 15728)
(.split 15 56648
(.leaf 8375 56648)
(.split 14 23880
(.leaf 8375 23880)
(.split 13 15656
(.leaf 215 15656)
(.split 0 7497
(.leaf 58038 7497)
(.split 5 7464
(.leaf 215 7464)
(.split 2 59015
(.leaf 58503 6520)
(.split 13 15140
(.leaf 1243 15140)
(.split 0 6981
(.leaf 58554 6981)
(.split 12 63761
(.leaf 238 63761)
(.split 11 59665
(.leaf 238 59665)
(.split 13 59054
(.leaf 57518 6481)
(.split 5 50862
(.leaf 49326 14673)
(.split 15 63808
(.leaf 191 63808)
(.split 14 31040
(.leaf 191 31040)
(.split 3 54991
(.leaf 207 14640)
(.split 9 1800
(.leaf 246 1800)
(.split 12 7432
(.leaf 246 7432)
(.split 11 3336
(.leaf 246 3336)
(.split 9 59257
(.leaf 6278 59257)
(.split 2 63111
(.leaf 4230 60793)
(.split 10 65267
(.leaf 7410 780)
(.split 1 64243
(.leaf 6386 1804)
(.split 12 56578
(.leaf 733 56578)
(.split 11 52482
(.leaf 733 52482)
(.split 15 53980
(.leaf 49884 15651)
(.split 14 21212
(.leaf 17116 48419)
(.split 7 63741
(.leaf 221 50946)
(.leaf 640 64895)))))))))))))))))))))))))))))))
(.split 0 15137
(.split 9 15137
(.leaf 49374 15137)
(.split 8 14625
(.leaf 49374 14625)
(.split 9 16169
(.leaf 49366 16169)
(.split 8 15657
(.leaf 49366 15657)
(.split 2 15141
(.leaf 50394 15141)
(.split 9 15225
(.leaf 50310 15225)
(.split 8 14713
(.leaf 50310 14713)
(.split 12 64277
(.leaf 1258 64277)
(.split 13 59050
(.leaf 59050 6485)
(.split 5 50858
(.leaf 50346 15189)
(.split 3 50891
(.leaf 1227 15156)
(.split 10 65267
(.leaf 7410 780)
(.split 1 64243
(.leaf 6386 1804)
(.split 8 50434
(.leaf 733 50434)
(.split 7 63741
(.leaf 221 50946)
(.leaf 49793 15742))))))))))))))))
(.split 3 64655
(.split 9 16240
(.leaf 142 16240)
(.split 8 15728
(.leaf 142 15728)
(.split 10 65267
(.leaf 7410 780)
(.split 1 64243
(.leaf 6386 1804)
(.split 8 50434
(.leaf 717 50434)
(.split 8 58627
(.leaf 748 58627)
(.split 7 63741
(.leaf 205 50946)
(.split 2 1286
(.leaf 49913 1286)
(.split 12 7446
(.leaf 49897 7446)
(.split 11 3350
(.leaf 49897 3350)
(.split 9 64241
(.leaf 49793 15742)
(.leaf 8873 56662))))))))))))
(.split 7 14517
(.leaf 8373 57162)
(.split 2 1286
(.leaf 49881 1286)
(.split 3 1800
(.split 9 1800
(.leaf 246 1800)
(.leaf 49873 1294))
(.split 13 15156
(.leaf 1227 15156)
(.split 0 6997
(.leaf 58538 6997)
(.split 9 10025
(.leaf 55510 10025)
(.split 8 9513
(.leaf 55510 9513)
(.split 5 6964
(.leaf 1227 6964)
(.split 1 56018
(.leaf 55506 10029)
(.split 13 15662
(.leaf 49873 15662)
(.split 1 58018
(.leaf 57506 8029)
(.split 5 7470
(.leaf 49873 7470)
(.split 2 263
(.leaf 59128 263)
(.split 9 1881
(.leaf 63654 1881)
(.split 8 1369
(.leaf 63654 1369)
(.split 12 7454
(.leaf 49857 7454)
(.split 10 65171
(.leaf 64659 876)
(.split 11 3358
(.leaf 49857 3358)
(.split 12 6423
(.leaf 59112 6423)
(.split 11 2327
(.leaf 59112 2327)
(.split 15 57032
(.leaf 50888 14647)
(.split 13 64308
(.leaf 1227 64308)
(.split 9 57161
(.leaf 8374 57161)
(.split 8 56649
(.leaf 8374 56649)
(.split 5 56638
(.leaf 705 56638)
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 12 56606
(.leaf 705 56606)
(.split 2 50020
(.leaf 15514 50020)
(.split 11 52510
(.leaf 705 52510)
(.split 12 15647
(.leaf 49888 15647)
(.split 2 58212
(.leaf 7322 58212)
(.split 11 11551
(.leaf 49888 11551)
(.split 14 24264
(.leaf 18120 47415)
(.split 7 64129
(.leaf 640 64895)
(.split 10 50946
(.leaf 193 50946)
(.split 1 49922
(.leaf 193 49922)
(.split 0 57173
(.leaf 8362 57173)
(.split 10 59042
(.leaf 9378 56157)
(.leaf 50370 15165))))))))))))))))))))))))))))))))))))))))))))))))
theorem ok291 : check D291 c291 = true := by decide +kernel

def D289 : List ℕ := [7260, 6520, 64643, 324, 62667, 57247, 32, 580, 55451, 55449, 6512, 58571, 58507, 57278, 9386, 9384]
def c289 : T := .split 5 4896 c290 c291
theorem ok289 : check D289 c289 = true :=
  split_ok D289 D290 D291 5 4896 c290 c291 (by decide +kernel) (by decide +kernel) ok290 ok291

def D287 : List ℕ := [7260, 6520, 64643, 324, 62667, 57247, 32, 49732, 55451, 55449, 6512, 58571, 58507, 57278, 9386, 9384]
def c287 : T := .split 7 57473 c288 c289
theorem ok287 : check D287 c287 = true :=
  split_ok D287 D288 D289 7 57473 c288 c289 (by decide +kernel) (by decide +kernel) ok288 ok289

def D285 : List ℕ := [7260, 6520, 64643, 324, 62667, 57247, 32, 55892, 55451, 55449, 6512, 58571, 58507, 57278, 9386, 9384]
def c285 : T := .split 7 14513 c286 c287
theorem ok285 : check D285 c285 = true :=
  split_ok D285 D286 D287 7 14513 c286 c287 (by decide +kernel) (by decide +kernel) ok286 ok287

def D283 : List ℕ := [7260, 14713, 64643, 324, 62667, 57247, 32, 55892, 55451, 55449, 6512, 58571, 58507, 57278, 9386, 9384]
def c283 : T := .split 1 57987 c284 c285
theorem ok283 : check D283 c283 = true :=
  split_ok D283 D284 D285 1 57987 c284 c285 (by decide +kernel) (by decide +kernel) ok284 ok285

def D281 : List ℕ := [7260, 14713, 64643, 324, 62667, 57247, 32, 55892, 55451, 55449, 64499, 58571, 58507, 57278, 9386, 9384]
def c281 : T := .split 10 59011 c282 c283
theorem ok281 : check D281 c281 = true :=
  split_ok D281 D282 D283 10 59011 c282 c283 (by decide +kernel) (by decide +kernel) ok282 ok283

def D279 : List ℕ := [7260, 14713, 64643, 65479, 62667, 57247, 32, 55892, 55451, 55449, 64499, 58571, 58507, 57278, 9386, 9384]
def c279 : T := .split 3 65163 c280 c281
theorem ok279 : check D279 c279 = true :=
  split_ok D279 D280 D281 3 65163 c280 c281 (by decide +kernel) (by decide +kernel) ok280 ok281

def D277 : List ℕ := [7260, 14713, 64739, 65479, 62667, 57247, 32, 55892, 55451, 55449, 64499, 58571, 58507, 57278, 9386, 9384]
def c277 : T := .split 2 868 c278 c279
theorem ok277 : check D277 c277 = true :=
  split_ok D277 D278 D279 2 868 c278 c279 (by decide +kernel) (by decide +kernel) ok278 ok279

def D275 : List ℕ := [7260, 14713, 64739, 65479, 62667, 57247, 32, 55892, 55515, 55449, 64499, 58571, 58507, 57278, 9386, 9384]
def c275 : T := .split 8 352 c276 c277
theorem ok275 : check D275 c275 = true :=
  split_ok D275 D276 D277 8 352 c276 c277 (by decide +kernel) (by decide +kernel) ok276 ok277

def D273 : List ℕ := [7260, 14713, 64739, 65479, 62667, 57247, 32, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c273 : T := .split 9 864 c274 c275
theorem ok273 : check D273 c273 = true :=
  split_ok D273 D274 D275 9 864 c274 c275 (by decide +kernel) (by decide +kernel) ok274 ok275

def D294 : List ℕ := [7260, 14713, 64739, 65479, 62667, 4864, 42122, 55892, 55515, 4096, 64499, 58571, 58507, 57278, 9386, 9384]
def c294 : T :=
(.leaf 60639 4896)
theorem ok294 : check D294 c294 = true := by decide +kernel

def D296 : List ℕ := [7260, 14713, 4128, 65479, 62667, 4864, 42122, 55892, 55515, 51417, 64499, 58571, 58507, 57278, 9386, 9384]
def c296 : T :=
(.leaf 60635 4900)
theorem ok296 : check D296 c296 = true := by decide +kernel

def D298 : List ℕ := [7260, 14713, 60611, 60611, 62667, 4864, 42122, 55892, 55515, 51417, 64499, 58571, 58507, 57278, 9386, 9384]
def c298 : T :=
(.leaf 60619 4916)
theorem ok298 : check D298 c298 = true := by decide +kernel

def D300 : List ℕ := [7260, 14713, 60611, 4868, 62667, 4864, 42122, 55892, 55515, 51417, 57539, 58571, 58507, 57278, 9386, 9384]
def c300 : T :=
(.leaf 58563 6972)
theorem ok300 : check D300 c300 = true := by decide +kernel

def D302 : List ℕ := [7260, 8257, 60611, 4868, 62667, 4864, 42122, 55892, 55515, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c302 : T :=
(.leaf 8387 7996)
theorem ok302 : check D302 c302 = true := by decide +kernel

def D304 : List ℕ := [7260, 6456, 60611, 4868, 62667, 4864, 42122, 2064, 55515, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c304 : T :=
(.leaf 10417 55118)
theorem ok304 : check D304 c304 = true := by decide +kernel

def D306 : List ℕ := [7260, 6456, 60611, 4868, 62667, 4864, 42122, 49216, 55515, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c306 : T :=
(.leaf 49345 7998)
theorem ok306 : check D306 c306 = true := by decide +kernel

def D309 : List ℕ := [7260, 6456, 60611, 4868, 62667, 4352, 42122, 4612, 4096, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c309 : T :=
(.leaf 60639 4384)
theorem ok309 : check D309 c309 = true := by decide +kernel

def D311 : List ℕ := [7260, 6456, 60611, 512, 62667, 4352, 42122, 4612, 51419, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c311 : T :=
(.leaf 1674 6452)
theorem ok311 : check D311 c311 = true := by decide +kernel

def D313 : List ℕ := [7260, 6456, 60611, 4356, 62667, 4352, 42122, 4612, 51419, 51417, 512, 58571, 58507, 57278, 9386, 9384]
def c313 : T :=
(.leaf 1666 6460)
theorem ok313 : check D313 c313 = true := by decide +kernel

def D315 : List ℕ := [7260, 6456, 60611, 4356, 62667, 256, 42122, 4612, 51419, 51417, 6448, 58571, 58507, 57278, 9386, 9384]
def c315 : T :=
(.split 9 2848
(.leaf 62687 2848)
(.split 8 2336
(.leaf 62687 2336)
(.split 9 1832
(.leaf 6359 1832)
(.split 8 1320
(.leaf 6359 1320)
(.split 9 824
(.leaf 64711 824)
(.split 8 312
(.leaf 64711 312)
(.split 2 2852
(.leaf 62683 2852)
(.split 3 65227
(.leaf 5323 2868)
(.split 10 65267
(.leaf 7411 780)
(.split 1 64243
(.leaf 6387 1804)
(.split 8 50434
(.leaf 4861 50434)
(.split 8 50498
(.leaf 12989 50498)
(.split 7 63741
(.leaf 4349 50946)
(.leaf 49857 7486))))))))))))))
theorem ok315 : check D315 c315 = true := by decide +kernel

def D317 : List ℕ := [64, 6456, 60611, 4356, 62667, 4096, 42122, 4612, 51419, 51417, 6448, 58571, 58507, 57278, 9386, 9384]
def c317 : T :=
(.split 9 58177
(.leaf 4286 58177)
(.split 8 57665
(.leaf 4286 57665)
(.split 2 58181
(.leaf 5306 58181)
(.split 13 59050
(.leaf 59050 6485)
(.split 12 15124
(.leaf 1259 15124)
(.split 11 60245
(.leaf 5290 60245)
(.split 4 58197
(.leaf 5290 58197)
(.split 9 56129
(.split 13 58558
(.leaf 8382 56129)
(.split 13 11040
(.leaf 5343 11040)
(.split 6 11104
(.leaf 54431 11104)
(.split 12 62622
(.leaf 54430 11105)
(.split 15 60256
(.leaf 5279 60256)
(.split 14 27488
(.leaf 5279 27488)
(.split 4 50334
(.leaf 1182 64353)
(.split 3 50318
(.leaf 142 65393)
(.split 15 57160
(.leaf 8375 57160)
(.split 14 24392
(.leaf 8375 24392)
(.split 6 8008
(.leaf 8375 8008)
(.split 2 50310
(.leaf 1158 64377)
(.split 8 11563
(.leaf 53972 11563)
(.split 8 9531
(.leaf 56004 9531)
(.split 7 59636
(.leaf 49396 16139)
(.leaf 56000 9535))))))))))))))))
(.split 8 55617
(.split 13 59070
(.leaf 8382 55617)
(.split 13 10528
(.leaf 5343 10528)
(.split 6 10592
(.leaf 54431 10592)
(.split 12 63134
(.leaf 54430 10593)
(.split 15 59744
(.leaf 5279 59744)
(.split 14 26976
(.leaf 5279 26976)
(.split 4 50846
(.leaf 1182 63841)
(.leaf 4757 60778))))))))
(.split 9 56145
(.split 13 58542
(.leaf 8366 56145)
(.split 3 52366
(.leaf 142 65393)
(.split 4 792
(.leaf 3303 792)
(.split 13 9016
(.leaf 7367 9016)
(.split 12 64646
(.leaf 56454 9081)
(.split 11 52358
(.leaf 3206 62329)
(.split 2 50310
(.leaf 1158 64377)
(.split 4 1816
(.leaf 2279 1816)
(.split 13 11044
(.leaf 5339 11044)
(.split 15 60260
(.leaf 5275 60260)
(.split 14 27492
(.leaf 5275 27492)
(.split 6 11108
(.leaf 5275 11108)
(.split 12 63130
(.leaf 5274 60261)
(.split 15 59256
(.leaf 6279 59256)
(.split 14 26488
(.leaf 6279 26488)
(.split 6 10104
(.leaf 6279 10104)
(.split 4 50842
(.leaf 1178 64357)
(.split 10 63203
(.leaf 5282 60253)
(.split 1 62179
(.leaf 4258 61277)
(.split 8 11563
(.leaf 53972 11563)
(.split 8 9531
(.leaf 56004 9531)
(.split 7 57580
(.leaf 49388 16147)
(.leaf 53968 11567)))))))))))))))))))))))
(.split 7 9897
(.leaf 8873 56662)
(.split 10 59203
(.leaf 4284 59203)
(.split 3 58189
(.leaf 7346 58189)
(.split 13 11060
(.leaf 5323 11060)
(.split 6 11124
(.leaf 54411 11124)
(.split 12 65162
(.leaf 54410 11125)
(.leaf 6293 59242)))))))))))))))))
theorem ok317 : check D317 c317 = true := by decide +kernel

def D318 : List ℕ := [7196, 6456, 60611, 4356, 62667, 4096, 42122, 4612, 51419, 51417, 6448, 58571, 58507, 57278, 9386, 9384]
def c318 : T :=
(.split 9 58176
(.split 15 58176
(.leaf 4286 58176)
(.split 7 58049
(.leaf 49857 7486)
(.split 10 59203
(.leaf 4284 59203)
(.split 3 780
(.leaf 7346 780)
(.split 15 57160
(.leaf 8375 57160)
(.split 13 11060
(.leaf 5323 11060)
(.split 0 11061
(.leaf 54474 11061)
(.split 13 10422
(.leaf 8374 57161)
(.split 11 2198
(.leaf 2198 63337)
(.split 4 150
(.leaf 150 65385)
(.split 2 134
(.leaf 134 65401)
(.split 1 58179
(.leaf 4268 58179)
(.split 2 1796
(.leaf 6330 1796)
(.split 13 59178
(.leaf 6357 59178)
(.split 12 15124
(.leaf 1259 15124)
(.split 6 11124
(.leaf 54411 11124)
(.split 15 55508
(.leaf 55508 10027)
(.split 12 15519
(.leaf 7327 58208)
(.split 11 11423
(.leaf 11423 54112)
(.split 4 9375
(.leaf 9375 56160)
(.split 8 13609
(.leaf 51414 13609)
(.split 8 5432
(.leaf 59591 5432)
(.split 2 9351
(.leaf 8327 57208)
(.split 10 52947
(.leaf 52434 13100)
(.split 0 60253
(.leaf 5282 60253)
(.split 1 51922
(.leaf 51410 14125)
(.split 0 61269
(.leaf 4266 61269)
(.split 12 39701
(.leaf 25834 39701)
(.leaf 34026 31509)))))))))))))))))))))))))))))
(.split 8 57664
(.split 15 57664
(.leaf 4286 57664)
(.split 10 58691
(.leaf 4796 58691)
(.split 3 780
(.leaf 7346 780)
(.split 15 56648
(.leaf 8375 56648)
(.split 13 11060
(.leaf 5323 11060)
(.split 0 11061
(.leaf 54474 11061)
(.split 13 10934
(.leaf 8374 56649)
(.split 11 2710
(.leaf 2198 62825)
(.split 4 662
(.leaf 150 64873)
(.split 2 646
(.leaf 134 64889)
(.split 1 57667
(.leaf 4780 57667)
(.split 2 1796
(.leaf 6330 1796)
(.split 12 14997
(.leaf 14997 50538)
(.split 6 11124
(.leaf 54410 11124)
(.split 7 10485
(.leaf 245 65290)
(.split 2 58694
(.leaf 6841 58694)
(.split 4 58714
(.leaf 6821 58714)
(.split 9 4768
(.leaf 4768 60767)
(.split 7 10933
(.leaf 8885 56650)
(.leaf 4256 61279))))))))))))))))))))
(.split 4 58591
(.split 9 6944
(.leaf 58591 6944)
(.split 8 6432
(.leaf 58591 6432)
(.split 2 6948
(.leaf 58587 6948)
(.split 9 6968
(.leaf 58567 6968)
(.split 8 6456
(.leaf 58567 6456)
(.split 7 8833
(.leaf 641 64894)
(.split 10 59203
(.leaf 4284 59203)
(.split 3 780
(.leaf 7346 780)
(.split 13 11060
(.leaf 5323 11060)
(.split 0 11061
(.leaf 54474 11061)
(.split 1 58179
(.leaf 4268 58179)
(.split 2 1796
(.leaf 6330 1796)
(.split 13 59178
(.leaf 6357 59178)
(.split 15 55508
(.leaf 55508 10027)
(.split 14 22740
(.leaf 22740 42795)
(.split 6 6356
(.leaf 6356 59179)
(.split 12 14485
(.leaf 14485 51050)
(.split 6 11124
(.leaf 54410 11124)
(.split 12 30869
(.leaf 22677 42858)
(.split 14 27508
(.leaf 38026 27508)
(.split 12 47253
(.leaf 39061 26474)
(.split 15 60276
(.leaf 5258 60276)
(.split 1 10931
(.leaf 10419 55116)
(.split 11 3860
(.leaf 4266 3860)
(.split 4 1812
(.leaf 4266 1812)
(.split 0 12085
(.leaf 53450 12085)
(.split 7 59637
(.leaf 245 57098)
(.leaf 54472 11063))))))))))))))))))))))))))))
(.split 9 11040
(.split 13 11040
(.leaf 4319 11040)
(.split 0 11041
(.leaf 53470 11041)
(.split 3 58575
(.leaf 142 7984)
(.split 12 7944
(.leaf 247 7944)
(.split 15 57160
(.leaf 8375 57160)
(.split 14 24392
(.leaf 8375 24392)
(.split 6 8008
(.leaf 8375 8008)
(.split 13 12072
(.leaf 4311 12072)
(.split 0 12073
(.leaf 53462 12073)
(.split 2 58567
(.leaf 58567 6968)
(.split 13 11044
(.leaf 5339 11044)
(.split 0 11045
(.leaf 54490 11045)
(.split 12 15121
(.leaf 49390 15121)
(.split 6 11104
(.leaf 53406 11104)
(.split 12 39697
(.leaf 24814 39697)
(.split 12 31505
(.leaf 33006 31505)
(.split 15 60256
(.leaf 4254 60256)
(.split 14 27488
(.leaf 4254 27488)
(.split 13 58542
(.leaf 57518 6993)
(.split 8 11563
(.leaf 53972 11563)
(.split 8 9531
(.leaf 56004 9531)
(.split 7 10421
(.leaf 8373 57162)
(.leaf 56000 9535)))))))))))))))))))))))
(.split 8 10528
(.split 13 10528
(.leaf 4319 10528)
(.split 0 10529
(.leaf 53470 10529)
(.split 3 59087
(.leaf 142 7472)
(.split 12 7432
(.leaf 247 7432)
(.split 15 56648
(.leaf 8375 56648)
(.split 14 23880
(.leaf 8375 23880)
(.split 6 7496
(.leaf 8375 7496)
(.split 13 11560
(.leaf 4311 11560)
(.split 0 11561
(.leaf 53462 11561)
(.split 2 59079
(.leaf 58567 6456)
(.split 13 11044
(.leaf 5339 11044)
(.split 0 11045
(.leaf 54490 11045)
(.split 12 14609
(.leaf 49390 14609)
(.split 6 10592
(.leaf 53406 10592)
(.split 12 39185
(.leaf 24814 39185)
(.split 12 30993
(.leaf 33006 30993)
(.split 15 59744
(.leaf 4254 59744)
(.leaf 53972 11563))))))))))))))))))
(.split 0 11041
(.split 9 11041
(.leaf 53470 11041)
(.split 8 10529
(.leaf 53470 10529)
(.split 9 12073
(.leaf 53462 12073)
(.split 8 11561
(.leaf 53462 11561)
(.split 2 11045
(.leaf 54490 11045)
(.split 9 15161
(.leaf 50374 15161)
(.split 8 14649
(.leaf 50374 14649)
(.split 12 15125
(.leaf 50410 15125)
(.split 2 11109
(.leaf 54426 11109)
(.split 11 11029
(.leaf 50410 11029)
(.split 12 39701
(.leaf 25834 39701)
(.split 11 35605
(.leaf 25834 35605)
(.split 12 23317
(.leaf 42218 23317)
(.split 2 60261
(.leaf 5274 60261)
(.split 11 19221
(.leaf 42218 19221)
(.split 13 59050
(.leaf 59050 6485)
(.split 11 60245
(.leaf 5290 60245)
(.split 3 54922
(.leaf 5258 60277)
(.split 10 65267
(.leaf 7346 780)
(.split 1 64243
(.leaf 6322 1804)
(.split 8 58691
(.leaf 4796 58691)
(.split 7 63741
(.leaf 4284 59203)
(.leaf 640 64895)))))))))))))))))))))))
(.split 3 60623
(.split 9 7984
(.leaf 142 7984)
(.split 8 7472
(.leaf 142 7472)
(.split 10 65267
(.leaf 7346 780)
(.split 1 64243
(.leaf 6322 1804)
(.split 8 58691
(.leaf 4780 58691)
(.split 7 63741
(.leaf 4268 59203)
(.leaf 8873 56662)))))))
(.split 7 10421
(.leaf 8373 57162)
(.split 2 58694
(.leaf 4793 58694)
(.split 9 7944
(.split 12 7944
(.leaf 247 7944)
(.split 3 1800
(.leaf 247 1800)
(.split 15 57160
(.leaf 8375 57160)
(.split 14 24392
(.leaf 8375 24392)
(.split 6 8008
(.leaf 8375 8008)
(.split 13 10024
(.leaf 6359 10024)
(.split 0 10025
(.leaf 55510 10025)
(.split 11 60631
(.leaf 60631 4904)
(.split 13 12072
(.leaf 4311 12072)
(.split 13 10040
(.leaf 6343 10040)
(.split 2 58567
(.leaf 135 7992)
(.split 0 10041
(.leaf 55494 10041)
(.split 12 15109
(.leaf 50426 15109)
(.split 6 10088
(.leaf 55446 10088)
(.split 12 39685
(.leaf 25850 39685)
(.split 12 31493
(.leaf 34042 31493)
(.split 15 59240
(.leaf 6294 59240)
(.leaf 53960 11575))))))))))))))))))
(.split 3 58702
(.leaf 4785 58702)
(.split 13 11060
(.leaf 5323 11060)
(.split 0 11061
(.leaf 54474 11061)
(.split 13 60718
(.leaf 4817 60718)
(.split 12 14993
(.leaf 12945 52590)
(.split 6 11124
(.leaf 54410 11124)
(.split 7 10993
(.leaf 753 56590)
(.split 11 61279
(.leaf 4256 61279)
(.split 9 63337
(.leaf 2198 63337)
(.split 8 62825
(.leaf 2198 62825)
(.split 9 5944
(.leaf 2183 5944)
(.split 8 5432
(.leaf 2183 5432)
(.split 10 61139
(.leaf 3218 4908)
(.split 1 51858
(.leaf 2194 63341)
(.split 2 59207
(.leaf 4256 59207)
(.split 10 59203
(.leaf 4256 59203)
(.split 1 58179
(.leaf 4256 58179)
(.split 15 57032
(.leaf 54472 11063)
(.split 12 7819
(.leaf 5258 60276)
(.split 14 24264
(.leaf 21704 43831)
(.split 6 7880
(.leaf 5320 60215)
(.split 6 12158
(.leaf 53377 12158)
(.split 12 24203
(.leaf 21643 43892)
(.leaf 36993 28542))))))))))))))))))))))))))))))))))
theorem ok318 : check D318 c318 = true := by decide +kernel

def D316 : List ℕ := [7260, 6456, 60611, 4356, 62667, 4096, 42122, 4612, 51419, 51417, 6448, 58571, 58507, 57278, 9386, 9384]
def c316 : T := .split 0 58177 c317 c318
theorem ok316 : check D316 c316 = true :=
  split_ok D316 D317 D318 0 58177 c317 c318 (by decide +kernel) (by decide +kernel) ok317 ok318

def D314 : List ℕ := [7260, 6456, 60611, 4356, 62667, 4352, 42122, 4612, 51419, 51417, 6448, 58571, 58507, 57278, 9386, 9384]
def c314 : T := .split 5 2848 c315 c316
theorem ok314 : check D314 c314 = true :=
  split_ok D314 D315 D316 5 2848 c315 c316 (by decide +kernel) (by decide +kernel) ok315 ok316

def D312 : List ℕ := [7260, 6456, 60611, 4356, 62667, 4352, 42122, 4612, 51419, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c312 : T := .split 10 59075 c313 c314
theorem ok312 : check D312 c312 = true :=
  split_ok D312 D313 D314 10 59075 c313 c314 (by decide +kernel) (by decide +kernel) ok313 ok314

def D310 : List ℕ := [7260, 6456, 60611, 4868, 62667, 4352, 42122, 4612, 51419, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c310 : T := .split 3 61131 c311 c312
theorem ok310 : check D310 c310 = true :=
  split_ok D310 D311 D312 3 61131 c311 c312 (by decide +kernel) (by decide +kernel) ok311 ok312

def D308 : List ℕ := [7260, 6456, 60611, 4868, 62667, 4352, 42122, 4612, 55515, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c308 : T := .split 8 4384 c309 c310
theorem ok308 : check D308 c308 = true :=
  split_ok D308 D309 D310 8 4384 c309 c310 (by decide +kernel) (by decide +kernel) ok309 ok310

def D319 : List ℕ := [7260, 6456, 60611, 4868, 62667, 512, 42122, 4612, 55515, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c319 : T :=
(.split 9 2848
(.leaf 62687 2848)
(.split 9 1832
(.leaf 6359 1832)
(.split 9 824
(.leaf 64711 824)
(.split 2 2852
(.leaf 62683 2852)
(.split 0 63829
(.leaf 1706 63829)
(.split 9 10025
(.leaf 55510 10025)
(.split 8 9513
(.leaf 55510 9513)
(.split 15 63828
(.leaf 1706 63828)
(.split 14 31060
(.leaf 1706 31060)
(.split 6 14676
(.leaf 1706 14676)
(.split 3 64715
(.leaf 5323 2868)
(.split 10 64755
(.leaf 7411 780)
(.split 1 63731
(.leaf 6387 1804)
(.split 7 63741
(.leaf 4349 50946)
(.split 13 15678
(.leaf 49857 15678)
(.split 12 7454
(.leaf 49857 7454)
(.split 11 3358
(.leaf 49857 3358)
(.split 4 1310
(.leaf 49857 1310)
(.split 3 1294
(.leaf 49857 1294)
(.split 15 63860
(.leaf 1674 63860)
(.leaf 50888 14647)))))))))))))))))))))
theorem ok319 : check D319 c319 = true := by decide +kernel

def D307 : List ℕ := [7260, 6456, 60611, 4868, 62667, 4864, 42122, 4612, 55515, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c307 : T := .split 5 4384 c308 c319
theorem ok307 : check D307 c307 = true :=
  split_ok D307 D308 D319 5 4384 c308 c319 (by decide +kernel) (by decide +kernel) ok308 ok319

def D305 : List ℕ := [7260, 6456, 60611, 4868, 62667, 4864, 42122, 53828, 55515, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c305 : T := .split 7 57537 c306 c307
theorem ok305 : check D305 c305 = true :=
  split_ok D305 D306 D307 7 57537 c306 c307 (by decide +kernel) (by decide +kernel) ok306 ok307

def D303 : List ℕ := [7260, 6456, 60611, 4868, 62667, 4864, 42122, 55892, 55515, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c303 : T := .split 7 10417 c304 c305
theorem ok303 : check D303 c303 = true :=
  split_ok D303 D304 D305 7 10417 c304 c305 (by decide +kernel) (by decide +kernel) ok304 ok305

def D301 : List ℕ := [7260, 14713, 60611, 4868, 62667, 4864, 42122, 55892, 55515, 51417, 6960, 58571, 58507, 57278, 9386, 9384]
def c301 : T := .split 1 57539 c302 c303
theorem ok301 : check D301 c301 = true :=
  split_ok D301 D302 D303 1 57539 c302 c303 (by decide +kernel) (by decide +kernel) ok302 ok303

def D299 : List ℕ := [7260, 14713, 60611, 4868, 62667, 4864, 42122, 55892, 55515, 51417, 64499, 58571, 58507, 57278, 9386, 9384]
def c299 : T := .split 10 58563 c300 c301
theorem ok299 : check D299 c299 = true :=
  split_ok D299 D300 D301 10 58563 c300 c301 (by decide +kernel) (by decide +kernel) ok300 ok301

def D297 : List ℕ := [7260, 14713, 60611, 65479, 62667, 4864, 42122, 55892, 55515, 51417, 64499, 58571, 58507, 57278, 9386, 9384]
def c297 : T := .split 3 60619 c298 c299
theorem ok297 : check D297 c297 = true :=
  split_ok D297 D298 D299 3 60619 c298 c299 (by decide +kernel) (by decide +kernel) ok298 ok299

def D295 : List ℕ := [7260, 14713, 64739, 65479, 62667, 4864, 42122, 55892, 55515, 51417, 64499, 58571, 58507, 57278, 9386, 9384]
def c295 : T := .split 2 4900 c296 c297
theorem ok295 : check D295 c295 = true :=
  split_ok D295 D296 D297 2 4900 c296 c297 (by decide +kernel) (by decide +kernel) ok296 ok297

def D293 : List ℕ := [7260, 14713, 64739, 65479, 62667, 4864, 42122, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c293 : T := .split 9 4896 c294 c295
theorem ok293 : check D293 c293 = true :=
  split_ok D293 D294 D295 9 4896 c294 c295 (by decide +kernel) (by decide +kernel) ok294 ok295

def D321 : List ℕ := [7260, 14713, 64739, 65479, 62667, 52383, 8192, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c321 : T :=
(.split 9 13120
(.leaf 52415 13120)
(.split 8 12608
(.leaf 52415 12608)
(.split 5 50859
(.leaf 50347 15188)
(.split 3 50827
(.leaf 50827 14708)
(.split 3 63179
(.leaf 13514 2868)
(.split 10 50819
(.leaf 50819 14716)
(.split 10 63171
(.leaf 13506 2876)
(.split 1 49795
(.leaf 131 16252)
(.split 1 62147
(.leaf 12482 3900)
(.split 7 8369
(.leaf 8369 57166)
(.split 7 61633
(.leaf 53441 3902)
(.split 0 62273
(.split 9 62273
(.leaf 2238 62273)
(.split 8 61761
(.leaf 2238 61761)
(.split 13 59050
(.leaf 59050 6485)
(.split 12 15124
(.leaf 1259 15124)
(.split 2 9060
(.leaf 56475 9060)
(.split 3 56971
(.leaf 56459 9076)
(.split 10 65267
(.leaf 3315 780)
(.split 1 64243
(.leaf 2291 1804)
(.split 8 62787
(.leaf 2748 62787)
(.split 7 63741
(.leaf 2236 63299)
(.split 8 56642
(.leaf 8893 56642)
(.split 8 56658
(.leaf 8877 56658)
(.split 2 50438
(.leaf 2809 50438)
(.split 2 263
(.leaf 61176 263)
(.split 2 54598
(.leaf 10937 54598)
(.split 9 9897
(.leaf 8873 56662)
(.leaf 2801 50446)))))))))))))))))
(.split 9 62272
(.split 15 62272
(.leaf 2238 62272)
(.split 7 49793
(.leaf 49793 15742)
(.split 10 63299
(.leaf 2236 63299)
(.split 3 780
(.leaf 3315 780)
(.split 15 57160
(.leaf 8375 57160)
(.split 13 9012
(.leaf 7371 9012)
(.split 5 820
(.leaf 7371 820)
(.split 8 2336
(.leaf 62687 2336)
(.split 2 13124
(.leaf 3258 13124)
(.split 2 2852
(.leaf 62683 2852)
(.split 8 14712
(.leaf 50311 14712)
(.split 4 13140
(.leaf 3242 13140)
(.split 0 9013
(.leaf 56522 9013)
(.split 12 57097
(.leaf 8438 57097)
(.split 15 50016
(.leaf 14495 50016)
(.leaf 55508 10027))))))))))))))))
(.split 8 61760
(.split 15 61760
(.leaf 2238 61760)
(.split 10 62787
(.leaf 2748 62787)
(.split 3 780
(.leaf 3315 780)
(.split 15 56648
(.leaf 8375 56648)
(.split 13 9012
(.leaf 7371 9012)
(.split 5 820
(.leaf 7371 820)
(.split 9 2848
(.leaf 62687 2848)
(.split 2 13124
(.leaf 3258 13124)
(.split 2 2852
(.leaf 62683 2852)
(.split 9 15224
(.leaf 50311 15224)
(.split 4 13140
(.leaf 3242 13140)
(.split 0 9013
(.leaf 56522 9013)
(.split 12 56585
(.leaf 8438 56585)
(.split 15 49504
(.leaf 14495 49504)
(.split 11 52489
(.leaf 8438 52489)
(.split 13 8886
(.leaf 8374 56649)
(.split 4 13014
(.leaf 150 64873)
(.split 2 12998
(.leaf 134 64889)
(.split 14 17268
(.leaf 15499 17268)
(.split 12 56971
(.leaf 7306 9076)
(.leaf 14997 50538)))))))))))))))))))))
(.split 5 50367
(.split 9 15168
(.leaf 190 15168)
(.split 8 14656
(.leaf 190 14656)
(.split 3 65227
(.leaf 7371 820)
(.split 10 65267
(.leaf 3315 780)
(.split 1 64243
(.leaf 2291 1804)
(.split 8 62787
(.leaf 2748 62787)
(.split 7 63741
(.leaf 2236 63299)
(.split 8 56658
(.leaf 8877 56658)
(.split 2 50438
(.leaf 761 50438)
(.split 2 56646
(.leaf 8889 56646)
(.split 8 56666
(.leaf 8869 56666)
(.split 9 64241
(.leaf 753 50446)
(.leaf 8873 56662)))))))))))))
(.split 9 2848
(.leaf 62687 2848)
(.split 8 2336
(.leaf 62687 2336)
(.split 2 13124
(.leaf 3258 13124)
(.split 2 2852
(.leaf 62683 2852)
(.split 9 15224
(.leaf 50311 15224)
(.split 8 14712
(.leaf 50311 14712)
(.split 4 13140
(.leaf 3242 13140)
(.split 7 8833
(.leaf 641 64894)
(.split 10 63299
(.leaf 2236 63299)
(.split 3 13132
(.leaf 3250 13132)
(.split 13 9012
(.leaf 7371 9012)
(.split 0 9013
(.leaf 56522 9013)
(.split 12 56971
(.leaf 56459 9076)
(.leaf 14485 51050)))))))))))))))))))))))))))))
theorem ok321 : check D321 c321 = true := by decide +kernel

def D323 : List ℕ := [7260, 14713, 64739, 65479, 62667, 2048, 33930, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c323 : T :=
(.split 9 2848
(.leaf 62687 2848)
(.split 8 2336
(.leaf 62687 2336)
(.split 2 2852
(.leaf 62683 2852)
(.split 9 2872
(.leaf 62663 2872)
(.split 8 2360
(.leaf 62663 2360)
(.split 3 63179
(.leaf 63179 2356)
(.split 10 63171
(.leaf 63171 2364)
(.split 1 62147
(.leaf 12483 3900)
(.split 7 8369
(.leaf 8369 57166)
(.split 7 62145
(.leaf 53953 3390)
(.split 10 63299
(.leaf 2236 63299)
(.split 3 780
(.leaf 3250 780)
(.split 13 9012
(.leaf 7371 9012)
(.split 0 9013
(.leaf 56522 9013)
(.split 1 62275
(.leaf 2220 62275)
(.split 2 1796
(.leaf 2234 1796)
(.split 13 59178
(.leaf 6357 59178)
(.split 15 55508
(.leaf 55508 10027)
(.split 14 22740
(.leaf 22740 42795)
(.split 6 6356
(.leaf 6356 59179)
(.split 12 14485
(.leaf 14485 51050)
(.split 0 9077
(.leaf 56458 9077)
(.split 12 30869
(.leaf 22677 42858)
(.split 14 25460
(.leaf 40074 25460)
(.split 12 47253
(.leaf 39061 26474)
(.split 15 58228
(.leaf 7306 58228)
(.split 9 57160
(.leaf 8375 57160)
(.split 8 56648
(.leaf 8375 56648)
(.split 1 8883
(.leaf 8371 57164)
(.split 4 1812
(.leaf 2218 1812)
(.split 0 10037
(.leaf 55498 10037)
(.split 11 43157
(.leaf 43157 22378)
(.split 0 45877
(.leaf 19658 45877)
(.split 13 13108
(.leaf 19658 13108)
(.split 11 26773
(.leaf 18581 46954)
(.split 7 57589
(.leaf 245 57098)
(.leaf 56520 9015)))))))))))))))))))))))))))))))))))))
theorem ok323 : check D323 c323 = true := by decide +kernel

def D325 : List ℕ := [7260, 14713, 64739, 1792, 62667, 50335, 33930, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c325 : T :=
(.split 9 1800
(.leaf 247 1800)
(.split 1 63731
(.leaf 14579 1804)
(.split 7 63733
(.leaf 55509 1802)
(.split 13 9518
(.leaf 56017 9518)
(.split 5 1326
(.leaf 56017 1326)
(.split 3 1294
(.leaf 56017 1294)
(.split 0 63861
(.leaf 1674 63861)
(.split 9 9993
(.leaf 49398 9993)
(.split 8 9513
(.leaf 55510 9513)
(.split 15 63860
(.leaf 1674 63860)
(.split 14 31092
(.leaf 1674 31092)
(.split 13 14644
(.leaf 1674 14644)
(.split 5 6452
(.leaf 1674 6452)
(.split 10 64755
(.leaf 64755 780)
(.split 2 1286
(.leaf 56017 1286)
(.split 2 8487
(.leaf 57048 8487)
(.split 9 10041
(.leaf 55494 10041)
(.leaf 57032 8503))))))))))))))))))
theorem ok325 : check D325 c325 = true := by decide +kernel

def D327 : List ℕ := [7260, 14713, 64739, 63687, 62667, 16, 33930, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c327 : T :=
(.split 9 816
(.leaf 63695 816)
(.split 8 304
(.leaf 63695 304)
(.split 3 65227
(.leaf 64715 820)
(.split 9 6960
(.leaf 142 6960)
(.split 8 6448
(.leaf 142 6448)
(.split 10 65267
(.leaf 65267 268)
(.split 1 64243
(.leaf 14579 1804)
(.split 8 1282
(.leaf 56021 1282)
(.split 7 63741
(.leaf 55509 1794)
(.split 8 64883
(.leaf 652 64883)
(.split 2 1286
(.leaf 49913 1286)
(.split 12 7446
(.leaf 49897 7446)
(.split 11 3350
(.leaf 49897 3350)
(.split 4 1302
(.leaf 49897 1302)
(.split 9 64241
(.leaf 49857 7486)
(.leaf 8873 56662))))))))))))))))
theorem ok327 : check D327 c327 = true := by decide +kernel

def D329 : List ℕ := [7260, 14713, 64739, 63687, 62667, 50319, 33930, 55892, 55515, 8, 64499, 58571, 58507, 57278, 9386, 9384]
def c329 : T :=
(.split 13 10024
(.leaf 6359 10024)
(.split 5 1832
(.leaf 6359 1832)
(.split 0 10025
(.leaf 55510 10025)
(.split 4 792
(.leaf 64743 792)
(.split 13 59050
(.leaf 58538 6997)
(.split 12 15124
(.leaf 1259 15124)
(.split 5 50858
(.leaf 50346 15189)
(.split 3 50891
(.leaf 50379 15156)
(.split 10 50883
(.leaf 50883 14652)
(.split 1 49859
(.leaf 195 16188)
(.split 7 49345
(.leaf 49345 16190)
(.split 7 9897
(.leaf 8873 56662)
(.split 10 50946
(.leaf 6389 50946)
(.split 3 780
(.leaf 15539 780)
(.split 15 65352
(.leaf 183 65352)
(.split 14 32584
(.leaf 183 32584)
(.split 6 16200
(.leaf 183 16200)
(.split 5 820
(.leaf 15563 820)
(.split 0 821
(.leaf 64714 821)
(.split 4 50326
(.leaf 50326 15209)
(.split 2 50310
(.leaf 50310 15225)
(.split 1 49922
(.leaf 6389 49922)
(.split 3 9995
(.leaf 55540 9995)
(.split 12 7944
(.leaf 247 7944)
(.split 13 58550
(.leaf 8374 57161)
(.split 4 50391
(.leaf 215 16168)
(.split 0 3881
(.leaf 61654 3881)
(.split 11 52374
(.leaf 52374 13161)
(.split 2 50375
(.leaf 199 16184)
(.split 10 9987
(.leaf 55540 9987)
(.split 1 8963
(.leaf 55540 8963)
(.split 15 55508
(.leaf 55508 10027)
(.split 12 15511
(.leaf 6295 59240)
(.split 0 10089
(.leaf 55446 10089)
(.split 12 48905
(.leaf 16630 48905)
(.leaf 33014 32521))))))))))))))))))))))))))))))))))))
theorem ok329 : check D329 c329 = true := by decide +kernel

def D331 : List ℕ := [7260, 14713, 64739, 63687, 62667, 50319, 33930, 55892, 8, 55505, 64499, 58571, 58507, 57278, 9386, 9384]
def c331 : T :=
(.split 13 9512
(.leaf 6359 9512)
(.split 5 1320
(.leaf 6359 1320)
(.split 0 9513
(.leaf 55510 9513)
(.split 4 280
(.leaf 64743 280)
(.split 13 59050
(.leaf 59050 6485)
(.split 12 15124
(.leaf 1259 15124)
(.split 5 50858
(.leaf 50346 15189)
(.split 3 50891
(.leaf 50379 15156)
(.split 10 50883
(.leaf 50883 14652)
(.split 1 49859
(.leaf 195 16188)
(.split 15 56020
(.leaf 56020 9515)
(.split 12 6807
(.leaf 6295 58728)
(.split 11 2711
(.leaf 2199 62824)
(.split 4 663
(.leaf 151 64872)
(.split 2 647
(.leaf 135 64888)
(.split 7 49345
(.leaf 49345 16190)
(.split 3 58698
(.leaf 6837 58698)
(.split 14 23252
(.leaf 23252 42283)
(.split 6 6868
(.leaf 6868 58667)
(.split 12 31381
(.leaf 23189 42346)
(.split 12 39573
(.leaf 39573 25962)
(.split 3 7432
(.leaf 247 7432)
(.split 2 58087
(.leaf 57574 7448)
(.split 13 8504
(.leaf 7367 8504)
(.split 0 8505
(.leaf 56518 8505)
(.split 10 65267
(.leaf 15539 780)
(.split 1 64243
(.leaf 14515 1804)
(.split 15 57044
(.leaf 57044 8491)
(.split 12 7831
(.leaf 7318 57704)
(.split 11 3735
(.leaf 3222 61800)
(.split 4 1687
(.leaf 1174 63848)
(.split 2 1671
(.leaf 1158 63864)
(.split 4 50907
(.leaf 50394 15140)
(.split 14 24276
(.leaf 24276 41259)
(.split 6 7892
(.leaf 7892 57643)
(.split 7 63741
(.leaf 6389 50946)
(.leaf 56017 1294)))))))))))))))))))))))))))))))))))))
theorem ok331 : check D331 c331 = true := by decide +kernel

def D334 : List ℕ := [1032, 14713, 64739, 63687, 62667, 50319, 33930, 55892, 55507, 1, 64499, 58571, 58507, 57278, 9386, 9384]
def c334 : T :=
(.leaf 55510 10025)
theorem ok334 : check D334 c334 = true := by decide +kernel

def D336 : List ℕ := [1032, 14713, 64739, 63687, 62667, 50319, 33930, 55892, 1, 55504, 64499, 58571, 58507, 57278, 9386, 9384]
def c336 : T :=
(.leaf 55510 9513)
theorem ok336 : check D336 c336 = true := by decide +kernel

def D338 : List ℕ := [1032, 6224, 64739, 63687, 62667, 50319, 33930, 55892, 55506, 55504, 64499, 58571, 58507, 57278, 9386, 9384]
def c338 : T :=
(.leaf 55506 10029)
theorem ok338 : check D338 c338 = true := by decide +kernel

def D340 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 33930, 55892, 55506, 32768, 64499, 58571, 58507, 57278, 9386, 9384]
def c340 : T :=
(.split 14 22742
(.leaf 22742 42793)
(.split 6 6358
(.leaf 6358 59177)
(.split 12 6294
(.leaf 6294 59241)
(.split 11 2198
(.leaf 2198 63337)
(.split 4 150
(.leaf 150 65385)
(.split 2 134
(.leaf 134 65401)
(.split 1 33411
(.leaf 131 32636)
(.split 7 33409
(.leaf 33409 32126)
(.split 13 42794
(.leaf 22741 42794)
(.split 5 34602
(.leaf 22741 34602)
(.split 3 34570
(.leaf 22741 34570)
(.split 10 34562
(.leaf 22741 34562)
(.split 3 780
(.leaf 31987 780)
(.split 5 820
(.leaf 31947 820)
(.split 1 33538
(.leaf 22741 33538)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 10 34435
(.leaf 1155 31612)
(.split 6 8020
(.leaf 8363 8020)
(.split 12 7956
(.leaf 8363 7956)
(.split 11 3860
(.leaf 8363 3860)
(.split 4 1812
(.leaf 8363 1812)
(.split 2 1796
(.leaf 8363 1796)
(.split 15 55508
(.leaf 55508 10027)
(.split 13 59176
(.leaf 6359 59176)
(.split 3 51017
(.leaf 14518 51017)
(.split 12 23703
(.leaf 22679 42856)
(.split 12 14486
(.leaf 14486 51049)
(.split 11 19607
(.leaf 18583 46952)
(.split 4 17559
(.leaf 16535 49000)
(.split 2 17543
(.leaf 16519 49016)
(.split 14 17268
(.leaf 48267 17268)
(.split 10 18051
(.leaf 17539 47996)
(.split 7 24801
(.leaf 16577 40734)
(.split 10 51011
(.leaf 14516 51011)
(.split 3 42826
(.leaf 22709 42826)
(.split 13 9012
(.leaf 7371 9012)
(.split 14 25460
(.leaf 40074 25460)
(.split 10 42659
(.leaf 9379 23388)
(.split 5 17196
(.leaf 7379 17196)
(.split 15 64320
(.leaf 191 64320)
(.split 11 27799
(.leaf 10391 55144)
(.split 4 25751
(.leaf 8343 57192)
(.split 2 25735
(.leaf 8327 57208)
(.split 0 9005
(.leaf 56530 9005)
(.split 12 48913
(.leaf 16622 48913)
(.split 15 58208
(.leaf 6302 58208)
(.split 13 24750
(.leaf 8366 57169)
(.split 5 16558
(.leaf 174 65361)
(.split 10 59249
(.leaf 6286 59249)
(.split 4 24798
(.leaf 16606 48929)
(.split 3 24782
(.leaf 142 65393)
(.leaf 247 65288)))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem ok340 : check D340 c340 = true := by decide +kernel

def D342 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 33930, 55892, 32768, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c342 : T :=
(.split 14 23254
(.leaf 22742 42281)
(.split 6 6870
(.leaf 6358 58665)
(.split 12 6806
(.leaf 6294 58729)
(.split 11 2710
(.leaf 2198 62825)
(.split 4 662
(.leaf 150 64873)
(.split 2 646
(.leaf 134 64889)
(.split 1 33411
(.leaf 131 32636)
(.split 7 24705
(.leaf 16513 49022)
(.split 7 32897
(.leaf 32897 32638)
(.split 13 58666
(.leaf 6869 58666)
(.split 3 50505
(.leaf 15030 50505)
(.split 12 14998
(.leaf 14998 50537)
(.split 5 50474
(.leaf 6869 50474)
(.split 15 63808
(.leaf 191 63808)
(.split 3 50442
(.leaf 6869 50442)
(.split 10 50434
(.leaf 6869 50434)
(.split 3 268
(.leaf 16115 268)
(.split 5 820
(.leaf 15563 820)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 41603
(.leaf 8323 24444)
(.split 1 49410
(.leaf 6869 49410)
(.split 12 7956
(.leaf 235 7956)
(.split 11 3860
(.leaf 235 3860)
(.split 4 1812
(.leaf 235 1812)
(.split 2 1796
(.leaf 235 1796)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 10 42627
(.leaf 9859 22908)
(.split 6 8020
(.leaf 8363 8020)
(.split 0 50497
(.split 10 50497
(.leaf 15038 50497)
(.split 3 654
(.leaf 142 64881)
(.split 15 64840
(.leaf 183 64840)
(.split 5 694
(.leaf 182 64841)
(.split 12 48917
(.leaf 16618 48917)
(.split 11 44821
(.leaf 16618 44821)
(.split 4 42773
(.leaf 16618 42773)
(.split 2 42757
(.leaf 16618 42757)
(.split 12 32533
(.leaf 33002 32533)
(.split 10 58721
(.leaf 6302 58721)
(.split 15 57696
(.leaf 6302 57696)
(.split 13 25262
(.leaf 8878 56657)
(.split 9 16137
(.leaf 49398 16137)
(.split 14 17142
(.leaf 16630 48393)
(.split 10 46369
(.leaf 18654 46369)
(.split 10 44321
(.leaf 20702 44321)
(.leaf 30926 34097)))))))))))))))))
(.split 3 8973
(.leaf 56562 8973)
(.split 13 9012
(.leaf 7371 9012)
(.split 10 57042
(.leaf 56530 9005)
(.split 12 6940
(.leaf 1251 6940)
(.split 11 2844
(.leaf 1251 2844)
(.split 4 796
(.leaf 1251 796)
(.split 12 15133
(.leaf 50402 15133)
(.split 9 10089
(.leaf 55446 10089)
(.split 15 56092
(.leaf 1251 56092)
(.split 11 11037
(.leaf 50402 11037)
(.split 9 14121
(.leaf 51414 14121)
(.split 4 8989
(.leaf 50402 8989)
(.split 9 12073
(.leaf 53462 12073)
(.split 14 23388
(.leaf 9379 23388)
(.split 12 48779
(.leaf 40074 25460)
(.split 15 42344
(.leaf 22679 42344)
(.split 3 42635
(.leaf 1162 31604)
(.split 13 26294
(.leaf 8374 56649)
(.split 5 18102
(.leaf 182 64841)
(.split 11 43805
(.leaf 17634 43805)
(.split 4 41757
(.leaf 17634 41757)
(.split 6 42722
(.leaf 34018 31517)
(.leaf 9379 7004)))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem ok342 : check D342 c342 = true := by decide +kernel

def D345 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 22738, 16384, 64499, 58571, 58507, 57278, 9386, 9384]
def c345 : T :=
(.leaf 39126 26409)
theorem ok345 : check D345 c345 = true := by decide +kernel

def D347 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 16384, 6352, 64499, 58571, 58507, 57278, 9386, 9384]
def c347 : T :=
(.leaf 39126 25897)
theorem ok347 : check D347 c347 = true := by decide +kernel

def D349 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 6354, 64, 64499, 58571, 58507, 57278, 9386, 9384]
def c349 : T :=
(.split 12 55446
(.leaf 55446 10089)
(.split 15 50016
(.leaf 15519 50016)
(.split 14 17248
(.leaf 15519 17248)
(.split 11 51350
(.leaf 51350 14185)
(.split 4 49302
(.leaf 49302 16233)
(.split 2 49286
(.leaf 49286 16249)
(.split 1 49890
(.leaf 49378 16157)
(.split 10 57152
(.split 15 57152
(.leaf 8383 57152)
(.split 7 8381
(.leaf 8373 57154)
(.split 13 9534
(.leaf 56001 9534)
(.split 5 1342
(.leaf 56001 1342)
(.split 4 1310
(.leaf 56001 1310)
(.split 3 1294
(.leaf 56001 1294)
(.split 2 1286
(.leaf 56001 1286)
(.split 2 1287
(.leaf 64216 1287)
(.split 4 1303
(.leaf 64232 1303)
(.split 15 56000
(.leaf 56000 9535)
(.split 12 7319
(.leaf 7319 58216)
(.split 11 3223
(.leaf 3223 62312)
(.split 10 1667
(.leaf 1666 63868)
(.split 1 643
(.leaf 131 65404)
(.split 10 24384
(.split 14 24384
(.leaf 8383 24384)
(.split 0 57153
(.split 13 41150
(.leaf 41150 24385)
(.split 5 32958
(.leaf 32958 32577)
(.split 3 32910
(.leaf 32910 32625)
(.split 8 19753
(.leaf 45270 19753)
(.split 10 1219
(.leaf 1219 64316)
(.split 1 47810
(.leaf 41154 24381)
(.split 7 193
(.leaf 193 65342)
(.split 8 32001
(.split 12 32001
(.leaf 33022 32001)
(.split 13 41662
(.leaf 8894 56641)
(.split 10 34625
(.leaf 30910 34625)
(.split 10 59233
(.leaf 6302 59233)
(.split 13 57534
(.leaf 24766 40769)
(.split 5 49342
(.leaf 49342 16193)
(.split 15 65344
(.leaf 191 65344)
(.split 14 32576
(.leaf 191 32576)
(.split 10 38177
(.leaf 26846 38177)
(.leaf 3235 62300))))))))))
(.split 8 34113
(.split 10 34113
(.leaf 31422 34113)
(.split 13 41662
(.leaf 8894 56641)
(.split 3 1865
(.leaf 63670 1865)
(.split 5 1207
(.leaf 183 65352)
(.split 10 16193
(.leaf 49342 16193)
(.split 13 47294
(.leaf 14526 51009)
(.split 12 39070
(.leaf 6302 59233)
(.leaf 63638 1897))))))))
(.split 10 55105
(.split 13 43198
(.leaf 10430 55105)
(.split 11 34974
(.leaf 2206 63329)
(.split 7 10429
(.leaf 10401 55106)
(.split 10 51009
(.split 13 47294
(.leaf 12478 51009)
(.split 12 39070
(.leaf 6302 59233)
(.split 8 32017
(.leaf 33006 32017)
(.split 15 51048
(.leaf 14487 51048)
(.leaf 1259 64276)))))
(.split 13 59582
(.leaf 24766 40769)
(.split 5 51390
(.leaf 49342 16193)
(.leaf 5283 60252)))))))
(.split 13 57534
(.leaf 24766 40769)
(.split 5 49342
(.leaf 49342 16193)
(.leaf 3235 62300)))))))))))))
(.split 10 57026
(.leaf 56514 9021)
(.split 8 1282
(.leaf 56001 1282)
(.split 7 63741
(.leaf 55489 1794)
(.split 8 56642
(.leaf 8893 56642)
(.split 8 56658
(.leaf 8877 56658)
(.split 13 64830
(.leaf 705 64830)
(.split 1 57986
(.leaf 8834 56701)
(.split 5 56638
(.leaf 705 56638)
(.split 15 65344
(.leaf 191 65344)
(.split 14 32576
(.leaf 191 32576)
(.split 3 57160
(.leaf 8375 57160)
(.split 3 65352
(.leaf 183 65352)
(.split 12 15511
(.leaf 14487 51048)
(.leaf 705 56606))))))))))))))))
(.split 0 31613
(.leaf 33922 31613)
(.split 13 14526
(.leaf 14526 51009)
(.split 5 6334
(.leaf 190 65345)
(.split 12 6302
(.leaf 6302 59233)
(.split 11 2206
(.leaf 2206 63329)
(.split 3 142
(.leaf 142 65393)
(.split 15 51048
(.leaf 14487 51048)
(.leaf 1259 64276)))))))))))))))))))))))
(.split 3 780
(.leaf 9395 780)
(.split 5 820
(.leaf 64715 820)
(.split 5 7359
(.split 15 64320
(.leaf 1215 64320)
(.split 14 31552
(.leaf 1215 31552)
(.split 10 57168
(.split 15 57168
(.leaf 8367 57168)
(.split 14 24400
(.leaf 8367 24400)
(.split 13 9004
(.leaf 7379 9004)
(.split 5 812
(.leaf 7379 812)
(.split 0 9005
(.leaf 56530 9005)
(.split 13 57518
(.leaf 57518 8017)
(.split 5 49326
(.leaf 174 65361)
(.split 3 49294
(.leaf 49294 16241)
(.split 1 49859
(.leaf 131 16188)
(.split 1 64194
(.leaf 57538 7997)
(.split 7 8365
(.leaf 8365 57170)
(.split 13 9518
(.leaf 56017 9518)
(.split 3 51017
(.leaf 14518 51017)
(.split 8 34097
(.leaf 30926 34097)
(.split 8 15625
(.leaf 49398 15625)
(.split 15 64328
(.leaf 1207 64328)
(.leaf 56016 9519)))))))))))))))))
(.split 15 56156
(.leaf 9379 56156)
(.split 14 23388
(.leaf 9379 23388)
(.split 12 6940
(.leaf 9379 6940)
(.split 11 2844
(.leaf 9379 2844)
(.split 4 796
(.leaf 9379 796)
(.split 8 8491
(.leaf 57044 8491)
(.split 7 56532
(.leaf 56532 9003)
(.split 13 64830
(.leaf 705 64830)
(.split 1 57986
(.leaf 8834 56701)
(.split 5 56638
(.leaf 705 56638)
(.split 12 56606
(.leaf 705 56606)
(.leaf 50920 14615)))))))))))))))
(.split 3 16201
(.leaf 49334 16201)
(.split 2 49318
(.leaf 49318 16217)
(.split 2 51366
(.leaf 51366 14169)
(.split 2 53414
(.leaf 53414 12121)
(.split 13 15156
(.leaf 50314 15156)
(.split 7 14549
(.leaf 6357 50986)
(.split 13 15678
(.leaf 49857 15678)
(.split 12 63638
(.leaf 63638 1897)
(.split 15 58208
(.leaf 7327 58208)
(.split 14 25440
(.leaf 7327 25440)
(.split 11 59542
(.leaf 59542 5993)
(.split 4 57494
(.leaf 57494 8041)
(.split 2 57478
(.leaf 57478 8057)
(.split 1 58082
(.leaf 57538 7965)
(.split 12 7454
(.leaf 49857 7454)
(.leaf 50920 14615)))))))))))))))))))))))))))
theorem ok349 : check D349 c349 = true := by decide +kernel

def D351 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 64, 6288, 64499, 58571, 58507, 57278, 9386, 9384]
def c351 : T :=
(.split 12 55958
(.leaf 55446 9577)
(.split 15 49504
(.leaf 15519 49504)
(.split 14 16736
(.leaf 15519 16736)
(.split 11 51862
(.leaf 51350 13673)
(.split 4 49814
(.leaf 49302 15721)
(.split 2 49798
(.leaf 49286 15737)
(.split 1 49890
(.leaf 49378 16157)
(.split 10 56640
(.split 15 56640
(.leaf 8383 56640)
(.split 7 8381
(.leaf 8373 57154)
(.split 13 9518
(.leaf 56017 9518)
(.split 3 1353
(.leaf 64182 1353)
(.split 12 64150
(.leaf 64150 1385)
(.split 15 57696
(.leaf 7327 57696)
(.split 14 24928
(.leaf 7327 24928)
(.split 1 58082
(.leaf 57538 7965)
(.split 5 1326
(.leaf 56017 1326)
(.split 3 1294
(.leaf 56017 1294)
(.split 2 1286
(.leaf 56017 1286)
(.split 2 9511
(.leaf 56024 9511)
(.split 9 10041
(.leaf 55494 10041)
(.split 13 9534
(.leaf 56001 9534)
(.split 4 1310
(.leaf 56001 1310)
(.split 4 9495
(.leaf 56040 9495)
(.split 9 12073
(.leaf 53462 12073)
(.split 5 1335
(.leaf 64200 1335)
(.split 3 15689
(.leaf 49334 15689)
(.leaf 56008 9527))))))))))))))))))))
(.split 3 268
(.leaf 9907 268)
(.split 5 820
(.leaf 64715 820)
(.split 5 7871
(.split 15 63808
(.leaf 1215 63808)
(.split 14 31040
(.leaf 1215 31040)
(.split 10 56656
(.split 15 56656
(.leaf 8367 56656)
(.split 14 23888
(.leaf 8367 23888)
(.split 13 9004
(.leaf 7379 9004)
(.split 5 812
(.leaf 7379 812)
(.split 0 9005
(.leaf 56530 9005)
(.split 13 58030
(.leaf 57518 7505)
(.split 5 49838
(.leaf 174 64849)
(.split 3 49806
(.leaf 49294 15729)
(.split 1 49859
(.leaf 131 16188)
(.split 1 64194
(.leaf 57538 7997)
(.split 7 8365
(.leaf 8365 57170)
(.split 13 9518
(.leaf 56017 9518)
(.split 3 50505
(.leaf 14518 50505)
(.split 9 34609
(.leaf 30926 34609)
(.split 9 16137
(.leaf 49398 16137)
(.split 15 63816
(.leaf 1207 63816)
(.leaf 56016 9519)))))))))))))))))
(.split 15 55644
(.leaf 9891 55644)
(.split 14 22876
(.leaf 9891 22876)
(.split 12 6428
(.leaf 9891 6428)
(.split 11 2332
(.leaf 9891 2332)
(.split 4 284
(.leaf 9891 284)
(.split 7 56532
(.leaf 56532 9003)
(.split 10 56642
(.leaf 8893 56642)
(.split 1 55618
(.leaf 8893 55618)
(.split 2 1796
(.leaf 8379 1796)
(.split 15 57172
(.leaf 8363 57172)
(.leaf 56016 9519))))))))))))))
(.split 3 15689
(.leaf 49334 15689)
(.split 2 49830
(.leaf 49318 15705)
(.split 2 51878
(.leaf 51366 13657)
(.split 2 53926
(.leaf 53414 11609)
(.split 13 15156
(.leaf 50314 15156)
(.split 7 14549
(.leaf 6357 50986)
(.split 3 1294
(.leaf 55985 1294)
(.split 2 1286
(.leaf 55985 1286)
(.split 2 263
(.leaf 65272 263)
(.split 6 9542
(.leaf 55985 9542)
(.split 15 57016
(.leaf 57016 8519)
(.split 12 7839
(.leaf 7327 57696)
(.split 11 3743
(.leaf 3231 61792)
(.split 4 1695
(.leaf 1183 63840)
(.split 3 1679
(.leaf 142 63856)
(.split 13 15030
(.leaf 8374 56649)
(.split 9 65288
(.leaf 247 65288)
(.split 14 17768
(.leaf 14487 17768)
(.split 13 64150
(.leaf 63638 1385)
(.leaf 56017 9518)))))))))))))))))))))))))))))))
theorem ok351 : check D351 c351 = true := by decide +kernel

def D353 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 6290, 4096, 64499, 58571, 58507, 57278, 9386, 9384]
def c353 : T :=
(.split 11 51350
(.leaf 51350 14185)
(.split 11 51414
(.leaf 51414 14121)
(.split 15 54112
(.leaf 11423 54112)
(.split 14 21344
(.leaf 11423 21344)
(.split 4 49302
(.leaf 49302 16233)
(.split 4 49366
(.leaf 49366 16169)
(.split 2 49286
(.leaf 49286 16249)
(.split 2 49350
(.leaf 49350 16185)
(.split 1 53986
(.leaf 49378 12061)
(.split 10 7936
(.split 12 7936
(.leaf 255 7936)
(.split 15 57152
(.leaf 8383 57152)
(.split 14 24384
(.leaf 8383 24384)
(.split 7 8381
(.leaf 8373 57154)
(.split 13 9534
(.leaf 56001 9534)
(.split 5 1342
(.leaf 56001 1342)
(.split 4 1310
(.leaf 56001 1310)
(.split 3 1294
(.leaf 56001 1294)
(.split 2 1286
(.leaf 56001 1286)
(.split 2 1287
(.leaf 64216 1287)
(.split 4 1303
(.leaf 64232 1303)
(.split 15 56000
(.leaf 56000 9535)
(.split 11 3223
(.leaf 3223 62312)
(.split 10 1667
(.leaf 1666 63868)
(.split 1 643
(.leaf 131 65404)
(.split 12 16128
(.split 13 16128
(.leaf 255 16128)
(.split 0 16129
(.leaf 49406 16129)
(.split 3 16137
(.leaf 49398 16137)
(.split 3 32521
(.leaf 33014 32521)
(.split 3 8009
(.leaf 57526 8009)
(.split 14 32624
(.leaf 32910 32624)
(.split 11 60566
(.leaf 59542 5993)
(.split 15 62304
(.leaf 2206 62304)
(.leaf 56008 9527)))))))))
(.split 0 16129
(.split 12 16129
(.leaf 49406 16129)
(.split 12 40705
(.leaf 24830 40705)
(.split 12 32513
(.leaf 33022 32513)
(.split 13 57534
(.leaf 57534 8001)
(.split 5 49342
(.leaf 49342 16193)
(.split 15 65344
(.leaf 191 65344)
(.split 14 32576
(.leaf 191 32576)
(.split 10 38689
(.leaf 26846 38689)
(.leaf 3235 62300)))))))))
(.split 10 57026
(.leaf 56514 9021)
(.split 8 1282
(.leaf 56001 1282)
(.split 7 63741
(.leaf 55489 1794)
(.split 8 56642
(.leaf 8893 56642)
(.split 8 56658
(.leaf 8877 56658)
(.split 13 60702
(.leaf 4833 60702)
(.split 11 52510
(.leaf 4833 52510)
(.split 15 55144
(.leaf 10391 55144)
(.split 5 3263
(.leaf 191 65344)
(.leaf 4801 52542)))))))))))))))))))))))))))
(.split 3 780
(.leaf 58611 780)
(.split 5 820
(.leaf 64715 820)
(.split 12 15104
(.split 13 15104
(.leaf 255 15104)
(.split 13 15120
(.leaf 239 15120)
(.split 3 16137
(.leaf 49398 16137)
(.split 13 15152
(.leaf 49358 15152)
(.split 3 32521
(.leaf 33014 32521)
(.split 2 51430
(.leaf 51430 14105)
(.split 13 15124
(.leaf 1259 15124)
(.split 7 14485
(.leaf 14485 51050)
(.split 13 11582
(.leaf 53953 11582)
(.split 3 8009
(.leaf 57526 8009)
(.split 14 31600
(.leaf 32910 31600)
(.split 11 59542
(.leaf 59542 5993)
(.split 15 62304
(.leaf 3231 62304)
(.split 4 57494
(.leaf 57494 8041)
(.split 2 57478
(.leaf 57478 8057)
(.split 1 62178
(.leaf 57538 3869)
(.split 5 3390
(.leaf 53953 3390)
(.split 11 3358
(.leaf 53953 3358)
(.leaf 55016 10519)))))))))))))))))))
(.split 10 57152
(.split 15 57152
(.leaf 8383 57152)
(.split 0 15165
(.leaf 50370 15165)
(.split 13 10430
(.leaf 10430 55105)
(.split 5 2238
(.leaf 190 65345)
(.split 11 2206
(.leaf 2206 63329)
(.split 4 158
(.leaf 158 65377)
(.split 3 142
(.leaf 142 65393)
(.split 15 54120
(.leaf 11415 54120)
(.split 14 21352
(.leaf 11415 21352)
(.split 13 15164
(.leaf 50370 15164)
(.split 12 6940
(.leaf 50370 6940)
(.split 1 53994
(.leaf 49386 12053)
(.split 7 14525
(.leaf 14517 51010)
(.split 13 11582
(.leaf 53953 11582)
(.split 10 8001
(.leaf 57534 8001)
(.split 3 8009
(.leaf 57526 8009)
(.split 11 59542
(.leaf 59542 5993)
(.leaf 62144 3359))))))))))))))))))
(.split 5 3263
(.split 15 64320
(.leaf 1215 64320)
(.split 14 31552
(.leaf 1215 31552)
(.split 11 52447
(.split 13 13088
(.leaf 3231 13088)
(.split 1 62178
(.leaf 57538 3869)
(.split 4 50399
(.split 13 15136
(.leaf 1183 15136)
(.split 10 7952
(.split 12 7952
(.leaf 239 7952)
(.split 15 57168
(.leaf 8367 57168)
(.split 14 24400
(.leaf 8367 24400)
(.split 13 9004
(.leaf 7379 9004)
(.split 5 812
(.leaf 7379 812)
(.split 0 9005
(.leaf 56530 9005)
(.split 12 48913
(.leaf 16622 48913)
(.split 12 32529
(.leaf 33006 32529)
(.split 13 57518
(.leaf 57518 8017)
(.split 5 49326
(.leaf 174 65361)
(.split 3 49359
(.leaf 49359 16176)
(.split 8 34097
(.leaf 30926 34097)
(.split 3 57550
(.leaf 24782 40753)
(.split 12 7944
(.leaf 247 7944)
(.split 15 57160
(.leaf 8375 57160)
(.split 14 24392
(.leaf 8375 24392)
(.split 13 57526
(.leaf 8374 57161)
(.split 11 51415
(.leaf 2199 14120)
(.split 4 49367
(.leaf 151 16168)
(.split 2 49351
(.leaf 135 16184)
(.split 2 57542
(.leaf 24774 40761)
(.split 1 56003
(.leaf 131 16188)
(.split 1 55946
(.leaf 6282 59253)
(.split 8 9515
(.leaf 56020 9515)
(.split 7 64765
(.leaf 55508 10027)
(.leaf 4833 60702))))))))))))))))))))))))))
(.split 15 56156
(.leaf 9379 56156)
(.split 14 23388
(.leaf 9379 23388)
(.split 12 6940
(.leaf 9379 6940)
(.split 11 2844
(.leaf 9379 2844)
(.split 13 13096
(.leaf 3223 13096)
(.split 5 4904
(.leaf 3223 4904)
(.split 4 796
(.leaf 9379 796)
(.split 8 8491
(.leaf 57044 8491)
(.split 7 56532
(.leaf 56532 9003)
(.split 11 52510
(.leaf 4833 52510)
(.leaf 55016 10519)))))))))))))
(.split 10 7952
(.split 12 7952
(.leaf 239 7952)
(.split 15 57168
(.leaf 8367 57168)
(.split 14 24400
(.leaf 8367 24400)
(.split 13 9004
(.leaf 7379 9004)
(.split 5 812
(.leaf 7379 812)
(.split 0 9005
(.leaf 56530 9005)
(.split 12 48913
(.leaf 16622 48913)
(.split 12 32529
(.leaf 33006 32529)
(.split 13 57518
(.leaf 57518 8017)
(.split 5 49326
(.leaf 174 65361)
(.split 3 49359
(.leaf 49359 16176)
(.split 8 34097
(.leaf 30926 34097)
(.split 3 57550
(.leaf 24782 40753)
(.split 12 7944
(.leaf 247 7944)
(.split 15 57160
(.leaf 8375 57160)
(.split 14 24392
(.leaf 8375 24392)
(.split 13 57526
(.leaf 8374 57161)
(.split 8 36137
(.leaf 28886 36137)
(.split 4 57558
(.leaf 24790 40745)
(.split 13 59566
(.leaf 10414 55121)
(.split 11 51415
(.leaf 2199 14120)
(.split 2 49351
(.leaf 135 16184)
(.split 2 57542
(.leaf 24774 40761)
(.split 1 56003
(.leaf 131 16188)
(.split 1 55946
(.leaf 6282 59253)
(.split 8 9515
(.leaf 56020 9515)
(.split 7 64765
(.leaf 55508 10027)
(.leaf 4833 60702))))))))))))))))))))))))))))
(.split 15 56156
(.leaf 9379 56156)
(.split 14 23388
(.leaf 9379 23388)
(.split 12 6940
(.leaf 9379 6940)
(.split 11 2844
(.leaf 9379 2844)
(.split 13 13096
(.leaf 3223 13096)
(.split 5 4904
(.leaf 3223 4904)
(.split 8 8491
(.leaf 57044 8491)
(.split 7 56532
(.leaf 56532 9003)
(.split 11 52510
(.leaf 4833 52510)
(.leaf 55016 10519))))))))))))))
(.split 15 55144
(.leaf 10391 55144)
(.split 14 22376
(.leaf 10391 22376)
(.split 5 5928
(.leaf 10391 5928)
(.split 5 38697
(.leaf 26838 38697)
(.split 3 65353
(.leaf 182 65353)
(.split 13 15152
(.leaf 142 15152)
(.split 13 59542
(.leaf 59542 5993)
(.split 4 49367
(.leaf 151 16168)
(.split 2 49351
(.leaf 135 16184)
(.split 2 49318
(.leaf 166 65369)
(.split 2 51366
(.leaf 2214 63321)
(.split 1 56003
(.leaf 131 16188)
(.split 8 9515
(.leaf 56020 9515)
(.split 7 55509
(.leaf 55508 10027)
(.leaf 4833 60702))))))))))))))))))
(.split 3 16201
(.leaf 49334 16201)
(.split 13 15152
(.leaf 49294 15152)
(.split 2 49318
(.leaf 49318 16217)
(.split 2 51366
(.leaf 51366 14169)
(.split 13 15156
(.leaf 50314 15156)
(.split 7 14549
(.leaf 6357 50986)
(.split 11 3358
(.leaf 53921 3358)
(.split 15 55144
(.leaf 10391 55144)
(.split 14 22376
(.leaf 10391 22376)
(.split 4 1310
(.leaf 53921 1310)
(.split 3 1294
(.leaf 53921 1294)
(.split 2 1286
(.leaf 53921 1286)
(.split 11 3359
(.leaf 62176 3359)
(.split 5 38697
(.leaf 26838 38697)
(.leaf 43222 22313))))))))))))))))))))))))))))))
theorem ok353 : check D353 c353 = true := by decide +kernel

def D355 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 4096, 2192, 64499, 58571, 58507, 57278, 9386, 9384]
def c355 : T :=
(.split 11 51862
(.leaf 51350 13673)
(.split 11 51926
(.leaf 51414 13609)
(.split 15 53600
(.leaf 11423 53600)
(.split 14 20832
(.leaf 11423 20832)
(.split 4 49814
(.leaf 49302 15721)
(.split 4 49878
(.leaf 49366 15657)
(.split 2 49798
(.leaf 49286 15737)
(.split 2 49862
(.leaf 49350 15673)
(.split 1 53986
(.leaf 49378 12061)
(.split 10 7424
(.split 12 7424
(.leaf 255 7424)
(.split 15 56640
(.leaf 8383 56640)
(.split 14 23872
(.leaf 8383 23872)
(.split 7 8381
(.leaf 8373 57154)
(.split 13 9518
(.leaf 56017 9518)
(.split 5 1326
(.leaf 56017 1326)
(.split 3 1294
(.leaf 56017 1294)
(.split 2 1286
(.leaf 56017 1286)
(.split 2 1287
(.leaf 64216 1287)
(.split 15 56016
(.leaf 56016 9519)
(.split 11 3735
(.leaf 3223 61800)
(.split 4 1687
(.leaf 1175 63848)
(.split 1 643
(.leaf 131 65404)
(.split 7 8893
(.leaf 8893 56642)
(.split 13 10046
(.leaf 55489 10046)
(.split 4 1822
(.leaf 55489 1822)
(.split 10 1794
(.leaf 55489 1794)
(.split 13 58172
(.leaf 7363 58172)
(.split 0 9021
(.leaf 56514 9021)
(.split 12 15617
(.leaf 49406 15617)
(.split 12 40193
(.leaf 24830 40193)
(.split 12 32001
(.leaf 33022 32001)
(.split 13 58046
(.leaf 8382 56641)
(.split 5 49854
(.leaf 49342 15681)
(.split 15 64832
(.leaf 191 64832)
(.split 14 32064
(.leaf 191 32064)
(.split 10 38177
(.leaf 26846 38177)
(.leaf 3235 62300))))))))))))))))))))))))))))
(.split 3 268
(.leaf 59123 268)
(.split 5 820
(.leaf 64715 820)
(.split 12 14592
(.split 13 14592
(.leaf 255 14592)
(.split 13 14608
(.leaf 239 14608)
(.split 3 15625
(.leaf 49398 15625)
(.split 13 14640
(.leaf 49358 14640)
(.split 3 32009
(.leaf 33014 32009)
(.split 2 51942
(.leaf 51430 13593)
(.split 13 15124
(.leaf 1259 15124)
(.split 7 14485
(.leaf 14485 51050)
(.split 3 1294
(.leaf 51953 1294)
(.split 2 1286
(.leaf 51953 1286)
(.split 2 263
(.leaf 61176 263)
(.split 13 13574
(.leaf 51953 13574)
(.split 15 52984
(.leaf 52984 12551)
(.split 13 63744
(.leaf 255 63744)
(.split 5 3775
(.leaf 1215 63808)
(.split 11 3743
(.leaf 3231 61792)
(.split 4 1695
(.leaf 1183 63840)
(.split 3 1679
(.leaf 142 63856)
(.split 13 10934
(.leaf 8374 56649)
(.leaf 56017 9518))))))))))))))))))))
(.split 10 56640
(.split 15 56640
(.leaf 8383 56640)
(.split 0 15165
(.leaf 50370 15165)
(.split 13 10942
(.leaf 10942 54593)
(.split 5 2750
(.leaf 190 64833)
(.split 11 2718
(.leaf 2206 62817)
(.split 4 670
(.leaf 158 64865)
(.split 3 654
(.leaf 142 64881)
(.split 15 53608
(.leaf 11415 53608)
(.split 14 20840
(.leaf 11415 20840)
(.split 13 15164
(.leaf 50370 15164)
(.split 12 6940
(.leaf 50370 6940)
(.split 1 53994
(.leaf 49386 12053)
(.split 7 14525
(.leaf 14517 51010)
(.split 2 1286
(.leaf 51953 1286)
(.split 3 1295
(.leaf 60144 1295)
(.split 2 1287
(.leaf 60144 1287)
(.split 13 9518
(.leaf 56017 9518)
(.split 10 7489
(.leaf 57534 7489)
(.split 3 7497
(.leaf 57526 7497)
(.split 11 60054
(.leaf 59542 5481)
(.split 15 61792
(.leaf 3231 61792)
(.leaf 56016 9519))))))))))))))))))))))
(.split 5 3775
(.split 15 63808
(.leaf 1215 63808)
(.split 14 31040
(.leaf 1215 31040)
(.split 11 52959
(.split 13 12576
(.leaf 3231 12576)
(.split 1 62178
(.leaf 57538 3869)
(.split 4 50911
(.split 13 14624
(.leaf 1183 14624)
(.split 9 15136
(.split 13 15136
(.leaf 1183 15136)
(.split 3 12041
(.leaf 49398 12041)
(.split 13 11056
(.leaf 53454 11056)
(.split 3 28425
(.leaf 33014 28425)
(.split 2 61670
(.leaf 61670 3865)
(.split 13 11060
(.leaf 38090 11060)
(.split 10 7936
(.split 12 7936
(.leaf 255 7936)
(.split 11 3840
(.leaf 255 3840)
(.split 15 57152
(.leaf 8383 57152)
(.split 14 24384
(.leaf 8383 24384)
(.split 0 28465
(.leaf 37070 28465)
(.leaf 1666 63869))))))
(.split 10 7952
(.split 12 7952
(.leaf 239 7952)
(.split 11 3856
(.leaf 239 3856)
(.split 15 57168
(.leaf 8367 57168)
(.split 14 24400
(.leaf 8367 24400)
(.split 0 28465
(.leaf 37070 28465)
(.leaf 56530 9005))))))
(.split 15 56156
(.leaf 9379 56156)
(.split 14 23388
(.leaf 9379 23388)
(.split 12 6940
(.leaf 9379 6940)
(.split 11 2844
(.leaf 9379 2844)
(.split 13 12584
(.leaf 3223 12584)
(.split 5 4392
(.leaf 3223 4392)
(.split 4 796
(.leaf 9379 796)
(.split 7 56532
(.leaf 56532 9003)
(.split 10 56642
(.leaf 8893 56642)
(.split 1 55618
(.leaf 8893 55618)
(.split 2 1796
(.leaf 251 1796)
(.split 12 7956
(.leaf 235 7956)
(.split 11 3860
(.leaf 235 3860)
(.leaf 2709 62826))))))))))))))))))))))
(.split 10 7440
(.split 12 7440
(.leaf 239 7440)
(.split 15 56656
(.leaf 8367 56656)
(.split 14 23888
(.leaf 8367 23888)
(.split 13 9004
(.leaf 7379 9004)
(.split 5 812
(.leaf 7379 812)
(.split 0 9005
(.leaf 56530 9005)
(.split 12 48401
(.leaf 16622 48401)
(.split 12 32017
(.leaf 33006 32017)
(.split 13 58030
(.leaf 57518 7505)
(.split 5 49838
(.leaf 174 64849)
(.split 3 49871
(.leaf 49359 15664)
(.split 9 34609
(.leaf 30926 34609)
(.split 3 58062
(.leaf 24782 40241)
(.split 12 7432
(.leaf 247 7432)
(.split 15 56648
(.leaf 8375 56648)
(.split 14 23880
(.leaf 8375 23880)
(.split 13 58038
(.leaf 8374 56649)
(.split 11 51927
(.leaf 2199 13608)
(.split 4 49879
(.leaf 151 15656)
(.split 2 49863
(.leaf 135 15672)
(.split 2 58054
(.leaf 24774 40249)
(.split 1 56003
(.leaf 131 16188)
(.split 1 55946
(.leaf 6282 59253)
(.split 7 64765
(.leaf 55508 10027)
(.leaf 640 64895)))))))))))))))))))))))))
(.split 15 55644
(.leaf 9891 55644)
(.split 14 22876
(.leaf 9891 22876)
(.split 12 6428
(.leaf 9891 6428)
(.split 11 2332
(.leaf 9891 2332)
(.split 13 12584
(.leaf 3223 12584)
(.split 5 4392
(.leaf 3223 4392)
(.split 4 284
(.leaf 9891 284)
(.split 7 56532
(.leaf 56532 9003)
(.split 10 56642
(.leaf 8893 56642)
(.split 1 55618
(.leaf 8893 55618)
(.split 2 1796
(.leaf 251 1796)
(.split 12 7956
(.leaf 235 7956)
(.split 11 3860
(.leaf 235 3860)
(.leaf 2709 62826)))))))))))))))))
(.split 10 7440
(.split 12 7440
(.leaf 239 7440)
(.split 15 56656
(.leaf 8367 56656)
(.split 14 23888
(.leaf 8367 23888)
(.split 13 9004
(.leaf 7379 9004)
(.split 5 812
(.leaf 7379 812)
(.split 0 9005
(.leaf 56530 9005)
(.split 12 48401
(.leaf 16622 48401)
(.split 12 32017
(.leaf 33006 32017)
(.split 13 58030
(.leaf 57518 7505)
(.split 5 49838
(.leaf 174 64849)
(.split 3 49871
(.leaf 49359 15664)
(.split 9 34609
(.leaf 30926 34609)
(.split 3 58062
(.leaf 24782 40241)
(.split 12 7432
(.leaf 247 7432)
(.split 15 56648
(.leaf 8375 56648)
(.split 14 23880
(.leaf 8375 23880)
(.split 13 58038
(.leaf 8374 56649)
(.split 9 36649
(.leaf 28886 36649)
(.split 4 58070
(.leaf 24790 40233)
(.split 13 60078
(.leaf 10414 54609)
(.split 11 51927
(.leaf 2199 13608)
(.split 2 49863
(.leaf 135 15672)
(.split 2 58054
(.leaf 24774 40249)
(.split 1 56003
(.leaf 131 16188)
(.split 1 55946
(.leaf 6282 59253)
(.split 7 64765
(.leaf 55508 10027)
(.leaf 640 64895)))))))))))))))))))))))))))
(.split 15 55644
(.leaf 9891 55644)
(.split 14 22876
(.leaf 9891 22876)
(.split 12 6428
(.leaf 9891 6428)
(.split 11 2332
(.leaf 9891 2332)
(.split 13 12584
(.leaf 3223 12584)
(.split 5 4392
(.leaf 3223 4392)
(.split 7 56532
(.leaf 56532 9003)
(.split 10 56642
(.leaf 8893 56642)
(.split 1 55618
(.leaf 8893 55618)
(.split 2 1796
(.leaf 251 1796)
(.split 12 7956
(.leaf 235 7956)
(.split 11 3860
(.leaf 235 3860)
(.leaf 2709 62826)))))))))))))))))
(.split 15 54632
(.leaf 10391 54632)
(.split 14 21864
(.leaf 10391 21864)
(.split 5 5416
(.leaf 10391 5416)
(.split 5 38185
(.leaf 26838 38185)
(.split 3 64841
(.leaf 182 64841)
(.split 13 14640
(.leaf 142 14640)
(.split 13 60054
(.leaf 60054 5481)
(.split 4 49879
(.leaf 151 15656)
(.split 2 49863
(.leaf 135 15672)
(.split 2 49830
(.leaf 166 64857)
(.split 2 51878
(.leaf 2214 62809)
(.split 1 56003
(.leaf 131 16188)
(.split 7 55509
(.leaf 55508 10027)
(.leaf 10901 54634)))))))))))))))))
(.split 3 15689
(.leaf 49334 15689)
(.split 13 14640
(.leaf 49294 14640)
(.split 2 49830
(.leaf 49318 15705)
(.split 2 51878
(.leaf 51366 13657)
(.split 13 15156
(.leaf 50314 15156)
(.split 7 14549
(.leaf 6357 50986)
(.split 3 1294
(.leaf 51889 1294)
(.split 2 1286
(.leaf 51889 1286)
(.split 2 263
(.leaf 61176 263)
(.split 6 13638
(.leaf 51889 13638)
(.split 15 52920
(.leaf 52920 12615)
(.split 11 3743
(.leaf 3231 61792)
(.split 4 1695
(.leaf 1183 63840)
(.split 3 1679
(.leaf 142 63856)
(.split 13 10934
(.leaf 8374 56649)
(.split 9 61192
(.leaf 247 61192)
(.split 12 64776
(.leaf 247 64776)
(.split 14 21864
(.leaf 10391 21864)
(.split 5 38185
(.leaf 26838 38185)
(.leaf 43222 21801)))))))))))))))))))))))))))))))))))
theorem ok355 : check D355 c355 = true := by decide +kernel

def D358 : List ℕ := [1032, 8489, 64739, 63687, 49282, 50319, 32898, 55892, 2194, 2048, 64499, 58571, 58507, 57278, 9386, 9384]
def c358 : T :=
(.leaf 49302 16233)
theorem ok358 : check D358 c358 = true := by decide +kernel

def D360 : List ℕ := [1032, 8489, 64739, 63687, 49282, 50319, 32898, 55892, 2048, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c360 : T :=
(.leaf 49302 15721)
theorem ok360 : check D360 c360 = true := by decide +kernel

def D362 : List ℕ := [1032, 8489, 49282, 63687, 49282, 50319, 32898, 55892, 146, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c362 : T :=
(.split 9 16249
(.leaf 49286 16249)
(.split 8 15737
(.leaf 49286 15737)
(.split 7 640
(.leaf 640 64895)
(.split 13 10026
(.leaf 55509 10026)
(.split 5 1834
(.leaf 55509 1834)
(.split 3 1802
(.leaf 55509 1802)
(.split 10 1794
(.leaf 55509 1794)
(.split 3 780
(.leaf 64755 780)
(.split 5 820
(.leaf 64715 820)
(.split 1 770
(.leaf 55509 770)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 12 7956
(.leaf 8363 7956)
(.split 11 3860
(.leaf 8363 3860)
(.split 10 1795
(.leaf 63740 1795)
(.split 1 771
(.leaf 63740 771)
(.split 15 55508
(.leaf 55508 10027)
(.split 10 1667
(.leaf 1154 64380)
(.split 12 15124
(.split 13 15124
(.leaf 1259 15124)
(.split 0 8021
(.leaf 57514 8021)
(.split 3 781
(.leaf 64754 781)
(.split 10 57042
(.leaf 56530 9005)
(.leaf 58530 7005)))))
(.split 11 11028
(.split 13 11028
(.leaf 1259 11028)
(.split 1 53986
(.leaf 49378 12061)
(.split 7 10389
(.leaf 10389 55146)
(.split 4 1822
(.leaf 53441 1822)
(.split 2 1798
(.leaf 53441 1798)
(.split 15 55016
(.leaf 53480 12055)
(.split 13 60180
(.leaf 1259 60180)
(.split 5 1707
(.leaf 1195 64340)
(.split 3 1675
(.leaf 1163 64372)
(.split 7 15041
(.leaf 4289 53054)
(.split 6 16254
(.leaf 49281 16254)
(.split 13 16190
(.leaf 49281 16190)
(.leaf 57472 8063)))))))))))))
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 10 9859
(.leaf 9347 56188)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 9867
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 10 9891
(.leaf 9379 56156)
(.split 0 9005
(.leaf 56530 9005)
(.split 13 9004
(.leaf 56530 9004)
(.split 12 48917
(.leaf 16618 48917)
(.split 11 44821
(.leaf 16618 44821)
(.split 4 42773
(.leaf 16618 42773)
(.split 2 42757
(.leaf 16618 42757)
(.split 12 32533
(.leaf 33002 32533)
(.split 11 28437
(.leaf 33002 28437)
(.split 4 26389
(.leaf 33002 26389)
(.split 10 9875
(.leaf 1170 64364)
(.split 13 9020
(.leaf 56514 9020)
(.split 2 26373
(.leaf 33002 26373)
(.split 13 58026
(.leaf 57514 8021)
(.split 3 50891
(.leaf 1163 15156)
(.split 10 50883
(.leaf 50370 15164)
(.leaf 7331 58188)))))))))))))))))))
(.split 13 9012
(.leaf 56522 9012)
(.split 7 8373
(.leaf 8373 57162)
(.split 4 1822
(.leaf 55489 1822)
(.split 2 1798
(.leaf 55489 1798)
(.split 15 57032
(.leaf 55496 10039)
(.split 2 58148
(.split 13 58148
(.leaf 7387 58148)
(.split 12 16027
(.leaf 7323 58212)
(.split 11 11931
(.leaf 3227 62308)
(.split 4 9883
(.leaf 1178 64356)
(.split 0 51029
(.leaf 14506 51029)
(.split 10 57042
(.leaf 56530 9005)
(.leaf 15522 50013)))))))
(.split 3 54987
(.split 13 11060
(.leaf 54474 11060)
(.split 7 10929
(.leaf 10401 55118)
(.split 11 3870
(.leaf 53441 3870)
(.split 11 12063
(.leaf 53472 12063)
(.split 3 52939
(.split 13 15156
(.leaf 50378 15156)
(.split 0 8021
(.leaf 57514 8021)
(.split 10 57042
(.leaf 56530 9005)
(.leaf 58530 7005))))
(.split 13 60212
(.leaf 5323 60212)
(.split 12 16011
(.leaf 5259 60276)
(.split 7 8929
(.leaf 193 57118)
(.split 6 12158
(.leaf 53377 12158)
(.split 11 3935
(.leaf 61600 3935)
(.split 10 1859
(.leaf 61600 1859)
(.split 6 43892
(.split 12 32395
(.leaf 21643 43892)
(.split 14 27508
(.leaf 38026 27508)
(.split 10 26243
(.leaf 17539 47996)
(.split 0 48917
(.leaf 16618 48917)
(.split 10 57042
(.leaf 40082 25453)
(.split 14 26338
(.leaf 17634 47901)
(.leaf 9379 23388)))))))
(.split 0 65301
(.leaf 234 65301)
(.split 10 12018
(.leaf 3314 62221)
(.leaf 54402 11133)))))))))))))))
(.split 13 58164
(.leaf 7371 58164)
(.split 12 16011
(.leaf 7307 58228)
(.split 13 13108
(.leaf 52427 13108)
(.split 11 11915
(.leaf 3211 62324)
(.split 7 8929
(.leaf 193 57118)
(.split 6 10110
(.leaf 55425 10110)
(.split 10 1859
(.leaf 63648 1859)
(.split 7 12961
(.leaf 12449 53086)
(.split 10 5955
(.leaf 59552 5955)
(.split 6 41844
(.split 12 32395
(.leaf 23691 41844)
(.split 14 25460
(.leaf 40074 25460)
(.split 11 28299
(.leaf 19594 45940)
(.split 10 26243
(.leaf 17539 47996)
(.split 0 48917
(.leaf 16618 48917)
(.split 10 57042
(.leaf 40082 25453)
(.split 14 26338
(.leaf 17634 47901)
(.leaf 9379 23388))))))))
(.split 0 65301
(.leaf 234 65301)
(.split 10 9970
(.leaf 1266 64269)
(.leaf 56450 9085)))))))))))))))))))))))))
(.split 1 49826
(.leaf 49314 16221)
(.split 7 14549
(.leaf 6357 50986)
(.split 6 16254
(.leaf 49281 16254)
(.split 13 16190
(.leaf 49281 16190)
(.leaf 57512 8023))))))))))))))))))))))))))
theorem ok362 : check D362 c362 = true := by decide +kernel

def D363 : List ℕ := [1032, 8489, 15457, 63687, 49282, 50319, 32898, 55892, 146, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c363 : T :=
(.split 2 55494
(.split 9 10041
(.leaf 55494 10041)
(.split 8 9529
(.leaf 55494 9529)
(.split 7 9913
(.leaf 8881 56646)
(.split 13 10042
(.leaf 55493 10042)
(.split 5 1850
(.leaf 55493 1850)
(.split 4 1818
(.leaf 55493 1818)
(.split 3 1802
(.leaf 55493 1802)
(.split 10 1794
(.leaf 55493 1794)
(.split 3 780
(.leaf 64755 780)
(.split 5 820
(.leaf 64715 820)
(.split 1 770
(.leaf 55493 770)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 12 7956
(.leaf 8363 7956)
(.split 11 3860
(.leaf 8363 3860)
(.split 10 1795
(.leaf 63724 1795)
(.split 1 771
(.leaf 63724 771)
(.split 15 55492
(.leaf 55492 10043)
(.split 10 1667
(.leaf 1154 64380)
(.split 5 1723
(.split 15 64324
(.leaf 1211 64324)
(.split 14 31556
(.leaf 1211 31556)
(.split 10 9859
(.leaf 9347 56188)
(.split 1 8835
(.leaf 8323 57212)
(.split 2 15140
(.split 13 15140
(.leaf 50330 15140)
(.split 0 8021
(.leaf 57514 8021)
(.split 3 8973
(.leaf 56562 8973)
(.split 10 57042
(.leaf 56530 9005)
(.leaf 58530 7005)))))
(.split 7 16057
(.leaf 14497 51014)
(.split 13 16186
(.leaf 49349 16186)
(.split 12 7962
(.leaf 49349 7962)
(.split 11 3866
(.leaf 49349 3866)
(.split 12 16027
(.split 15 50020
(.leaf 15515 50020)
(.split 14 17252
(.leaf 15515 17252)
(.split 10 16019
(.leaf 15507 50028)
(.split 10 9891
(.leaf 9379 56156)
(.split 0 15165
(.leaf 50370 15165)
(.split 13 15164
(.leaf 50370 15164)
(.leaf 57514 8021)))))))
(.split 7 8421
(.leaf 197 57114)
(.split 6 16254
(.leaf 49281 16254)
(.split 13 16190
(.leaf 49281 16190)
(.leaf 57512 8023))))))))))))))
(.split 1 49826
(.leaf 49314 16221)
(.split 7 14549
(.leaf 6341 51002)
(.split 6 16254
(.leaf 49281 16254)
(.split 13 16190
(.leaf 49281 16190)
(.leaf 57512 8023)))))))))))))))))))))))))
(.split 9 56152
(.split 15 56152
(.leaf 9383 56152)
(.split 14 23384
(.leaf 9383 23384)
(.split 12 6936
(.leaf 9383 6936)
(.split 11 2840
(.leaf 9383 2840)
(.split 10 7952
(.split 12 7952
(.leaf 239 7952)
(.split 15 57168
(.leaf 8367 57168)
(.split 14 24400
(.leaf 8367 24400)
(.split 7 8365
(.leaf 8365 57170)
(.split 13 9518
(.leaf 56017 9518)
(.split 5 1326
(.leaf 56017 1326)
(.split 3 1294
(.leaf 56017 1294)
(.split 2 1286
(.leaf 56017 1286)
(.split 11 3864
(.leaf 8359 3864)
(.split 3 1295
(.leaf 64240 1295)
(.split 2 1287
(.leaf 64240 1287)
(.split 12 40729
(.leaf 24806 40729)
(.split 11 36633
(.leaf 24806 36633)
(.split 4 34585
(.leaf 24806 34585)
(.split 12 24345
(.leaf 41190 24345)
(.split 11 20249
(.leaf 41190 20249)
(.split 4 18201
(.leaf 41190 18201)
(.split 13 57510
(.leaf 57510 8025)
(.split 12 16144
(.leaf 239 16144)
(.split 3 50383
(.leaf 49358 16176)
(.split 15 50032
(.leaf 14479 50032)
(.split 14 17264
(.leaf 14479 17264)
(.split 15 64356
(.leaf 1178 64356)
(.leaf 56016 9519))))))))))))))))))))))))
(.split 3 780
(.leaf 58595 780)
(.split 5 820
(.leaf 64715 820)
(.split 12 15120
(.split 13 15120
(.leaf 239 15120)
(.split 2 49382
(.leaf 49382 16153)
(.split 15 56184
(.leaf 9351 56184)
(.split 14 23416
(.leaf 9351 23416)
(.split 5 6968
(.leaf 9351 6968)
(.split 13 15124
(.leaf 1259 15124)
(.split 1 49890
(.leaf 49378 16157)
(.split 7 14485
(.leaf 14485 51050)
(.split 3 1294
(.leaf 49905 1294)
(.split 2 1286
(.leaf 49905 1286)
(.split 15 57208
(.leaf 8327 57208)
(.split 14 24440
(.leaf 8327 24440)
(.split 5 7992
(.leaf 8327 7992)
(.split 11 3864
(.leaf 8327 3864)
(.split 3 1295
(.leaf 58096 1295)
(.split 2 1287
(.leaf 58096 1287)
(.split 5 40761
(.leaf 24774 40761)
(.split 11 36633
(.leaf 24774 36633)
(.split 4 34585
(.leaf 24774 34585)
(.split 5 24377
(.leaf 41158 24377)
(.split 15 64336
(.leaf 174 64336)
(.leaf 49904 15623))))))))))))))))))))))
(.split 11 11024
(.split 13 11024
(.leaf 239 11024)
(.split 2 53478
(.leaf 49382 12057)
(.split 15 56184
(.leaf 9351 56184)
(.split 14 23416
(.leaf 9351 23416)
(.split 5 6968
(.leaf 9351 6968)
(.split 13 11028
(.leaf 1259 11028)
(.split 1 53986
(.leaf 49378 12061)
(.split 7 10389
(.leaf 10389 55146)
(.split 3 1294
(.leaf 54001 1294)
(.split 2 1286
(.leaf 54001 1286)
(.split 15 57208
(.leaf 8327 57208)
(.split 14 24440
(.leaf 8327 24440)
(.split 5 7992
(.leaf 8327 7992)
(.split 12 7960
(.leaf 8327 7960)
(.split 3 1295
(.leaf 62192 1295)
(.split 2 1287
(.leaf 62192 1287)
(.split 5 40761
(.leaf 24774 40761)
(.split 12 40729
(.leaf 24774 40729)
(.split 4 34585
(.leaf 24774 34585)
(.split 5 24377
(.leaf 41158 24377)
(.split 15 64336
(.leaf 174 64336)
(.leaf 54000 11527))))))))))))))))))))))
(.split 10 57168
(.split 15 57168
(.leaf 8367 57168)
(.split 0 15165
(.leaf 50370 15165)
(.split 13 8366
(.leaf 8366 57169)
(.split 5 174
(.leaf 174 65361)
(.split 3 142
(.leaf 142 65393)
(.split 13 15164
(.leaf 50370 15164)
(.split 1 56026
(.leaf 55514 10021)
(.split 7 14525
(.leaf 14517 51010)
(.split 2 1286
(.leaf 49905 1286)
(.split 14 24408
(.leaf 8359 24408)
(.split 12 7960
(.leaf 8359 7960)
(.split 11 3864
(.leaf 8359 3864)
(.split 3 1295
(.leaf 58096 1295)
(.split 2 1287
(.leaf 58096 1287)
(.split 12 40729
(.leaf 24806 40729)
(.split 11 36633
(.leaf 24806 36633)
(.split 4 34585
(.leaf 24806 34585)
(.split 12 24345
(.leaf 41190 24345)
(.split 3 6286
(.leaf 6286 59249)
(.split 11 20249
(.leaf 41190 20249)
(.split 4 18201
(.leaf 41190 18201)
(.split 13 57510
(.leaf 57510 8025)
(.leaf 56017 9518)))))))))))))))))))))))
(.split 5 1199
(.split 15 64336
(.leaf 1199 64336)
(.split 14 31568
(.leaf 1199 31568)
(.split 5 1840
(.split 10 1840
(.leaf 63695 1840)
(.split 2 63687
(.leaf 8327 7992)
(.split 0 64345
(.leaf 1190 64345)
(.split 15 56188
(.leaf 9347 56188)
(.split 14 23420
(.leaf 9347 23420)
(.split 1 64195
(.leaf 8323 7996)
(.split 1 64219
(.leaf 6363 1828)
(.split 8 1322
(.leaf 56021 1322)
(.split 7 56540
(.leaf 55509 1834)
(.leaf 6865 50478))))))))))
(.split 10 65360
(.split 15 65360
(.leaf 175 65360)
(.split 14 32592
(.leaf 175 32592)
(.split 15 56188
(.leaf 9347 56188)
(.split 14 23420
(.leaf 9347 23420)
(.split 5 6972
(.leaf 9347 6972)
(.split 8 9515
(.leaf 56020 9515)
(.split 7 55548
(.leaf 55508 10027)
(.leaf 56016 9519))))))))
(.split 3 9359
(.split 15 56176
(.leaf 8335 56176)
(.split 14 23408
(.leaf 8335 23408)
(.split 8 8491
(.leaf 57044 8491)
(.split 7 56532
(.leaf 56532 9003)
(.split 3 50446
(.leaf 753 50446)
(.split 2 50438
(.leaf 753 50438)
(.leaf 57048 8487)))))))
(.split 13 9008
(.leaf 55502 9008)
(.split 13 9012
(.leaf 56522 9012)
(.split 7 8373
(.leaf 8373 57162)
(.split 13 9518
(.leaf 56017 9518)
(.split 5 1326
(.leaf 56017 1326)
(.split 2 1286
(.leaf 56017 1286)
(.split 15 57176
(.leaf 8359 57176)
(.split 14 24408
(.leaf 8359 24408)
(.split 12 7960
(.leaf 8359 7960)
(.split 11 3864
(.leaf 8359 3864)
(.split 2 9479
(.leaf 56048 9479)
(.split 12 48921
(.leaf 16614 48921)
(.split 11 44825
(.leaf 16614 44825)
(.split 4 42777
(.leaf 16614 42777)
(.split 12 32537
(.leaf 32998 32537)
(.split 11 28441
(.leaf 32998 28441)
(.split 4 26393
(.leaf 32998 26393)
(.split 13 57510
(.leaf 57510 8025)
(.leaf 1178 15140))))))))))))))))))))))))
(.split 2 49318
(.leaf 49318 16217)
(.split 15 56184
(.leaf 9351 56184)
(.split 14 23416
(.leaf 9351 23416)
(.split 1 49826
(.leaf 49314 16221)
(.split 7 14549
(.leaf 6357 50986)
(.split 3 1294
(.leaf 49841 1294)
(.split 2 1286
(.leaf 49841 1286)
(.split 15 57208
(.leaf 8327 57208)
(.split 14 24440
(.leaf 8327 24440)
(.split 12 7960
(.leaf 8327 7960)
(.split 11 3864
(.leaf 8327 3864)
(.split 3 1295
(.leaf 58096 1295)
(.split 2 1287
(.leaf 58096 1287)
(.split 5 40761
(.leaf 24774 40761)
(.leaf 41158 24377))))))))))))))))))))))))))
(.split 7 640
(.leaf 640 64895)
(.split 13 10026
(.leaf 55509 10026)
(.split 5 1834
(.leaf 55509 1834)
(.split 3 1802
(.leaf 55509 1802)
(.split 10 1794
(.leaf 55509 1794)
(.split 3 780
(.leaf 64755 780)
(.split 5 820
(.leaf 64715 820)
(.split 1 770
(.leaf 55509 770)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 12 7956
(.leaf 8363 7956)
(.split 11 3860
(.leaf 8363 3860)
(.split 2 1796
(.leaf 8363 1796)
(.split 10 1795
(.leaf 63740 1795)
(.split 1 771
(.leaf 63740 771)
(.split 15 55508
(.leaf 55508 10027)
(.split 10 1667
(.leaf 1154 64380)
(.split 7 8357
(.leaf 8357 57178)
(.split 13 10030
(.leaf 55505 10030)
(.split 2 1799
(.leaf 63736 1799)
(.split 13 15140
(.leaf 50330 15140)
(.split 1 58002
(.leaf 57490 8045)
(.split 15 57048
(.leaf 55512 10023)
(.split 13 58148
(.leaf 7387 58148)
(.split 12 7835
(.leaf 7323 58212)
(.split 11 3739
(.leaf 3227 62308)
(.split 4 1691
(.leaf 1178 64356)
(.split 3 1675
(.leaf 1163 64372)
(.split 7 15073
(.leaf 6337 50974)
(.split 6 16238
(.leaf 49297 16238)
(.split 3 8015
(.leaf 57520 8015)
(.split 10 8003
(.leaf 57520 8003)
(.split 15 64144
(.leaf 57488 8047)
(.split 3 9867
(.leaf 9355 56180)
(.split 13 15156
(.leaf 50314 15156)
(.split 8 56665
(.leaf 8358 56665)
(.split 10 9859
(.leaf 9346 56188)
(.split 0 57173
(.leaf 8362 57173)
(.split 10 16050
(.leaf 9394 56141)
(.leaf 50306 15229))))))))))))))))))))))))))))))))))))))))))
theorem ok363 : check D363 c363 = true := by decide +kernel

def D361 : List ℕ := [1032, 8489, 64739, 63687, 49282, 50319, 32898, 55892, 146, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c361 : T := .split 2 49286 c362 c363
theorem ok361 : check D361 c361 = true :=
  split_ok D361 D362 D363 2 49286 c362 c363 (by decide +kernel) (by decide +kernel) ok362 ok363

def D359 : List ℕ := [1032, 8489, 64739, 63687, 49282, 50319, 32898, 55892, 2194, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c359 : T := .split 8 15721 c360 c361
theorem ok359 : check D359 c359 = true :=
  split_ok D359 D360 D361 8 15721 c360 c361 (by decide +kernel) (by decide +kernel) ok360 ok361

def D357 : List ℕ := [1032, 8489, 64739, 63687, 49282, 50319, 32898, 55892, 2194, 2192, 64499, 58571, 58507, 57278, 9386, 9384]
def c357 : T := .split 9 16233 c358 c359
theorem ok357 : check D357 c357 = true :=
  split_ok D357 D358 D359 9 16233 c358 c359 (by decide +kernel) (by decide +kernel) ok358 ok359

def D366 : List ℕ := [1032, 8489, 64739, 63687, 4160, 50319, 32898, 55892, 2194, 2048, 64499, 58571, 58507, 57278, 9386, 9384]
def c366 : T :=
(.leaf 53462 12073)
theorem ok366 : check D366 c366 = true := by decide +kernel

def D368 : List ℕ := [1032, 8489, 64739, 63687, 4160, 50319, 32898, 55892, 2048, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c368 : T :=
(.leaf 53462 11561)
theorem ok368 : check D368 c368 = true := by decide +kernel

def D370 : List ℕ := [1032, 8489, 64739, 63687, 4160, 50319, 32898, 2048, 146, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c370 : T :=
(.leaf 10401 55134)
theorem ok370 : check D370 c370 = true := by decide +kernel

def D372 : List ℕ := [1032, 8489, 49282, 63687, 4160, 50319, 32898, 53844, 146, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c372 : T :=
(.split 9 16249
(.leaf 49286 16249)
(.split 8 15737
(.leaf 49286 15737)
(.split 7 640
(.leaf 640 64895)
(.split 13 12074
(.leaf 53461 12074)
(.split 5 3882
(.leaf 53461 3882)
(.split 3 1802
(.leaf 53461 1802)
(.split 10 1794
(.leaf 53461 1794)
(.split 3 780
(.leaf 64755 780)
(.split 5 820
(.leaf 64715 820)
(.split 1 770
(.leaf 53461 770)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 12 7956
(.leaf 8363 7956)
(.split 11 3860
(.leaf 8363 3860)
(.split 10 1795
(.leaf 61692 1795)
(.split 1 771
(.leaf 61692 771)
(.split 15 55508
(.leaf 53460 12075)
(.split 10 1667
(.leaf 1154 64380)
(.split 12 15124
(.split 13 15124
(.leaf 1259 15124)
(.split 0 8021
(.leaf 57514 8021)
(.split 3 781
(.leaf 64754 781)
(.split 10 57042
(.leaf 56530 9005)
(.leaf 58530 7005)))))
(.split 11 11028
(.split 13 11028
(.leaf 1259 11028)
(.split 1 53986
(.leaf 49378 12061)
(.split 7 10389
(.leaf 10389 55146)
(.split 2 1798
(.leaf 53441 1798)
(.split 15 55016
(.leaf 53480 12055)
(.split 13 60180
(.leaf 1259 60180)
(.split 5 1707
(.leaf 1195 64340)
(.split 3 1675
(.leaf 1163 64372)
(.split 7 15041
(.leaf 4289 53054)
(.split 6 16254
(.leaf 49281 16254)
(.split 13 16190
(.leaf 49281 16190)
(.leaf 57472 8063))))))))))))
(.split 5 1707
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 10 9859
(.leaf 9347 56188)
(.split 1 8835
(.leaf 8323 57212)
(.split 3 9867
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 10 9891
(.leaf 9379 56156)
(.split 0 9005
(.leaf 56530 9005)
(.split 13 9004
(.leaf 56530 9004)
(.split 10 11939
(.leaf 11427 54108)
(.split 12 48917
(.leaf 16618 48917)
(.split 11 44821
(.leaf 16618 44821)
(.split 2 42757
(.leaf 16618 42757)
(.split 12 32533
(.leaf 33002 32533)
(.split 11 28437
(.leaf 33002 28437)
(.split 2 26373
(.leaf 33002 26373)
(.split 13 58026
(.leaf 57514 8021)
(.split 3 52939
(.leaf 1163 15156)
(.split 10 7859
(.leaf 5299 58188)
(.leaf 50370 15164))))))))))))))))
(.split 13 9012
(.leaf 56522 9012)
(.split 7 8373
(.leaf 8373 57162)
(.split 11 3870
(.leaf 53441 3870)
(.split 2 1798
(.leaf 53441 1798)
(.split 11 12055
(.leaf 53480 12055)
(.split 15 57032
(.leaf 55496 10039)
(.split 2 58148
(.split 13 58148
(.leaf 7387 58148)
(.split 12 16027
(.leaf 7323 58212)
(.split 11 11931
(.leaf 3226 62308)
(.split 0 53077
(.leaf 12458 53077)
(.split 10 57042
(.leaf 56530 9005)
(.leaf 13474 52061))))))
(.split 3 52939
(.split 13 13108
(.leaf 52426 13108)
(.split 0 8021
(.leaf 57514 8021)
(.split 10 57042
(.leaf 56530 9005)
(.leaf 58530 7005))))
(.split 13 60212
(.leaf 5323 60212)
(.split 12 16011
(.leaf 5259 60276)
(.split 7 8929
(.leaf 193 57118)
(.split 6 12158
(.leaf 53377 12158)
(.split 11 3935
(.leaf 61600 3935)
(.split 4 1887
(.leaf 61600 1887)
(.split 10 1859
(.leaf 61600 1859)
(.split 6 43892
(.split 12 32395
(.leaf 21643 43892)
(.split 14 27508
(.leaf 38026 27508)
(.split 10 26243
(.leaf 17539 47996)
(.split 0 48917
(.leaf 16618 48917)
(.split 10 57042
(.leaf 40082 25453)
(.split 14 26338
(.leaf 17634 47901)
(.leaf 9379 23388)))))))
(.split 0 65301
(.leaf 234 65301)
(.split 10 12018
(.leaf 3314 62221)
(.leaf 54402 11133))))))))))))))))))))))))
(.split 1 49826
(.leaf 49314 16221)
(.split 7 14549
(.leaf 4309 53034)
(.split 6 16254
(.leaf 49281 16254)
(.split 13 16190
(.leaf 49281 16190)
(.leaf 57512 8023))))))))))))))))))))))))))
theorem ok372 : check D372 c372 = true := by decide +kernel

def D374 : List ℕ := [1032, 8489, 6208, 63687, 4160, 50319, 32898, 53844, 146, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c374 : T :=
(.split 9 10041
(.leaf 55494 10041)
(.split 8 9529
(.leaf 55494 9529)
(.split 7 9913
(.leaf 8881 56646)
(.split 10 1794
(.leaf 53469 1794)
(.split 3 780
(.leaf 64755 780)
(.split 5 820
(.leaf 64715 820)
(.split 1 770
(.leaf 53469 770)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 12 7956
(.leaf 8363 7956)
(.split 11 3860
(.leaf 8363 3860)
(.split 10 1795
(.leaf 61692 1795)
(.split 1 771
(.leaf 61692 771)
(.split 13 12074
(.leaf 53461 12074)
(.split 5 3882
(.leaf 53461 3882)
(.split 3 1802
(.leaf 53461 1802)
(.split 15 55508
(.leaf 53460 12075)
(.split 10 1667
(.leaf 1154 64380)
(.split 13 10042
(.leaf 55493 10042)
(.split 5 1723
(.split 15 64324
(.leaf 1211 64324)
(.split 14 31556
(.leaf 1211 31556)
(.split 10 9859
(.leaf 9347 56188)
(.split 1 8835
(.leaf 8323 57212)
(.split 2 11044
(.split 13 11044
(.leaf 5339 11044)
(.split 7 10405
(.leaf 10405 55130)
(.split 11 3870
(.leaf 53441 3870)
(.split 11 12055
(.leaf 53480 12055)
(.split 15 55000
(.leaf 53464 12071)
(.split 13 60196
(.leaf 5339 60196)
(.split 3 9867
(.leaf 9355 56180)
(.split 12 15108
(.split 13 15108
(.leaf 1275 15108)
(.split 4 13979
(.leaf 13466 52068)
(.split 3 16011
(.leaf 15498 50036)
(.split 10 16019
(.leaf 15506 50028)
(.split 0 15133
(.leaf 50402 15133)
(.leaf 16618 48917))))))
(.split 4 50907
(.split 13 64292
(.leaf 1243 64292)
(.split 0 57173
(.leaf 8362 57173)
(.split 10 9906
(.leaf 9394 56141)
(.leaf 56514 9021))))
(.split 12 13979
(.leaf 5275 60260)
(.split 7 8929
(.leaf 193 57118)
(.split 6 12158
(.leaf 53377 12158)
(.split 11 3935
(.leaf 61600 3935)
(.split 3 1871
(.leaf 61600 1871)
(.split 10 1859
(.leaf 61600 1859)
(.split 6 43876
(.split 12 30363
(.leaf 21659 43876)
(.split 14 27492
(.leaf 38042 27492)
(.split 3 26251
(.leaf 17546 47988)
(.split 10 26243
(.leaf 17539 47996)
(.split 0 48917
(.leaf 16618 48917)
(.split 10 57042
(.leaf 40082 25453)
(.split 14 26338
(.leaf 17634 47901)
(.leaf 9379 23388))))))))
(.split 0 65301
(.leaf 234 65301)
(.split 10 9970
(.leaf 1266 64269)
(.leaf 56450 9085)))))))))))))))))))
(.split 11 3866
(.leaf 53445 3866)
(.split 11 11931
(.split 15 54116
(.leaf 11419 54116)
(.split 14 21348
(.leaf 11419 21348)
(.split 10 11923
(.leaf 11411 54124)
(.split 10 9891
(.leaf 9379 56156)
(.split 0 11069
(.leaf 54466 11069)
(.split 13 11068
(.leaf 54466 11068)
(.split 12 48917
(.leaf 16618 48917)
(.split 11 44821
(.leaf 16618 44821)
(.split 12 32533
(.leaf 33002 32533)
(.split 4 1877
(.leaf 61610 1877)
(.split 2 1861
(.leaf 61610 1861)
(.split 13 13092
(.leaf 3226 13092)
(.leaf 57514 8021)))))))))))))
(.split 7 12961
(.leaf 12449 53086)
(.split 13 14122
(.leaf 51413 14122)
(.split 2 13092
(.split 13 13092
(.leaf 52442 13092)
(.split 0 8021
(.leaf 57514 8021)
(.split 3 8973
(.leaf 56562 8973)
(.split 10 57042
(.leaf 56530 9005)
(.leaf 58530 7005)))))
(.split 12 7962
(.leaf 49349 7962)
(.split 12 16027
(.split 15 50020
(.leaf 15515 50020)
(.split 14 17252
(.leaf 15515 17252)
(.split 10 16019
(.leaf 15507 50028)
(.split 10 9891
(.leaf 9379 56156)
(.split 0 15165
(.leaf 50370 15165)
(.split 13 15164
(.leaf 50370 15164)
(.leaf 57514 8021)))))))
(.split 7 8421
(.leaf 197 57114)
(.split 6 16254
(.leaf 49281 16254)
(.split 13 16190
(.leaf 49281 16190)
(.leaf 57512 8023))))))))))))))))
(.split 1 49826
(.leaf 49314 16221)
(.split 7 14549
(.leaf 4309 53034)
(.split 6 16254
(.leaf 49281 16254)
(.split 13 16190
(.leaf 49281 16190)
(.leaf 57512 8023)))))))))))))))))))))))))
theorem ok374 : check D374 c374 = true := by decide +kernel

def D375 : List ℕ := [1032, 8489, 9249, 63687, 4160, 50319, 32898, 53844, 146, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c375 : T :=
(.split 9 56152
(.split 15 56152
(.leaf 9383 56152)
(.split 14 23384
(.leaf 9383 23384)
(.split 12 6936
(.leaf 9383 6936)
(.split 11 2840
(.leaf 9383 2840)
(.split 10 7952
(.split 12 7952
(.leaf 239 7952)
(.split 15 57168
(.leaf 8367 57168)
(.split 14 24400
(.leaf 8367 24400)
(.split 7 8365
(.leaf 8365 57170)
(.split 13 11566
(.leaf 53969 11566)
(.split 5 3374
(.leaf 53969 3374)
(.split 3 1294
(.leaf 53969 1294)
(.split 2 1286
(.leaf 53969 1286)
(.split 11 3864
(.leaf 8359 3864)
(.split 3 1295
(.leaf 62192 1295)
(.split 2 1287
(.leaf 62192 1287)
(.split 12 40729
(.leaf 24806 40729)
(.split 11 36633
(.leaf 24806 36633)
(.split 12 24345
(.leaf 41190 24345)
(.split 11 20249
(.leaf 41190 20249)
(.split 13 57510
(.leaf 57510 8025)
(.split 12 16144
(.leaf 239 16144)
(.split 3 50383
(.leaf 49358 16176)
(.split 15 50032
(.leaf 14479 50032)
(.split 14 17264
(.leaf 14479 17264)
(.split 15 58212
(.leaf 7322 58212)
(.leaf 53968 11567))))))))))))))))))))))
(.split 3 780
(.leaf 58595 780)
(.split 5 820
(.leaf 64715 820)
(.split 12 15120
(.split 13 15120
(.leaf 239 15120)
(.split 2 49382
(.leaf 49382 16153)
(.split 15 56184
(.leaf 9351 56184)
(.split 14 23416
(.leaf 9351 23416)
(.split 5 6968
(.leaf 9351 6968)
(.split 13 15124
(.leaf 1259 15124)
(.split 1 49890
(.leaf 49378 16157)
(.split 7 14485
(.leaf 14485 51050)
(.split 3 1294
(.leaf 49905 1294)
(.split 2 1286
(.leaf 49905 1286)
(.split 15 57208
(.leaf 8327 57208)
(.split 14 24440
(.leaf 8327 24440)
(.split 5 7992
(.leaf 8327 7992)
(.split 11 3864
(.leaf 8327 3864)
(.split 3 1295
(.leaf 58096 1295)
(.split 2 1287
(.leaf 58096 1287)
(.split 5 40761
(.leaf 24774 40761)
(.split 11 36633
(.leaf 24774 36633)
(.split 5 24377
(.leaf 41158 24377)
(.split 15 64336
(.leaf 174 64336)
(.leaf 49904 15623)))))))))))))))))))))
(.split 11 11024
(.split 13 11024
(.leaf 239 11024)
(.split 2 53478
(.leaf 49382 12057)
(.split 15 56184
(.leaf 9351 56184)
(.split 14 23416
(.leaf 9351 23416)
(.split 5 6968
(.leaf 9351 6968)
(.split 13 11028
(.leaf 1259 11028)
(.split 1 53986
(.leaf 49378 12061)
(.split 7 10389
(.leaf 10389 55146)
(.split 13 11566
(.leaf 53969 11566)
(.split 5 3374
(.leaf 53969 3374)
(.split 3 1294
(.leaf 53969 1294)
(.split 2 1286
(.leaf 53969 1286)
(.split 15 57208
(.leaf 8327 57208)
(.split 14 24440
(.leaf 8327 24440)
(.split 12 7960
(.leaf 8327 7960)
(.split 5 3375
(.leaf 62160 3375)
(.split 3 1295
(.leaf 62160 1295)
(.split 2 1287
(.leaf 62160 1287)
(.split 5 40761
(.leaf 24774 40761)
(.split 12 40729
(.leaf 24774 40729)
(.leaf 61574 3961)))))))))))))))))))))
(.split 10 57168
(.split 15 57168
(.leaf 8367 57168)
(.split 0 15165
(.leaf 50370 15165)
(.split 13 8366
(.leaf 8366 57169)
(.split 13 10414
(.leaf 10414 55121)
(.split 5 174
(.leaf 174 65361)
(.split 3 142
(.leaf 142 65393)
(.split 13 15164
(.leaf 50370 15164)
(.split 1 56026
(.leaf 55514 10021)
(.split 7 14525
(.leaf 12469 51010)
(.split 2 1286
(.leaf 49905 1286)
(.split 14 24408
(.leaf 8359 24408)
(.split 12 7960
(.leaf 8359 7960)
(.split 11 3864
(.leaf 8359 3864)
(.split 3 1295
(.leaf 58096 1295)
(.split 2 1287
(.leaf 58096 1287)
(.split 12 40729
(.leaf 24806 40729)
(.split 11 36633
(.leaf 24806 36633)
(.split 12 24345
(.leaf 41190 24345)
(.split 3 6286
(.leaf 6286 59249)
(.split 11 20249
(.leaf 41190 20249)
(.split 13 57510
(.leaf 57510 8025)
(.leaf 56017 9518))))))))))))))))))))))
(.split 5 1199
(.split 15 64336
(.leaf 1199 64336)
(.split 14 31568
(.leaf 1199 31568)
(.split 5 1840
(.split 10 1840
(.leaf 63695 1840)
(.split 2 63687
(.leaf 8327 7992)
(.split 0 64345
(.leaf 1190 64345)
(.split 15 56188
(.leaf 9347 56188)
(.split 14 23420
(.leaf 9347 23420)
(.split 1 64195
(.leaf 8323 7996)
(.split 1 64219
(.leaf 6363 1828)
(.split 8 3370
(.leaf 53973 3370)
(.split 7 56540
(.leaf 53461 3882)
(.leaf 6865 50478))))))))))
(.split 10 65360
(.split 15 65360
(.leaf 175 65360)
(.split 14 32592
(.leaf 175 32592)
(.split 15 56188
(.leaf 9347 56188)
(.split 14 23420
(.leaf 9347 23420)
(.split 5 6972
(.leaf 9347 6972)
(.split 8 11563
(.leaf 53972 11563)
(.split 7 55548
(.leaf 53460 12075)
(.leaf 56016 9519))))))))
(.split 3 9359
(.split 15 56176
(.leaf 8335 56176)
(.split 14 23408
(.leaf 8335 23408)
(.split 8 10539
(.leaf 54996 10539)
(.split 7 56532
(.leaf 54484 11051)
(.split 3 50446
(.leaf 753 50446)
(.split 2 50438
(.leaf 753 50438)
(.leaf 57048 8487)))))))
(.split 13 9008
(.leaf 55502 9008)
(.split 13 9012
(.leaf 56522 9012)
(.split 7 8373
(.leaf 8373 57162)
(.split 13 11566
(.leaf 53969 11566)
(.split 5 3374
(.leaf 53969 3374)
(.split 2 1286
(.leaf 53969 1286)
(.split 15 57176
(.leaf 8359 57176)
(.split 14 24408
(.leaf 8359 24408)
(.split 12 7960
(.leaf 8359 7960)
(.split 11 3864
(.leaf 8359 3864)
(.split 2 9479
(.leaf 54000 9479)
(.split 12 48921
(.leaf 16614 48921)
(.split 11 44825
(.leaf 16614 44825)
(.split 12 32537
(.leaf 32998 32537)
(.split 11 28441
(.leaf 32998 28441)
(.split 11 3929
(.leaf 61606 3929)
(.split 4 1881
(.leaf 61606 1881)
(.split 13 57510
(.leaf 57510 8025)
(.leaf 3226 13092))))))))))))))))))))))))
(.split 2 49318
(.leaf 49318 16217)
(.split 15 56184
(.leaf 9351 56184)
(.split 14 23416
(.leaf 9351 23416)
(.split 1 49826
(.leaf 49314 16221)
(.split 7 14549
(.leaf 4309 53034)
(.split 3 1294
(.leaf 49841 1294)
(.split 2 1286
(.leaf 49841 1286)
(.split 15 57208
(.leaf 8327 57208)
(.split 14 24440
(.leaf 8327 24440)
(.split 12 7960
(.leaf 8327 7960)
(.split 11 3864
(.leaf 8327 3864)
(.split 3 1295
(.leaf 58096 1295)
(.split 2 1287
(.leaf 58096 1287)
(.split 5 40761
(.leaf 24774 40761)
(.leaf 41158 24377))))))))))))))))))))))))))
(.split 7 640
(.leaf 640 64895)
(.split 13 12074
(.leaf 53461 12074)
(.split 5 3882
(.leaf 53461 3882)
(.split 3 1802
(.leaf 53461 1802)
(.split 10 1794
(.leaf 53461 1794)
(.split 3 780
(.leaf 64755 780)
(.split 5 820
(.leaf 64715 820)
(.split 1 770
(.leaf 53461 770)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 12 7956
(.leaf 8363 7956)
(.split 11 3860
(.leaf 8363 3860)
(.split 2 1796
(.leaf 8363 1796)
(.split 10 1795
(.leaf 61692 1795)
(.split 1 771
(.leaf 61692 771)
(.split 15 55508
(.leaf 53460 12075)
(.split 10 1667
(.leaf 1154 64380)
(.split 7 8357
(.leaf 8357 57178)
(.split 13 12078
(.leaf 53457 12078)
(.split 2 1799
(.leaf 61688 1799)
(.split 15 57048
(.leaf 53464 12071)
(.split 13 58148
(.leaf 7387 58148)
(.split 12 7835
(.leaf 7323 58212)
(.split 11 3739
(.leaf 3227 62308)
(.split 3 1675
(.leaf 1163 64372)
(.split 1 64146
(.leaf 63634 1901)
(.split 8 23896
(.split 14 23896
(.leaf 8359 23896)
(.split 12 40217
(.leaf 24806 40217)
(.split 11 36121
(.leaf 24806 36121)
(.split 12 23833
(.leaf 41190 23833)
(.split 13 14608
(.leaf 239 14608)
(.leaf 8358 56665))))))
(.split 6 41828
(.split 12 24219
(.leaf 23707 41828)
(.split 11 20123
(.leaf 19611 45924)
(.split 3 18059
(.leaf 17547 47988)
(.split 10 18051
(.leaf 17539 47996)
(.split 7 25217
(.leaf 16513 49022)
(.split 2 17252
(.split 14 17252
(.leaf 48282 17252)
(.split 5 49956
(.split 15 49956
(.leaf 7387 49956)
(.split 13 64276
(.leaf 1259 64276)
(.split 5 18091
(.leaf 17579 47956)
(.split 14 31572
(.leaf 33962 31572)
(.split 0 48917
(.leaf 16618 48917)
(.split 10 57042
(.leaf 40146 25389)
(.leaf 9378 56157)))))))
(.split 15 64340
(.leaf 1195 64340)
(.split 12 16027
(.leaf 15514 50020)
(.split 14 25444
(.leaf 40090 25444)
(.split 11 11931
(.leaf 11419 54116)
(.split 13 13092
(.leaf 36058 13092)
(.split 3 9867
(.leaf 9355 56180)
(.split 13 9012
(.leaf 40138 9012)
(.split 10 9859
(.leaf 9346 56188)
(.split 0 48917
(.leaf 16618 48917)
(.split 10 9906
(.leaf 9394 56141)
(.leaf 40130 25405)))))))))))))
(.split 0 9989
(.leaf 49386 9989)
(.split 10 57042
(.leaf 40146 25389)
(.split 14 23388
(.leaf 9379 23388)
(.split 12 39709
(.leaf 25826 39709)
(.split 13 15108
(.leaf 1275 15108)
(.split 13 15124
(.leaf 1259 15124)
(.leaf 9378 56157)))))))))))))
(.split 0 65301
(.leaf 234 65301)
(.split 10 57042
(.leaf 56530 9005)
(.split 14 23388
(.leaf 9379 23388)
(.split 12 56093
(.leaf 9442 56093)
(.split 13 15124
(.leaf 1258 15124)
(.leaf 9378 56157)))))))))))))))))))))))))))))))))))
theorem ok375 : check D375 c375 = true := by decide +kernel

def D373 : List ℕ := [1032, 8489, 15457, 63687, 4160, 50319, 32898, 53844, 146, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c373 : T := .split 2 55494 c374 c375
theorem ok373 : check D373 c373 = true :=
  split_ok D373 D374 D375 2 55494 c374 c375 (by decide +kernel) (by decide +kernel) ok374 ok375

def D371 : List ℕ := [1032, 8489, 64739, 63687, 4160, 50319, 32898, 53844, 146, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c371 : T := .split 2 49286 c372 c373
theorem ok371 : check D371 c371 = true :=
  split_ok D371 D372 D373 2 49286 c372 c373 (by decide +kernel) (by decide +kernel) ok372 ok373

def D369 : List ℕ := [1032, 8489, 64739, 63687, 4160, 50319, 32898, 55892, 146, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c369 : T := .split 7 10401 c370 c371
theorem ok369 : check D369 c369 = true :=
  split_ok D369 D370 D371 7 10401 c370 c371 (by decide +kernel) (by decide +kernel) ok370 ok371

def D367 : List ℕ := [1032, 8489, 64739, 63687, 4160, 50319, 32898, 55892, 2194, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c367 : T := .split 8 11561 c368 c369
theorem ok367 : check D367 c367 = true :=
  split_ok D367 D368 D369 8 11561 c368 c369 (by decide +kernel) (by decide +kernel) ok368 ok369

def D365 : List ℕ := [1032, 8489, 64739, 63687, 4160, 50319, 32898, 55892, 2194, 2192, 64499, 58571, 58507, 57278, 9386, 9384]
def c365 : T := .split 9 12073 c366 c367
theorem ok365 : check D365 c365 = true :=
  split_ok D365 D366 D367 9 12073 c366 c367 (by decide +kernel) (by decide +kernel) ok366 ok367

def D377 : List ℕ := [1032, 32, 64739, 63687, 9225, 50319, 32898, 55892, 2194, 2192, 64499, 58571, 58507, 57278, 9386, 9384]
def c377 : T :=
(.leaf 49378 10013)
theorem ok377 : check D377 c377 = true := by decide +kernel

def D379 : List ℕ := [1032, 8457, 64739, 63687, 9225, 50319, 32898, 55892, 2194, 2048, 64499, 58571, 58507, 57278, 9386, 9384]
def c379 : T :=
(.split 15 56160
(.leaf 9375 56160)
(.split 14 23392
(.leaf 9375 23392)
(.split 2 49286
(.leaf 49286 16249)
(.split 2 53446
(.leaf 53446 12089)
(.split 10 7936
(.split 12 7936
(.leaf 255 7936)
(.split 15 57152
(.leaf 8383 57152)
(.split 14 24384
(.leaf 8383 24384)
(.split 7 8381
(.leaf 8373 57154)
(.split 13 9534
(.leaf 56001 9534)
(.split 5 1342
(.leaf 56001 1342)
(.split 4 1310
(.leaf 56001 1310)
(.split 15 57192
(.leaf 8343 57192)
(.split 14 24424
(.leaf 8343 24424)
(.split 3 1294
(.leaf 56001 1294)
(.split 2 1286
(.leaf 56001 1286)
(.split 5 1343
(.leaf 64192 1343)
(.split 0 16193
(.leaf 49342 16193)
(.split 3 16201
(.leaf 49334 16201)
(.split 13 16176
(.leaf 49294 16176)
(.split 4 58518
(.leaf 57494 8041)
(.leaf 64192 1311)))))))))))))))))
(.split 3 780
(.leaf 58611 780)
(.split 5 820
(.leaf 64715 820)
(.split 12 15104
(.split 13 15104
(.leaf 255 15104)
(.split 13 15120
(.leaf 239 15120)
(.split 3 16137
(.leaf 49398 16137)
(.split 13 15152
(.leaf 49358 15152)
(.split 3 32521
(.leaf 33014 32521)
(.split 2 49382
(.leaf 49382 16153)
(.split 13 15124
(.leaf 1259 15124)
(.split 7 14485
(.leaf 14485 51050)
(.split 4 1310
(.leaf 51937 1310)
(.split 15 57192
(.leaf 8343 57192)
(.split 14 24424
(.leaf 8343 24424)
(.split 5 7976
(.leaf 8343 7976)
(.split 3 1294
(.leaf 51937 1294)
(.split 2 1286
(.leaf 51937 1286)
(.split 4 1311
(.leaf 60128 1311)
(.split 5 40745
(.leaf 24790 40745)
(.split 3 16201
(.leaf 49334 16201)
(.split 14 31600
(.leaf 32910 31600)
(.split 3 48905
(.leaf 16630 48905)
(.split 15 64368
(.leaf 142 64368)
(.leaf 51936 13599)))))))))))))))))))))
(.split 11 11008
(.split 13 11008
(.leaf 255 11008)
(.split 13 11024
(.leaf 239 11024)
(.split 3 12041
(.leaf 49398 12041)
(.split 13 11056
(.leaf 53454 11056)
(.split 3 28425
(.leaf 33014 28425)
(.split 2 53478
(.leaf 49382 12057)
(.split 13 11028
(.leaf 1259 11028)
(.split 7 10389
(.leaf 10389 55146)
(.split 13 9534
(.leaf 56001 9534)
(.split 5 1342
(.leaf 56001 1342)
(.split 4 1310
(.leaf 56001 1310)
(.split 15 57192
(.leaf 8343 57192)
(.split 14 24424
(.leaf 8343 24424)
(.split 3 1294
(.leaf 56001 1294)
(.split 2 1286
(.leaf 56001 1286)
(.split 5 1343
(.leaf 64192 1343)
(.split 3 16201
(.leaf 49334 16201)
(.split 14 31600
(.leaf 32910 31600)
(.split 13 15152
(.leaf 32910 15152)
(.split 3 44809
(.leaf 16630 44809)
(.split 15 64368
(.leaf 142 64368)
(.leaf 56000 9535))))))))))))))))))))))
(.split 10 57152
(.split 15 57152
(.leaf 8383 57152)
(.split 0 15165
(.leaf 50370 15165)
(.split 13 8382
(.leaf 8382 57153)
(.split 5 190
(.leaf 190 65345)
(.split 4 158
(.leaf 158 65377)
(.split 3 142
(.leaf 142 65393)
(.split 15 56168
(.leaf 9367 56168)
(.split 14 23400
(.leaf 9367 23400)
(.split 13 15164
(.leaf 50370 15164)
(.split 12 6940
(.leaf 50370 6940)
(.split 11 2844
(.leaf 50370 2844)
(.split 1 56042
(.leaf 49386 10005)
(.split 7 14525
(.leaf 14517 51010)
(.split 4 1310
(.leaf 51937 1310)
(.split 14 24424
(.leaf 8343 24424)
(.split 5 7976
(.leaf 8343 7976)
(.split 2 1286
(.leaf 51937 1286)
(.split 4 1311
(.leaf 60128 1311)
(.split 5 40745
(.leaf 24790 40745)
(.leaf 41174 24361))))))))))))))))))))
(.split 5 1215
(.split 15 64320
(.leaf 1215 64320)
(.split 14 31552
(.leaf 1215 31552)
(.split 4 54495
(.split 13 15136
(.leaf 1183 15136)
(.split 1 64226
(.leaf 57538 1821)
(.split 10 7952
(.split 12 7952
(.leaf 239 7952)
(.split 11 3856
(.leaf 239 3856)
(.split 15 57168
(.leaf 8367 57168)
(.split 14 24400
(.leaf 8367 24400)
(.split 13 9004
(.leaf 7379 9004)
(.split 5 812
(.leaf 7379 812)
(.split 0 9005
(.leaf 56530 9005)
(.split 12 48913
(.leaf 16622 48913)
(.split 11 44817
(.leaf 16622 44817)
(.split 12 32529
(.leaf 33006 32529)
(.split 11 28433
(.leaf 33006 28433)
(.split 13 57518
(.leaf 57518 8017)
(.split 5 49326
(.leaf 174 65361)
(.split 3 53455
(.leaf 53455 12080)
(.split 8 34097
(.leaf 30926 34097)
(.split 3 61646
(.leaf 24782 40753)
(.split 12 7944
(.leaf 247 7944)
(.split 11 3848
(.leaf 247 3848)
(.split 15 57160
(.leaf 8375 57160)
(.split 14 24392
(.leaf 8375 24392)
(.split 13 57526
(.leaf 8374 57161)
(.split 4 53463
(.leaf 151 16168)
(.split 2 53447
(.leaf 135 16184)
(.split 2 61638
(.leaf 24774 40761)
(.split 1 56003
(.leaf 131 16188)
(.split 1 55946
(.leaf 6282 59253)
(.split 8 9515
(.leaf 56020 9515)
(.split 7 64765
(.leaf 55508 10027)
(.leaf 2785 58654)))))))))))))))))))))))))))))
(.split 15 56156
(.leaf 9379 56156)
(.split 14 23388
(.leaf 9379 23388)
(.split 12 6940
(.leaf 9379 6940)
(.split 11 2844
(.leaf 9379 2844)
(.split 4 796
(.leaf 9379 796)
(.split 13 15144
(.leaf 1175 15144)
(.split 5 6952
(.leaf 1175 6952)
(.split 8 8491
(.leaf 57044 8491)
(.split 7 56532
(.leaf 56532 9003)
(.split 4 50462
(.leaf 2785 50462)
(.leaf 52968 8471))))))))))))))
(.split 15 57192
(.leaf 8343 57192)
(.split 14 24424
(.leaf 8343 24424)
(.split 5 7976
(.leaf 8343 7976)
(.split 5 40745
(.leaf 24790 40745)
(.split 3 65353
(.leaf 182 65353)
(.split 13 15152
(.leaf 142 15152)
(.split 13 57494
(.leaf 57494 8041)
(.split 2 53447
(.leaf 135 16184)
(.split 2 49318
(.leaf 166 65369)
(.split 1 56003
(.leaf 131 16188)
(.split 8 9515
(.leaf 56020 9515)
(.split 7 55509
(.leaf 55508 10027)
(.leaf 2785 58654))))))))))))))))
(.split 3 16201
(.leaf 49334 16201)
(.split 13 15152
(.leaf 49294 15152)
(.split 2 49318
(.leaf 49318 16217)
(.split 13 15156
(.leaf 50314 15156)
(.split 7 14549
(.leaf 6357 50986)
(.split 4 1310
(.leaf 51873 1310)
(.split 15 57192
(.leaf 8343 57192)
(.split 14 24424
(.leaf 8343 24424)
(.split 3 1294
(.leaf 51873 1294)
(.split 2 1286
(.leaf 51873 1286)
(.split 4 1311
(.leaf 60128 1311)
(.split 5 40745
(.leaf 24790 40745)
(.leaf 41174 24361))))))))))))))))))))))))
theorem ok379 : check D379 c379 = true := by decide +kernel

def D381 : List ℕ := [1032, 8457, 64739, 63687, 9225, 50319, 32898, 55892, 2048, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c381 : T :=
(.split 15 55648
(.leaf 9375 55648)
(.split 14 22880
(.leaf 9375 22880)
(.split 2 49798
(.leaf 49286 15737)
(.split 2 53958
(.leaf 53446 11577)
(.split 10 7424
(.split 12 7424
(.leaf 255 7424)
(.split 15 56640
(.leaf 8383 56640)
(.split 14 23872
(.leaf 8383 23872)
(.split 7 8381
(.leaf 8373 57154)
(.split 13 9518
(.leaf 56017 9518)
(.split 5 1326
(.leaf 56017 1326)
(.split 3 1294
(.leaf 56017 1294)
(.split 2 1286
(.leaf 56017 1286)
(.split 2 1287
(.leaf 64216 1287)
(.split 15 56016
(.leaf 56016 9519)
(.split 4 1687
(.leaf 1175 63848)
(.split 1 643
(.leaf 131 65404)
(.split 7 8893
(.leaf 8893 56642)
(.split 13 10046
(.leaf 55489 10046)
(.split 4 1822
(.leaf 55489 1822)
(.split 15 56680
(.leaf 8343 56680)
(.split 5 1727
(.leaf 191 64832)
(.split 0 15681
(.leaf 49342 15681)
(.split 3 1679
(.leaf 143 64880)
(.split 3 15689
(.leaf 49334 15689)
(.split 13 15664
(.leaf 49294 15664)
(.leaf 57494 7529))))))))))))))))))))))
(.split 3 268
(.leaf 59123 268)
(.split 5 820
(.leaf 64715 820)
(.split 12 14592
(.split 13 14592
(.leaf 255 14592)
(.split 13 14608
(.leaf 239 14608)
(.split 3 15625
(.leaf 49398 15625)
(.split 13 14640
(.leaf 49358 14640)
(.split 3 32009
(.leaf 33014 32009)
(.split 2 49894
(.leaf 49382 15641)
(.split 13 15124
(.leaf 1259 15124)
(.split 7 14485
(.leaf 14485 51050)
(.split 3 1294
(.leaf 49905 1294)
(.split 2 1286
(.leaf 49905 1286)
(.split 2 263
(.leaf 59128 263)
(.split 13 15622
(.leaf 49905 15622)
(.split 15 50936
(.leaf 50936 14599)
(.split 13 63744
(.leaf 255 63744)
(.split 5 1727
(.leaf 1215 63808)
(.split 4 1695
(.leaf 1183 63840)
(.split 3 1679
(.leaf 142 63856)
(.split 13 8886
(.leaf 8374 56649)
(.leaf 56017 9518)))))))))))))))))))
(.split 11 10496
(.split 13 10496
(.leaf 255 10496)
(.split 13 10512
(.leaf 239 10512)
(.split 3 11529
(.leaf 49398 11529)
(.split 13 10544
(.leaf 53454 10544)
(.split 3 27913
(.leaf 33014 27913)
(.split 2 53990
(.leaf 49382 11545)
(.split 13 11028
(.leaf 1259 11028)
(.split 7 10389
(.leaf 10389 55146)
(.split 3 1294
(.leaf 54001 1294)
(.split 2 1286
(.leaf 54001 1286)
(.split 2 263
(.leaf 63224 263)
(.split 13 11526
(.leaf 54001 11526)
(.split 15 55032
(.leaf 55032 10503)
(.split 13 59648
(.leaf 255 59648)
(.split 5 1727
(.leaf 1215 63808)
(.split 4 1695
(.leaf 1183 63840)
(.split 3 1679
(.leaf 142 63856)
(.split 13 8886
(.leaf 8374 56649)
(.split 3 15689
(.leaf 49334 15689)
(.split 14 31088
(.leaf 32910 31088)
(.split 13 14640
(.leaf 32910 14640)
(.leaf 247 60680))))))))))))))))))))))
(.split 10 56640
(.split 15 56640
(.leaf 8383 56640)
(.split 0 15165
(.leaf 50370 15165)
(.split 13 8894
(.leaf 8894 56641)
(.split 5 702
(.leaf 190 64833)
(.split 4 670
(.leaf 158 64865)
(.split 3 654
(.leaf 142 64881)
(.split 15 55656
(.leaf 9367 55656)
(.split 14 22888
(.leaf 9367 22888)
(.split 13 15164
(.leaf 50370 15164)
(.split 12 6940
(.leaf 50370 6940)
(.split 11 2844
(.leaf 50370 2844)
(.split 1 56042
(.leaf 49386 10005)
(.split 7 14525
(.leaf 14517 51010)
(.split 2 1286
(.leaf 49905 1286)
(.split 3 1295
(.leaf 58096 1295)
(.split 2 1287
(.leaf 58096 1287)
(.split 13 9518
(.leaf 56017 9518)
(.split 10 7489
(.leaf 57534 7489)
(.split 3 7497
(.leaf 57526 7497)
(.split 4 58006
(.leaf 57494 7529)
(.split 15 63840
(.leaf 1183 63840)
(.leaf 56016 9519))))))))))))))))))))))
(.split 5 1727
(.split 15 63808
(.leaf 1215 63808)
(.split 14 31040
(.leaf 1215 31040)
(.split 4 55007
(.split 13 14624
(.leaf 1183 14624)
(.split 1 64226
(.leaf 57538 1821)
(.split 10 7440
(.split 12 7440
(.leaf 239 7440)
(.split 11 3344
(.leaf 239 3344)
(.split 15 56656
(.leaf 8367 56656)
(.split 14 23888
(.leaf 8367 23888)
(.split 13 9004
(.leaf 7379 9004)
(.split 5 812
(.leaf 7379 812)
(.split 0 9005
(.leaf 56530 9005)
(.split 12 48401
(.leaf 16622 48401)
(.split 11 44305
(.leaf 16622 44305)
(.split 12 32017
(.leaf 33006 32017)
(.split 11 27921
(.leaf 33006 27921)
(.split 13 58030
(.leaf 57518 7505)
(.split 5 49838
(.leaf 174 64849)
(.split 3 53967
(.leaf 53455 11568)
(.split 9 34609
(.leaf 30926 34609)
(.split 3 62158
(.leaf 24782 40241)
(.split 12 7432
(.leaf 247 7432)
(.split 11 3336
(.leaf 247 3336)
(.split 15 56648
(.leaf 8375 56648)
(.split 14 23880
(.leaf 8375 23880)
(.split 13 58038
(.leaf 8374 56649)
(.split 4 53975
(.leaf 151 15656)
(.split 2 53959
(.leaf 135 15672)
(.split 2 62150
(.leaf 24774 40249)
(.split 1 56003
(.leaf 131 16188)
(.split 1 55946
(.leaf 6282 59253)
(.split 7 64765
(.leaf 55508 10027)
(.leaf 640 64895))))))))))))))))))))))))))))
(.split 15 55644
(.leaf 9891 55644)
(.split 14 22876
(.leaf 9891 22876)
(.split 12 6428
(.leaf 9891 6428)
(.split 11 2332
(.leaf 9891 2332)
(.split 4 284
(.leaf 9891 284)
(.split 13 14632
(.leaf 1175 14632)
(.split 5 6440
(.leaf 1175 6440)
(.split 7 56532
(.leaf 56532 9003)
(.split 10 56642
(.leaf 8893 56642)
(.split 1 55618
(.leaf 8893 55618)
(.split 2 1796
(.leaf 251 1796)
(.split 12 7956
(.leaf 235 7956)
(.split 11 3860
(.leaf 235 3860)
(.split 4 1812
(.leaf 235 1812)
(.leaf 661 64874))))))))))))))))))
(.split 15 56680
(.leaf 8343 56680)
(.split 14 23912
(.leaf 8343 23912)
(.split 5 7464
(.leaf 8343 7464)
(.split 5 40233
(.leaf 24790 40233)
(.split 3 64841
(.leaf 182 64841)
(.split 13 14640
(.leaf 142 14640)
(.split 13 58006
(.leaf 58006 7529)
(.split 2 53959
(.leaf 135 15672)
(.split 2 49830
(.leaf 166 64857)
(.split 1 56003
(.leaf 131 16188)
(.split 7 55509
(.leaf 55508 10027)
(.leaf 8853 56682)))))))))))))))
(.split 3 15689
(.leaf 49334 15689)
(.split 13 14640
(.leaf 49294 14640)
(.split 2 49830
(.leaf 49318 15705)
(.split 13 15156
(.leaf 50314 15156)
(.split 7 14549
(.leaf 6357 50986)
(.split 3 1294
(.leaf 49841 1294)
(.split 2 1286
(.leaf 49841 1286)
(.split 2 263
(.leaf 59128 263)
(.split 6 15686
(.leaf 49841 15686)
(.split 15 50872
(.leaf 50872 14663)
(.split 4 1695
(.leaf 1183 63840)
(.split 3 1679
(.leaf 142 63856)
(.split 13 8886
(.leaf 8374 56649)
(.split 12 64776
(.leaf 247 64776)
(.split 11 60680
(.leaf 247 60680)
(.split 14 23912
(.leaf 8343 23912)
(.split 5 40233
(.leaf 24790 40233)
(.leaf 41174 23849)))))))))))))))))))))))))))))
theorem ok381 : check D381 c381 = true := by decide +kernel

def D382 : List ℕ := [1032, 8457, 64739, 63687, 9225, 50319, 32898, 55892, 146, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c382 : T :=
(.split 4 792
(.split 9 792
(.leaf 64743 792)
(.split 8 280
(.leaf 64743 280)
(.split 10 65251
(.leaf 65251 284)
(.split 1 64227
(.leaf 8323 1820)
(.split 7 8365
(.leaf 8365 57170)
(.split 13 9518
(.leaf 56017 9518)
(.split 5 1326
(.leaf 56017 1326)
(.split 3 1294
(.leaf 56017 1294)
(.split 2 1286
(.leaf 56017 1286)
(.split 2 263
(.leaf 65272 263)
(.split 15 56016
(.leaf 56016 9519)
(.split 7 64225
(.leaf 56001 1310)
(.split 3 50958
(.leaf 241 50958)
(.split 2 50950
(.leaf 241 50950)
(.split 10 50946
(.leaf 241 50946)
(.split 13 9004
(.leaf 7379 9004)
(.split 0 9005
(.leaf 56530 9005)
(.split 1 49922
(.leaf 241 49922)
(.split 2 65381
(.leaf 154 65381)
(.split 12 7956
(.leaf 235 7956)
(.split 11 3860
(.leaf 235 3860)
(.split 12 16149
(.leaf 49386 16149)
(.split 11 12053
(.leaf 49386 12053)
(.split 12 32533
(.leaf 33002 32533)
(.split 11 28437
(.leaf 33002 28437)
(.split 15 57172
(.leaf 8363 57172)
(.split 13 58156
(.leaf 7379 58156)
(.split 12 7827
(.leaf 7314 58220)
(.split 11 3731
(.leaf 3218 62316)
(.split 14 24404
(.leaf 8363 24404)
(.split 12 40725
(.leaf 24810 40725)
(.split 3 6924
(.leaf 1267 6924)
(.split 11 36629
(.leaf 24810 36629)
(.split 13 58026
(.leaf 8362 57173)
(.split 3 50891
(.leaf 1227 15156)
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 13 64268
(.leaf 1267 64268)
(.split 5 7859
(.leaf 1203 64332)
(.leaf 49322 16213))))))))))))))))))))))))))))))))))))))))
(.split 2 49286
(.split 9 16249
(.leaf 49286 16249)
(.split 8 15737
(.leaf 49286 15737)
(.split 7 640
(.leaf 640 64895)
(.split 13 10026
(.leaf 55509 10026)
(.split 5 1834
(.leaf 55509 1834)
(.split 3 1802
(.leaf 55509 1802)
(.split 10 1794
(.leaf 55509 1794)
(.split 3 780
(.leaf 64755 780)
(.split 5 820
(.leaf 64715 820)
(.split 1 770
(.leaf 55509 770)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 12 7956
(.leaf 8363 7956)
(.split 11 3860
(.leaf 8363 3860)
(.split 4 1812
(.leaf 8363 1812)
(.split 10 1795
(.leaf 63740 1795)
(.split 1 771
(.leaf 63740 771)
(.split 15 55508
(.leaf 55508 10027)
(.split 10 1667
(.leaf 1154 64380)
(.split 7 8341
(.leaf 8341 57194)
(.split 13 10046
(.leaf 55489 10046)
(.split 2 1798
(.leaf 55489 1798)
(.split 4 1815
(.leaf 63720 1815)
(.split 15 57064
(.leaf 55528 10007)
(.split 13 58132
(.leaf 1259 58132)
(.split 5 1707
(.leaf 1195 64340)
(.split 3 1675
(.leaf 1163 64372)
(.split 7 15041
(.leaf 6337 51006)
(.split 6 16254
(.leaf 49281 16254)
(.split 13 16190
(.leaf 49281 16190)
(.leaf 57472 8063)))))))))))))))))))))))))))))))
(.split 2 55526
(.split 9 10009
(.leaf 55526 10009)
(.split 8 9497
(.leaf 55526 9497)
(.split 15 56164
(.leaf 9371 56164)
(.split 14 23396
(.leaf 9371 23396)
(.split 7 9881
(.leaf 9881 55654)
(.split 10 1794
(.leaf 55517 1794)
(.split 3 780
(.leaf 64755 780)
(.split 5 820
(.leaf 64715 820)
(.split 1 770
(.leaf 55517 770)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 12 7956
(.leaf 8363 7956)
(.split 11 3860
(.leaf 8363 3860)
(.split 4 1812
(.leaf 8363 1812)
(.split 5 1844
(.leaf 63691 1844)
(.split 10 1795
(.leaf 63708 1795)
(.split 1 771
(.leaf 63708 771)
(.split 13 10026
(.leaf 55509 10026)
(.split 5 1834
(.leaf 55509 1834)
(.split 3 1802
(.leaf 55509 1802)
(.split 15 55508
(.leaf 55508 10027)
(.split 10 1667
(.leaf 1154 64380)
(.split 7 8341
(.leaf 8341 57194)
(.split 13 10046
(.leaf 55489 10046)
(.split 4 1815
(.leaf 63720 1815)
(.split 15 57064
(.leaf 55528 10007)
(.split 13 58132
(.leaf 1259 58132)
(.split 5 1707
(.leaf 1195 64340)
(.split 3 1675
(.leaf 1163 64372)
(.split 7 15041
(.leaf 6337 51006)
(.split 6 16254
(.leaf 49281 16254)
(.split 13 16190
(.leaf 49281 16190)
(.leaf 57472 8063)))))))))))))))))))))))))))))))))
(.split 9 56184
(.split 15 56184
(.leaf 9351 56184)
(.split 14 23416
(.leaf 9351 23416)
(.split 5 6968
(.leaf 9351 6968)
(.split 12 6936
(.leaf 9351 6936)
(.split 11 2840
(.leaf 9351 2840)
(.split 10 7952
(.split 12 7952
(.leaf 239 7952)
(.split 15 57168
(.leaf 8367 57168)
(.split 14 24400
(.leaf 8367 24400)
(.split 7 8365
(.leaf 8365 57170)
(.split 13 9518
(.leaf 56017 9518)
(.split 5 1326
(.leaf 56017 1326)
(.split 3 1294
(.leaf 56017 1294)
(.split 2 1286
(.leaf 56017 1286)
(.split 11 3864
(.leaf 8327 3864)
(.split 4 1816
(.leaf 8327 1816)
(.split 5 1327
(.leaf 64208 1327)
(.split 0 16209
(.leaf 49326 16209)
(.split 10 57042
(.leaf 57042 8493)
(.split 8 1282
(.leaf 56017 1282)
(.split 3 1295
(.leaf 64208 1295)
(.split 2 1287
(.leaf 64208 1287)
(.split 5 40761
(.leaf 24774 40761)
(.split 12 40729
(.leaf 24774 40729)
(.split 11 36633
(.leaf 24774 36633)
(.split 4 34585
(.leaf 24774 34585)
(.split 13 10000
(.leaf 239 10000)
(.leaf 63622 1913))))))))))))))))))))))
(.split 3 780
(.leaf 58595 780)
(.split 5 820
(.leaf 64715 820)
(.split 12 15120
(.split 13 15120
(.leaf 239 15120)
(.split 13 15124
(.leaf 1259 15124)
(.split 7 14485
(.leaf 14485 51050)
(.split 3 1294
(.leaf 49905 1294)
(.split 2 1286
(.leaf 49905 1286)
(.split 15 57208
(.leaf 8327 57208)
(.split 14 24440
(.leaf 8327 24440)
(.split 5 7992
(.leaf 8327 7992)
(.split 11 3864
(.leaf 8327 3864)
(.split 4 1816
(.leaf 8327 1816)
(.split 3 1295
(.leaf 58096 1295)
(.split 2 1287
(.leaf 58096 1287)
(.split 5 40761
(.leaf 24774 40761)
(.split 11 36633
(.leaf 24774 36633)
(.split 4 34585
(.leaf 24774 34585)
(.split 5 24377
(.leaf 41158 24377)
(.split 15 64336
(.leaf 174 64336)
(.leaf 49904 15623))))))))))))))))))
(.split 11 11024
(.split 13 11024
(.leaf 239 11024)
(.split 13 11028
(.leaf 1259 11028)
(.split 7 10389
(.leaf 10389 55146)
(.split 3 1294
(.leaf 54001 1294)
(.split 2 1286
(.leaf 54001 1286)
(.split 15 57208
(.leaf 8327 57208)
(.split 14 24440
(.leaf 8327 24440)
(.split 5 7992
(.leaf 8327 7992)
(.split 12 7960
(.leaf 8327 7960)
(.split 4 1816
(.leaf 8327 1816)
(.split 3 1295
(.leaf 62192 1295)
(.split 2 1287
(.leaf 62192 1287)
(.split 5 40761
(.leaf 24774 40761)
(.split 12 40729
(.leaf 24774 40729)
(.split 4 34585
(.leaf 24774 34585)
(.split 5 24377
(.leaf 41158 24377)
(.split 15 64336
(.leaf 174 64336)
(.leaf 54000 11527))))))))))))))))))
(.split 4 8976
(.split 13 8976
(.leaf 239 8976)
(.split 13 8980
(.leaf 1259 8980)
(.split 7 8341
(.leaf 8341 57194)
(.split 13 9518
(.leaf 56017 9518)
(.split 5 1326
(.leaf 56017 1326)
(.split 3 1294
(.leaf 56017 1294)
(.split 2 1286
(.leaf 56017 1286)
(.split 15 57208
(.leaf 8327 57208)
(.split 14 24440
(.leaf 8327 24440)
(.split 12 7960
(.leaf 8327 7960)
(.split 11 3864
(.leaf 8327 3864)
(.split 5 1327
(.leaf 64208 1327)
(.split 3 1295
(.leaf 64208 1295)
(.split 2 1287
(.leaf 64208 1287)
(.split 5 40761
(.leaf 24774 40761)
(.split 12 40729
(.leaf 24774 40729)
(.leaf 63622 1913)))))))))))))))))
(.split 2 63718
(.leaf 57542 1817)
(.split 15 64376
(.leaf 1159 64376)
(.split 14 31608
(.leaf 1159 31608)
(.split 13 15160
(.leaf 1159 15160)
(.split 1 64226
(.leaf 57538 1821)
(.split 8 8491
(.leaf 57044 8491)
(.split 7 56532
(.leaf 56532 9003)
(.split 3 50446
(.leaf 753 50446)
(.split 2 50438
(.leaf 753 50438)
(.leaf 50936 8455)))))))))))))))))))))
(.split 7 640
(.leaf 640 64895)
(.split 13 10026
(.leaf 55509 10026)
(.split 5 1834
(.leaf 55509 1834)
(.split 3 1802
(.leaf 55509 1802)
(.split 10 1794
(.leaf 55509 1794)
(.split 3 780
(.leaf 64755 780)
(.split 5 820
(.leaf 64715 820)
(.split 1 770
(.leaf 55509 770)
(.split 2 1796
(.leaf 8379 1796)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 12 7956
(.leaf 8363 7956)
(.split 11 3860
(.leaf 8363 3860)
(.split 4 1812
(.leaf 8363 1812)
(.split 10 1795
(.leaf 63740 1795)
(.split 1 771
(.leaf 63740 771)
(.split 15 55508
(.leaf 55508 10027)
(.split 10 1667
(.leaf 1154 64380)
(.split 7 8341
(.leaf 8341 57194)
(.split 13 10046
(.leaf 55489 10046)
(.split 4 1815
(.leaf 63720 1815)
(.split 2 1799
(.leaf 63720 1799)
(.split 15 57080
(.leaf 55528 10007)
(.split 13 58116
(.leaf 1275 58116)
(.split 5 7867
(.leaf 1211 64324)
(.split 12 7835
(.leaf 7323 58212)
(.split 8 1401
(.leaf 63622 1401)
(.split 13 64260
(.leaf 1275 64260)
(.split 11 3739
(.leaf 3227 62308)
(.split 3 1675
(.leaf 1163 64372)
(.split 0 57173
(.leaf 8362 57173)
(.split 10 57042
(.leaf 56530 9005)
(.leaf 9378 56157)))))))))))))))))))))))))))))))))))))
theorem ok382 : check D382 c382 = true := by decide +kernel

def D380 : List ℕ := [1032, 8457, 64739, 63687, 9225, 50319, 32898, 55892, 2194, 144, 64499, 58571, 58507, 57278, 9386, 9384]
def c380 : T := .split 8 55648 c381 c382
theorem ok380 : check D380 c380 = true :=
  split_ok D380 D381 D382 8 55648 c381 c382 (by decide +kernel) (by decide +kernel) ok381 ok382

def D378 : List ℕ := [1032, 8457, 64739, 63687, 9225, 50319, 32898, 55892, 2194, 2192, 64499, 58571, 58507, 57278, 9386, 9384]
def c378 : T := .split 9 56160 c379 c380
theorem ok378 : check D378 c378 = true :=
  split_ok D378 D379 D380 9 56160 c379 c380 (by decide +kernel) (by decide +kernel) ok379 ok380

def D376 : List ℕ := [1032, 8489, 64739, 63687, 9225, 50319, 32898, 55892, 2194, 2192, 64499, 58571, 58507, 57278, 9386, 9384]
def c376 : T := .split 1 56034 c377 c378
theorem ok376 : check D376 c376 = true :=
  split_ok D376 D377 D378 1 56034 c377 c378 (by decide +kernel) (by decide +kernel) ok377 ok378

def D364 : List ℕ := [1032, 8489, 64739, 63687, 13385, 50319, 32898, 55892, 2194, 2192, 64499, 58571, 58507, 57278, 9386, 9384]
def c364 : T := .split 4 53462 c365 c376
theorem ok364 : check D364 c364 = true :=
  split_ok D364 D365 D376 4 53462 c365 c376 (by decide +kernel) (by decide +kernel) ok365 ok376

def D356 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 2194, 2192, 64499, 58571, 58507, 57278, 9386, 9384]
def c356 : T := .split 4 49302 c357 c364
theorem ok356 : check D356 c356 = true :=
  split_ok D356 D357 D364 4 49302 c357 c364 (by decide +kernel) (by decide +kernel) ok357 ok364

def D354 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 6290, 2192, 64499, 58571, 58507, 57278, 9386, 9384]
def c354 : T := .split 8 62825 c355 c356
theorem ok354 : check D354 c354 = true :=
  split_ok D354 D355 D356 8 62825 c355 c356 (by decide +kernel) (by decide +kernel) ok355 ok356

def D352 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 6290, 6288, 64499, 58571, 58507, 57278, 9386, 9384]
def c352 : T := .split 9 63337 c353 c354
theorem ok352 : check D352 c352 = true :=
  split_ok D352 D353 D354 9 63337 c353 c354 (by decide +kernel) (by decide +kernel) ok353 ok354

def D350 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 6354, 6288, 64499, 58571, 58507, 57278, 9386, 9384]
def c350 : T := .split 8 58729 c351 c352
theorem ok350 : check D350 c350 = true :=
  split_ok D350 D351 D352 8 58729 c351 c352 (by decide +kernel) (by decide +kernel) ok351 ok352

def D348 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 6354, 6352, 64499, 58571, 58507, 57278, 9386, 9384]
def c348 : T := .split 9 59241 c349 c350
theorem ok348 : check D348 c348 = true :=
  split_ok D348 D349 D350 9 59241 c349 c350 (by decide +kernel) (by decide +kernel) ok349 ok350

def D346 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 22738, 6352, 64499, 58571, 58507, 57278, 9386, 9384]
def c346 : T := .split 8 25897 c347 c348
theorem ok346 : check D346 c346 = true :=
  split_ok D346 D347 D348 8 25897 c347 c348 (by decide +kernel) (by decide +kernel) ok347 ok348

def D344 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 32898, 55892, 22738, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c344 : T := .split 9 26409 c345 c346
theorem ok344 : check D344 c344 = true :=
  split_ok D344 D345 D346 9 26409 c345 c346 (by decide +kernel) (by decide +kernel) ok345 ok346

def D384 : List ℕ := [1032, 8193, 64739, 63687, 62667, 50319, 1032, 55892, 22738, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c384 : T :=
(.leaf 8323 8060)
theorem ok384 : check D384 c384 = true := by decide +kernel

def D386 : List ℕ := [1032, 32, 64739, 63687, 62667, 50319, 1032, 55892, 22738, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c386 : T :=
(.leaf 8355 8028)
theorem ok386 : check D386 c386 = true := by decide +kernel

def D388 : List ℕ := [1032, 264, 64739, 63687, 62667, 50319, 1032, 49152, 22738, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c388 : T :=
(.leaf 49281 16254)
theorem ok388 : check D388 c388 = true := by decide +kernel

def D390 : List ℕ := [1032, 264, 64739, 6208, 62667, 50319, 1032, 6740, 22738, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c390 : T :=
(.split 9 8008
(.leaf 8375 8008)
(.split 8 7496
(.leaf 8375 7496)
(.split 13 9012
(.leaf 7370 9012)
(.split 5 820
(.leaf 7370 820)
(.split 7 57525
(.leaf 8373 57162)
(.split 13 42286
(.leaf 23249 42286)
(.split 5 34094
(.leaf 23249 34094)
(.split 2 34054
(.leaf 23249 34054)
(.split 2 263
(.leaf 65272 263)
(.split 15 56016
(.leaf 56016 9519)
(.split 14 23248
(.leaf 23248 42287)
(.split 9 7880
(.leaf 7880 57655)
(.split 2 32902
(.leaf 134 65401)
(.split 7 7368
(.leaf 7368 58167)
(.leaf 25265 40270)))))))))))))))
theorem ok390 : check D390 c390 = true := by decide +kernel

def D392 : List ℕ := [1032, 264, 64739, 57479, 62667, 50319, 1032, 6740, 22738, 64, 64499, 58571, 58507, 57278, 9386, 9384]
def c392 : T :=
(.split 12 63639
(.leaf 63639 1896)
(.split 15 58208
(.leaf 7326 58208)
(.split 14 25440
(.leaf 7326 25440)
(.split 11 59543
(.leaf 59543 5992)
(.split 4 57495
(.leaf 57495 8040)
(.split 2 57479
(.leaf 57479 8056)
(.split 2 61607
(.leaf 12455 3928)
(.split 2 59559
(.leaf 10407 5976)
(.split 7 14521
(.leaf 14513 51014)
(.split 7 58081
(.leaf 705 56606)
(.split 10 50946
(.leaf 253 50946)
(.split 3 780
(.leaf 15603 780)
(.split 5 6964
(.leaf 58507 6964)
(.split 1 49922
(.leaf 253 49922)
(.split 2 1796
(.leaf 251 1796)
(.leaf 197 57114))))))))))))))))
theorem ok392 : check D392 c392 = true := by decide +kernel

def D394 : List ℕ := [1032, 264, 64739, 57479, 62667, 50319, 1032, 6740, 64, 22672, 64499, 58571, 58507, 57278, 9386, 9384]
def c394 : T :=
(.split 12 64151
(.leaf 63639 1384)
(.split 15 57696
(.leaf 7326 57696)
(.split 14 24928
(.leaf 7326 24928)
(.split 11 60055
(.leaf 59543 5480)
(.split 4 58007
(.leaf 57495 7528)
(.split 2 57991
(.leaf 57479 7544)
(.split 2 62119
(.leaf 12455 3416)
(.split 2 60071
(.leaf 10407 5464)
(.split 7 14521
(.leaf 14513 51014)
(.split 7 57569
(.leaf 193 57118)
(.split 10 56642
(.leaf 8893 56642)
(.split 3 268
(.leaf 9907 268)
(.split 5 6964
(.leaf 58507 6964)
(.split 1 55618
(.leaf 8893 55618)
(.split 2 1796
(.leaf 251 1796)
(.split 9 7960
(.leaf 199 7960)
(.split 15 57156
(.leaf 8379 57156)
(.split 14 24388
(.leaf 8379 24388)
(.split 6 8004
(.leaf 8379 8004)
(.split 12 65175
(.leaf 7318 8552)
(.split 11 61079
(.leaf 3222 12648)
(.split 4 59031
(.leaf 1174 14696)
(.split 10 59011
(.leaf 9859 6524)
(.split 10 59107
(.leaf 1251 6940)
(.leaf 8877 56658)))))))))))))))))))))))))
theorem ok394 : check D394 c394 = true := by decide +kernel

def D396 : List ℕ := [1032, 264, 64739, 57479, 62667, 50319, 1032, 6740, 22674, 16384, 64499, 58571, 58507, 57278, 9386, 9384]
def c396 : T :=
(.split 12 39062
(.leaf 39062 26473)
(.split 11 34966
(.leaf 34966 30569)
(.split 4 32918
(.leaf 32918 32617)
(.split 2 32902
(.leaf 32902 32633)
(.split 7 57985
(.leaf 17025 48510)
(.split 13 59178
(.leaf 6357 59178)
(.split 3 51017
(.leaf 14518 51017)
(.split 15 56176
(.leaf 8335 56176)
(.split 14 23408
(.leaf 8335 23408)
(.split 12 47254
(.leaf 14486 51049)
(.split 5 50986
(.leaf 6357 50986)
(.split 15 64320
(.leaf 191 64320)
(.split 14 31552
(.leaf 191 31552)
(.split 3 50954
(.leaf 6357 50954)
(.split 10 50946
(.leaf 6357 50946)
(.split 3 780
(.leaf 15603 780)
(.split 5 6964
(.leaf 9355 6964)
(.split 1 49922
(.leaf 6357 49922)
(.split 2 1796
(.leaf 251 1796)
(.split 12 7956
(.leaf 235 7956)
(.split 11 3860
(.leaf 235 3860)
(.split 4 1812
(.leaf 235 1812)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 6 8020
(.leaf 8363 8020)
(.split 10 59011
(.leaf 9347 7036)
(.split 10 59043
(.leaf 9379 7004)
(.split 13 9004
(.leaf 7379 9004)
(.split 0 9005
(.leaf 56530 9005)
(.split 10 51009
(.leaf 14526 51009)
(.split 12 65297
(.leaf 238 65297)
(.split 13 41134
(.leaf 8366 57169)
(.split 5 32942
(.leaf 174 65361)
(.leaf 8398 57137))))))))))))))))))))))))))))))))))
theorem ok396 : check D396 c396 = true := by decide +kernel

def D398 : List ℕ := [1032, 264, 64739, 57479, 62667, 50319, 1032, 6740, 16384, 6288, 64499, 58571, 58507, 57278, 9386, 9384]
def c398 : T :=
(.split 12 39574
(.leaf 39062 25961)
(.split 11 35478
(.leaf 34966 30057)
(.split 4 33430
(.leaf 32918 32105)
(.split 2 33414
(.leaf 32902 32121)
(.split 13 58666
(.leaf 6869 58666)
(.split 3 50505
(.leaf 15030 50505)
(.split 15 55664
(.leaf 8335 55664)
(.split 14 22896
(.leaf 8335 22896)
(.split 12 47766
(.leaf 14998 50537)
(.split 5 50474
(.leaf 6869 50474)
(.split 15 63808
(.leaf 191 63808)
(.split 14 31040
(.leaf 191 31040)
(.split 3 50442
(.leaf 6869 50442)
(.split 10 50434
(.leaf 6869 50434)
(.split 3 268
(.leaf 16115 268)
(.split 5 6964
(.leaf 9355 6964)
(.split 1 49410
(.leaf 6869 49410)
(.split 2 1796
(.leaf 251 1796)
(.split 12 7956
(.leaf 235 7956)
(.split 11 3860
(.leaf 235 3860)
(.split 4 1812
(.leaf 235 1812)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 6 8020
(.leaf 8363 8020)
(.split 10 59011
(.leaf 9859 6524)
(.split 10 59043
(.leaf 9379 7004)
(.split 13 9004
(.leaf 7379 9004)
(.split 0 9005
(.leaf 56530 9005)
(.split 10 50497
(.leaf 14526 50497)
(.split 12 64785
(.leaf 238 64785)
(.split 13 41646
(.leaf 8366 56657)
(.split 5 33454
(.leaf 174 64849)
(.leaf 8398 56625)))))))))))))))))))))))))))))))))
theorem ok398 : check D398 c398 = true := by decide +kernel

def D399 : List ℕ := [1032, 264, 64739, 57479, 62667, 50319, 1032, 6740, 6290, 6288, 64499, 58571, 58507, 57278, 9386, 9384]
def c399 : T :=
(.split 9 14184
(.split 11 59543
(.leaf 59543 5992)
(.split 13 13088
(.leaf 3294 13088)
(.split 11 51414
(.leaf 51414 14121)
(.split 15 62304
(.leaf 3230 62304)
(.split 14 29536
(.leaf 3230 29536)
(.split 4 57495
(.leaf 57495 8040)
(.split 4 49366
(.leaf 49366 16169)
(.split 2 57479
(.leaf 57479 8056)
(.split 2 59559
(.leaf 10407 5976)
(.split 2 49350
(.leaf 49350 16185)
(.split 7 10425
(.leaf 10417 55110)
(.split 7 62177
(.leaf 4801 52510)
(.split 10 50946
(.leaf 253 50946)
(.split 3 780
(.leaf 15603 780)
(.split 5 6964
(.leaf 58507 6964)
(.split 1 49922
(.leaf 253 49922)
(.split 12 7940
(.leaf 251 7940)
(.split 2 1796
(.leaf 251 1796)
(.leaf 4325 53018)))))))))))))))))))
(.split 8 13672
(.split 11 60055
(.leaf 59543 5480)
(.split 13 12576
(.leaf 3294 12576)
(.split 11 51926
(.leaf 51414 13609)
(.split 15 61792
(.leaf 3230 61792)
(.split 14 29024
(.leaf 3230 29024)
(.split 4 58007
(.leaf 57495 7528)
(.split 4 49878
(.leaf 49366 15657)
(.split 2 57991
(.leaf 57479 7544)
(.split 2 60071
(.leaf 10407 5464)
(.split 2 49862
(.leaf 49350 15673)
(.split 7 10937
(.leaf 10929 54598)
(.split 10 50946
(.leaf 4349 50946)
(.split 3 780
(.leaf 15603 780)
(.split 5 6964
(.leaf 58507 6964)
(.split 1 49922
(.leaf 4349 49922)
(.split 12 7940
(.leaf 251 7940)
(.split 2 1796
(.leaf 251 1796)
(.leaf 4293 53018))))))))))))))))))
(.split 4 57495
(.split 9 8040
(.leaf 57495 8040)
(.split 8 7528
(.leaf 57495 7528)
(.split 2 57479
(.split 9 8056
(.leaf 57479 8056)
(.split 8 7544
(.leaf 57479 7544)
(.split 7 640
(.leaf 640 64895)
(.split 13 59178
(.leaf 6357 59178)
(.split 5 50986
(.leaf 6357 50986)
(.split 3 50954
(.leaf 6357 50954)
(.split 10 50946
(.leaf 6357 50946)
(.split 3 780
(.leaf 15603 780)
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 5 6964
(.leaf 9355 6964)
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 1 49922
(.leaf 6357 49922)
(.split 12 7956
(.leaf 235 7956)
(.split 11 3860
(.leaf 235 3860)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 6 8020
(.leaf 8363 8020)
(.split 10 59011
(.leaf 9347 7036)
(.split 10 59027
(.leaf 58515 7020)
(.split 10 59043
(.leaf 9379 7004)
(.split 13 9020
(.leaf 7363 9020)
(.split 0 9021
(.leaf 56514 9021)
(.split 2 59141
(.leaf 250 59141)
(.split 12 65301
(.leaf 234 65301)
(.split 11 61205
(.leaf 234 61205)
(.split 4 59157
(.leaf 234 59157)
(.split 13 58026
(.leaf 8362 57173)
(.split 3 50891
(.leaf 1163 15156)
(.leaf 14474 51061)))))))))))))))))))))))))))))))
(.split 2 57511
(.split 9 8024
(.leaf 8359 8024)
(.split 8 7512
(.leaf 8359 7512)
(.split 13 8996
(.leaf 7386 8996)
(.split 5 804
(.leaf 7386 804)
(.split 7 57509
(.leaf 8357 57178)
(.leaf 7896 57639))))))
(.split 7 8889
(.leaf 8881 56646)
(.split 10 50946
(.leaf 6365 50946)
(.split 3 780
(.leaf 15603 780)
(.split 5 6964
(.leaf 58507 6964)
(.split 1 49922
(.leaf 6365 49922)
(.split 2 1796
(.leaf 251 1796)
(.split 9 10041
(.leaf 55494 10041)
(.split 8 9529
(.leaf 55494 9529)
(.split 15 57156
(.leaf 8379 57156)
(.split 14 24388
(.leaf 8379 24388)
(.split 6 8004
(.leaf 8379 8004)
(.split 10 59011
(.leaf 9347 7036)
(.split 10 59027
(.leaf 58515 7020)
(.split 10 59043
(.leaf 9379 7004)
(.split 13 9020
(.leaf 7363 9020)
(.split 5 828
(.leaf 7363 828)
(.split 0 9021
(.leaf 56514 9021)
(.split 13 58042
(.leaf 57530 8005)
(.split 5 49850
(.leaf 49338 16197)
(.split 15 64324
(.leaf 1211 64324)
(.split 14 31556
(.leaf 1211 31556)
(.split 4 49818
(.leaf 49306 16229)
(.leaf 234 59157)))))))))))))))))))))))))))
(.split 7 59553
(.leaf 10401 55134)
(.split 9 11040
(.split 13 11040
(.leaf 5342 11040)
(.split 4 53462
(.leaf 53462 12073)
(.split 15 64352
(.leaf 1182 64352)
(.split 14 31584
(.leaf 1182 31584)
(.split 13 15136
(.leaf 1182 15136)
(.split 2 57479
(.leaf 57479 8056)
(.split 2 57511
(.leaf 8359 8024)
(.split 2 53446
(.leaf 53446 12089)
(.split 7 8377
(.leaf 8369 57158)
(.split 7 64225
(.leaf 6849 50462)
(.split 10 50946
(.leaf 253 50946)
(.split 3 780
(.leaf 15603 780)
(.split 5 6964
(.leaf 58507 6964)
(.split 1 49922
(.leaf 253 49922)
(.split 12 7940
(.leaf 251 7940)
(.split 11 3844
(.leaf 251 3844)
(.split 2 1796
(.leaf 251 1796)
(.leaf 2277 50970))))))))))))))))))
(.split 8 10528
(.split 13 10528
(.leaf 5342 10528)
(.split 4 53974
(.leaf 53462 11561)
(.split 15 63840
(.leaf 1182 63840)
(.split 14 31072
(.leaf 1182 31072)
(.split 13 14624
(.leaf 1182 14624)
(.split 2 57991
(.leaf 57479 7544)
(.split 2 58023
(.leaf 8359 7512)
(.split 2 53958
(.leaf 53446 11577)
(.split 1 59683
(.leaf 5852 59683)
(.split 12 7940
(.leaf 251 7940)
(.split 11 3844
(.leaf 251 3844)
(.split 2 1796
(.leaf 251 1796)
(.split 9 1816
(.leaf 2279 1816)
(.split 13 15140
(.leaf 1178 15140)
(.split 5 6948
(.leaf 1178 6948)
(.split 15 57156
(.leaf 8379 57156)
(.split 14 24388
(.leaf 8379 24388)
(.split 6 8004
(.leaf 8379 8004)
(.split 4 59031
(.leaf 1174 14696)
(.split 10 65251
(.leaf 65251 284)
(.split 5 7472
(.leaf 57487 7472)
(.split 0 65381
(.leaf 154 65381)
(.split 10 57042
(.leaf 56530 9005)
(.leaf 4828 60707))))))))))))))))))))))))
(.split 4 792
(.split 9 792
(.leaf 64743 792)
(.split 8 280
(.leaf 64743 280)
(.split 10 65251
(.leaf 65251 284)
(.split 7 8365
(.leaf 8365 57170)
(.split 3 50446
(.leaf 4849 50446)
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 5 6964
(.leaf 9355 6964)
(.split 2 50438
(.leaf 4849 50438)
(.split 2 263
(.leaf 63224 263)
(.split 2 57607
(.leaf 5880 57607)
(.split 13 58670
(.leaf 6865 58670)
(.split 5 50478
(.leaf 6865 50478)
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 2 8487
(.leaf 57048 8487)
(.split 15 56016
(.leaf 56016 9519)
(.split 14 23248
(.leaf 23248 42287)
(.split 2 10535
(.leaf 55000 10535)
(.split 7 64225
(.leaf 4801 50462)
(.split 10 50946
(.leaf 241 50946)
(.split 13 9004
(.leaf 7379 9004)
(.split 0 9005
(.leaf 56530 9005)
(.split 1 49922
(.leaf 241 49922)
(.split 2 65381
(.leaf 154 65381)
(.split 12 7956
(.leaf 235 7956)
(.split 11 3860
(.leaf 235 3860)
(.split 12 16149
(.leaf 49386 16149)
(.split 11 12053
(.leaf 49386 12053)
(.split 15 57172
(.leaf 8363 57172)
(.split 3 64332
(.leaf 1203 64332)
(.split 13 15156
(.leaf 1163 15156)
(.leaf 8362 57173)))))))))))))))))))))))))))))))))
(.split 2 57479
(.split 9 8056
(.leaf 57479 8056)
(.split 8 7544
(.leaf 57479 7544)
(.split 7 640
(.leaf 640 64895)
(.split 3 50954
(.leaf 4341 50954)
(.split 10 50946
(.leaf 4341 50946)
(.split 3 780
(.leaf 15603 780)
(.split 15 56180
(.leaf 9355 56180)
(.split 14 23412
(.leaf 9355 23412)
(.split 5 6964
(.leaf 9355 6964)
(.split 1 49922
(.leaf 4341 49922)
(.split 12 7956
(.leaf 235 7956)
(.split 11 3860
(.leaf 235 3860)
(.split 4 1812
(.leaf 235 1812)
(.split 15 57172
(.leaf 8363 57172)
(.split 14 24404
(.leaf 8363 24404)
(.split 6 8020
(.leaf 8363 8020)
(.split 10 59011
(.leaf 9347 7036)
(.split 10 59043
(.leaf 9379 7004)
(.split 13 9004
(.leaf 7379 9004)
(.split 5 812
(.leaf 7379 812)
(.split 0 9005
(.leaf 56530 9005)
(.split 10 61091
(.leaf 11427 4956)
(.split 13 11052
(.leaf 5331 11052)
(.split 2 59141
(.leaf 250 59141)
(.split 12 65301
(.leaf 234 65301)
(.split 11 61205
(.leaf 234 61205)
(.split 13 58026
(.leaf 57514 8021)
(.split 5 49834
(.leaf 49322 16213)
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 5 7988
(.leaf 8331 7988)
(.split 3 51915
(.leaf 139 16180)
(.leaf 8394 57141)))))))))))))))))))))))))))))))))
(.split 2 57511
(.split 9 8024
(.leaf 8359 8024)
(.split 8 7512
(.leaf 8359 7512)
(.split 13 8996
(.leaf 7386 8996)
(.split 5 804
(.leaf 7386 804)
(.split 13 11044
(.leaf 5338 11044)
(.split 7 57509
(.leaf 8357 57178)
(.leaf 7896 57639)))))))
(.split 7 8889
(.leaf 8881 56646)
(.split 10 50946
(.leaf 4349 50946)
(.split 3 780
(.leaf 15603 780)
(.split 5 6964
(.leaf 58507 6964)
(.split 1 49922
(.leaf 4349 49922)
(.split 2 1796
(.leaf 251 1796)
(.split 9 10041
(.leaf 55494 10041)
(.split 8 9529
(.leaf 55494 9529)
(.split 15 57156
(.leaf 8379 57156)
(.split 14 24388
(.leaf 8379 24388)
(.split 6 8004
(.leaf 8379 8004)
(.split 10 59011
(.leaf 9347 7036)
(.split 10 59043
(.leaf 9379 7004)
(.split 13 9004
(.leaf 7379 9004)
(.split 5 812
(.leaf 7379 812)
(.split 0 9005
(.leaf 56530 9005)
(.split 13 58042
(.leaf 57530 8005)
(.split 5 49850
(.leaf 49338 16197)
(.split 15 64324
(.leaf 1211 64324)
(.split 14 31556
(.leaf 1211 31556)
(.split 12 65301
(.leaf 234 65301)
(.split 2 59237
(.leaf 6298 59237)
(.split 4 49882
(.leaf 218 65317)
(.split 11 61205
(.leaf 234 61205)
(.split 2 63269
(.leaf 2266 63269)
(.split 15 60260
(.leaf 5274 60260)
(.split 14 27492
(.leaf 5274 27492)
(.split 13 11044
(.leaf 5274 11044)
(.split 4 53914
(.leaf 4250 61285)
(.leaf 234 59157)))))))))))))))))))))))))))))))))))))))
theorem ok399 : check D399 c399 = true := by decide +kernel

def D397 : List ℕ := [1032, 264, 64739, 57479, 62667, 50319, 1032, 6740, 22674, 6288, 64499, 58571, 58507, 57278, 9386, 9384]
def c397 : T := .split 8 58729 c398 c399
theorem ok397 : check D397 c397 = true :=
  split_ok D397 D398 D399 8 58729 c398 c399 (by decide +kernel) (by decide +kernel) ok398 ok399

def D395 : List ℕ := [1032, 264, 64739, 57479, 62667, 50319, 1032, 6740, 22674, 22672, 64499, 58571, 58507, 57278, 9386, 9384]
def c395 : T := .split 9 59241 c396 c397
theorem ok395 : check D395 c395 = true :=
  split_ok D395 D396 D397 9 59241 c396 c397 (by decide +kernel) (by decide +kernel) ok396 ok397

def D393 : List ℕ := [1032, 264, 64739, 57479, 62667, 50319, 1032, 6740, 22738, 22672, 64499, 58571, 58507, 57278, 9386, 9384]
def c393 : T := .split 8 9576 c394 c395
theorem ok393 : check D393 c393 = true :=
  split_ok D393 D394 D395 8 9576 c394 c395 (by decide +kernel) (by decide +kernel) ok394 ok395

def D391 : List ℕ := [1032, 264, 64739, 57479, 62667, 50319, 1032, 6740, 22738, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c391 : T := .split 9 10088 c392 c393
theorem ok391 : check D391 c391 = true :=
  split_ok D391 D392 D393 9 10088 c392 c393 (by decide +kernel) (by decide +kernel) ok392 ok393

def D389 : List ℕ := [1032, 264, 64739, 63687, 62667, 50319, 1032, 6740, 22738, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c389 : T := .split 3 8008 c390 c391
theorem ok389 : check D389 c389 = true :=
  split_ok D389 D390 D391 3 8008 c390 c391 (by decide +kernel) (by decide +kernel) ok390 ok391

def D387 : List ℕ := [1032, 264, 64739, 63687, 62667, 50319, 1032, 55892, 22738, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c387 : T := .split 7 57473 c388 c389
theorem ok387 : check D387 c387 = true :=
  split_ok D387 D388 D389 7 57473 c388 c389 (by decide +kernel) (by decide +kernel) ok388 ok389

def D385 : List ℕ := [1032, 296, 64739, 63687, 62667, 50319, 1032, 55892, 22738, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c385 : T := .split 1 58019 c386 c387
theorem ok385 : check D385 c385 = true :=
  split_ok D385 D386 D387 1 58019 c386 c387 (by decide +kernel) (by decide +kernel) ok386 ok387

def D383 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 1032, 55892, 22738, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c383 : T := .split 1 57987 c384 c385
theorem ok383 : check D383 c383 = true :=
  split_ok D383 D384 D385 1 57987 c384 c385 (by decide +kernel) (by decide +kernel) ok384 ok385

def D343 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 33930, 55892, 22738, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c343 : T := .split 6 39126 c344 c383
theorem ok343 : check D343 c343 = true :=
  split_ok D343 D344 D383 6 39126 c344 c383 (by decide +kernel) (by decide +kernel) ok344 ok383

def D341 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 33930, 55892, 55506, 22736, 64499, 58571, 58507, 57278, 9386, 9384]
def c341 : T := .split 8 42281 c342 c343
theorem ok341 : check D341 c341 = true :=
  split_ok D341 D342 D343 8 42281 c342 c343 (by decide +kernel) (by decide +kernel) ok342 ok343

def D339 : List ℕ := [1032, 8489, 64739, 63687, 62667, 50319, 33930, 55892, 55506, 55504, 64499, 58571, 58507, 57278, 9386, 9384]
def c339 : T := .split 9 42793 c340 c341
theorem ok339 : check D339 c339 = true :=
  split_ok D339 D340 D341 9 42793 c340 c341 (by decide +kernel) (by decide +kernel) ok340 ok341

def D337 : List ℕ := [1032, 14713, 64739, 63687, 62667, 50319, 33930, 55892, 55506, 55504, 64499, 58571, 58507, 57278, 9386, 9384]
def c337 : T := .split 1 56018 c338 c339
theorem ok337 : check D337 c337 = true :=
  split_ok D337 D338 D339 1 56018 c338 c339 (by decide +kernel) (by decide +kernel) ok338 ok339

def D335 : List ℕ := [1032, 14713, 64739, 63687, 62667, 50319, 33930, 55892, 55507, 55504, 64499, 58571, 58507, 57278, 9386, 9384]
def c335 : T := .split 8 9513 c336 c337
theorem ok335 : check D335 c335 = true :=
  split_ok D335 D336 D337 8 9513 c336 c337 (by decide +kernel) (by decide +kernel) ok336 ok337

def D333 : List ℕ := [1032, 14713, 64739, 63687, 62667, 50319, 33930, 55892, 55507, 55505, 64499, 58571, 58507, 57278, 9386, 9384]
def c333 : T := .split 9 10025 c334 c335
theorem ok333 : check D333 c333 = true :=
  split_ok D333 D334 D335 9 10025 c334 c335 (by decide +kernel) (by decide +kernel) ok334 ok335

def D400 : List ℕ := [6228, 14713, 64739, 63687, 62667, 50319, 33930, 55892, 55507, 55505, 64499, 58571, 58507, 57278, 9386, 9384]
def c400 : T :=
(.split 13 59050
(.leaf 59050 6485)
(.split 12 15124
(.leaf 1259 15124)
(.split 5 50858
(.leaf 50346 15189)
(.split 3 50891
(.leaf 50379 15156)
(.split 10 50883
(.leaf 50883 14652)
(.split 1 49859
(.leaf 195 16188)
(.split 7 49345
(.leaf 49345 16190)
(.split 9 64320
(.split 15 64320
(.leaf 191 64320)
(.split 10 57152
(.split 15 57152
(.leaf 8383 57152)
(.split 7 8381
(.leaf 8373 57154)
(.split 13 9534
(.leaf 56001 9534)
(.split 5 1342
(.leaf 56001 1342)
(.split 14 31572
(.leaf 1195 31572)
(.split 4 1310
(.leaf 56001 1310)
(.split 3 1294
(.leaf 56001 1294)
(.split 15 65352
(.leaf 183 65352)
(.split 0 821
(.leaf 64714 821)
(.split 4 1182
(.leaf 158 65377)
(.split 2 1158
(.leaf 1158 64377)
(.split 4 9503
(.leaf 56032 9503)
(.split 3 9487
(.leaf 56032 9487)
(.split 2 9479
(.leaf 56032 9479)
(.split 15 56000
(.leaf 56000 9535)
(.split 12 16011
(.leaf 7307 58228)
(.split 0 9077
(.leaf 56458 9077)
(.split 12 47893
(.leaf 17642 47893)
(.leaf 34026 31509)))))))))))))))))))
(.split 3 780
(.leaf 9395 780)
(.split 15 65352
(.leaf 183 65352)
(.split 5 820
(.leaf 15563 820)
(.split 14 31572
(.leaf 1195 31572)
(.split 0 821
(.leaf 64714 821)
(.split 13 9406
(.leaf 8382 56129)
(.split 4 1182
(.leaf 1182 64353)
(.split 2 1158
(.leaf 1158 64377)
(.split 7 181
(.leaf 181 65354)
(.split 13 9534
(.leaf 56001 9534)
(.split 4 9503
(.leaf 56032 9503)
(.split 3 9487
(.leaf 56032 9487)
(.split 14 23372
(.leaf 9395 23372)
(.split 6 6988
(.leaf 9395 6988)
(.split 12 6924
(.leaf 9395 6924)
(.split 2 9479
(.leaf 56032 9479)
(.split 15 56000
(.leaf 56000 9535)
(.split 12 16011
(.leaf 7307 58228)
(.split 0 9077
(.leaf 56458 9077)
(.split 12 47893
(.leaf 17642 47893)
(.leaf 34026 31509)))))))))))))))))))))))
(.split 8 63808
(.split 15 63808
(.leaf 191 63808)
(.split 10 56640
(.split 15 56640
(.leaf 8383 56640)
(.split 7 8381
(.leaf 8373 57154)
(.split 3 50446
(.leaf 6897 50446)
(.split 15 64840
(.leaf 183 64840)
(.split 5 820
(.leaf 15563 820)
(.split 14 31572
(.leaf 1195 31572)
(.split 0 821
(.leaf 64714 821)
(.split 13 9918
(.leaf 8382 56641)
(.split 4 1694
(.leaf 1182 63841)
(.split 2 1670
(.leaf 1158 63865)
(.split 3 58702
(.leaf 6833 58702)
(.split 13 9012
(.leaf 7371 9012)
(.split 2 58694
(.leaf 6833 58694)
(.split 4 50842
(.leaf 50330 15205)
(.split 12 14993
(.leaf 6801 58734)
(.split 0 9077
(.leaf 56458 9077)
(.split 4 59098
(.leaf 58586 6949)
(.split 12 47893
(.leaf 17642 47893)
(.split 12 31509
(.leaf 34026 31509)
(.split 15 58228
(.leaf 7306 58228)
(.split 14 25460
(.leaf 7306 25460)
(.split 1 58050
(.leaf 57538 7997)
(.split 9 56016
(.leaf 56016 9519)
(.split 12 16129
(.leaf 49406 16129)
(.split 12 16137
(.leaf 49398 16137)
(.split 7 8893
(.leaf 8893 56642)
(.leaf 55488 10047)))))))))))))))))))))))))))
(.split 3 780
(.leaf 9395 780)
(.split 15 64840
(.leaf 183 64840)
(.split 5 820
(.leaf 15563 820)
(.split 14 31572
(.leaf 1195 31572)
(.split 0 821
(.leaf 64714 821)
(.split 13 9918
(.leaf 8382 55617)
(.split 4 1694
(.leaf 1182 63841)
(.split 2 1670
(.leaf 1158 63865)
(.split 7 181
(.leaf 181 65354)
(.split 3 58702
(.leaf 6833 58702)
(.split 13 9012
(.leaf 7371 9012)
(.split 14 23372
(.leaf 9395 23372)
(.split 6 6988
(.leaf 9395 6988)
(.split 12 6924
(.leaf 9395 6924)
(.split 2 58694
(.leaf 6833 58694)
(.split 4 50842
(.leaf 50330 15205)
(.split 12 14993
(.leaf 6801 58734)
(.split 0 9077
(.leaf 56458 9077)
(.split 4 59098
(.leaf 58586 6949)
(.split 12 47893
(.leaf 17642 47893)
(.split 12 31509
(.leaf 34026 31509)
(.split 15 58228
(.leaf 7306 58228)
(.split 14 25460
(.leaf 7306 25460)
(.split 10 59074
(.leaf 25794 39741)
(.split 1 58050
(.leaf 57538 7997)
(.split 9 56016
(.leaf 56016 9519)
(.split 12 16137
(.leaf 49398 16137)
(.split 7 8885
(.leaf 8885 56650)
(.leaf 55488 10047)))))))))))))))))))))))))))))))
(.split 9 64336
(.split 15 64336
(.leaf 175 64336)
(.split 14 31568
(.leaf 175 31568)
(.split 4 792
(.leaf 64743 792)
(.split 10 7952
(.split 12 7952
(.leaf 239 7952)
(.split 15 57168
(.leaf 8367 57168)
(.split 14 24400
(.leaf 8367 24400)
(.split 6 8016
(.leaf 8367 8016)
(.split 7 8365
(.leaf 8365 57170)
(.split 3 50446
(.leaf 6897 50446)
(.split 5 820
(.leaf 15563 820)
(.split 0 817
(.leaf 63694 817)
(.split 0 821
(.leaf 64714 821)
(.split 13 58542
(.leaf 8366 57169)
(.split 2 50375
(.leaf 50375 15160)
(.split 4 1816
(.leaf 14503 1816)
(.split 4 50842
(.leaf 50330 15205)
(.split 2 9479
(.leaf 56056 9479)
(.split 3 58702
(.leaf 6833 58702)
(.split 13 9008
(.leaf 6351 9008)
(.split 4 50907
(.leaf 1243 15140)
(.split 15 56016
(.leaf 56016 9519)
(.split 1 8835
(.leaf 8323 57212)
(.split 14 23248
(.leaf 23248 42287)
(.split 6 6864
(.leaf 6864 58671)
(.split 12 14993
(.leaf 6801 58734)
(.split 0 9073
(.leaf 55438 9073)
(.split 12 48913
(.leaf 16622 48913)
(.split 12 32529
(.leaf 33006 32529)
(.split 15 58224
(.leaf 6286 58224)
(.split 14 25456
(.leaf 6286 25456)
(.split 4 59224
(.leaf 6311 59224)
(.split 2 9383
(.leaf 8359 57176)
(.split 12 15495
(.leaf 6278 59256)
(.split 8 15625
(.leaf 49398 15625)
(.split 2 60647
(.leaf 2279 55064)
(.split 11 53016
(.leaf 4327 53016)
(.split 11 53080
(.leaf 12455 53080)
(.split 11 61272
(.leaf 4263 61272)
(.split 13 61240
(.leaf 4295 61240)
(.leaf 3227 13092)))))))))))))))))))))))))))))))))))))
(.split 15 56156
(.leaf 9379 56156)
(.split 14 23388
(.leaf 9379 23388)
(.split 6 7004
(.leaf 9379 7004)
(.split 12 6940
(.leaf 9379 6940)
(.split 11 2844
(.leaf 9379 2844)
(.split 3 780
(.leaf 9379 780)
(.split 5 820
(.leaf 15563 820)
(.split 0 817
(.leaf 63694 817)
(.split 0 821
(.leaf 64714 821)
(.split 13 58542
(.leaf 8366 56145)
(.split 2 50375
(.leaf 50375 15160)
(.split 4 1816
(.leaf 14503 1816)
(.split 4 50842
(.leaf 50330 15205)
(.split 7 181
(.leaf 181 65354)
(.split 2 8455
(.leaf 57080 8455)
(.split 3 58702
(.leaf 6833 58702)
(.split 13 10032
(.leaf 6351 10032)
(.split 4 50907
(.leaf 1243 15140)
(.split 15 56016
(.leaf 56016 9519)
(.split 12 6287
(.leaf 6287 59248)
(.split 0 9073
(.leaf 56462 9073)
(.split 12 47889
(.leaf 17646 47889)
(.split 12 31505
(.leaf 34030 31505)
(.split 10 16144
(.leaf 239 16144)
(.split 15 58224
(.leaf 7310 58224)
(.split 14 25456
(.leaf 7310 25456)
(.split 8 15625
(.leaf 49398 15625)
(.split 4 59224
(.leaf 6311 59224)
(.split 2 57575
(.leaf 231 65304)
(.split 2 59623
(.leaf 2279 55064)
(.split 11 53016
(.leaf 4327 53016)
(.split 11 53080
(.leaf 12455 53080)
(.split 3 10383
(.leaf 10383 55152)
(.split 13 61232
(.leaf 4303 61232)
(.split 0 12081
(.leaf 53454 12081)
(.split 11 61272
(.leaf 4263 61272)
(.leaf 3227 13092)))))))))))))))))))))))))))))))))))))))))
(.split 7 8833
(.leaf 641 64894)
(.split 10 50946
(.leaf 6389 50946)
(.split 3 780
(.leaf 15539 780)
(.split 5 820
(.leaf 15563 820)
(.split 15 64340
(.leaf 1195 64340)
(.split 14 31572
(.leaf 1195 31572)
(.split 0 821
(.leaf 64714 821)
(.split 1 49922
(.leaf 6389 49922)
(.split 2 1796
(.leaf 14523 1796)
(.split 1 8963
(.leaf 56572 8963)
(.split 3 59210
(.leaf 6325 59210)
(.split 13 9012
(.leaf 7371 9012)
(.split 10 59202
(.leaf 6325 59202)
(.split 15 55508
(.leaf 55508 10027)
(.split 14 22740
(.leaf 22740 42795)
(.split 6 6356
(.leaf 6356 59179)
(.split 12 47253
(.leaf 39061 26474)
(.split 0 9077
(.leaf 56458 9077)
(.split 12 31509
(.leaf 34026 31509)
(.split 15 58228
(.leaf 7306 58228)
(.split 14 25460
(.leaf 7306 25460)
(.split 1 8883
(.leaf 8371 57164)
(.split 4 1812
(.leaf 6379 1812)
(.split 7 57589
(.leaf 245 65290)
(.leaf 56520 9015)))))))))))))))))))))))))))))))))))
theorem ok400 : check D400 c400 = true := by decide +kernel

def D332 : List ℕ := [7260, 14713, 64739, 63687, 62667, 50319, 33930, 55892, 55507, 55505, 64499, 58571, 58507, 57278, 9386, 9384]
def c332 : T := .split 0 10025 c333 c400
theorem ok332 : check D332 c332 = true :=
  split_ok D332 D333 D400 0 10025 c333 c400 (by decide +kernel) (by decide +kernel) ok333 ok400

def D330 : List ℕ := [7260, 14713, 64739, 63687, 62667, 50319, 33930, 55892, 55515, 55505, 64499, 58571, 58507, 57278, 9386, 9384]
def c330 : T := .split 8 9512 c331 c332
theorem ok330 : check D330 c330 = true :=
  split_ok D330 D331 D332 8 9512 c331 c332 (by decide +kernel) (by decide +kernel) ok331 ok332

def D328 : List ℕ := [7260, 14713, 64739, 63687, 62667, 50319, 33930, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c328 : T := .split 9 10024 c329 c330
theorem ok328 : check D328 c328 = true :=
  split_ok D328 D329 D330 9 10024 c329 c330 (by decide +kernel) (by decide +kernel) ok329 ok330

def D326 : List ℕ := [7260, 14713, 64739, 63687, 62667, 50335, 33930, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c326 : T := .split 5 816 c327 c328
theorem ok326 : check D326 c326 = true :=
  split_ok D326 D327 D328 5 816 c327 c328 (by decide +kernel) (by decide +kernel) ok327 ok328

def D324 : List ℕ := [7260, 14713, 64739, 65479, 62667, 50335, 33930, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c324 : T := .split 3 1800 c325 c326
theorem ok324 : check D324 c324 = true :=
  split_ok D324 D325 D326 3 1800 c325 c326 (by decide +kernel) (by decide +kernel) ok325 ok326

def D322 : List ℕ := [7260, 14713, 64739, 65479, 62667, 52383, 33930, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c322 : T := .split 5 2848 c323 c324
theorem ok322 : check D322 c322 = true :=
  split_ok D322 D323 D324 5 2848 c323 c324 (by decide +kernel) (by decide +kernel) ok323 ok324

def D320 : List ℕ := [7260, 14713, 64739, 65479, 62667, 52383, 42122, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c320 : T := .split 6 13120 c321 c322
theorem ok320 : check D320 c320 = true :=
  split_ok D320 D321 D322 6 13120 c321 c322 (by decide +kernel) (by decide +kernel) ok321 ok322

def D292 : List ℕ := [7260, 14713, 64739, 65479, 62667, 57247, 42122, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c292 : T := .split 5 4896 c293 c320
theorem ok292 : check D292 c292 = true :=
  split_ok D292 D293 D320 5 4896 c293 c320 (by decide +kernel) (by decide +kernel) ok293 ok320

def D272 : List ℕ := [7260, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c272 : T := .split 6 864 c273 c292
theorem ok272 : check D272 c272 = true :=
  split_ok D272 D273 D292 6 864 c273 c292 (by decide +kernel) (by decide +kernel) ok273 ok292

def D244 : List ℕ := [7292, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 55515, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c244 : T := .split 0 8993 c245 c272
theorem ok244 : check D244 c244 = true :=
  split_ok D244 D245 D272 0 8993 c245 c272 (by decide +kernel) (by decide +kernel) ok245 ok272

def D242 : List ℕ := [7292, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55513, 64499, 58571, 58507, 57278, 9386, 9384]
def c242 : T := .split 8 8480 c243 c244
theorem ok242 : check D242 c242 = true :=
  split_ok D242 D243 D244 8 8480 c243 c244 (by decide +kernel) (by decide +kernel) ok243 ok244

def D240 : List ℕ := [7292, 14713, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c240 : T := .split 9 8992 c241 c242
theorem ok240 : check D240 c240 = true :=
  split_ok D240 D241 D242 9 8992 c241 c242 (by decide +kernel) (by decide +kernel) ok241 ok242

def D238 : List ℕ := [7292, 31097, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c238 : T := .split 1 49794 c239 c240
theorem ok238 : check D238 c238 = true :=
  split_ok D238 D239 D240 1 49794 c239 c240 (by decide +kernel) (by decide +kernel) ok239 ok240

def D158 : List ℕ := [23676, 31097, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c158 : T := .split 0 17153 c159 c238
theorem ok158 : check D158 c158 = true :=
  split_ok D158 D159 D238 0 17153 c159 c238 (by decide +kernel) (by decide +kernel) ok159 ok238

def D156 : List ℕ := [23676, 63865, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c156 : T := .split 1 33410 c157 c158
theorem ok156 : check D156 c156 = true :=
  split_ok D156 D157 D158 1 33410 c157 c158 (by decide +kernel) (by decide +kernel) ok157 ok158

def D34 : List ℕ := [56444, 63865, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c34 : T := .split 0 33537 c35 c156
theorem ok34 : check D34 c34 = true :=
  split_ok D34 D35 D156 0 33537 c35 c156 (by decide +kernel) (by decide +kernel) ok35 ok156

def D32 : List ℕ := [56444, 64377, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c32 : T := .split 1 642 c33 c34
theorem ok32 : check D32 c32 = true :=
  split_ok D32 D33 D34 1 642 c33 c34 (by decide +kernel) (by decide +kernel) ok33 ok34

def D30 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 55892, 55547, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c30 : T := .split 0 8961 c31 c32
theorem ok30 : check D30 c30 = true :=
  split_ok D30 D31 D32 0 8961 c31 c32 (by decide +kernel) (by decide +kernel) ok31 ok32

def D28 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 55892, 63739, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c28 : T := .split 8 8448 c29 c30
theorem ok28 : check D28 c28 = true :=
  split_ok D28 D29 D30 8 8448 c29 c30 (by decide +kernel) (by decide +kernel) ok29 ok30

def D26 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 55892, 64763, 55545, 64499, 58571, 58507, 57278, 9386, 9384]
def c26 : T := .split 8 1280 c27 c28
theorem ok26 : check D26 c26 = true :=
  split_ok D26 D27 D28 8 1280 c27 c28 (by decide +kernel) (by decide +kernel) ok27 ok28

def D24 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 55892, 64763, 63737, 64499, 58571, 58507, 57278, 9386, 9384]
def c24 : T := .split 9 8960 c25 c26
theorem ok24 : check D24 c24 = true :=
  split_ok D24 D25 D26 9 8960 c25 c26 (by decide +kernel) (by decide +kernel) ok25 ok26

def D22 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 55892, 64763, 64761, 64499, 58571, 58507, 57278, 9386, 9384]
def c22 : T := .split 9 1792 c23 c24
theorem ok22 : check D22 c22 = true :=
  split_ok D22 D23 D24 9 1792 c23 c24 (by decide +kernel) (by decide +kernel) ok23 ok24

def D20 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 56956, 64763, 64761, 64499, 58571, 58507, 57278, 9386, 9384]
def c20 : T := .split 7 9385 c21 c22
theorem ok20 : check D20 c20 = true :=
  split_ok D20 D21 D22 7 9385 c21 c22 (by decide +kernel) (by decide +kernel) ok21 ok22

def D18 : List ℕ := [65404, 64377, 64739, 65479, 62667, 57247, 42154, 65149, 64763, 64761, 64499, 58571, 58507, 57278, 9386, 9384]
def c18 : T := .split 7 8321 c19 c20
theorem ok18 : check D18 c18 = true :=
  split_ok D18 D19 D20 7 8321 c19 c20 (by decide +kernel) (by decide +kernel) ok19 ok20

def D16 : List ℕ := [65404, 64505, 64739, 65479, 62667, 57247, 42154, 65149, 64763, 64761, 64499, 58571, 58507, 57278, 9386, 9384]
def c16 : T := .split 1 130 c17 c18
theorem ok16 : check D16 c16 = true :=
  split_ok D16 D17 D18 1 130 c17 c18 (by decide +kernel) (by decide +kernel) ok17 ok18

def D14 : List ℕ := [65404, 64505, 64739, 65479, 62667, 57247, 49086, 65149, 64763, 64761, 64499, 58571, 58507, 57278, 9386, 9384]
def c14 : T := .split 6 6996 c15 c16
theorem ok14 : check D14 c14 = true :=
  split_ok D14 D15 D16 6 6996 c15 c16 (by decide +kernel) (by decide +kernel) ok15 ok16

def D12 : List ℕ := [65404, 64505, 64739, 65479, 62667, 57247, 49086, 65149, 64763, 64761, 64499, 58571, 58507, 57278, 16382, 9384]
def c12 : T := .split 14 23380 c13 c14
theorem ok12 : check D12 c12 = true :=
  split_ok D12 D13 D14 14 23380 c13 c14 (by decide +kernel) (by decide +kernel) ok13 ok14

def D10 : List ℕ := [65404, 64505, 64739, 65479, 62667, 57247, 49086, 65149, 64763, 64761, 64499, 58571, 58507, 57278, 16382, 32764]
def c10 : T := .split 15 56148 c11 c12
theorem ok10 : check D10 c10 = true :=
  split_ok D10 D11 D12 15 56148 c11 c12 (by decide +kernel) (by decide +kernel) ok11 ok12

def D8 : List ℕ := [65404, 64505, 64739, 65479, 63439, 57247, 49086, 65149, 64763, 64761, 64499, 58571, 58507, 57278, 16382, 32764]
def c8 : T := .split 4 788 c9 c10
theorem ok8 : check D8 c8 = true :=
  split_ok D8 D9 D10 4 788 c9 c10 (by decide +kernel) (by decide +kernel) ok9 ok10

def D6 : List ℕ := [65404, 64505, 64739, 65479, 63439, 57247, 49086, 65149, 64763, 64761, 64499, 59359, 58507, 57278, 16382, 32764]
def c6 : T := .split 11 2836 c7 c8
theorem ok6 : check D6 c6 = true :=
  split_ok D6 D7 D8 11 2836 c7 c8 (by decide +kernel) (by decide +kernel) ok7 ok8

def D4 : List ℕ := [65404, 64505, 64739, 65479, 63439, 57247, 49086, 65149, 64763, 64761, 64499, 59359, 61343, 57278, 16382, 32764]
def c4 : T := .split 12 6932 c5 c6
theorem ok4 : check D4 c4 = true :=
  split_ok D4 D5 D6 12 6932 c5 c6 (by decide +kernel) (by decide +kernel) ok5 ok6

def D2 : List ℕ := [65404, 64505, 65507, 65479, 63439, 57247, 49086, 65149, 64763, 64761, 64499, 59359, 61343, 57278, 16382, 32764]
def c2 : T := .split 2 772 c3 c4
theorem ok2 : check D2 c2 = true :=
  split_ok D2 D3 D4 2 772 c3 c4 (by decide +kernel) (by decide +kernel) ok3 ok4

def c0 : T := .split 9 768 c1 c2
theorem ok0 : check D0 c0 = true :=
  split_ok D0 D1 D2 9 768 c1 c2 (by decide +kernel) (by decide +kernel) ok1 ok2

def tree : T := c0

theorem tree_ok : check D0 tree = true := ok0

theorem main (M : List (List ℕ))
    (hN : ∀ v, v < 16 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hcard : ∀ v, v < 16 → 3 ≤ (M.getD v []).toFinset.card)
    (hrange : ∀ v, v < 16 → ∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) : Sep M :=
  sound M hN tree D0 tree_ok (inv0 M hcard hrange)

end PEqualNP.Outside.L_lib_29114

open PEqualNP.Outside.L_lib_29114 in
theorem PEqualNP.Outside.L_lib_29114 : (
  let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [0, 6], [0, 15], [0, 1]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hlen hM
  exact main M (fun v hv w hw => (hM v hv).1 w hw) (fun v hv => (hM v hv).2.2) (fun v hv => (hM v hv).2.1)
