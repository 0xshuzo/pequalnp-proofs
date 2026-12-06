import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31265

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 9], [0, 24], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [0, 2], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 1]]

def dom0 : List Nat := [34359738356, 34359737849, 34342961146, 34359738341, 34359738315, 34359738269, 34359738171, 34359737981, 34359738105, 34359736827, 34359735294, 34359732219, 34359726078, 34359713787, 34359689214, 34359640059, 34359541758, 34359345147, 34358951934, 34358165499, 34356592638, 34353446907, 34347155454, 34351349754, 34309406718, 34259075069, 34158411774, 33957085181, 33554431998, 32749125629, 31138512894, 27917287421, 21474836478, 8589934589, 17179869180]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 35, ∃ w < 35, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 35) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 35).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 14 && b.testBit 21 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 35, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 35) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 35 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 35 ∧ s.testBit y = true}
  have step (y : V) : ∃ w : V, w.val ∈ m y.val := by
    have h := List.all_eq_true.mp hc y.val (List.mem_range.mpr y.property.1)
    simp only [y.property.2, Bool.not_true, Bool.false_or, gok, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨w, hw, hb, ht⟩ | hdom
    · exact ⟨⟨w, hb, ht⟩, sub _ y.property.1 _ hw⟩
    · obtain ⟨w, hb, hdw, hwm⟩ := hI y.val y.property.1
      have hbit : ((d.getD y.val 0) &&& s).testBit w = true := by rw [hdom]; exact hdw
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact ⟨⟨w, hb, hbit.2⟩, hwm⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ y => (step y).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

private theorem goodD_sound {m : Graph} {d : List Nat} {a b : Nat}
    (sub : ∀ x < 35, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 14 < 35) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 21 < 35) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 17923, 34359720444, 0, 0), (0, 34343018500, 16719867, 0, 0), (0, 17923, 17179851260, 0, 0), (0, 17163149316, 17196589051, 0, 0), (0, 17923, 8589916668, 0, 0), (0, 8573214724, 25786523643, 0, 0), (0, 17923, 4294949372, 0, 0), (0, 4278247428, 30081490939, 0, 0), (0, 17923, 2147465724, 0, 0), (0, 2130763780, 32228974587, 0, 0), (0, 17923, 1073723900, 0, 0), (0, 1057021956, 33302716411, 0, 0), (0, 17923, 536852988, 0, 0), (0, 520151044, 33839587323, 0, 0), (0, 17923, 268417532, 0, 0), (0, 251715588, 34108022779, 0, 0), (0, 17923, 134199804, 0, 0), (0, 117497860, 34242240507, 0, 0), (0, 17923, 67090940, 0, 0), (0, 50388996, 34309349371, 0, 0), (0, 17923, 33536508, 0, 0), (0, 16834564, 34342903803, 0, 0), (0, 17923, 16759292, 0, 0), (0, 57348, 34359681019, 0, 0), (0, 16391, 16744448, 0, 0), (0, 16889, 34359721478, 0, 0), (0, 17913, 34359720454, 0, 0), (0, 20985, 34359717382, 0, 0), (0, 29177, 34359709190, 0, 0), (0, 82425, 34359655942, 0, 0), (0, 279033, 34359459334, 0, 0), (0, 1065465, 34358672902, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4211193, 34355527174, 0, 0), (0, 12599801, 34347138566, 0, 0), (0, 16794105, 34342944262, 0, 0), (0, 67125753, 34292612614, 0, 0), (0, 268452345, 34091286022, 0, 0), (0, 1073758713, 33285979654, 0, 0), (0, 4294984185, 30064754182, 0, 0), (0, 17179886073, 17179852294, 0, 0), (0, 18425, 34359719942, 0, 0), (0, 24057, 34359714310, 0, 0), (0, 115193, 34359623174, 0, 0), (0, 475641, 34359262726, 0, 0), (0, 1851897, 34357886470, 0, 0), (0, 469778937, 33889959430, 0, 0), (0, 1879065081, 32480673286, 0, 0), (0, 7516209657, 26843528710, 0, 0), (0, 12884920313, 21474818054, 0, 0), (0, 50380806, 34309349369, 0, 0), (0, 100680185, 34259058182, 0, 0), (0, 100680185, 34242280966, 0, 0), (0, 34259093497, 100644870, 0, 0), (0, 33571321, 34326167046, 0, 0), (0, 33572345, 34326166022, 0, 0), (0, 302006777, 34057731590, 0, 0), (0, 1107313145, 33252425222, 0, 0), (0, 4328538617, 30031199750, 0, 0), (0, 17213440505, 17146297862, 0, 0), (0, 33572857, 34326165510, 0, 0), (0, 1912619513, 32447118854, 0, 0), (0, 7549764089, 26809974278, 0, 0), (0, 12918474745, 21441263622, 0, 0), (0, 436224505, 33923513862, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 33990658041, 369080326, 0, 0), (0, 167789049, 34191949318, 0, 0), (0, 167790073, 34191948294, 0, 0), (0, 1241530873, 33118207494, 0, 0), (0, 4462756345, 29896982022, 0, 0), (0, 17347658233, 17012080134, 0, 0), (0, 167790585, 34191947782, 0, 0), (0, 7683981817, 26675756550, 0, 0), (0, 13052692473, 21307045894, 0, 0), (0, 1778401785, 32581336582, 0, 0), (0, 32916916217, 1442822150, 0, 0), (0, 704659961, 33655078406, 0, 0), (0, 704660985, 33655077382, 0, 0), (0, 4999627257, 29360111110, 0, 0), (0, 17884529145, 16475209222, 0, 0), (0, 704661497, 33655076870, 0, 0), (0, 13589563385, 20770174982, 0, 0), (0, 7147110905, 27212627462, 0, 0), (0, 28621948921, 5737789446, 0, 0), (0, 2852143609, 31507594758, 0, 0), (0, 2852144633, 31507593734, 0, 0), (0, 20032012793, 14327725574, 0, 0), (0, 2852145145, 31507593222, 0, 0), (0, 11442079737, 22917658630, 0, 0), (0, 28621947385, 5737790982, 0, 0), (2, 32, 22917658630, 87, 88), (2, 31, 2852145145, 86, 89), (2, 31, 20032012793, 85, 90), (2, 31, 2852144633, 84, 91), (2, 31, 2852143609, 83, 92), (2, 32, 5737789446, 82, 93), (2, 30, 27212627462, 81, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 29, 13589563385, 80, 95), (2, 29, 704661497, 79, 96), (2, 29, 17884529145, 78, 97), (2, 29, 4999627257, 77, 98), (2, 29, 704660985, 76, 99), (2, 29, 704659961, 75, 100), (2, 30, 1442822150, 74, 101), (2, 28, 32581336582, 73, 102), (2, 27, 13052692473, 72, 103), (2, 27, 7683981817, 71, 104), (2, 27, 167790585, 70, 105), (2, 27, 17347658233, 69, 106), (2, 27, 4462756345, 68, 107), (2, 27, 1241530873, 67, 108), (2, 27, 167790073, 66, 109), (2, 27, 167789049, 65, 110), (2, 28, 369080326, 64, 111), (2, 26, 33923513862, 63, 112), (2, 25, 12918474745, 62, 113), (2, 25, 7549764089, 61, 114), (2, 25, 1912619513, 60, 115), (2, 25, 33572857, 59, 116), (2, 25, 17213440505, 58, 117), (2, 25, 4328538617, 57, 118), (2, 25, 1107313145, 56, 119), (2, 25, 302006777, 55, 120), (2, 25, 33572345, 54, 121), (2, 25, 33571321, 53, 122), (2, 26, 100644870, 52, 123), (2, 2, 34242280966, 51, 124), (2, 24, 34259058182, 50, 125), (2, 8, 34309349369, 49, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 12884920313, 48, 127), (2, 8, 7516209657, 47, 128), (2, 8, 1879065081, 46, 129), (2, 8, 469778937, 45, 130), (2, 8, 1851897, 44, 131), (2, 8, 475641, 43, 132), (2, 8, 115193, 42, 133), (2, 8, 24057, 41, 134), (2, 8, 18425, 40, 135), (2, 8, 17179886073, 39, 136), (2, 8, 4294984185, 38, 137), (2, 8, 1073758713, 37, 138), (2, 8, 268452345, 36, 139), (2, 8, 67125753, 35, 140), (2, 8, 16794105, 34, 141), (2, 8, 12599801, 33, 142), (2, 8, 4211193, 32, 143), (2, 8, 1065465, 31, 144), (2, 8, 279033, 30, 145), (2, 8, 82425, 29, 146), (2, 8, 29177, 28, 147), (2, 8, 20985, 27, 148), (2, 8, 17913, 26, 149), (2, 8, 16889, 25, 150), (2, 23, 16744448, 24, 151), (2, 2, 57348, 23, 152), (2, 2, 16759292, 22, 153), (2, 24, 16834564, 21, 154), (2, 24, 33536508, 20, 155), (2, 25, 50388996, 19, 156), (2, 25, 67090940, 18, 157), (2, 26, 117497860, 17, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 26, 134199804, 16, 159), (2, 27, 251715588, 15, 160), (2, 27, 268417532, 14, 161), (2, 28, 520151044, 13, 162), (2, 28, 536852988, 12, 163), (2, 29, 1057021956, 11, 164), (2, 29, 1073723900, 10, 165), (2, 30, 2130763780, 9, 166), (2, 30, 2147465724, 8, 167), (2, 31, 4278247428, 7, 168), (2, 31, 4294949372, 6, 169), (2, 32, 8573214724, 5, 170), (2, 32, 8589916668, 4, 171), (2, 33, 17163149316, 3, 172), (2, 33, 17179851260, 2, 173), (2, 34, 34343018500, 1, 174), (2, 34, 34359720444, 0, 175)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 35) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 35) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 35
  · obtain ⟨w, hwn, hdw, hwm⟩ := hI x hx
    by_cases hmw : mask.testBit w = true
    · left
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
    · right
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_xor, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
  · left
    intro y hy
    have hyx : y ≠ x := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
    exact hI y hy

private theorem soundD {m : Graph}
    (sub : ∀ x < 35, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 35) (hI : Inv m d)
    (hc : checkD f idx d = true) : Apart m := by
  induction f generalizing idx d with
  | zero => contradiction
  | succ f ih =>
    unfold checkD at hc
    generalize (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0) = entry at hc
    obtain ⟨tag, a, b, c, e⟩ := entry
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at hc
      exact goodD_sound sub hI hc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h1 : (tag == 1) = true
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨w, _, hdw, _⟩ := hI a hc.1
        rw [hc.2] at hdw
        simp at hdw
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        rcases inv_split hI hlen a b with hL | hR
        · exact ih c _ (by simp [hlen]) hL hc.1
        · exact ih e _ (by simp [hlen]) hR hc.2

private theorem dom0_extra_ok :
    (List.range 35).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 35).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 35).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 35) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 35, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 35, (∀ w ∈ m x, w < 35 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
  intro x hx
  by_cases hlt : (base.getD x []).dedup.length < 3
  · have ex : ∃ w ∈ m x, w ∉ base.getD x [] := by
      by_contra! h
      have hs : (m x).toFinset ⊆ (base.getD x []).toFinset := fun z hz =>
        List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
      have h1 := Finset.card_le_card hs
      have h2 : (base.getD x []).toFinset.card ≤ (base.getD x []).dedup.length := by
        rw [← List.toFinset_dedup]
        exact List.toFinset_card_le (l := (base.getD x []).dedup)
      have h3 := (deg x hx).2
      omega
    obtain ⟨w, hwm, hwn⟩ := ex
    obtain ⟨hwb, hwne⟩ := (deg x hx).1 w hwm
    have h1 := List.all_eq_true.mp dom0_extra_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 w (List.mem_range.mpr hwb)
    simp only [hwne, hwn, or_self, decide_false, Bool.false_or] at h2
    exact ⟨w, hwb, h2, hwm⟩
  · have h1 := List.all_eq_true.mp dom0_base_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨w, hw, hwb, hdw⟩ := h1
    exact ⟨w, hwb, hdw, sub x hx w hw⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_dom : checkD 90 176 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 35, (∀ w ∈ m v, w < 35 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 35, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 90 176 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31265

theorem PEqualNP.Outside.L_lib_31265 : let N : List (List ℕ) := [[1, 3], [2, 9], [0, 24], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [0, 2], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 1]]
∀ M : List (List ℕ), M.length = 35 →
  (∀ v : ℕ, v < 35 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31265.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
