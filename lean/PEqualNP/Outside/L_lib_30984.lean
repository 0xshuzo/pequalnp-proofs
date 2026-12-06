import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30984

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 13], [2, 14], [3, 4], [4, 15], [5, 16], [17, 18], [7, 19], [20, 21, 22, 23], [9, 10], [10, 11], [11, 12], [0, 12], [0, 24], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7, 18], [6, 7], [7, 8], [8, 9, 21, 22, 23], [8, 9, 22, 23], [8, 9, 23], [8, 9], [0, 1]]

def dom0 : List Nat := [33546236, 33538041, 33554403, 33521639, 33488847, 33161183, 33029951, 15728640, 33552639, 33550847, 33547263, 33548286, 16773118, 33546233, 33538035, 33521615, 33488799, 262336, 33292095, 33029759, 14680832, 12583680, 8389376, 25165055, 16777212]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 25, ∃ w < 25, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 25) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 25).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 14 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 25) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 25 ∧ s.testBit y = true}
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
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 14 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 17372502, 16181929, 0, 0), (0, 17372502, 16173737, 0, 0), (0, 17372501, 16181930, 0, 0), (0, 603477, 32950954, 0, 0), (0, 593236, 32961195, 0, 0), (0, 590676, 32963755, 0, 0), (0, 1639380, 17234987, 0, 0), (0, 1125077, 32429354, 0, 0), (0, 16318676, 17235755, 0, 0), (0, 2173653, 31380778, 0, 0), (0, 1639380, 16841771, 0, 0), (0, 1125077, 32036138, 0, 0), (0, 16318676, 16842539, 0, 0), (0, 2173653, 30987562, 0, 0), (0, 1639412, 16841739, 0, 0), (0, 1125109, 32036106, 0, 0), (0, 16318708, 16842507, 0, 0), (0, 2173685, 30987530, 0, 0), (0, 1190581, 32363850, 0, 0), (0, 458804, 33095627, 0, 0), (0, 327732, 33226699, 0, 0), (0, 32780, 33521651, 0, 0), (0, 17372508, 16181923, 0, 0), (0, 17380700, 16173731, 0, 0), (0, 17503580, 16050851, 0, 0), (0, 17634652, 15919779, 0, 0), (0, 18421084, 15133347, 0, 0), (0, 19469660, 14084771, 0, 0), (0, 21566812, 11987619, 0, 0), (0, 25761116, 7793315, 0, 0), (0, 595292, 32959139, 0, 0), (0, 603484, 32950947, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 726364, 32828067, 0, 0), (0, 857436, 32696995, 0, 0), (0, 1643868, 31910563, 0, 0), (0, 2692444, 30861987, 0, 0), (0, 4789596, 28764835, 0, 0), (0, 8983900, 24570531, 0, 0), (0, 591196, 32963235, 0, 0), (0, 599391, 32955040, 0, 0), (0, 722268, 32832163, 0, 0), (0, 853340, 32701091, 0, 0), (0, 1639772, 31914659, 0, 0), (0, 2688348, 30866083, 0, 0), (0, 4785500, 28768931, 0, 0), (0, 8979804, 24574627, 0, 0), (0, 17376605, 16177826, 0, 0), (0, 590172, 32964259, 0, 0), (0, 598367, 32956064, 0, 0), (0, 721244, 32833187, 0, 0), (0, 852316, 32702115, 0, 0), (0, 1638748, 31915683, 0, 0), (0, 2687324, 30867107, 0, 0), (0, 4784476, 28769955, 0, 0), (0, 8978780, 24575651, 0, 0), (0, 17381727, 16172704, 0, 0), (0, 589916, 32964515, 0, 0), (0, 598111, 32956320, 0, 0), (0, 720988, 32833443, 0, 0), (0, 852060, 32702371, 0, 0), (0, 8978524, 24575907, 0, 0), (0, 17383007, 16171424, 0, 0), (0, 10027100, 23527331, 0, 0), (0, 11075676, 22478755, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 13172828, 20381603, 0, 0), (0, 65628, 33488803, 0, 0), (0, 73823, 33480608, 0, 0), (0, 196700, 33357731, 0, 0), (0, 327772, 33226659, 0, 0), (0, 16858719, 16695712, 0, 0), (0, 17907295, 15647136, 0, 0), (0, 18955871, 14598560, 0, 0), (0, 21053023, 12501408, 0, 0), (0, 25247327, 8307104, 0, 0), (0, 65564, 33488867, 0, 0), (0, 73759, 33480672, 0, 0), (0, 327708, 33226723, 0, 0), (0, 32587679, 966752, 0, 0), (0, 32718751, 835680, 0, 0), (0, 1649309, 31905122, 0, 0), (0, 6, 33554425, 0, 0), (0, 8196, 33546235, 0, 0), (0, 32772, 33521659, 0, 0), (0, 7, 33554424, 0, 0), (0, 33439719, 114712, 0, 0), (0, 12, 33554419, 0, 0), (0, 14, 33554417, 0, 0), (0, 8204, 33546227, 0, 0), (0, 15, 33554416, 0, 0), (0, 33439727, 114704, 0, 0), (0, 1190581, 32331082, 0, 0), (2, 3, 33439727, 89, 90), (2, 3, 15, 88, 91), (2, 3, 8204, 87, 92), (2, 3, 14, 86, 93), (2, 3, 12, 85, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 33439719, 84, 95), (2, 2, 7, 83, 96), (2, 2, 32772, 82, 97), (2, 2, 8196, 81, 98), (2, 2, 6, 80, 99), (2, 16, 1649309, 79, 100), (2, 16, 32718751, 78, 101), (2, 16, 32587679, 77, 102), (2, 16, 327708, 76, 103), (2, 16, 73759, 75, 104), (2, 16, 65564, 74, 105), (2, 6, 25247327, 73, 106), (2, 6, 21053023, 72, 107), (2, 6, 18955871, 71, 108), (2, 6, 17907295, 70, 109), (2, 6, 16858719, 69, 110), (2, 6, 327772, 68, 111), (2, 6, 196700, 67, 112), (2, 6, 73823, 66, 113), (2, 6, 65628, 65, 114), (2, 19, 13172828, 64, 115), (2, 19, 11075676, 63, 116), (2, 19, 10027100, 62, 117), (2, 19, 17383007, 61, 118), (2, 19, 8978524, 60, 119), (2, 19, 852060, 59, 120), (2, 19, 720988, 58, 121), (2, 19, 598111, 57, 122), (2, 19, 589916, 56, 123), (2, 8, 17381727, 55, 124), (2, 8, 8978780, 54, 125), (2, 8, 4784476, 53, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 2687324, 52, 127), (2, 8, 1638748, 51, 128), (2, 8, 852316, 50, 129), (2, 8, 721244, 49, 130), (2, 8, 598367, 48, 131), (2, 8, 590172, 47, 132), (2, 10, 17376605, 46, 133), (2, 10, 8979804, 45, 134), (2, 10, 4785500, 44, 135), (2, 10, 2688348, 43, 136), (2, 10, 1639772, 42, 137), (2, 10, 853340, 41, 138), (2, 10, 722268, 40, 139), (2, 10, 599391, 39, 140), (2, 10, 591196, 38, 141), (2, 12, 8983900, 37, 142), (2, 12, 4789596, 36, 143), (2, 12, 2692444, 35, 144), (2, 12, 1643868, 34, 145), (2, 12, 857436, 33, 146), (2, 12, 726364, 32, 147), (2, 12, 603484, 31, 148), (2, 12, 595292, 30, 149), (2, 24, 25761116, 29, 150), (2, 24, 21566812, 28, 151), (2, 24, 19469660, 27, 152), (2, 24, 18421084, 26, 153), (2, 24, 17634652, 25, 154), (2, 24, 17503580, 24, 155), (2, 24, 17380700, 23, 156), (2, 24, 17372508, 22, 157), (2, 14, 33521651, 21, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 15, 33226699, 20, 159), (2, 15, 33095627, 19, 160), (2, 15, 32363850, 18, 161), (2, 15, 30987530, 17, 162), (2, 15, 16842507, 16, 163), (2, 15, 32036106, 15, 164), (2, 15, 16841739, 14, 165), (2, 5, 30987562, 13, 166), (2, 5, 16842539, 12, 167), (2, 5, 32036138, 11, 168), (2, 5, 16841771, 10, 169), (2, 18, 31380778, 9, 170), (2, 18, 17235755, 8, 171), (2, 18, 32429354, 7, 172), (2, 18, 17234987, 6, 173), (2, 23, 32963755, 5, 174), (2, 9, 32961195, 4, 175), (2, 11, 32950954, 3, 176), (2, 11, 16181930, 2, 177), (2, 0, 16173737, 1, 178), (2, 13, 16181929, 0, 179)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 25) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 25) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 25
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
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 25) (hI : Inv m d)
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
    (List.range 25).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 25).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 25).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 25) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 25, (∀ w ∈ m x, w < 25 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 92 180 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 92 180 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30984

theorem PEqualNP.Outside.L_lib_30984 : let N : List (List ℕ) := [[1, 13], [2, 14], [3, 4], [4, 15], [5, 16], [17, 18], [7, 19], [20, 21, 22, 23], [9, 10], [10, 11], [11, 12], [0, 12], [0, 24], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7, 18], [6, 7], [7, 8], [8, 9, 21, 22, 23], [8, 9, 22, 23], [8, 9, 23], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30984.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
