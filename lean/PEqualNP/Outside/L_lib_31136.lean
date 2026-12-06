import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31136

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [15, 16], [17, 18], [4, 19], [20, 21], [23, 24], [7, 27], [28, 29], [31, 32], [0, 10], [0, 37], [1, 2, 12, 13], [1, 2, 13, 14], [1, 2, 14], [1, 2], [2, 3, 16], [2, 3], [3, 4, 18], [3, 4], [4, 5], [5, 6, 21, 22], [5, 6, 22], [5, 6], [6, 7, 24, 25], [6, 7, 25, 26], [6, 7, 26], [6, 7], [7, 8], [8, 9, 29, 30], [8, 9, 30], [8, 9], [9, 10, 32, 33], [9, 10, 33, 34], [9, 10, 34, 35], [9, 10, 35, 36], [9, 10, 36], [9, 10], [0, 1]]

def dom0 : List Nat := [274877900798, 274877808637, 274877513723, 274877382631, 274874761199, 274852741087, 274743689023, 274072600447, 268435455743, 274877905406, 137438952446, 12294, 24582, 16390, 274877890553, 65548, 274877841395, 262168, 274877644775, 274877382607, 6291552, 4194400, 274873712543, 50331840, 100663488, 67109056, 274810797887, 274743688831, 1610613504, 1073742592, 273804164351, 12884903424, 25769805312, 51539609088, 103079216640, 68719478272, 206158428671, 137438953468]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 29 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 38, ∃ w < 38, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 38) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 38).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 14 && b.testBit 29 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 38) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 38 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 38 ∧ s.testBit y = true}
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
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 14 < 38) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 29 < 38) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 139863836074, 135014070869, 0, 0), (0, 142011319722, 132866587221, 0, 0), (0, 259485780, 3767045035, 0, 0), (0, 251097172, 3775433643, 0, 0), (0, 259453012, 3767077803, 0, 0), (0, 139863836074, 134879853141, 0, 0), (0, 142011319722, 132732369493, 0, 0), (0, 125268052, 3767045035, 0, 0), (0, 116879444, 3775433643, 0, 0), (0, 125235284, 3767077803, 0, 0), (0, 139863836138, 134762412565, 0, 0), (0, 142011319786, 132614928917, 0, 0), (0, 139998053738, 134879853205, 0, 0), (0, 139729618282, 135148288661, 0, 0), (0, 139863836010, 135014070933, 0, 0), (0, 7827476, 3767045035, 0, 0), (0, 7794708, 3767077803, 0, 0), (0, 139863836138, 134755072533, 0, 0), (0, 142011319786, 132607588885, 0, 0), (0, 139998053738, 134872513173, 0, 0), (0, 139729618282, 135140948629, 0, 0), (0, 139863836010, 135006730901, 0, 0), (0, 487444, 3767045035, 0, 0), (0, 454676, 3767077803, 0, 0), (0, 139864360442, 134755072517, 0, 0), (0, 142011844090, 132607588869, 0, 0), (0, 139730142586, 135140948613, 0, 0), (0, 139864884602, 135006730885, 0, 0), (0, 487428, 3767569339, 0, 0), (0, 454660, 3767602107, 0, 0), (0, 134595705477, 140275385722, 0, 0), (0, 134619298469, 140258608474, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 134618249893, 140259657050, 0, 0), (0, 278121215, 274475255040, 0, 0), (0, 278121151, 274598987072, 0, 0), (0, 134619200171, 140258706772, 0, 0), (0, 134619198123, 140258708820, 0, 0), (0, 134619196075, 140258710868, 0, 0), (0, 134619191979, 140258714964, 0, 0), (0, 134619167403, 140258739540, 0, 0), (0, 134619134635, 140258772308, 0, 0), (0, 134619069103, 140258837840, 0, 0), (0, 134611991231, 140265915712, 0, 0), (0, 278121215, 137036301568, 0, 0), (0, 278121151, 137160033600, 0, 0), (0, 272058153643, 2819753300, 0, 0), (0, 272058151595, 2819755348, 0, 0), (0, 272058149547, 2819757396, 0, 0), (0, 272058145451, 2819761492, 0, 0), (0, 272058120875, 2819786068, 0, 0), (0, 272058088107, 2819818836, 0, 0), (0, 272058022575, 2819884368, 0, 0), (0, 272050944703, 2826962240, 0, 0), (0, 278121215, 137036300544, 0, 0), (0, 273133074943, 1610614272, 0, 0), (0, 2425931258, 272194025989, 0, 0), (0, 2424882666, 272201366037, 0, 0), (0, 2424882602, 272453024341, 0, 0), (0, 2424882602, 272318806613, 0, 0), (0, 2424882666, 272194026005, 0, 0), (0, 137851815550, 137019523456, 0, 0), (0, 273149852031, 1728054912, 0, 0), (0, 278121151, 137160032576, 0, 0), (0, 421250686, 137011134848, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 279169727, 137158984000, 0, 0), (0, 138914166442, 135963740501, 0, 0), (0, 273008161258, 1618087445, 0, 0), (0, 2433271146, 272444635797, 0, 0), (0, 134746700517, 140131206426, 0, 0), (0, 273008161194, 1869745749, 0, 0), (0, 403851861, 274474055082, 0, 0), (0, 144228474, 274727387013, 0, 0), (0, 143179882, 274734727061, 0, 0), (0, 144425086, 274726913920, 0, 0), (0, 8110110, 274869520352, 0, 0), (0, 311302, 274877581304, 0, 0), (0, 139721852244, 135156054699, 0, 0), (2, 37, 274877581304, 75, 76), (2, 37, 274869520352, 74, 77), (2, 37, 274726913920, 73, 78), (2, 22, 274734727061, 72, 79), (2, 18, 274727387013, 71, 80), (2, 27, 403851861, 70, 81), (2, 27, 1869745749, 69, 82), (2, 18, 134746700517, 68, 83), (2, 22, 272444635797, 67, 84), (2, 22, 1618087445, 66, 85), (2, 36, 135963740501, 65, 86), (2, 36, 137158984000, 64, 87), (2, 36, 137011134848, 63, 88), (2, 36, 137160032576, 62, 89), (2, 10, 1728054912, 61, 90), (2, 36, 137019523456, 60, 91), (2, 4, 272194026005, 59, 92), (2, 6, 272318806613, 58, 93), (2, 27, 272453024341, 57, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 22, 272201366037, 56, 95), (2, 18, 272194025989, 55, 96), (2, 10, 1610614272, 54, 97), (2, 36, 137036300544, 53, 98), (2, 10, 2826962240, 52, 99), (2, 10, 2819884368, 51, 100), (2, 10, 2819818836, 50, 101), (2, 10, 2819786068, 49, 102), (2, 10, 2819761492, 48, 103), (2, 10, 2819757396, 47, 104), (2, 10, 2819755348, 46, 105), (2, 10, 2819753300, 45, 106), (2, 10, 137160033600, 44, 107), (2, 10, 137036301568, 43, 108), (2, 37, 140265915712, 42, 109), (2, 37, 140258837840, 41, 110), (2, 37, 140258772308, 40, 111), (2, 37, 140258739540, 39, 112), (2, 37, 140258714964, 38, 113), (2, 37, 140258710868, 37, 114), (2, 37, 140258708820, 36, 115), (2, 37, 140258706772, 35, 116), (2, 37, 274598987072, 34, 117), (2, 37, 274475255040, 33, 118), (2, 18, 134618249893, 32, 119), (2, 18, 134619298469, 31, 120), (2, 18, 134595705477, 30, 121), (2, 18, 454660, 29, 122), (2, 18, 487428, 28, 123), (2, 18, 135006730885, 27, 124), (2, 18, 135140948613, 26, 125), (2, 18, 132607588869, 25, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 18, 134755072517, 24, 127), (2, 4, 454676, 23, 128), (2, 4, 487444, 22, 129), (2, 4, 135006730901, 21, 130), (2, 4, 135140948629, 20, 131), (2, 4, 134872513173, 19, 132), (2, 4, 132607588885, 18, 133), (2, 4, 134755072533, 17, 134), (2, 22, 7794708, 16, 135), (2, 22, 7827476, 15, 136), (2, 22, 135014070933, 14, 137), (2, 22, 135148288661, 13, 138), (2, 22, 134879853205, 12, 139), (2, 22, 132614928917, 11, 140), (2, 22, 134762412565, 10, 141), (2, 6, 125235284, 9, 142), (2, 6, 116879444, 8, 143), (2, 6, 125268052, 7, 144), (2, 6, 132732369493, 6, 145), (2, 6, 134879853141, 5, 146), (2, 27, 259453012, 4, 147), (2, 27, 251097172, 3, 148), (2, 27, 259485780, 2, 149), (2, 27, 132866587221, 1, 150), (2, 27, 135014070869, 0, 151)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 38) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 38) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 38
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
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 38) (hI : Inv m d)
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
    (List.range 38).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 38).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 38).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 38) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 38, (∀ w ∈ m x, w < 38 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 78 152 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 38, (∀ w ∈ m v, w < 38 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 38, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 78 152 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31136

theorem PEqualNP.Outside.L_lib_31136 : let N : List (List ℕ) := [[11, 12], [15, 16], [17, 18], [4, 19], [20, 21], [23, 24], [7, 27], [28, 29], [31, 32], [0, 10], [0, 37], [1, 2, 12, 13], [1, 2, 13, 14], [1, 2, 14], [1, 2], [2, 3, 16], [2, 3], [3, 4, 18], [3, 4], [4, 5], [5, 6, 21, 22], [5, 6, 22], [5, 6], [6, 7, 24, 25], [6, 7, 25, 26], [6, 7, 26], [6, 7], [7, 8], [8, 9, 29, 30], [8, 9, 30], [8, 9], [9, 10, 32, 33], [9, 10, 33, 34], [9, 10, 34, 35], [9, 10, 35, 36], [9, 10, 36], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 38 →
  (∀ v : ℕ, v < 38 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 38 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 29 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31136.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
