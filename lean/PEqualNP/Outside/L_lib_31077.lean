import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31077

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 6], [0, 31], [1, 4], [2, 5], [1, 2], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 24], [2, 25], [0, 26], [2, 27], [0, 28], [2, 29], [0, 30], [0, 2], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [0, 1]]

def dom0 : List Nat := [137438953460, 137438953401, 135291469818, 137438953445, 137438953419, 137438953433, 137438953275, 137438953086, 137438952699, 137438951934, 137438950395, 137438947326, 137438941179, 137438928894, 137438904315, 137438855166, 137438756859, 137438560254, 137438167035, 137437380606, 137435807739, 137432662014, 137426370555, 137413787646, 137388621819, 137338290174, 137237626875, 137036300286, 136633647099, 135828340734, 136365211642, 130996502526, 124554051581, 111669149694, 85899345917, 34359738366, 68719476732]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 22 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 37, ∃ w < 37, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 37) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 37).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 13 && b.testBit 22 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 37, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 37) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 37 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 37 ∧ s.testBit y = true}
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
    (sub : ∀ x < 37, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 13 < 37) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 22 < 37) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8387, 137438945084, 0, 0), (0, 135291498500, 2147454971, 0, 0), (0, 8387, 68719468348, 0, 0), (0, 66572021764, 70866931707, 0, 0), (0, 8387, 34359729980, 0, 0), (0, 32212283396, 105226670075, 0, 0), (0, 8387, 17179860796, 0, 0), (0, 15032414212, 122406539259, 0, 0), (0, 8387, 8589926204, 0, 0), (0, 6442479620, 130996473851, 0, 0), (0, 8387, 4294958908, 0, 0), (0, 2147512324, 135291441147, 0, 0), (0, 8387, 2147475260, 0, 0), (0, 28676, 137438924795, 0, 0), (0, 8199, 2147467264, 0, 0), (0, 8199, 1073725440, 0, 0), (0, 8199, 536854528, 0, 0), (0, 8199, 268419072, 0, 0), (0, 8199, 134201344, 0, 0), (0, 8199, 67092480, 0, 0), (0, 8199, 33538048, 0, 0), (0, 8199, 16760832, 0, 0), (0, 4186112, 137434767359, 0, 0), (0, 4190208, 137434763263, 0, 0), (0, 4194242, 137434759229, 0, 0), (0, 4194274, 137434759197, 0, 0), (0, 6446645186, 130992308285, 0, 0), (0, 30068965314, 107369988157, 0, 0), (0, 51543801794, 85895151677, 0, 0), (0, 68723670976, 68715282495, 0, 0), (0, 8199, 8372224, 0, 0), (0, 2088960, 137436864511, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2093056, 137436860415, 0, 0), (0, 2097090, 137436856381, 0, 0), (0, 2097122, 137436856349, 0, 0), (0, 6444548034, 130994405437, 0, 0), (0, 30066868162, 107372085309, 0, 0), (0, 51541704642, 85897248829, 0, 0), (0, 68721573824, 68717379647, 0, 0), (0, 1040384, 137437913087, 0, 0), (0, 1044480, 137437908991, 0, 0), (0, 1048514, 137437904957, 0, 0), (0, 1048546, 137437904925, 0, 0), (0, 6443499458, 130995454013, 0, 0), (0, 30065819586, 107373133885, 0, 0), (0, 51540656066, 85898297405, 0, 0), (0, 68720525248, 68718428223, 0, 0), (0, 516096, 137438437375, 0, 0), (0, 520192, 137438433279, 0, 0), (0, 524226, 137438429245, 0, 0), (0, 524258, 137438429213, 0, 0), (0, 6442975170, 130995978301, 0, 0), (0, 30065295298, 107373658173, 0, 0), (0, 51540131778, 85898821693, 0, 0), (0, 68720000960, 68718952511, 0, 0), (0, 8249, 137438945222, 0, 0), (0, 8377, 137438945094, 0, 0), (0, 8761, 137438944710, 0, 0), (0, 10297, 137438943174, 0, 0), (0, 14393, 137438939078, 0, 0), (0, 41017, 137438912454, 0, 0), (0, 139321, 137438814150, 0, 0), (0, 532537, 137438420934, 0, 0), (0, 2105401, 137436848070, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8396857, 137430556614, 0, 0), (0, 33562681, 137405390790, 0, 0), (0, 134225977, 137304727494, 0, 0), (0, 536879161, 136902074310, 0, 0), (0, 1610620985, 135828332486, 0, 0), (0, 2147491897, 135291461574, 0, 0), (0, 8589942841, 128849010630, 0, 0), (0, 34359746617, 103079206854, 0, 0), (0, 68719484985, 68719468486, 0, 0), (0, 8441, 137438945030, 0, 0), (0, 9145, 137438944326, 0, 0), (0, 11833, 137438941638, 0, 0), (0, 57401, 137438896070, 0, 0), (0, 2147512326, 135291441145, 0, 0), (0, 2147512390, 135291441081, 0, 0), (0, 2147512774, 135291440697, 0, 0), (0, 70866989510, 66571963961, 0, 0), (0, 28678, 137438924793, 0, 0), (0, 28742, 137438924729, 0, 0), (0, 29126, 137438924345, 0, 0), (0, 68719505862, 68719447609, 0, 0), (0, 237625, 137438715846, 0, 0), (0, 925753, 137438027718, 0, 0), (0, 3678265, 137435275206, 0, 0), (0, 58728505, 137380224966, 0, 0), (0, 234889273, 137204064198, 0, 0), (0, 939532345, 136499421126, 0, 0), (0, 128849027321, 8589926150, 0, 0), (0, 62277050822, 70866931257, 0, 0), (0, 12884910137, 124554043334, 0, 0), (0, 12884910137, 122406559686, 0, 0), (0, 124554060025, 12884893446, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4294975545, 133143977926, 0, 0), (0, 4294975673, 133143977798, 0, 0), (0, 38654713913, 98784239558, 0, 0), (0, 73014452281, 64424501190, 0, 0), (0, 4294975737, 133143977734, 0, 0), (0, 55834583097, 81604370374, 0, 0), (0, 90194321657, 47244631814, 0, 0), (0, 21474844729, 115964108742, 0, 0), (0, 21474844857, 115964108614, 0, 0), (0, 90194321465, 47244632006, 0, 0), (0, 21474844921, 115964108550, 0, 0), (2, 34, 90194321465, 105, 106), (2, 34, 21474844857, 104, 107), (2, 34, 21474844729, 103, 108), (2, 35, 47244631814, 102, 109), (2, 33, 81604370374, 101, 110), (2, 32, 4294975737, 100, 111), (2, 32, 73014452281, 99, 112), (2, 32, 38654713913, 98, 113), (2, 32, 4294975673, 97, 114), (2, 32, 4294975545, 96, 115), (2, 33, 12884893446, 95, 116), (2, 2, 122406559686, 94, 117), (2, 31, 124554043334, 93, 118), (2, 5, 70866931257, 92, 119), (2, 5, 128849027321, 91, 120), (2, 5, 939532345, 90, 121), (2, 5, 234889273, 89, 122), (2, 5, 58728505, 88, 123), (2, 5, 3678265, 87, 124), (2, 5, 925753, 86, 125), (2, 5, 237625, 85, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 68719505862, 84, 127), (2, 2, 29126, 83, 128), (2, 2, 28742, 82, 129), (2, 2, 28678, 81, 130), (2, 31, 70866989510, 80, 131), (2, 31, 2147512774, 79, 132), (2, 31, 2147512390, 78, 133), (2, 31, 2147512326, 77, 134), (2, 5, 57401, 76, 135), (2, 5, 11833, 75, 136), (2, 5, 9145, 74, 137), (2, 5, 8441, 73, 138), (2, 5, 68719484985, 72, 139), (2, 5, 34359746617, 71, 140), (2, 5, 8589942841, 70, 141), (2, 5, 2147491897, 69, 142), (2, 5, 1610620985, 68, 143), (2, 5, 536879161, 67, 144), (2, 5, 134225977, 66, 145), (2, 5, 33562681, 65, 146), (2, 5, 8396857, 64, 147), (2, 5, 2105401, 63, 148), (2, 5, 532537, 62, 149), (2, 5, 139321, 61, 150), (2, 5, 41017, 60, 151), (2, 5, 14393, 59, 152), (2, 5, 10297, 58, 153), (2, 5, 8761, 57, 154), (2, 5, 8377, 56, 155), (2, 5, 8249, 55, 156), (2, 18, 68720000960, 54, 157), (2, 18, 51540131778, 53, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 18, 30065295298, 52, 159), (2, 18, 6442975170, 51, 160), (2, 18, 524258, 50, 161), (2, 18, 524226, 49, 162), (2, 18, 520192, 48, 163), (2, 18, 516096, 47, 164), (2, 19, 68720525248, 46, 165), (2, 19, 51540656066, 45, 166), (2, 19, 30065819586, 44, 167), (2, 19, 6443499458, 43, 168), (2, 19, 1048546, 42, 169), (2, 19, 1048514, 41, 170), (2, 19, 1044480, 40, 171), (2, 19, 1040384, 39, 172), (2, 20, 68721573824, 38, 173), (2, 20, 51541704642, 37, 174), (2, 20, 30066868162, 36, 175), (2, 20, 6444548034, 35, 176), (2, 20, 2097122, 34, 177), (2, 20, 2097090, 33, 178), (2, 20, 2093056, 32, 179), (2, 20, 2088960, 31, 180), (2, 22, 8372224, 30, 181), (2, 21, 68723670976, 29, 182), (2, 21, 51543801794, 28, 183), (2, 21, 30068965314, 27, 184), (2, 21, 6446645186, 26, 185), (2, 21, 4194274, 25, 186), (2, 21, 4194242, 24, 187), (2, 21, 4190208, 23, 188), (2, 21, 4186112, 22, 189), (2, 23, 16760832, 21, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 24, 33538048, 20, 191), (2, 25, 67092480, 19, 192), (2, 26, 134201344, 18, 193), (2, 27, 268419072, 17, 194), (2, 28, 536854528, 16, 195), (2, 29, 1073725440, 15, 196), (2, 30, 2147467264, 14, 197), (2, 2, 28676, 13, 198), (2, 2, 2147475260, 12, 199), (2, 31, 2147512324, 11, 200), (2, 31, 4294958908, 10, 201), (2, 32, 6442479620, 9, 202), (2, 32, 8589926204, 8, 203), (2, 33, 15032414212, 7, 204), (2, 33, 17179860796, 6, 205), (2, 34, 32212283396, 5, 206), (2, 34, 34359729980, 4, 207), (2, 35, 66572021764, 3, 208), (2, 35, 68719468348, 2, 209), (2, 36, 135291498500, 1, 210), (2, 36, 137438945084, 0, 211)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 37) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 37) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 37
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
    (sub : ∀ x < 37, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 37) (hI : Inv m d)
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
    (List.range 37).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 37).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 37).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 37) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 37, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 37, (∀ w ∈ m x, w < 37 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 108 212 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 37, (∀ w ∈ m v, w < 37 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 37, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 108 212 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31077

theorem PEqualNP.Outside.L_lib_31077 : let N : List (List ℕ) := [[1, 3], [2, 6], [0, 31], [1, 4], [2, 5], [1, 2], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 24], [2, 25], [0, 26], [2, 27], [0, 28], [2, 29], [0, 30], [0, 2], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [0, 1]]
∀ M : List (List ℕ), M.length = 37 →
  (∀ v : ℕ, v < 37 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31077.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
