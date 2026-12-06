import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31294

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 27], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 2], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [0, 1]]

def dom0 : List Nat := [137438953460, 137438953337, 137304735738, 137438953445, 137438953419, 137438953373, 137438953401, 137438953083, 137438952702, 137438951931, 137438950398, 137438947323, 137438941182, 137438928891, 137438904318, 137438855163, 137438756862, 137438560251, 137438167038, 137437380603, 137435807742, 137432662011, 137426370558, 137413787643, 137388621822, 137338290171, 137371844602, 137036300286, 136633647101, 135828340734, 134217727997, 130996502526, 124554051581, 111669149694, 85899345917, 34359738366, 68719476732]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 19 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 37, ∃ w < 37, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 37) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 37).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 10 && b.testBit 19 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 10 < 37) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 19 < 37) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1411, 137438952060, 0, 0), (0, 137304739332, 134214139, 0, 0), (0, 1411, 68719475324, 0, 0), (0, 68585262596, 68853690875, 0, 0), (0, 1411, 34359736956, 0, 0), (0, 34225524228, 103213429243, 0, 0), (0, 1411, 17179867772, 0, 0), (0, 17045655044, 120393298427, 0, 0), (0, 1411, 8589933180, 0, 0), (0, 8455720452, 128983233019, 0, 0), (0, 1411, 4294965884, 0, 0), (0, 4160753156, 133278200315, 0, 0), (0, 1411, 2147482236, 0, 0), (0, 2013269508, 135425683963, 0, 0), (0, 1411, 1073740412, 0, 0), (0, 939527684, 136499425787, 0, 0), (0, 1411, 536869500, 0, 0), (0, 402656772, 137036296699, 0, 0), (0, 1411, 268434044, 0, 0), (0, 134221316, 137304732155, 0, 0), (0, 1411, 134216316, 0, 0), (0, 3588, 137438949883, 0, 0), (0, 1031, 134215680, 0, 0), (0, 1031, 67106816, 0, 0), (0, 1031, 33552384, 0, 0), (0, 1031, 16775168, 0, 0), (0, 1031, 8386560, 0, 0), (0, 1031, 4192256, 0, 0), (0, 1031, 2095104, 0, 0), (0, 523264, 137438430207, 0, 0), (0, 523776, 137438429695, 0, 0), (0, 524162, 137438429309, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 524194, 137438429277, 0, 0), (0, 524258, 137438429213, 0, 0), (0, 137305259904, 524295, 0, 0), (0, 1031, 1046528, 0, 0), (0, 261120, 137438692351, 0, 0), (0, 261632, 137438691839, 0, 0), (0, 262018, 137438691453, 0, 0), (0, 262050, 137438691421, 0, 0), (0, 262114, 137438691357, 0, 0), (0, 137304997760, 524295, 0, 0), (0, 130048, 137438823423, 0, 0), (0, 130560, 137438822911, 0, 0), (0, 130946, 137438822525, 0, 0), (0, 130978, 137438822493, 0, 0), (0, 131042, 137438822429, 0, 0), (0, 137304866688, 524295, 0, 0), (0, 1145, 137438952326, 0, 0), (0, 1401, 137438952070, 0, 0), (0, 1913, 137438951558, 0, 0), (0, 5241, 137438948230, 0, 0), (0, 17529, 137438935942, 0, 0), (0, 66681, 137438886790, 0, 0), (0, 263289, 137438690182, 0, 0), (0, 1049721, 137437903750, 0, 0), (0, 4195449, 137434758022, 0, 0), (0, 16778361, 137422175110, 0, 0), (0, 67110009, 137371843462, 0, 0), (0, 134218873, 137304734598, 0, 0), (0, 536872057, 136902081414, 0, 0), (0, 2147484793, 135291468678, 0, 0), (0, 8589935737, 128849017734, 0, 0), (0, 34359739513, 103079213958, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 68719477881, 68719475590, 0, 0), (0, 1529, 137438951942, 0, 0), (0, 7289, 137438946182, 0, 0), (0, 29817, 137438923654, 0, 0), (0, 115833, 137438837638, 0, 0), (0, 459897, 137438493574, 0, 0), (0, 7341177, 137431612294, 0, 0), (0, 29361273, 137409592198, 0, 0), (0, 117441657, 137321511814, 0, 0), (0, 3758097529, 133680855942, 0, 0), (0, 15032386681, 122406566790, 0, 0), (0, 128849020409, 8589933062, 0, 0), (0, 402656262, 137036296697, 0, 0), (0, 805307513, 136633645958, 0, 0), (0, 805307513, 136499428230, 0, 0), (0, 137171042296, 267911175, 0, 0), (0, 136633648633, 805304838, 0, 0), (0, 137170780152, 268173319, 0, 0), (0, 268436601, 137170516870, 0, 0), (0, 268436857, 137170516614, 0, 0), (0, 2415920249, 135023033222, 0, 0), (0, 8858371193, 128580582278, 0, 0), (0, 34628174969, 102810778502, 0, 0), (0, 68987913337, 68451040134, 0, 0), (0, 268436985, 137170516486, 0, 0), (0, 15300822137, 122138131334, 0, 0), (0, 129117455865, 8321497606, 0, 0), (0, 3489662073, 133949291398, 0, 0), (0, 134486164985, 2952788486, 0, 0), (0, 1342178425, 136096775046, 0, 0), (0, 1342178681, 136096774790, 0, 0), (0, 9932113017, 127506840454, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 35701916793, 101737036678, 0, 0), (0, 70061655161, 67377298310, 0, 0), (0, 1342178809, 136096774662, 0, 0), (0, 130191197689, 7247755782, 0, 0), (0, 14227080313, 123211873158, 0, 0), (0, 125896230393, 11542723078, 0, 0), (0, 5637145721, 131801807750, 0, 0), (0, 5637145977, 131801807494, 0, 0), (0, 39996884089, 97442069382, 0, 0), (0, 74356622457, 63082331014, 0, 0), (0, 5637146105, 131801807366, 0, 0), (0, 57176753273, 80262200198, 0, 0), (0, 91536492025, 45902461446, 0, 0), (0, 22817014905, 114621938566, 0, 0), (0, 22817015161, 114621938310, 0, 0), (0, 91536491641, 45902461830, 0, 0), (0, 22817015289, 114621938182, 0, 0), (2, 34, 91536491641, 111, 112), (2, 34, 22817015161, 110, 113), (2, 34, 22817014905, 109, 114), (2, 35, 45902461446, 108, 115), (2, 33, 80262200198, 107, 116), (2, 32, 5637146105, 106, 117), (2, 32, 74356622457, 105, 118), (2, 32, 39996884089, 104, 119), (2, 32, 5637145977, 103, 120), (2, 32, 5637145721, 102, 121), (2, 33, 11542723078, 101, 122), (2, 31, 123211873158, 100, 123), (2, 30, 130191197689, 99, 124), (2, 30, 1342178809, 98, 125), (2, 30, 70061655161, 97, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 30, 35701916793, 96, 127), (2, 30, 9932113017, 95, 128), (2, 30, 1342178681, 94, 129), (2, 30, 1342178425, 93, 130), (2, 31, 2952788486, 92, 131), (2, 29, 133949291398, 91, 132), (2, 28, 129117455865, 90, 133), (2, 28, 15300822137, 89, 134), (2, 28, 268436985, 88, 135), (2, 28, 68987913337, 87, 136), (2, 28, 34628174969, 86, 137), (2, 28, 8858371193, 85, 138), (2, 28, 2415920249, 84, 139), (2, 28, 268436857, 83, 140), (2, 28, 268436601, 82, 141), (2, 17, 137170780152, 81, 142), (2, 29, 805304838, 80, 143), (2, 18, 137171042296, 79, 144), (2, 2, 136499428230, 78, 145), (2, 27, 136633645958, 77, 146), (2, 6, 137036296697, 76, 147), (2, 6, 128849020409, 75, 148), (2, 6, 15032386681, 74, 149), (2, 6, 3758097529, 73, 150), (2, 6, 117441657, 72, 151), (2, 6, 29361273, 71, 152), (2, 6, 7341177, 70, 153), (2, 6, 459897, 69, 154), (2, 6, 115833, 68, 155), (2, 6, 29817, 67, 156), (2, 6, 7289, 66, 157), (2, 6, 1529, 65, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 68719477881, 64, 159), (2, 6, 34359739513, 63, 160), (2, 6, 8589935737, 62, 161), (2, 6, 2147484793, 61, 162), (2, 6, 536872057, 60, 163), (2, 6, 134218873, 59, 164), (2, 6, 67110009, 58, 165), (2, 6, 16778361, 57, 166), (2, 6, 4195449, 56, 167), (2, 6, 1049721, 55, 168), (2, 6, 263289, 54, 169), (2, 6, 66681, 53, 170), (2, 6, 17529, 52, 171), (2, 6, 5241, 51, 172), (2, 6, 1913, 50, 173), (2, 6, 1401, 49, 174), (2, 6, 1145, 48, 175), (2, 16, 137304866688, 47, 176), (2, 16, 131042, 46, 177), (2, 16, 130978, 45, 178), (2, 16, 130946, 44, 179), (2, 16, 130560, 43, 180), (2, 16, 130048, 42, 181), (2, 17, 137304997760, 41, 182), (2, 17, 262114, 40, 183), (2, 17, 262050, 39, 184), (2, 17, 262018, 38, 185), (2, 17, 261632, 37, 186), (2, 17, 261120, 36, 187), (2, 19, 1046528, 35, 188), (2, 18, 137305259904, 34, 189), (2, 18, 524258, 33, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 18, 524194, 32, 191), (2, 18, 524162, 31, 192), (2, 18, 523776, 30, 193), (2, 18, 523264, 29, 194), (2, 20, 2095104, 28, 195), (2, 21, 4192256, 27, 196), (2, 22, 8386560, 26, 197), (2, 23, 16775168, 25, 198), (2, 24, 33552384, 24, 199), (2, 25, 67106816, 23, 200), (2, 26, 134215680, 22, 201), (2, 2, 3588, 21, 202), (2, 2, 134216316, 20, 203), (2, 27, 134221316, 19, 204), (2, 27, 268434044, 18, 205), (2, 28, 402656772, 17, 206), (2, 28, 536869500, 16, 207), (2, 29, 939527684, 15, 208), (2, 29, 1073740412, 14, 209), (2, 30, 2013269508, 13, 210), (2, 30, 2147482236, 12, 211), (2, 31, 4160753156, 11, 212), (2, 31, 4294965884, 10, 213), (2, 32, 8455720452, 9, 214), (2, 32, 8589933180, 8, 215), (2, 33, 17045655044, 7, 216), (2, 33, 17179867772, 6, 217), (2, 34, 34225524228, 5, 218), (2, 34, 34359736956, 4, 219), (2, 35, 68585262596, 3, 220), (2, 35, 68719475324, 2, 221), (2, 36, 137304739332, 1, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 36, 137438952060, 0, 223)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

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
private theorem cert_dom : checkD 114 224 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 37, (∀ w ∈ m v, w < 37 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 37, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 114 224 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31294

theorem PEqualNP.Outside.L_lib_31294 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 27], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 2], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [0, 1]]
∀ M : List (List ℕ), M.length = 37 →
  (∀ v : ℕ, v < 37 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31294.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
