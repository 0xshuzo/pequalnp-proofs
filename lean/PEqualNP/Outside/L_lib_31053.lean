import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31053

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 4], [0, 19], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [0, 2], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 1]]

def dom0 : List Nat := [4294967284, 4294967273, 4294443002, 4294967281, 4294967243, 4294967198, 4294967099, 4294966910, 4294966523, 4294965758, 4294964219, 4294961150, 4294955003, 4294942718, 4294918139, 4294868990, 4294770683, 4294574078, 4294705146, 4293394430, 4291821565, 4288675838, 4282384381, 4269801470, 4244635645, 4194303998, 4093640701, 3892314110, 3489660925, 2684354558, 1073741821, 2147483644]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 32, ∃ w < 32, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 32) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 32).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 7 && b.testBit 10 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 32) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 32 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 32 ∧ s.testBit y = true}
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
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 7 < 32) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 10 < 32) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 179, 4294967116, 0, 0), (0, 4294443460, 523835, 0, 0), (0, 179, 2147483468, 0, 0), (0, 2146959812, 2148007483, 0, 0), (0, 179, 1073741644, 0, 0), (0, 1073217988, 3221749307, 0, 0), (0, 179, 536870732, 0, 0), (0, 536347076, 3758620219, 0, 0), (0, 179, 268435276, 0, 0), (0, 267911620, 4027055675, 0, 0), (0, 179, 134217548, 0, 0), (0, 133693892, 4161273403, 0, 0), (0, 179, 67108684, 0, 0), (0, 66585028, 4228382267, 0, 0), (0, 179, 33554252, 0, 0), (0, 33030596, 4261936699, 0, 0), (0, 179, 16777036, 0, 0), (0, 16253380, 4278713915, 0, 0), (0, 179, 8388428, 0, 0), (0, 7864772, 4287102523, 0, 0), (0, 179, 4194124, 0, 0), (0, 3670468, 4291296827, 0, 0), (0, 179, 2096972, 0, 0), (0, 1573316, 4293393979, 0, 0), (0, 179, 1048396, 0, 0), (0, 524740, 4294442555, 0, 0), (0, 179, 524108, 0, 0), (0, 452, 4294966843, 0, 0), (0, 135, 524032, 0, 0), (0, 135, 261888, 0, 0), (0, 135, 130816, 0, 0), (0, 135, 65280, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 135, 32512, 0, 0), (0, 135, 16128, 0, 0), (0, 135, 7936, 0, 0), (0, 135, 3840, 0, 0), (0, 131, 4294967164, 0, 0), (0, 139, 4294967156, 0, 0), (0, 643, 4294966652, 0, 0), (0, 2179, 4294965116, 0, 0), (0, 8323, 4294958972, 0, 0), (0, 32899, 4294934396, 0, 0), (0, 131203, 4294836092, 0, 0), (0, 393347, 4294573948, 0, 0), (0, 899, 4294966396, 0, 0), (0, 14467, 4294952828, 0, 0), (0, 57475, 4294909820, 0, 0), (0, 229507, 4294737788, 0, 0), (0, 4294443508, 523787, 0, 0), (0, 4294443235, 524060, 0, 0), (0, 137, 4294967158, 0, 0), (0, 169, 4294967126, 0, 0), (0, 233, 4294967062, 0, 0), (0, 649, 4294966646, 0, 0), (0, 2185, 4294965110, 0, 0), (0, 8329, 4294958966, 0, 0), (0, 32905, 4294934390, 0, 0), (0, 131209, 4294836086, 0, 0), (0, 393353, 4294573942, 0, 0), (0, 524425, 4294442870, 0, 0), (0, 2097289, 4292870006, 0, 0), (0, 8388745, 4286578550, 0, 0), (0, 33554569, 4261412726, 0, 0), (0, 134217865, 4160749430, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 536871049, 3758096246, 0, 0), (0, 2147483785, 2147483510, 0, 0), (0, 185, 4294967110, 0, 0), (0, 905, 4294966390, 0, 0), (0, 14473, 4294952822, 0, 0), (0, 57481, 4294909814, 0, 0), (0, 229513, 4294737782, 0, 0), (0, 14680201, 4280287094, 0, 0), (0, 58720393, 4236246902, 0, 0), (0, 234881161, 4060086134, 0, 0), (0, 939524233, 3355443062, 0, 0), (0, 1610612921, 2684354374, 0, 0), (0, 1573254, 4293393977, 0, 0), (0, 3145865, 4291821430, 0, 0), (0, 3145865, 4291297142, 0, 0), (0, 4291821753, 3145542, 0, 0), (0, 1048713, 4293918582, 0, 0), (0, 1048745, 4293918550, 0, 0), (0, 9437321, 4285529974, 0, 0), (0, 34603145, 4260364150, 0, 0), (0, 135266441, 4159700854, 0, 0), (0, 537919625, 3757047670, 0, 0), (0, 2148532361, 2146434934, 0, 0), (0, 1048761, 4293918534, 0, 0), (0, 59768969, 4235198326, 0, 0), (0, 235929737, 4059037558, 0, 0), (0, 940572809, 3354394486, 0, 0), (0, 1611661497, 2683305798, 0, 0), (0, 13631625, 4281335670, 0, 0), (0, 4283433145, 11534150, 0, 0), (0, 5243017, 4289724278, 0, 0), (0, 5243049, 4289724246, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 38797449, 4256169846, 0, 0), (0, 139460745, 4155506550, 0, 0), (0, 542113929, 3752853366, 0, 0), (0, 2152726665, 2142240630, 0, 0), (0, 5243065, 4289724230, 0, 0), (0, 240124041, 4054843254, 0, 0), (0, 944767113, 3350200182, 0, 0), (0, 1615855801, 2679111494, 0, 0), (0, 55574665, 4239392630, 0, 0), (0, 4249878713, 45088582, 0, 0), (0, 22020233, 4272947062, 0, 0), (0, 22020265, 4272947030, 0, 0), (0, 156237961, 4138729334, 0, 0), (0, 558891145, 3736076150, 0, 0), (0, 2169503881, 2125463414, 0, 0), (0, 22020281, 4272947014, 0, 0), (0, 961544329, 3333422966, 0, 0), (0, 1632633017, 2662334278, 0, 0), (0, 223346825, 4071620470, 0, 0), (0, 4115660985, 179306310, 0, 0), (0, 89129097, 4205838198, 0, 0), (0, 89129129, 4205838166, 0, 0), (0, 626000009, 3668967286, 0, 0), (0, 2236612745, 2058354550, 0, 0), (0, 89129145, 4205838150, 0, 0), (0, 1699741881, 2595225414, 0, 0), (0, 894435465, 3400531830, 0, 0), (0, 3578790073, 716177222, 0, 0), (0, 357564553, 3937402742, 0, 0), (0, 357564585, 3937402710, 0, 0), (0, 2505048201, 1789919094, 0, 0), (0, 357564601, 3937402694, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1431306425, 2863660870, 0, 0), (0, 3578790025, 716177270, 0, 0), (2, 29, 2863660870, 128, 129), (2, 28, 357564601, 127, 130), (2, 28, 2505048201, 126, 131), (2, 28, 357564585, 125, 132), (2, 28, 357564553, 124, 133), (2, 29, 716177222, 123, 134), (2, 27, 3400531830, 122, 135), (2, 26, 1699741881, 121, 136), (2, 26, 89129145, 120, 137), (2, 26, 2236612745, 119, 138), (2, 26, 626000009, 118, 139), (2, 26, 89129129, 117, 140), (2, 26, 89129097, 116, 141), (2, 27, 179306310, 115, 142), (2, 25, 4071620470, 114, 143), (2, 24, 1632633017, 113, 144), (2, 24, 961544329, 112, 145), (2, 24, 22020281, 111, 146), (2, 24, 2169503881, 110, 147), (2, 24, 558891145, 109, 148), (2, 24, 156237961, 108, 149), (2, 24, 22020265, 107, 150), (2, 24, 22020233, 106, 151), (2, 25, 45088582, 105, 152), (2, 23, 4239392630, 104, 153), (2, 22, 1615855801, 103, 154), (2, 22, 944767113, 102, 155), (2, 22, 240124041, 101, 156), (2, 22, 5243065, 100, 157), (2, 22, 2152726665, 99, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 22, 542113929, 98, 159), (2, 22, 139460745, 97, 160), (2, 22, 38797449, 96, 161), (2, 22, 5243049, 95, 162), (2, 22, 5243017, 94, 163), (2, 23, 11534150, 93, 164), (2, 21, 4281335670, 92, 165), (2, 20, 1611661497, 91, 166), (2, 20, 940572809, 90, 167), (2, 20, 235929737, 89, 168), (2, 20, 59768969, 88, 169), (2, 20, 1048761, 87, 170), (2, 20, 2148532361, 86, 171), (2, 20, 537919625, 85, 172), (2, 20, 135266441, 84, 173), (2, 20, 34603145, 83, 174), (2, 20, 9437321, 82, 175), (2, 20, 1048745, 81, 176), (2, 20, 1048713, 80, 177), (2, 21, 3145542, 79, 178), (2, 2, 4291297142, 78, 179), (2, 19, 4291821430, 77, 180), (2, 3, 4293393977, 76, 181), (2, 3, 1610612921, 75, 182), (2, 3, 939524233, 74, 183), (2, 3, 234881161, 73, 184), (2, 3, 58720393, 72, 185), (2, 3, 14680201, 71, 186), (2, 3, 229513, 70, 187), (2, 3, 57481, 69, 188), (2, 3, 14473, 68, 189), (2, 3, 905, 67, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 185, 66, 191), (2, 3, 2147483785, 65, 192), (2, 3, 536871049, 64, 193), (2, 3, 134217865, 63, 194), (2, 3, 33554569, 62, 195), (2, 3, 8388745, 61, 196), (2, 3, 2097289, 60, 197), (2, 3, 524425, 59, 198), (2, 3, 393353, 58, 199), (2, 3, 131209, 57, 200), (2, 3, 32905, 56, 201), (2, 3, 8329, 55, 202), (2, 3, 2185, 54, 203), (2, 3, 649, 53, 204), (2, 3, 233, 52, 205), (2, 3, 169, 51, 206), (2, 3, 137, 50, 207), (2, 2, 524060, 49, 208), (2, 1, 523787, 48, 209), (2, 1, 229507, 47, 210), (2, 1, 57475, 46, 211), (2, 1, 14467, 45, 212), (2, 1, 899, 44, 213), (2, 1, 393347, 43, 214), (2, 1, 131203, 42, 215), (2, 1, 32899, 41, 216), (2, 1, 8323, 40, 217), (2, 1, 2179, 39, 218), (2, 1, 643, 38, 219), (2, 1, 139, 37, 220), (2, 1, 131, 36, 221), (2, 11, 3840, 35, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 7936, 34, 223), (2, 13, 16128, 33, 224), (2, 14, 32512, 32, 225), (2, 15, 65280, 31, 226), (2, 16, 130816, 30, 227), (2, 17, 261888, 29, 228), (2, 18, 524032, 28, 229), (2, 2, 452, 27, 230), (2, 2, 524108, 26, 231), (2, 19, 524740, 25, 232), (2, 19, 1048396, 24, 233), (2, 20, 1573316, 23, 234), (2, 20, 2096972, 22, 235), (2, 21, 3670468, 21, 236), (2, 21, 4194124, 20, 237), (2, 22, 7864772, 19, 238), (2, 22, 8388428, 18, 239), (2, 23, 16253380, 17, 240), (2, 23, 16777036, 16, 241), (2, 24, 33030596, 15, 242), (2, 24, 33554252, 14, 243), (2, 25, 66585028, 13, 244), (2, 25, 67108684, 12, 245), (2, 26, 133693892, 11, 246), (2, 26, 134217548, 10, 247), (2, 27, 267911620, 9, 248), (2, 27, 268435276, 8, 249), (2, 28, 536347076, 7, 250), (2, 28, 536870732, 6, 251), (2, 29, 1073217988, 5, 252), (2, 29, 1073741644, 4, 253), (2, 30, 2146959812, 3, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 30, 2147483468, 2, 255), (2, 31, 4294443460, 1, 256), (2, 31, 4294967116, 0, 257)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 32) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 32) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 32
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
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 32) (hI : Inv m d)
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
    (List.range 32).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 32).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 32).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 32) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 32, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 32, (∀ w ∈ m x, w < 32 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 131 258 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 32, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 131 258 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31053

theorem PEqualNP.Outside.L_lib_31053 : let N : List (List ℕ) := [[1, 3], [2, 4], [0, 19], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [0, 2], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31053.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
