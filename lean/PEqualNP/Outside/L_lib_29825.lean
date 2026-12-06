import Mathlib

namespace PEqualNP.Outside.L_lib_29825

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[8, 10], [3, 4], [0, 6], [4, 5], [5, 12], [0, 2], [0, 7], [8, 9], [1, 3], [0, 8], [8, 11], [1, 8], [5, 13], [2, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 8 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 8 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(13, [358, 359, 0, 360, 352, 0, 361, 362, 360, 363, 364, 365, 351, 0]), (13, [349, 350, 0, 351, 352, 0, 353, 354, 351, 355, 356, 357, 351, 0]), (10, [117, 175, 117, 119, 270, 231, 122, 333, 0, 124, 0, 0, 177, 159]), (0, [0, 171, 107, 108, 269, 226, 111, 332, 0, 113, 0, 173, 174, 157]), (11, [147, 0, 147, 148, 268, 267, 101, 331, 0, 152, 147, 0, 170, 154]), (10, [117, 166, 117, 119, 167, 231, 122, 333, 0, 124, 0, 0, 168, 159]), (0, [0, 162, 107, 108, 163, 226, 111, 332, 0, 113, 0, 164, 165, 157]), (11, [147, 0, 147, 148, 160, 267, 101, 331, 0, 152, 147, 0, 161, 154]), (5, [0, 331, 0, 102, 331, 0, 345, 223, 331, 238, 10, 9, 347, 348]), (10, [117, 118, 117, 119, 230, 231, 122, 333, 0, 124, 0, 0, 232, 233]), (0, [0, 106, 107, 108, 225, 226, 111, 332, 0, 113, 0, 346, 228, 229]), (10, [117, 175, 117, 119, 176, 158, 122, 333, 0, 124, 0, 0, 177, 159]), (0, [0, 171, 107, 108, 172, 155, 111, 332, 0, 113, 0, 173, 174, 157]), (11, [147, 0, 147, 148, 169, 150, 101, 331, 0, 152, 147, 0, 170, 154]), (10, [117, 166, 117, 119, 167, 158, 122, 333, 0, 124, 0, 0, 168, 159]), (0, [0, 162, 107, 108, 163, 155, 111, 332, 0, 113, 0, 164, 165, 157]), (11, [147, 0, 147, 148, 160, 150, 101, 331, 0, 152, 147, 0, 161, 154]), (6, [0, 334, 335, 336, 337, 338, 0, 0, 339, 340, 341, 342, 343, 344]), (10, [117, 118, 117, 119, 120, 158, 122, 333, 0, 124, 0, 0, 125, 159]), (0, [0, 106, 107, 108, 109, 155, 111, 332, 0, 113, 0, 156, 115, 157]), (11, [147, 0, 147, 148, 149, 150, 101, 331, 0, 152, 147, 0, 153, 154]), (12, [325, 326, 327, 141, 326, 0, 294, 263, 326, 328, 329, 330, 0, 0]), (4, [318, 319, 320, 320, 0, 0, 292, 254, 319, 321, 322, 323, 0, 324]), (5, [0, 310, 0, 102, 310, 0, 311, 223, 310, 312, 25, 24, 316, 317]), (10, [117, 118, 117, 119, 230, 231, 122, 315, 0, 124, 0, 0, 232, 233]), (0, [0, 106, 107, 108, 225, 226, 111, 313, 0, 113, 0, 314, 228, 229]), (10, [117, 118, 117, 308, 120, 158, 122, 309, 0, 124, 0, 0, 125, 126]), (0, [0, 106, 107, 306, 109, 155, 111, 307, 0, 113, 0, 156, 115, 116]), (11, [147, 0, 147, 300, 149, 301, 302, 303, 0, 304, 147, 0, 153, 305]), (13, [296, 297, 0, 95, 95, 0, 289, 97, 95, 98, 298, 299, 95, 0]), (12, [259, 260, 261, 141, 260, 0, 294, 295, 260, 264, 265, 266, 0, 0]), (4, [250, 251, 252, 252, 0, 0, 292, 293, 251, 255, 256, 257, 0, 258])],
    [(5, [0, 152, 0, 102, 152, 0, 291, 237, 152, 238, 66, 65, 248, 249]), (5, [0, 101, 0, 102, 101, 0, 290, 104, 101, 105, 35, 34, 127, 128]), (10, [117, 118, 117, 119, 120, 158, 122, 123, 0, 124, 0, 0, 125, 126]), (0, [0, 106, 107, 108, 109, 155, 111, 112, 0, 113, 0, 114, 115, 116]), (13, [218, 219, 0, 95, 95, 0, 289, 97, 95, 98, 220, 221, 95, 0]), (12, [259, 260, 261, 141, 260, 0, 287, 288, 260, 264, 265, 266, 0, 0]), (4, [250, 251, 252, 252, 0, 0, 285, 286, 251, 255, 256, 257, 0, 258]), (10, [117, 175, 117, 119, 284, 121, 122, 123, 0, 124, 0, 0, 177, 159]), (0, [0, 171, 107, 108, 283, 110, 111, 112, 0, 113, 0, 173, 174, 157]), (11, [147, 0, 147, 148, 282, 281, 101, 151, 0, 152, 147, 0, 170, 154]), (10, [117, 166, 117, 119, 167, 121, 122, 123, 0, 124, 0, 0, 168, 159]), (0, [0, 162, 107, 108, 163, 110, 111, 112, 0, 113, 0, 164, 165, 157]), (11, [147, 0, 147, 148, 160, 281, 101, 151, 0, 152, 147, 0, 161, 154]), (12, [259, 260, 261, 141, 260, 0, 142, 263, 260, 264, 265, 266, 0, 0]), (4, [250, 251, 252, 252, 0, 0, 132, 254, 251, 255, 256, 257, 0, 258]), (5, [0, 101, 0, 102, 101, 0, 103, 104, 101, 105, 49, 48, 127, 128]), (10, [117, 118, 117, 119, 278, 121, 122, 123, 0, 124, 0, 0, 279, 280]), (0, [0, 106, 107, 108, 275, 110, 111, 112, 0, 113, 0, 114, 276, 277]), (10, [117, 175, 117, 119, 274, 245, 122, 123, 0, 124, 0, 0, 177, 159]), (0, [0, 171, 107, 108, 273, 240, 111, 112, 0, 113, 0, 173, 174, 157]), (11, [147, 0, 147, 148, 272, 271, 101, 151, 0, 152, 147, 0, 170, 154]), (10, [117, 166, 117, 119, 167, 245, 122, 123, 0, 124, 0, 0, 168, 159]), (0, [0, 162, 107, 108, 163, 240, 111, 112, 0, 113, 0, 164, 165, 157]), (11, [147, 0, 147, 148, 160, 271, 101, 151, 0, 152, 147, 0, 161, 154]), (10, [117, 175, 117, 119, 270, 231, 122, 123, 0, 124, 0, 0, 177, 159]), (0, [0, 171, 107, 108, 269, 226, 111, 112, 0, 113, 0, 173, 174, 157]), (11, [147, 0, 147, 148, 268, 267, 101, 151, 0, 152, 147, 0, 170, 154]), (10, [117, 166, 117, 119, 167, 231, 122, 123, 0, 124, 0, 0, 168, 159]), (0, [0, 162, 107, 108, 163, 226, 111, 112, 0, 113, 0, 164, 165, 157]), (11, [147, 0, 147, 148, 160, 267, 101, 151, 0, 152, 147, 0, 161, 154]), (12, [259, 260, 261, 141, 260, 0, 262, 263, 260, 264, 265, 266, 0, 0]), (4, [250, 251, 252, 252, 0, 0, 253, 254, 251, 255, 256, 257, 0, 258])],
    [(5, [0, 152, 0, 102, 152, 0, 236, 237, 152, 238, 66, 65, 248, 249]), (10, [117, 118, 117, 119, 244, 245, 122, 123, 0, 124, 0, 0, 246, 247]), (0, [0, 106, 107, 108, 239, 240, 111, 112, 0, 113, 0, 241, 242, 243]), (5, [0, 151, 0, 102, 151, 0, 222, 223, 151, 224, 69, 68, 234, 235]), (10, [117, 118, 117, 119, 230, 231, 122, 123, 0, 124, 0, 0, 232, 233]), (0, [0, 106, 107, 108, 225, 226, 111, 112, 0, 113, 0, 227, 228, 229]), (13, [218, 219, 0, 95, 95, 0, 96, 97, 95, 98, 220, 221, 95, 0]), (13, [210, 211, 0, 212, 211, 0, 213, 214, 211, 215, 216, 217, 211, 0]), (1, [95, 0, 95, 0, 0, 188, 189, 190, 191, 192, 95, 95, 74, 73]), (12, [202, 203, 204, 141, 203, 0, 205, 206, 203, 207, 208, 209, 0, 0]), (4, [193, 194, 195, 195, 0, 0, 196, 197, 194, 198, 199, 200, 0, 201]), (10, [117, 184, 117, 119, 185, 158, 122, 123, 0, 124, 0, 0, 186, 187]), (0, [0, 179, 107, 108, 180, 155, 111, 112, 0, 113, 0, 181, 182, 183]), (11, [147, 0, 147, 148, 178, 150, 101, 151, 0, 152, 147, 0, 161, 154]), (10, [117, 175, 117, 119, 176, 158, 122, 123, 0, 124, 0, 0, 177, 159]), (0, [0, 171, 107, 108, 172, 155, 111, 112, 0, 113, 0, 173, 174, 157]), (11, [147, 0, 147, 148, 169, 150, 101, 151, 0, 152, 147, 0, 170, 154]), (10, [117, 166, 117, 119, 167, 158, 122, 123, 0, 124, 0, 0, 168, 159]), (0, [0, 162, 107, 108, 163, 155, 111, 112, 0, 113, 0, 164, 165, 157]), (11, [147, 0, 147, 148, 160, 150, 101, 151, 0, 152, 147, 0, 161, 154]), (10, [117, 118, 117, 119, 120, 158, 122, 123, 0, 124, 0, 0, 125, 159]), (0, [0, 106, 107, 108, 109, 155, 111, 112, 0, 113, 0, 156, 115, 157]), (11, [147, 0, 147, 148, 149, 150, 101, 151, 0, 152, 147, 0, 153, 154]), (12, [138, 139, 140, 141, 139, 0, 142, 143, 139, 144, 145, 146, 0, 0]), (4, [129, 130, 131, 131, 0, 0, 132, 133, 130, 134, 135, 136, 0, 137]), (5, [0, 101, 0, 102, 101, 0, 103, 104, 101, 105, 91, 90, 127, 128]), (10, [117, 118, 117, 119, 120, 121, 122, 123, 0, 124, 0, 0, 125, 126]), (0, [0, 106, 107, 108, 109, 110, 111, 112, 0, 113, 0, 114, 115, 116]), (13, [93, 94, 0, 95, 95, 0, 96, 97, 95, 98, 99, 100, 95, 0])]]

def leaves : List (List (Nat × Nat)) := [
  [(108, 12563), (108, 12562), (3079, 12568), (3079, 12632), (3079, 12696), (3079, 13080), (108, 13586), (108, 14610), (3141, 306), (15383, 296), (15383, 360), (3141, 434), (3141, 818), (12311, 1320), (5, 1338), (13, 1330), (53, 450), (37, 12634), (69, 1338), (133, 1338), (517, 1338), (2117, 1330), (4133, 450), (8197, 450), (1029, 2362), (13335, 2344), (1037, 2354), (1077, 450), (1061, 12634), (1093, 2362), (1157, 2362), (1541, 2362)],
  [(5157, 450), (9221, 450), (3141, 4402), (3141, 8498), (108, 275), (108, 274), (92, 4387), (7207, 344), (108, 402), (108, 786), (108, 1298), (108, 2322), (8284, 4387), (108, 4371), (108, 4370), (4188, 8483), (11271, 4376), (11271, 4440), (108, 4498), (108, 4882), (108, 5394), (108, 6418), (3077, 314), (3085, 306), (3125, 450), (3109, 12754), (3205, 306), (3589, 306), (7205, 450), (11269, 306), (37, 12762), (14359, 1320)],
  [(8197, 1330), (1061, 12762), (9221, 2354), (3093, 4386), (15365, 306), (23, 1320), (21, 1322), (2071, 1320), (12293, 1330), (1047, 2344), (1045, 2346), (13317, 2354), (3125, 8642), (7173, 306), (4119, 1320), (53, 8642), (6167, 1320), (4101, 1330), (5143, 2344), (1077, 8642), (5125, 2354), (15381, 298), (15, 1312), (12309, 1322), (2063, 1312), (12293, 1312), (8197, 1312), (1039, 2336), (13333, 2346), (13317, 2336), (9221, 2336), (3111, 12568)],
  [(60, 322), (60, 386), (60, 258), (60, 770), (44, 275), (44, 274), (28, 4387), (44, 338), (44, 402), (44, 786), (44, 1298), (44, 2322), (7207, 8472), (44, 4371), (44, 4370), (4124, 8483), (44, 4434), (44, 4498), (44, 4882), (44, 5394), (44, 6418), (36, 12563), (36, 12562), (36, 12570), (36, 12626), (36, 12690), (36, 13074), (36, 13586), (36, 14610), (748, 12563), (748, 12562), (748, 13586)],
  [(748, 14610), (3205, 370), (15383, 424), (3205, 818), (53, 386), (37, 12698), (2181, 1330), (4133, 386), (8197, 386), (1077, 386), (1061, 12698), (5157, 386), (9221, 386), (3205, 4402), (3205, 8498), (3589, 370), (3589, 434), (15383, 808), (53, 770), (37, 13082), (2565, 1330), (4133, 770), (8197, 770), (1077, 770), (1061, 13082), (5157, 770), (9221, 770), (3589, 4402), (3589, 8498), (748, 275), (748, 274), (732, 4387)],
  [(684, 338), (7207, 408), (7207, 792), (748, 1298), (748, 2322), (8924, 4387), (748, 4371), (748, 4370), (4828, 8483), (684, 4434), (11271, 4504), (11271, 4888), (748, 5394), (748, 6418), (3109, 12690), (3125, 8578), (53, 8578), (1077, 8578), (3109, 13074), (3125, 8962), (53, 8962), (1077, 8962), (53, 322), (4133, 322), (8197, 322), (1077, 322), (5157, 322), (9221, 322), (3109, 12626), (3125, 8514), (53, 8514), (1077, 8514)],
  [(556, 338), (556, 402), (556, 4434), (556, 4498), (3079, 12760), (15383, 488), (3589, 498), (7207, 472), (620, 402), (11271, 4568), (620, 4498), (236, 12563), (236, 12562), (236, 13586), (236, 14610), (3133, 450), (3109, 450), (3141, 298), (3717, 298), (3589, 450), (11269, 450), (61, 450), (645, 1322), (1085, 450), (1669, 2346), (3213, 306), (3213, 370), (3213, 818), (141, 1330), (2189, 1330), (1165, 2354), (3213, 4402)],
  [(3213, 8498), (236, 275), (236, 274), (220, 4387), (236, 786), (236, 1298), (236, 2322), (8412, 4387), (236, 4371), (236, 4370), (4316, 8483), (236, 4882), (236, 5394), (236, 6418), (3717, 306), (645, 1338), (1669, 2362), (12374, 297), (68, 307), (76, 307), (116, 386), (100, 386), (3239, 12632), (612, 386), (15446, 297), (14422, 297), (4196, 386), (8260, 386), (3717, 370), (2693, 1330), (3717, 4402), (3717, 8498)],
  [(228, 12553), (228, 12554), (3127, 12552), (228, 12562), (3127, 12744), (3127, 12680), (3127, 13064), (228, 13576), (228, 14600), (228, 8457), (228, 8458), (3127, 8456), (3127, 8648), (3127, 8584), (3127, 8968), (228, 9480), (228, 10504)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 93 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 93
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

private def g_s1 : Graph := extend g_0 7 0

private def g_s2 : Graph := extend g_s1 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 92 (extend g_s2 1 2) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 1 6

private def g_s4 : Graph := extend g_s3 13 6

private def g_s5 : Graph := extend g_s4 8 2

private def g_s6 : Graph := extend g_s5 11 6

private def g_s7 : Graph := extend g_s6 3 0

private def g_s8 : Graph := extend g_s7 9 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 89 (extend g_s8 2 8) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 54) (b := 265) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 60) (b := 450) sub' (by decide)
  · exact good_sound (a := 52) (b := 450) sub' (by decide)
  · exact good_sound (a := 36) (b := 12754) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 700) (b := 323) sub' (by decide)
  · exact sound deg 3 89 _ sub' cert_1
  · exact good_sound (a := 572) (b := 450) sub' (by decide)
  · exact good_sound (a := 3126) (b := 265) sub' (by decide)
  · exact good_sound (a := 2102) (b := 265) sub' (by decide)
  · exact good_sound (a := 4132) (b := 450) sub' (by decide)
  · exact good_sound (a := 8196) (b := 450) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 710) (b := 265) sub' (by decide)
  · exact good_sound (a := 708) (b := 307) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 756) (b := 265) sub' (by decide)
  · exact good_sound (a := 740) (b := 265) sub' (by decide)
  · exact good_sound (a := 708) (b := 307) sub' (by decide)
  · exact good_sound (a := 708) (b := 307) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 3780) (b := 307) sub' (by decide)
  · exact good_sound (a := 2756) (b := 307) sub' (by decide)
  · exact good_sound (a := 12996) (b := 307) sub' (by decide)
  · exact good_sound (a := 8900) (b := 307) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_7 deg sub'
  · exact good_sound (a := 3141) (b := 266) sub' (by decide)
  · exact good_sound (a := 76) (b := 307) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 3148) (b := 307) sub' (by decide)
  · exact good_sound (a := 2124) (b := 307) sub' (by decide)
  · exact good_sound (a := 3127) (b := 12616) sub' (by decide)
  · exact good_sound (a := 3127) (b := 8520) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 12634) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 12634) sub' (by decide)
  · exact good_sound (a := 3133) (b := 450) sub' (by decide)
  · exact good_sound (a := 3125) (b := 450) sub' (by decide)
  · exact good_sound (a := 3109) (b := 450) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 3205) (b := 12634) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 450) sub' (by decide)
  · exact good_sound (a := 3077) (b := 12634) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 450) sub' (by decide)
  · exact good_sound (a := 11269) (b := 450) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 124) (b := 257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3119) (b := 12752) sub' (by decide)
  · exact good_sound (a := 12380) (b := 289) sub' (by decide)
  · exact good_sound (a := 3135) (b := 448) sub' (by decide)
  · exact good_sound (a := 3135) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3135) (b := 768) sub' (by decide)
  · exact good_sound (a := 124) (b := 1280) sub' (by decide)
  · exact good_sound (a := 124) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3135) (b := 12736) sub' (by decide)
  · exact good_sound (a := 3135) (b := 8640) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 108) (b := 12563) sub' (by decide)
  · exact good_sound (a := 108) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3143) (b := 12568) sub' (by decide)
  · exact good_sound (a := 108) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 108) (b := 12690) sub' (by decide)
  · exact good_sound (a := 108) (b := 12562) sub' (by decide)
  · exact good_sound (a := 108) (b := 13074) sub' (by decide)
  · exact good_sound (a := 108) (b := 13586) sub' (by decide)
  · exact good_sound (a := 108) (b := 14610) sub' (by decide)
  · exact good_sound (a := 108) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 88 (extend g_s2 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 87 (extend g_s2 1 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 124) (b := 259) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 92 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12380) (b := 291) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 124) (b := 386) sub' (by decide)
  · exact good_sound (a := 124) (b := 258) sub' (by decide)
  · exact good_sound (a := 124) (b := 770) sub' (by decide)
  · exact good_sound (a := 124) (b := 1282) sub' (by decide)
  · exact good_sound (a := 124) (b := 2306) sub' (by decide)
  · exact sound deg 2 88 _ sub' cert_2
  · exact sound deg 2 87 _ sub' cert_3

private def g_s9 : Graph := extend g_s1 6 5

private def g_s10 : Graph := extend g_s9 13 6

private def g_s11 : Graph := extend g_s10 3 2

private def g_s12 : Graph := extend g_s11 9 5

private def g_s13 : Graph := extend g_s12 2 8

private def g_s14 : Graph := extend g_s13 8 2

private def g_s15 : Graph := extend g_s14 1 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 86 (extend g_s15 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 85 (extend g_s15 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 84 (extend g_s15 5 11) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 86 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact good_sound (a := 15383) (b := 296) sub' (by decide)
  · exact good_sound (a := 3143) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15383) (b := 360) sub' (by decide)
  · exact good_sound (a := 15383) (b := 424) sub' (by decide)
  · exact good_sound (a := 15383) (b := 296) sub' (by decide)
  · exact good_sound (a := 15383) (b := 808) sub' (by decide)
  · exact sound deg 2 85 _ sub' cert_5
  · exact sound deg 2 84 _ sub' cert_6
  · exact good_sound (a := 3143) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3143) (b := 8488) sub' (by decide)

private def g_s16 : Graph := extend g_s14 1 12

private def g_s17 : Graph := extend g_s16 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 83 (extend g_s17 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 82 (extend g_s17 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 81 (extend g_s17 5 11) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 83 _ sub' cert_7
  · exact absurd (by decide) hn
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 15367) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3095) (b := 360) sub' (by decide)
  · exact good_sound (a := 3095) (b := 424) sub' (by decide)
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 3095) (b := 808) sub' (by decide)
  · exact sound deg 2 82 _ sub' cert_8
  · exact sound deg 2 81 _ sub' cert_9
  · exact good_sound (a := 3095) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3095) (b := 8488) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 100) (b := 275) sub' (by decide)
  · exact good_sound (a := 100) (b := 274) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 7207) (b := 280) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 472) sub' (by decide)
  · exact good_sound (a := 100) (b := 402) sub' (by decide)
  · exact good_sound (a := 100) (b := 274) sub' (by decide)
  · exact good_sound (a := 100) (b := 786) sub' (by decide)
  · exact good_sound (a := 100) (b := 1298) sub' (by decide)
  · exact good_sound (a := 100) (b := 2322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 8664) sub' (by decide)

private def g_s18 : Graph := extend g_s14 1 13

private def g_s19 : Graph := extend g_s18 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 80 (extend g_s19 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 79 (extend g_s19 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 78 (extend g_s19 5 11) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 80 _ sub' cert_10
  · exact absurd (by decide) hn
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 11271) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7191) (b := 360) sub' (by decide)
  · exact good_sound (a := 7191) (b := 424) sub' (by decide)
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 7191) (b := 808) sub' (by decide)
  · exact sound deg 2 79 _ sub' cert_11
  · exact sound deg 2 78 _ sub' cert_12
  · exact good_sound (a := 11271) (b := 4392) sub' (by decide)
  · exact good_sound (a := 7191) (b := 8488) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 100) (b := 4371) sub' (by decide)
  · exact good_sound (a := 100) (b := 4370) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 11271) (b := 4376) sub' (by decide)
  · exact good_sound (a := 100) (b := 4370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11271) (b := 4568) sub' (by decide)
  · exact good_sound (a := 100) (b := 4498) sub' (by decide)
  · exact good_sound (a := 100) (b := 4370) sub' (by decide)
  · exact good_sound (a := 100) (b := 4882) sub' (by decide)
  · exact good_sound (a := 100) (b := 5394) sub' (by decide)
  · exact good_sound (a := 100) (b := 6418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 12760) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3079) (b := 12760) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3111) (b := 12760) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 100) (b := 386) sub' (by decide)
  · exact good_sound (a := 100) (b := 258) sub' (by decide)
  · exact good_sound (a := 100) (b := 770) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12760) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12760) sub' (by decide)
  · exact node_16 deg sub'
  · exact node_18 deg sub'

private def g_s20 : Graph := extend g_s13 8 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 77 (extend g_s20 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 76 (extend g_s20 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 75 (extend g_s20 5 11) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 77 _ sub' cert_13
  · exact absurd (by decide) hn
  · exact good_sound (a := 15383) (b := 296) sub' (by decide)
  · exact good_sound (a := 3087) (b := 304) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3087) (b := 352) sub' (by decide)
  · exact good_sound (a := 3087) (b := 416) sub' (by decide)
  · exact good_sound (a := 3087) (b := 288) sub' (by decide)
  · exact good_sound (a := 3087) (b := 800) sub' (by decide)
  · exact sound deg 2 76 _ sub' cert_14
  · exact sound deg 2 75 _ sub' cert_15
  · exact good_sound (a := 3087) (b := 4384) sub' (by decide)
  · exact good_sound (a := 3087) (b := 8480) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 100) (b := 257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3087) (b := 12752) sub' (by decide)
  · exact node_20 deg sub'
  · exact good_sound (a := 3087) (b := 448) sub' (by decide)
  · exact good_sound (a := 3087) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3087) (b := 768) sub' (by decide)
  · exact good_sound (a := 100) (b := 1280) sub' (by decide)
  · exact good_sound (a := 100) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3087) (b := 12736) sub' (by decide)
  · exact good_sound (a := 3087) (b := 8640) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12310) (b := 297) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12) (b := 307) sub' (by decide)
  · exact good_sound (a := 12308) (b := 297) sub' (by decide)
  · exact good_sound (a := 36) (b := 12627) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 676) (b := 12627) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 548) (b := 12627) sub' (by decide)
  · exact good_sound (a := 15382) (b := 297) sub' (by decide)
  · exact good_sound (a := 14358) (b := 297) sub' (by decide)
  · exact good_sound (a := 12292) (b := 307) sub' (by decide)
  · exact good_sound (a := 8196) (b := 307) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 13014) (b := 297) sub' (by decide)
  · exact good_sound (a := 708) (b := 307) sub' (by decide)
  · exact good_sound (a := 716) (b := 307) sub' (by decide)
  · exact good_sound (a := 13012) (b := 297) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 708) (b := 307) sub' (by decide)
  · exact good_sound (a := 708) (b := 307) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 16086) (b := 297) sub' (by decide)
  · exact good_sound (a := 15062) (b := 297) sub' (by decide)
  · exact good_sound (a := 12996) (b := 307) sub' (by decide)
  · exact good_sound (a := 8900) (b := 307) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 100) (b := 265) sub' (by decide)
  · exact good_sound (a := 100) (b := 266) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 456) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 100) (b := 1288) sub' (by decide)
  · exact good_sound (a := 100) (b := 2312) sub' (by decide)
  · exact good_sound (a := 3127) (b := 12744) sub' (by decide)
  · exact good_sound (a := 3127) (b := 8648) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 100) (b := 12563) sub' (by decide)
  · exact good_sound (a := 100) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 100) (b := 12570) sub' (by decide)
  · exact good_sound (a := 100) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_10 deg sub'
  · exact good_sound (a := 100) (b := 12690) sub' (by decide)
  · exact good_sound (a := 100) (b := 12562) sub' (by decide)
  · exact good_sound (a := 100) (b := 13074) sub' (by decide)
  · exact good_sound (a := 100) (b := 13586) sub' (by decide)
  · exact good_sound (a := 100) (b := 14610) sub' (by decide)
  · exact good_sound (a := 100) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private def g_s21 : Graph := extend g_s1 6 8

private def g_s22 : Graph := extend g_s21 2 3

private def g_s23 : Graph := extend g_s22 13 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 72 (extend g_s23 9 3) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 13014) (b := 297) sub' (by decide)
  · exact good_sound (a := 708) (b := 12570) sub' (by decide)
  · exact sound deg 3 72 _ sub' cert_16
  · exact good_sound (a := 13012) (b := 297) sub' (by decide)
  · exact good_sound (a := 740) (b := 12570) sub' (by decide)
  · exact good_sound (a := 708) (b := 12570) sub' (by decide)
  · exact good_sound (a := 708) (b := 12570) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 16086) (b := 297) sub' (by decide)
  · exact good_sound (a := 15062) (b := 297) sub' (by decide)
  · exact good_sound (a := 12996) (b := 297) sub' (by decide)
  · exact good_sound (a := 8900) (b := 297) sub' (by decide)

private theorem node_22 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 44) (b := 12563) sub' (by decide)
  · exact good_sound (a := 44) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_23 deg sub'
  · exact good_sound (a := 44) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 44) (b := 12626) sub' (by decide)
  · exact good_sound (a := 44) (b := 12690) sub' (by decide)
  · exact good_sound (a := 44) (b := 12562) sub' (by decide)
  · exact good_sound (a := 44) (b := 13074) sub' (by decide)
  · exact good_sound (a := 44) (b := 13586) sub' (by decide)
  · exact good_sound (a := 44) (b := 14610) sub' (by decide)
  · exact good_sound (a := 44) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 71 (extend g_s21 2 5) = true := by
  decide +kernel

private def g_s24 : Graph := extend g_s21 2 7

private def g_s25 : Graph := extend g_s24 9 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 70 (extend g_s25 1 2) = true := by
  decide +kernel

private def g_s26 : Graph := extend g_s25 1 7

private def g_s27 : Graph := extend g_s26 11 7

private def g_s28 : Graph := extend g_s27 3 0

private def g_s29 : Graph := extend g_s28 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 67 (extend g_s29 8 2) = true := by
  decide +kernel

private theorem node_29 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 764) (b := 257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 67 _ sub' cert_19
  · exact absurd (by decide) hn
  · exact good_sound (a := 3087) (b := 12688) sub' (by decide)
  · exact good_sound (a := 13020) (b := 289) sub' (by decide)
  · exact good_sound (a := 3087) (b := 320) sub' (by decide)
  · exact good_sound (a := 3087) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3087) (b := 768) sub' (by decide)
  · exact good_sound (a := 764) (b := 1280) sub' (by decide)
  · exact good_sound (a := 764) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3087) (b := 12672) sub' (by decide)
  · exact good_sound (a := 3087) (b := 8576) sub' (by decide)

private theorem node_28 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 748) (b := 12563) sub' (by decide)
  · exact good_sound (a := 3205) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3207) (b := 12568) sub' (by decide)
  · exact good_sound (a := 3205) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3205) (b := 12626) sub' (by decide)
  · exact node_29 deg sub'
  · exact good_sound (a := 3205) (b := 12562) sub' (by decide)
  · exact good_sound (a := 3205) (b := 13074) sub' (by decide)
  · exact good_sound (a := 748) (b := 13586) sub' (by decide)
  · exact good_sound (a := 748) (b := 14610) sub' (by decide)
  · exact good_sound (a := 3205) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_27 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_28 deg sub'
  · exact good_sound (a := 3205) (b := 266) sub' (by decide)
  · exact good_sound (a := 716) (b := 307) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 3788) (b := 307) sub' (by decide)
  · exact good_sound (a := 2764) (b := 307) sub' (by decide)
  · exact good_sound (a := 13004) (b := 307) sub' (by decide)
  · exact good_sound (a := 8908) (b := 307) sub' (by decide)

private theorem node_26 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 386) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 386) sub' (by decide)
  · exact good_sound (a := 3133) (b := 386) sub' (by decide)
  · exact good_sound (a := 3125) (b := 386) sub' (by decide)
  · exact good_sound (a := 3109) (b := 386) sub' (by decide)
  · exact good_sound (a := 3141) (b := 386) sub' (by decide)
  · exact node_27 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 386) sub' (by decide)
  · exact good_sound (a := 3077) (b := 386) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 386) sub' (by decide)
  · exact good_sound (a := 11269) (b := 386) sub' (by decide)

private def g_s30 : Graph := extend g_s25 1 9

private def g_s31 : Graph := extend g_s30 11 9

private def g_s32 : Graph := extend g_s31 3 0

private def g_s33 : Graph := extend g_s32 13 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 64 (extend g_s33 8 2) = true := by
  decide +kernel

private theorem node_33 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 764) (b := 257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 64 _ sub' cert_20
  · exact absurd (by decide) hn
  · exact good_sound (a := 3087) (b := 13072) sub' (by decide)
  · exact good_sound (a := 13020) (b := 289) sub' (by decide)
  · exact good_sound (a := 3087) (b := 320) sub' (by decide)
  · exact good_sound (a := 3087) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3087) (b := 768) sub' (by decide)
  · exact good_sound (a := 764) (b := 1280) sub' (by decide)
  · exact good_sound (a := 764) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3087) (b := 13056) sub' (by decide)
  · exact good_sound (a := 3087) (b := 8960) sub' (by decide)

private theorem node_32 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 748) (b := 12563) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3591) (b := 12568) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 12626) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact node_33 deg sub'
  · exact good_sound (a := 748) (b := 13586) sub' (by decide)
  · exact good_sound (a := 748) (b := 14610) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_31 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_32 deg sub'
  · exact good_sound (a := 3589) (b := 266) sub' (by decide)
  · exact good_sound (a := 716) (b := 307) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 3788) (b := 307) sub' (by decide)
  · exact good_sound (a := 2764) (b := 307) sub' (by decide)
  · exact good_sound (a := 13004) (b := 307) sub' (by decide)
  · exact good_sound (a := 8908) (b := 307) sub' (by decide)

private theorem node_30 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 770) sub' (by decide)
  · exact good_sound (a := 3133) (b := 770) sub' (by decide)
  · exact good_sound (a := 3125) (b := 770) sub' (by decide)
  · exact good_sound (a := 3109) (b := 770) sub' (by decide)
  · exact good_sound (a := 3141) (b := 770) sub' (by decide)
  · exact good_sound (a := 3205) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_31 deg sub'
  · exact good_sound (a := 3077) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 770) sub' (by decide)
  · exact good_sound (a := 11269) (b := 770) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 63 (extend g_s25 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 62 (extend g_s25 1 13) = true := by
  decide +kernel

private theorem node_25 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 764) (b := 259) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 70 _ sub' cert_18
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13020) (b := 291) sub' (by decide)
  · exact good_sound (a := 700) (b := 322) sub' (by decide)
  · exact node_26 deg sub'
  · exact good_sound (a := 764) (b := 258) sub' (by decide)
  · exact node_30 deg sub'
  · exact good_sound (a := 764) (b := 1282) sub' (by decide)
  · exact good_sound (a := 764) (b := 2306) sub' (by decide)
  · exact sound deg 2 63 _ sub' cert_21
  · exact sound deg 2 62 _ sub' cert_22

private def g_s34 : Graph := extend g_s24 9 5

private def g_s35 : Graph := extend g_s34 13 7

private def g_s36 : Graph := extend g_s35 3 2

private def g_s37 : Graph := extend g_s36 1 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 3 67 (extend g_s37 11 7) = true := by
  decide +kernel

private theorem node_37 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s37 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s37 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 12698) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 12698) sub' (by decide)
  · exact good_sound (a := 3085) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3125) (b := 386) sub' (by decide)
  · exact good_sound (a := 3109) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3141) (b := 12690) sub' (by decide)
  · exact sound deg 3 67 _ sub' cert_23
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3077) (b := 12698) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 386) sub' (by decide)
  · exact good_sound (a := 11269) (b := 386) sub' (by decide)

private def g_s38 : Graph := extend g_s36 1 12

private def g_s39 : Graph := extend g_s38 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 61 (extend g_s39 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 60 (extend g_s39 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 59 (extend g_s39 5 11) = true := by
  decide +kernel

private theorem node_39 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s39 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s39 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 61 _ sub' cert_24
  · exact absurd (by decide) hn
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 15367) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3095) (b := 360) sub' (by decide)
  · exact good_sound (a := 3095) (b := 424) sub' (by decide)
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 3095) (b := 808) sub' (by decide)
  · exact sound deg 2 60 _ sub' cert_25
  · exact sound deg 2 59 _ sub' cert_26
  · exact good_sound (a := 3095) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3095) (b := 8488) sub' (by decide)

private theorem node_38 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s38 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s38 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 275) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact node_39 deg sub'
  · exact good_sound (a := 7207) (b := 280) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 676) (b := 338) sub' (by decide)
  · exact good_sound (a := 7207) (b := 408) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact good_sound (a := 7207) (b := 792) sub' (by decide)
  · exact good_sound (a := 740) (b := 1298) sub' (by decide)
  · exact good_sound (a := 740) (b := 2322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 8600) sub' (by decide)

private def g_s40 : Graph := extend g_s36 1 13

private def g_s41 : Graph := extend g_s40 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 58 (extend g_s41 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 57 (extend g_s41 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 56 (extend g_s41 5 11) = true := by
  decide +kernel

private theorem node_41 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s41 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s41 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 58 _ sub' cert_27
  · exact absurd (by decide) hn
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 11271) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7191) (b := 360) sub' (by decide)
  · exact good_sound (a := 7191) (b := 424) sub' (by decide)
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 7191) (b := 808) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_28
  · exact sound deg 2 56 _ sub' cert_29
  · exact good_sound (a := 11271) (b := 4392) sub' (by decide)
  · exact good_sound (a := 7191) (b := 8488) sub' (by decide)

private theorem node_40 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s40 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s40 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 4371) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact node_41 deg sub'
  · exact good_sound (a := 11271) (b := 4376) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 676) (b := 4434) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4504) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4888) sub' (by decide)
  · exact good_sound (a := 740) (b := 5394) sub' (by decide)
  · exact good_sound (a := 740) (b := 6418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_36 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s36 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s36 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 12696) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3079) (b := 12696) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3111) (b := 12696) sub' (by decide)
  · exact good_sound (a := 676) (b := 322) sub' (by decide)
  · exact node_37 deg sub'
  · exact good_sound (a := 740) (b := 258) sub' (by decide)
  · exact good_sound (a := 3591) (b := 12696) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12696) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12696) sub' (by decide)
  · exact node_38 deg sub'
  · exact node_40 deg sub'

private theorem node_35 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s35 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s35 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 265) sub' (by decide)
  · exact good_sound (a := 740) (b := 266) sub' (by decide)
  · exact node_36 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 740) (b := 1288) sub' (by decide)
  · exact good_sound (a := 740) (b := 2312) sub' (by decide)
  · exact good_sound (a := 3127) (b := 12680) sub' (by decide)
  · exact good_sound (a := 3127) (b := 8584) sub' (by decide)

private def g_s42 : Graph := extend g_s34 13 9

private def g_s43 : Graph := extend g_s42 3 2

private def g_s44 : Graph := extend g_s43 1 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 3 64 (extend g_s44 11 9) = true := by
  decide +kernel

private theorem node_44 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s44 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s44 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 13082) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 13082) sub' (by decide)
  · exact good_sound (a := 3085) (b := 13074) sub' (by decide)
  · exact good_sound (a := 3125) (b := 770) sub' (by decide)
  · exact good_sound (a := 3109) (b := 13074) sub' (by decide)
  · exact good_sound (a := 3141) (b := 13074) sub' (by decide)
  · exact good_sound (a := 3205) (b := 13074) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 64 _ sub' cert_30
  · exact good_sound (a := 3077) (b := 13082) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 770) sub' (by decide)
  · exact good_sound (a := 11269) (b := 770) sub' (by decide)

private def g_s45 : Graph := extend g_s43 1 12

private def g_s46 : Graph := extend g_s45 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 2 55 (extend g_s46 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 54 (extend g_s46 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 53 (extend g_s46 5 11) = true := by
  decide +kernel

private theorem node_46 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s46 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s46 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 55 _ sub' cert_31
  · exact absurd (by decide) hn
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 15367) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3095) (b := 360) sub' (by decide)
  · exact good_sound (a := 3095) (b := 424) sub' (by decide)
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 3095) (b := 808) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_32
  · exact sound deg 2 53 _ sub' cert_33
  · exact good_sound (a := 3095) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3095) (b := 8488) sub' (by decide)

private theorem node_45 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s45 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s45 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 275) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact node_46 deg sub'
  · exact good_sound (a := 7207) (b := 280) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 676) (b := 338) sub' (by decide)
  · exact good_sound (a := 7207) (b := 408) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact good_sound (a := 7207) (b := 792) sub' (by decide)
  · exact good_sound (a := 740) (b := 1298) sub' (by decide)
  · exact good_sound (a := 740) (b := 2322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 8984) sub' (by decide)

private def g_s47 : Graph := extend g_s43 1 13

private def g_s48 : Graph := extend g_s47 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 52 (extend g_s48 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 2 51 (extend g_s48 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 2 50 (extend g_s48 5 11) = true := by
  decide +kernel

private theorem node_48 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s48 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s48 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 52 _ sub' cert_34
  · exact absurd (by decide) hn
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 11271) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7191) (b := 360) sub' (by decide)
  · exact good_sound (a := 7191) (b := 424) sub' (by decide)
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 7191) (b := 808) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_35
  · exact sound deg 2 50 _ sub' cert_36
  · exact good_sound (a := 11271) (b := 4392) sub' (by decide)
  · exact good_sound (a := 7191) (b := 8488) sub' (by decide)

private theorem node_47 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s47 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s47 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 4371) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact node_48 deg sub'
  · exact good_sound (a := 11271) (b := 4376) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 676) (b := 4434) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4504) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4888) sub' (by decide)
  · exact good_sound (a := 740) (b := 5394) sub' (by decide)
  · exact good_sound (a := 740) (b := 6418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_43 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s43 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s43 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3111) (b := 13080) sub' (by decide)
  · exact good_sound (a := 676) (b := 322) sub' (by decide)
  · exact good_sound (a := 3207) (b := 13080) sub' (by decide)
  · exact good_sound (a := 740) (b := 258) sub' (by decide)
  · exact node_44 deg sub'
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact node_45 deg sub'
  · exact node_47 deg sub'

private theorem node_42 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s42 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s42 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 265) sub' (by decide)
  · exact good_sound (a := 740) (b := 266) sub' (by decide)
  · exact node_43 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 740) (b := 1288) sub' (by decide)
  · exact good_sound (a := 740) (b := 2312) sub' (by decide)
  · exact good_sound (a := 3127) (b := 13064) sub' (by decide)
  · exact good_sound (a := 3127) (b := 8968) sub' (by decide)

private theorem node_34 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 12563) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 740) (b := 12570) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 676) (b := 12626) sub' (by decide)
  · exact node_35 deg sub'
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact node_42 deg sub'
  · exact good_sound (a := 740) (b := 13586) sub' (by decide)
  · exact good_sound (a := 740) (b := 14610) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_24 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 13014) (b := 297) sub' (by decide)
  · exact good_sound (a := 708) (b := 297) sub' (by decide)
  · exact node_25 deg sub'
  · exact good_sound (a := 13012) (b := 297) sub' (by decide)
  · exact node_34 deg sub'
  · exact good_sound (a := 708) (b := 297) sub' (by decide)
  · exact good_sound (a := 708) (b := 297) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 16086) (b := 297) sub' (by decide)
  · exact good_sound (a := 15062) (b := 297) sub' (by decide)
  · exact good_sound (a := 12996) (b := 297) sub' (by decide)
  · exact good_sound (a := 8900) (b := 297) sub' (by decide)

private def g_s49 : Graph := extend g_s21 2 8

private def g_s50 : Graph := extend g_s49 9 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 70 (extend g_s50 1 2) = true := by
  decide +kernel

private def g_s51 : Graph := extend g_s50 1 6

private def g_s52 : Graph := extend g_s51 11 6

private def g_s53 : Graph := extend g_s52 3 0

private def g_s54 : Graph := extend g_s53 13 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 3 47 (extend g_s54 8 2) = true := by
  decide +kernel

private theorem node_54 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s54 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s54 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 764) (b := 257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 47 _ sub' cert_38
  · exact absurd (by decide) hn
  · exact good_sound (a := 3087) (b := 12624) sub' (by decide)
  · exact good_sound (a := 13020) (b := 289) sub' (by decide)
  · exact good_sound (a := 3087) (b := 320) sub' (by decide)
  · exact good_sound (a := 3087) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3087) (b := 768) sub' (by decide)
  · exact good_sound (a := 764) (b := 1280) sub' (by decide)
  · exact good_sound (a := 764) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3087) (b := 12608) sub' (by decide)
  · exact good_sound (a := 3087) (b := 8512) sub' (by decide)

private theorem node_53 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s53 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s53 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 748) (b := 12563) sub' (by decide)
  · exact good_sound (a := 3141) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3143) (b := 12568) sub' (by decide)
  · exact good_sound (a := 3141) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_54 deg sub'
  · exact good_sound (a := 3141) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3141) (b := 12562) sub' (by decide)
  · exact good_sound (a := 3141) (b := 13074) sub' (by decide)
  · exact good_sound (a := 748) (b := 13586) sub' (by decide)
  · exact good_sound (a := 748) (b := 14610) sub' (by decide)
  · exact good_sound (a := 3141) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_52 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s52 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s52 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_53 deg sub'
  · exact good_sound (a := 3141) (b := 266) sub' (by decide)
  · exact good_sound (a := 716) (b := 307) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 3788) (b := 307) sub' (by decide)
  · exact good_sound (a := 2764) (b := 307) sub' (by decide)
  · exact good_sound (a := 13004) (b := 307) sub' (by decide)
  · exact good_sound (a := 8908) (b := 307) sub' (by decide)

private theorem node_51 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s51 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s51 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 322) sub' (by decide)
  · exact good_sound (a := 3133) (b := 322) sub' (by decide)
  · exact good_sound (a := 3125) (b := 322) sub' (by decide)
  · exact good_sound (a := 3109) (b := 322) sub' (by decide)
  · exact node_52 deg sub'
  · exact good_sound (a := 3205) (b := 322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 322) sub' (by decide)
  · exact good_sound (a := 3077) (b := 322) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 322) sub' (by decide)
  · exact good_sound (a := 11269) (b := 322) sub' (by decide)

private def g_s55 : Graph := extend g_s50 1 7

private def g_s56 : Graph := extend g_s55 11 7

private def g_s57 : Graph := extend g_s56 3 0

private def g_s58 : Graph := extend g_s57 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 3 67 (extend g_s58 8 2) = true := by
  decide +kernel

private theorem node_58 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s58 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s58 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 764) (b := 257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 67 _ sub' cert_39
  · exact absurd (by decide) hn
  · exact good_sound (a := 3087) (b := 12688) sub' (by decide)
  · exact good_sound (a := 13020) (b := 289) sub' (by decide)
  · exact good_sound (a := 3087) (b := 320) sub' (by decide)
  · exact good_sound (a := 3087) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3087) (b := 768) sub' (by decide)
  · exact good_sound (a := 764) (b := 1280) sub' (by decide)
  · exact good_sound (a := 764) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3087) (b := 12672) sub' (by decide)
  · exact good_sound (a := 3087) (b := 8576) sub' (by decide)

private theorem node_57 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s57 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s57 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 748) (b := 12563) sub' (by decide)
  · exact good_sound (a := 3205) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3207) (b := 12568) sub' (by decide)
  · exact good_sound (a := 3205) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3205) (b := 12626) sub' (by decide)
  · exact node_58 deg sub'
  · exact good_sound (a := 3205) (b := 12562) sub' (by decide)
  · exact good_sound (a := 3205) (b := 13074) sub' (by decide)
  · exact good_sound (a := 748) (b := 13586) sub' (by decide)
  · exact good_sound (a := 748) (b := 14610) sub' (by decide)
  · exact good_sound (a := 3205) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_56 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s56 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s56 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_57 deg sub'
  · exact good_sound (a := 3205) (b := 266) sub' (by decide)
  · exact good_sound (a := 716) (b := 307) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 3788) (b := 307) sub' (by decide)
  · exact good_sound (a := 2764) (b := 307) sub' (by decide)
  · exact good_sound (a := 13004) (b := 307) sub' (by decide)
  · exact good_sound (a := 8908) (b := 307) sub' (by decide)

private theorem node_55 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s55 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s55 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 386) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 386) sub' (by decide)
  · exact good_sound (a := 3133) (b := 386) sub' (by decide)
  · exact good_sound (a := 3125) (b := 386) sub' (by decide)
  · exact good_sound (a := 3109) (b := 386) sub' (by decide)
  · exact good_sound (a := 3141) (b := 386) sub' (by decide)
  · exact node_56 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 386) sub' (by decide)
  · exact good_sound (a := 3077) (b := 386) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 386) sub' (by decide)
  · exact good_sound (a := 11269) (b := 386) sub' (by decide)

private def g_s59 : Graph := extend g_s50 1 9

private def g_s60 : Graph := extend g_s59 11 9

private def g_s61 : Graph := extend g_s60 3 0

private def g_s62 : Graph := extend g_s61 13 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 3 64 (extend g_s62 8 2) = true := by
  decide +kernel

private theorem node_62 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s62 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s62 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 764) (b := 257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 64 _ sub' cert_40
  · exact absurd (by decide) hn
  · exact good_sound (a := 3087) (b := 13072) sub' (by decide)
  · exact good_sound (a := 13020) (b := 289) sub' (by decide)
  · exact good_sound (a := 3087) (b := 320) sub' (by decide)
  · exact good_sound (a := 3087) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3087) (b := 768) sub' (by decide)
  · exact good_sound (a := 764) (b := 1280) sub' (by decide)
  · exact good_sound (a := 764) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3087) (b := 13056) sub' (by decide)
  · exact good_sound (a := 3087) (b := 8960) sub' (by decide)

private theorem node_61 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s61 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s61 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 748) (b := 12563) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3591) (b := 12568) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 12626) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact node_62 deg sub'
  · exact good_sound (a := 748) (b := 13586) sub' (by decide)
  · exact good_sound (a := 748) (b := 14610) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_60 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s60 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s60 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_61 deg sub'
  · exact good_sound (a := 3589) (b := 266) sub' (by decide)
  · exact good_sound (a := 716) (b := 307) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 3788) (b := 307) sub' (by decide)
  · exact good_sound (a := 2764) (b := 307) sub' (by decide)
  · exact good_sound (a := 13004) (b := 307) sub' (by decide)
  · exact good_sound (a := 8908) (b := 307) sub' (by decide)

private theorem node_59 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s59 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s59 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 770) sub' (by decide)
  · exact good_sound (a := 3133) (b := 770) sub' (by decide)
  · exact good_sound (a := 3125) (b := 770) sub' (by decide)
  · exact good_sound (a := 3109) (b := 770) sub' (by decide)
  · exact good_sound (a := 3141) (b := 770) sub' (by decide)
  · exact good_sound (a := 3205) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_60 deg sub'
  · exact good_sound (a := 3077) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 770) sub' (by decide)
  · exact good_sound (a := 11269) (b := 770) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_41 : check 2 46 (extend g_s50 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_42 : check 2 45 (extend g_s50 1 13) = true := by
  decide +kernel

private theorem node_50 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s50 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s50 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 764) (b := 259) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 70 _ sub' cert_37
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13020) (b := 291) sub' (by decide)
  · exact node_51 deg sub'
  · exact node_55 deg sub'
  · exact good_sound (a := 764) (b := 258) sub' (by decide)
  · exact node_59 deg sub'
  · exact good_sound (a := 764) (b := 1282) sub' (by decide)
  · exact good_sound (a := 764) (b := 2306) sub' (by decide)
  · exact sound deg 2 46 _ sub' cert_41
  · exact sound deg 2 45 _ sub' cert_42

private def g_s63 : Graph := extend g_s49 9 5

private def g_s64 : Graph := extend g_s63 13 6

private def g_s65 : Graph := extend g_s64 3 2

private def g_s66 : Graph := extend g_s65 1 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_43 : check 3 47 (extend g_s66 11 6) = true := by
  decide +kernel

private theorem node_66 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s66 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s66 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 12634) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 12634) sub' (by decide)
  · exact good_sound (a := 3085) (b := 12626) sub' (by decide)
  · exact good_sound (a := 3125) (b := 322) sub' (by decide)
  · exact good_sound (a := 3109) (b := 12626) sub' (by decide)
  · exact sound deg 3 47 _ sub' cert_43
  · exact good_sound (a := 3205) (b := 12626) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 12626) sub' (by decide)
  · exact good_sound (a := 3077) (b := 12634) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 322) sub' (by decide)
  · exact good_sound (a := 11269) (b := 322) sub' (by decide)

private def g_s67 : Graph := extend g_s65 1 12

private def g_s68 : Graph := extend g_s67 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_44 : check 2 44 (extend g_s68 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_45 : check 2 43 (extend g_s68 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_46 : check 2 42 (extend g_s68 5 11) = true := by
  decide +kernel

private theorem node_68 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s68 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s68 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 44 _ sub' cert_44
  · exact absurd (by decide) hn
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 15367) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3095) (b := 360) sub' (by decide)
  · exact good_sound (a := 3095) (b := 424) sub' (by decide)
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 3095) (b := 808) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_45
  · exact sound deg 2 42 _ sub' cert_46
  · exact good_sound (a := 3095) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3095) (b := 8488) sub' (by decide)

private theorem node_67 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s67 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s67 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 275) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact node_68 deg sub'
  · exact good_sound (a := 7207) (b := 280) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 344) sub' (by decide)
  · exact good_sound (a := 7207) (b := 408) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact good_sound (a := 7207) (b := 792) sub' (by decide)
  · exact good_sound (a := 740) (b := 1298) sub' (by decide)
  · exact good_sound (a := 740) (b := 2322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 8536) sub' (by decide)

private def g_s69 : Graph := extend g_s65 1 13

private def g_s70 : Graph := extend g_s69 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_47 : check 2 41 (extend g_s70 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_48 : check 2 40 (extend g_s70 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_49 : check 2 39 (extend g_s70 5 11) = true := by
  decide +kernel

private theorem node_70 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s70 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s70 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 41 _ sub' cert_47
  · exact absurd (by decide) hn
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 11271) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7191) (b := 360) sub' (by decide)
  · exact good_sound (a := 7191) (b := 424) sub' (by decide)
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 7191) (b := 808) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_48
  · exact sound deg 2 39 _ sub' cert_49
  · exact good_sound (a := 11271) (b := 4392) sub' (by decide)
  · exact good_sound (a := 7191) (b := 8488) sub' (by decide)

private theorem node_69 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s69 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s69 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 4371) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact node_70 deg sub'
  · exact good_sound (a := 11271) (b := 4376) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11271) (b := 4440) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4504) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4888) sub' (by decide)
  · exact good_sound (a := 740) (b := 5394) sub' (by decide)
  · exact good_sound (a := 740) (b := 6418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_65 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s65 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s65 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 12632) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3079) (b := 12632) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3111) (b := 12632) sub' (by decide)
  · exact node_66 deg sub'
  · exact good_sound (a := 3207) (b := 12632) sub' (by decide)
  · exact good_sound (a := 740) (b := 258) sub' (by decide)
  · exact good_sound (a := 3591) (b := 12632) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12632) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12632) sub' (by decide)
  · exact node_67 deg sub'
  · exact node_69 deg sub'

private theorem node_64 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s64 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s64 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 265) sub' (by decide)
  · exact good_sound (a := 740) (b := 266) sub' (by decide)
  · exact node_65 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 740) (b := 1288) sub' (by decide)
  · exact good_sound (a := 740) (b := 2312) sub' (by decide)
  · exact good_sound (a := 3127) (b := 12616) sub' (by decide)
  · exact good_sound (a := 3127) (b := 8520) sub' (by decide)

private def g_s71 : Graph := extend g_s63 13 7

private def g_s72 : Graph := extend g_s71 3 2

private def g_s73 : Graph := extend g_s72 1 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_50 : check 3 67 (extend g_s73 11 7) = true := by
  decide +kernel

private theorem node_73 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s73 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s73 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 12698) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 12698) sub' (by decide)
  · exact good_sound (a := 3085) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3125) (b := 386) sub' (by decide)
  · exact good_sound (a := 3109) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3141) (b := 12690) sub' (by decide)
  · exact sound deg 3 67 _ sub' cert_50
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3077) (b := 12698) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 386) sub' (by decide)
  · exact good_sound (a := 11269) (b := 386) sub' (by decide)

private def g_s74 : Graph := extend g_s72 1 12

private def g_s75 : Graph := extend g_s74 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_51 : check 2 61 (extend g_s75 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_52 : check 2 60 (extend g_s75 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_53 : check 2 59 (extend g_s75 5 11) = true := by
  decide +kernel

private theorem node_75 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s75 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s75 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 61 _ sub' cert_51
  · exact absurd (by decide) hn
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 15367) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3095) (b := 360) sub' (by decide)
  · exact good_sound (a := 3095) (b := 424) sub' (by decide)
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 3095) (b := 808) sub' (by decide)
  · exact sound deg 2 60 _ sub' cert_52
  · exact sound deg 2 59 _ sub' cert_53
  · exact good_sound (a := 3095) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3095) (b := 8488) sub' (by decide)

private theorem node_74 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s74 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s74 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 275) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact node_75 deg sub'
  · exact good_sound (a := 7207) (b := 280) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 344) sub' (by decide)
  · exact good_sound (a := 7207) (b := 408) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact good_sound (a := 7207) (b := 792) sub' (by decide)
  · exact good_sound (a := 740) (b := 1298) sub' (by decide)
  · exact good_sound (a := 740) (b := 2322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 8600) sub' (by decide)

private def g_s76 : Graph := extend g_s72 1 13

private def g_s77 : Graph := extend g_s76 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_54 : check 2 58 (extend g_s77 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_55 : check 2 57 (extend g_s77 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_56 : check 2 56 (extend g_s77 5 11) = true := by
  decide +kernel

private theorem node_77 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s77 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s77 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 58 _ sub' cert_54
  · exact absurd (by decide) hn
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 11271) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7191) (b := 360) sub' (by decide)
  · exact good_sound (a := 7191) (b := 424) sub' (by decide)
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 7191) (b := 808) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_55
  · exact sound deg 2 56 _ sub' cert_56
  · exact good_sound (a := 11271) (b := 4392) sub' (by decide)
  · exact good_sound (a := 7191) (b := 8488) sub' (by decide)

private theorem node_76 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s76 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s76 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 4371) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact node_77 deg sub'
  · exact good_sound (a := 11271) (b := 4376) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11271) (b := 4440) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4504) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4888) sub' (by decide)
  · exact good_sound (a := 740) (b := 5394) sub' (by decide)
  · exact good_sound (a := 740) (b := 6418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_72 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s72 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s72 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 12696) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3079) (b := 12696) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3111) (b := 12696) sub' (by decide)
  · exact good_sound (a := 3143) (b := 12696) sub' (by decide)
  · exact node_73 deg sub'
  · exact good_sound (a := 740) (b := 258) sub' (by decide)
  · exact good_sound (a := 3591) (b := 12696) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12696) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12696) sub' (by decide)
  · exact node_74 deg sub'
  · exact node_76 deg sub'

private theorem node_71 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s71 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s71 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 265) sub' (by decide)
  · exact good_sound (a := 740) (b := 266) sub' (by decide)
  · exact node_72 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 740) (b := 1288) sub' (by decide)
  · exact good_sound (a := 740) (b := 2312) sub' (by decide)
  · exact good_sound (a := 3127) (b := 12680) sub' (by decide)
  · exact good_sound (a := 3127) (b := 8584) sub' (by decide)

private def g_s78 : Graph := extend g_s63 13 9

private def g_s79 : Graph := extend g_s78 3 2

private def g_s80 : Graph := extend g_s79 1 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_57 : check 3 64 (extend g_s80 11 9) = true := by
  decide +kernel

private theorem node_80 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s80 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s80 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 13082) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 13082) sub' (by decide)
  · exact good_sound (a := 3085) (b := 13074) sub' (by decide)
  · exact good_sound (a := 3125) (b := 770) sub' (by decide)
  · exact good_sound (a := 3109) (b := 13074) sub' (by decide)
  · exact good_sound (a := 3141) (b := 13074) sub' (by decide)
  · exact good_sound (a := 3205) (b := 13074) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 64 _ sub' cert_57
  · exact good_sound (a := 3077) (b := 13082) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 770) sub' (by decide)
  · exact good_sound (a := 11269) (b := 770) sub' (by decide)

private def g_s81 : Graph := extend g_s79 1 12

private def g_s82 : Graph := extend g_s81 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_58 : check 2 55 (extend g_s82 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_59 : check 2 54 (extend g_s82 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_60 : check 2 53 (extend g_s82 5 11) = true := by
  decide +kernel

private theorem node_82 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s82 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s82 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 55 _ sub' cert_58
  · exact absurd (by decide) hn
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 15367) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3095) (b := 360) sub' (by decide)
  · exact good_sound (a := 3095) (b := 424) sub' (by decide)
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 3095) (b := 808) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_59
  · exact sound deg 2 53 _ sub' cert_60
  · exact good_sound (a := 3095) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3095) (b := 8488) sub' (by decide)

private theorem node_81 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s81 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s81 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 275) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact node_82 deg sub'
  · exact good_sound (a := 7207) (b := 280) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 344) sub' (by decide)
  · exact good_sound (a := 7207) (b := 408) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact good_sound (a := 7207) (b := 792) sub' (by decide)
  · exact good_sound (a := 740) (b := 1298) sub' (by decide)
  · exact good_sound (a := 740) (b := 2322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 8984) sub' (by decide)

private def g_s83 : Graph := extend g_s79 1 13

private def g_s84 : Graph := extend g_s83 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_61 : check 2 52 (extend g_s84 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_62 : check 2 51 (extend g_s84 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_63 : check 2 50 (extend g_s84 5 11) = true := by
  decide +kernel

private theorem node_84 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s84 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s84 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 52 _ sub' cert_61
  · exact absurd (by decide) hn
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 11271) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7191) (b := 360) sub' (by decide)
  · exact good_sound (a := 7191) (b := 424) sub' (by decide)
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 7191) (b := 808) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_62
  · exact sound deg 2 50 _ sub' cert_63
  · exact good_sound (a := 11271) (b := 4392) sub' (by decide)
  · exact good_sound (a := 7191) (b := 8488) sub' (by decide)

private theorem node_83 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s83 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s83 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 4371) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact node_84 deg sub'
  · exact good_sound (a := 11271) (b := 4376) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11271) (b := 4440) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4504) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4888) sub' (by decide)
  · exact good_sound (a := 740) (b := 5394) sub' (by decide)
  · exact good_sound (a := 740) (b := 6418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_79 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s79 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s79 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3111) (b := 13080) sub' (by decide)
  · exact good_sound (a := 3143) (b := 13080) sub' (by decide)
  · exact good_sound (a := 3207) (b := 13080) sub' (by decide)
  · exact good_sound (a := 740) (b := 258) sub' (by decide)
  · exact node_80 deg sub'
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact node_81 deg sub'
  · exact node_83 deg sub'

private theorem node_78 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s78 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s78 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 265) sub' (by decide)
  · exact good_sound (a := 740) (b := 266) sub' (by decide)
  · exact node_79 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 740) (b := 1288) sub' (by decide)
  · exact good_sound (a := 740) (b := 2312) sub' (by decide)
  · exact good_sound (a := 3127) (b := 13064) sub' (by decide)
  · exact good_sound (a := 3127) (b := 8968) sub' (by decide)

private theorem node_63 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s63 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s63 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 12563) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 740) (b := 12570) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_64 deg sub'
  · exact node_71 deg sub'
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact node_78 deg sub'
  · exact good_sound (a := 740) (b := 13586) sub' (by decide)
  · exact good_sound (a := 740) (b := 14610) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_49 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s49 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s49 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 13014) (b := 297) sub' (by decide)
  · exact good_sound (a := 708) (b := 297) sub' (by decide)
  · exact node_50 deg sub'
  · exact good_sound (a := 13012) (b := 297) sub' (by decide)
  · exact node_63 deg sub'
  · exact good_sound (a := 708) (b := 297) sub' (by decide)
  · exact good_sound (a := 708) (b := 297) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 16086) (b := 297) sub' (by decide)
  · exact good_sound (a := 15062) (b := 297) sub' (by decide)
  · exact good_sound (a := 12996) (b := 297) sub' (by decide)
  · exact good_sound (a := 8900) (b := 297) sub' (by decide)

private def g_s85 : Graph := extend g_s21 2 9

private def g_s86 : Graph := extend g_s85 9 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_64 : check 2 70 (extend g_s86 1 2) = true := by
  decide +kernel

private def g_s87 : Graph := extend g_s86 1 9

private def g_s88 : Graph := extend g_s87 11 9

private def g_s89 : Graph := extend g_s88 3 0

private def g_s90 : Graph := extend g_s89 13 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_65 : check 3 64 (extend g_s90 8 2) = true := by
  decide +kernel

private theorem node_90 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s90 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s90 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 764) (b := 257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 64 _ sub' cert_65
  · exact absurd (by decide) hn
  · exact good_sound (a := 3087) (b := 13072) sub' (by decide)
  · exact good_sound (a := 13020) (b := 289) sub' (by decide)
  · exact good_sound (a := 3087) (b := 320) sub' (by decide)
  · exact good_sound (a := 3087) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3087) (b := 768) sub' (by decide)
  · exact good_sound (a := 764) (b := 1280) sub' (by decide)
  · exact good_sound (a := 764) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3087) (b := 13056) sub' (by decide)
  · exact good_sound (a := 3087) (b := 8960) sub' (by decide)

private theorem node_89 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s89 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s89 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 748) (b := 12563) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3591) (b := 12568) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 12626) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact node_90 deg sub'
  · exact good_sound (a := 748) (b := 13586) sub' (by decide)
  · exact good_sound (a := 748) (b := 14610) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_88 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s88 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s88 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_89 deg sub'
  · exact good_sound (a := 3589) (b := 266) sub' (by decide)
  · exact good_sound (a := 716) (b := 307) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 3788) (b := 307) sub' (by decide)
  · exact good_sound (a := 2764) (b := 307) sub' (by decide)
  · exact good_sound (a := 13004) (b := 307) sub' (by decide)
  · exact good_sound (a := 8908) (b := 307) sub' (by decide)

private theorem node_87 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s87 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s87 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 770) sub' (by decide)
  · exact good_sound (a := 3133) (b := 770) sub' (by decide)
  · exact good_sound (a := 3125) (b := 770) sub' (by decide)
  · exact good_sound (a := 3109) (b := 770) sub' (by decide)
  · exact good_sound (a := 3141) (b := 770) sub' (by decide)
  · exact good_sound (a := 3205) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_88 deg sub'
  · exact good_sound (a := 3077) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 770) sub' (by decide)
  · exact good_sound (a := 11269) (b := 770) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_66 : check 2 38 (extend g_s86 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_67 : check 2 37 (extend g_s86 1 13) = true := by
  decide +kernel

private theorem node_86 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s86 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s86 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 764) (b := 259) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 70 _ sub' cert_64
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13020) (b := 291) sub' (by decide)
  · exact good_sound (a := 572) (b := 322) sub' (by decide)
  · exact good_sound (a := 572) (b := 386) sub' (by decide)
  · exact good_sound (a := 764) (b := 258) sub' (by decide)
  · exact node_87 deg sub'
  · exact good_sound (a := 764) (b := 1282) sub' (by decide)
  · exact good_sound (a := 764) (b := 2306) sub' (by decide)
  · exact sound deg 2 38 _ sub' cert_66
  · exact sound deg 2 37 _ sub' cert_67

private def g_s91 : Graph := extend g_s85 9 5

private def g_s92 : Graph := extend g_s91 13 9

private def g_s93 : Graph := extend g_s92 3 2

private def g_s94 : Graph := extend g_s93 1 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_68 : check 3 64 (extend g_s94 11 9) = true := by
  decide +kernel

private theorem node_94 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s94 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s94 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 13082) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 13082) sub' (by decide)
  · exact good_sound (a := 3085) (b := 13074) sub' (by decide)
  · exact good_sound (a := 3125) (b := 770) sub' (by decide)
  · exact good_sound (a := 3109) (b := 13074) sub' (by decide)
  · exact good_sound (a := 3141) (b := 13074) sub' (by decide)
  · exact good_sound (a := 3205) (b := 13074) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 64 _ sub' cert_68
  · exact good_sound (a := 3077) (b := 13082) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 770) sub' (by decide)
  · exact good_sound (a := 11269) (b := 770) sub' (by decide)

private def g_s95 : Graph := extend g_s93 1 12

private def g_s96 : Graph := extend g_s95 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_69 : check 2 55 (extend g_s96 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_70 : check 2 54 (extend g_s96 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_71 : check 2 53 (extend g_s96 5 11) = true := by
  decide +kernel

private theorem node_96 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s96 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s96 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 55 _ sub' cert_69
  · exact absurd (by decide) hn
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 15367) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3095) (b := 360) sub' (by decide)
  · exact good_sound (a := 3095) (b := 424) sub' (by decide)
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 3095) (b := 808) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_70
  · exact sound deg 2 53 _ sub' cert_71
  · exact good_sound (a := 3095) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3095) (b := 8488) sub' (by decide)

private theorem node_95 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s95 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s95 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 275) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact node_96 deg sub'
  · exact good_sound (a := 7207) (b := 280) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 548) (b := 338) sub' (by decide)
  · exact good_sound (a := 548) (b := 402) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact good_sound (a := 7207) (b := 792) sub' (by decide)
  · exact good_sound (a := 740) (b := 1298) sub' (by decide)
  · exact good_sound (a := 740) (b := 2322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 8984) sub' (by decide)

private def g_s97 : Graph := extend g_s93 1 13

private def g_s98 : Graph := extend g_s97 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_72 : check 2 52 (extend g_s98 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_73 : check 2 51 (extend g_s98 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_74 : check 2 50 (extend g_s98 5 11) = true := by
  decide +kernel

private theorem node_98 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s98 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s98 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 52 _ sub' cert_72
  · exact absurd (by decide) hn
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 11271) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7191) (b := 360) sub' (by decide)
  · exact good_sound (a := 7191) (b := 424) sub' (by decide)
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 7191) (b := 808) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_73
  · exact sound deg 2 50 _ sub' cert_74
  · exact good_sound (a := 11271) (b := 4392) sub' (by decide)
  · exact good_sound (a := 7191) (b := 8488) sub' (by decide)

private theorem node_97 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s97 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s97 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 4371) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact node_98 deg sub'
  · exact good_sound (a := 11271) (b := 4376) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 548) (b := 4434) sub' (by decide)
  · exact good_sound (a := 548) (b := 4498) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4888) sub' (by decide)
  · exact good_sound (a := 740) (b := 5394) sub' (by decide)
  · exact good_sound (a := 740) (b := 6418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_93 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s93 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s93 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3111) (b := 13080) sub' (by decide)
  · exact good_sound (a := 548) (b := 322) sub' (by decide)
  · exact good_sound (a := 548) (b := 386) sub' (by decide)
  · exact good_sound (a := 740) (b := 258) sub' (by decide)
  · exact node_94 deg sub'
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact node_95 deg sub'
  · exact node_97 deg sub'

private theorem node_92 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s92 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s92 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 265) sub' (by decide)
  · exact good_sound (a := 740) (b := 266) sub' (by decide)
  · exact node_93 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 328) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 740) (b := 1288) sub' (by decide)
  · exact good_sound (a := 740) (b := 2312) sub' (by decide)
  · exact good_sound (a := 3127) (b := 13064) sub' (by decide)
  · exact good_sound (a := 3127) (b := 8968) sub' (by decide)

private theorem node_91 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s91 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s91 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 12563) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 740) (b := 12570) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 548) (b := 12626) sub' (by decide)
  · exact good_sound (a := 548) (b := 12690) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact node_92 deg sub'
  · exact good_sound (a := 740) (b := 13586) sub' (by decide)
  · exact good_sound (a := 740) (b := 14610) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_85 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s85 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s85 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 13014) (b := 297) sub' (by decide)
  · exact good_sound (a := 708) (b := 297) sub' (by decide)
  · exact node_86 deg sub'
  · exact good_sound (a := 13012) (b := 297) sub' (by decide)
  · exact node_91 deg sub'
  · exact good_sound (a := 708) (b := 297) sub' (by decide)
  · exact good_sound (a := 708) (b := 297) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 16086) (b := 297) sub' (by decide)
  · exact good_sound (a := 15062) (b := 297) sub' (by decide)
  · exact good_sound (a := 12996) (b := 297) sub' (by decide)
  · exact good_sound (a := 8900) (b := 297) sub' (by decide)

private theorem node_21 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12310) (b := 297) sub' (by decide)
  · exact absurd rfl hne
  · exact node_22 deg sub'
  · exact good_sound (a := 12308) (b := 297) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_17
  · exact absurd (by decide) hn
  · exact node_24 deg sub'
  · exact node_49 deg sub'
  · exact node_85 deg sub'
  · exact good_sound (a := 15382) (b := 297) sub' (by decide)
  · exact good_sound (a := 14358) (b := 297) sub' (by decide)
  · exact good_sound (a := 12292) (b := 297) sub' (by decide)
  · exact good_sound (a := 8196) (b := 297) sub' (by decide)

private def g_s99 : Graph := extend g_s1 6 9

private def g_s100 : Graph := extend g_s99 9 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_75 : check 2 36 (extend g_s100 1 2) = true := by
  decide +kernel

private def g_s101 : Graph := extend g_s100 1 6

private def g_s102 : Graph := extend g_s101 2 8

private def g_s103 : Graph := extend g_s102 11 6

private def g_s104 : Graph := extend g_s103 3 0

private def g_s105 : Graph := extend g_s104 13 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_76 : check 3 33 (extend g_s105 8 2) = true := by
  decide +kernel

private theorem node_105 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s105 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s105 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 764) (b := 257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 33 _ sub' cert_76
  · exact absurd (by decide) hn
  · exact good_sound (a := 3087) (b := 12752) sub' (by decide)
  · exact good_sound (a := 13020) (b := 289) sub' (by decide)
  · exact good_sound (a := 3087) (b := 448) sub' (by decide)
  · exact good_sound (a := 3087) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3087) (b := 768) sub' (by decide)
  · exact good_sound (a := 764) (b := 1280) sub' (by decide)
  · exact good_sound (a := 764) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3087) (b := 12736) sub' (by decide)
  · exact good_sound (a := 3087) (b := 8640) sub' (by decide)

private theorem node_104 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s104 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s104 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 748) (b := 12563) sub' (by decide)
  · exact good_sound (a := 3141) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3143) (b := 12568) sub' (by decide)
  · exact good_sound (a := 3141) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_105 deg sub'
  · exact good_sound (a := 3141) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3141) (b := 12562) sub' (by decide)
  · exact good_sound (a := 3141) (b := 13074) sub' (by decide)
  · exact good_sound (a := 748) (b := 13586) sub' (by decide)
  · exact good_sound (a := 748) (b := 14610) sub' (by decide)
  · exact good_sound (a := 3141) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_103 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s103 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s103 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_104 deg sub'
  · exact good_sound (a := 3141) (b := 266) sub' (by decide)
  · exact good_sound (a := 716) (b := 307) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 456) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 3788) (b := 307) sub' (by decide)
  · exact good_sound (a := 2764) (b := 307) sub' (by decide)
  · exact good_sound (a := 13004) (b := 307) sub' (by decide)
  · exact good_sound (a := 8908) (b := 307) sub' (by decide)

private theorem node_102 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s102 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s102 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 450) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 450) sub' (by decide)
  · exact good_sound (a := 3133) (b := 450) sub' (by decide)
  · exact good_sound (a := 3125) (b := 450) sub' (by decide)
  · exact good_sound (a := 3109) (b := 450) sub' (by decide)
  · exact node_103 deg sub'
  · exact good_sound (a := 3205) (b := 834) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 450) sub' (by decide)
  · exact good_sound (a := 3077) (b := 450) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 450) sub' (by decide)
  · exact good_sound (a := 11269) (b := 450) sub' (by decide)

private theorem node_101 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s101 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s101 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12310) (b := 297) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 60) (b := 323) sub' (by decide)
  · exact good_sound (a := 52) (b := 323) sub' (by decide)
  · exact good_sound (a := 36) (b := 323) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 700) (b := 323) sub' (by decide)
  · exact node_102 deg sub'
  · exact good_sound (a := 572) (b := 323) sub' (by decide)
  · exact good_sound (a := 15382) (b := 297) sub' (by decide)
  · exact good_sound (a := 14358) (b := 297) sub' (by decide)
  · exact good_sound (a := 4132) (b := 323) sub' (by decide)
  · exact good_sound (a := 8196) (b := 323) sub' (by decide)

private def g_s106 : Graph := extend g_s100 1 9

private def g_s107 : Graph := extend g_s106 11 9

private def g_s108 : Graph := extend g_s107 3 0

private def g_s109 : Graph := extend g_s108 13 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_77 : check 3 32 (extend g_s109 8 2) = true := by
  decide +kernel

private theorem node_109 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s109 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s109 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 764) (b := 257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 32 _ sub' cert_77
  · exact absurd (by decide) hn
  · exact good_sound (a := 3087) (b := 13072) sub' (by decide)
  · exact good_sound (a := 13020) (b := 289) sub' (by decide)
  · exact good_sound (a := 3087) (b := 448) sub' (by decide)
  · exact good_sound (a := 3087) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3087) (b := 768) sub' (by decide)
  · exact good_sound (a := 764) (b := 1280) sub' (by decide)
  · exact good_sound (a := 764) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3087) (b := 13056) sub' (by decide)
  · exact good_sound (a := 3087) (b := 8960) sub' (by decide)

private theorem node_108 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s108 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s108 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 748) (b := 12563) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3591) (b := 12568) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 12754) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact node_109 deg sub'
  · exact good_sound (a := 748) (b := 13586) sub' (by decide)
  · exact good_sound (a := 748) (b := 14610) sub' (by decide)
  · exact good_sound (a := 3589) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_107 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s107 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s107 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_108 deg sub'
  · exact good_sound (a := 3589) (b := 266) sub' (by decide)
  · exact good_sound (a := 716) (b := 307) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 456) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 3788) (b := 307) sub' (by decide)
  · exact good_sound (a := 2764) (b := 307) sub' (by decide)
  · exact good_sound (a := 13004) (b := 307) sub' (by decide)
  · exact good_sound (a := 8908) (b := 307) sub' (by decide)

private theorem node_106 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s106 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s106 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 770) sub' (by decide)
  · exact good_sound (a := 3133) (b := 770) sub' (by decide)
  · exact good_sound (a := 3125) (b := 770) sub' (by decide)
  · exact good_sound (a := 3109) (b := 770) sub' (by decide)
  · exact good_sound (a := 3141) (b := 770) sub' (by decide)
  · exact good_sound (a := 3205) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_107 deg sub'
  · exact good_sound (a := 3077) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 770) sub' (by decide)
  · exact good_sound (a := 11269) (b := 770) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_78 : check 2 31 (extend g_s100 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_79 : check 2 30 (extend g_s100 1 13) = true := by
  decide +kernel

private theorem node_100 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s100 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s100 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 764) (b := 259) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 36 _ sub' cert_75
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13020) (b := 291) sub' (by decide)
  · exact node_101 deg sub'
  · exact good_sound (a := 636) (b := 386) sub' (by decide)
  · exact good_sound (a := 764) (b := 258) sub' (by decide)
  · exact node_106 deg sub'
  · exact good_sound (a := 764) (b := 1282) sub' (by decide)
  · exact good_sound (a := 764) (b := 2306) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_78
  · exact sound deg 2 30 _ sub' cert_79

private def g_s110 : Graph := extend g_s99 9 5

private def g_s111 : Graph := extend g_s110 13 6

private def g_s112 : Graph := extend g_s111 2 8

private def g_s113 : Graph := extend g_s112 3 2

private def g_s114 : Graph := extend g_s113 1 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_80 : check 3 33 (extend g_s114 11 6) = true := by
  decide +kernel

private theorem node_114 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s114 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s114 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 12762) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 12762) sub' (by decide)
  · exact good_sound (a := 3085) (b := 12754) sub' (by decide)
  · exact good_sound (a := 3125) (b := 450) sub' (by decide)
  · exact good_sound (a := 3109) (b := 12754) sub' (by decide)
  · exact sound deg 3 33 _ sub' cert_80
  · exact good_sound (a := 3205) (b := 13138) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 12754) sub' (by decide)
  · exact good_sound (a := 3077) (b := 12762) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 450) sub' (by decide)
  · exact good_sound (a := 11269) (b := 450) sub' (by decide)

private def g_s115 : Graph := extend g_s113 1 12

private def g_s116 : Graph := extend g_s115 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_81 : check 2 83 (extend g_s116 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_82 : check 2 82 (extend g_s116 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_83 : check 2 81 (extend g_s116 5 11) = true := by
  decide +kernel

private theorem node_116 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s116 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s116 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 83 _ sub' cert_81
  · exact absurd (by decide) hn
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 15367) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3095) (b := 488) sub' (by decide)
  · exact good_sound (a := 3095) (b := 424) sub' (by decide)
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 3095) (b := 808) sub' (by decide)
  · exact sound deg 2 82 _ sub' cert_82
  · exact sound deg 2 81 _ sub' cert_83
  · exact good_sound (a := 3095) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3095) (b := 8488) sub' (by decide)

private theorem node_115 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s115 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s115 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 275) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact node_116 deg sub'
  · exact good_sound (a := 7207) (b := 280) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 472) sub' (by decide)
  · exact good_sound (a := 612) (b := 402) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact good_sound (a := 7207) (b := 792) sub' (by decide)
  · exact good_sound (a := 740) (b := 1298) sub' (by decide)
  · exact good_sound (a := 740) (b := 2322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 8664) sub' (by decide)

private def g_s117 : Graph := extend g_s113 1 13

private def g_s118 : Graph := extend g_s117 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_84 : check 2 80 (extend g_s118 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_85 : check 2 79 (extend g_s118 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_86 : check 2 78 (extend g_s118 5 11) = true := by
  decide +kernel

private theorem node_118 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s118 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s118 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 80 _ sub' cert_84
  · exact absurd (by decide) hn
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 11271) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7191) (b := 488) sub' (by decide)
  · exact good_sound (a := 7191) (b := 424) sub' (by decide)
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 7191) (b := 808) sub' (by decide)
  · exact sound deg 2 79 _ sub' cert_85
  · exact sound deg 2 78 _ sub' cert_86
  · exact good_sound (a := 11271) (b := 4392) sub' (by decide)
  · exact good_sound (a := 7191) (b := 8488) sub' (by decide)

private theorem node_117 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s117 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s117 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 4371) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact node_118 deg sub'
  · exact good_sound (a := 11271) (b := 4376) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11271) (b := 4568) sub' (by decide)
  · exact good_sound (a := 612) (b := 4498) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4888) sub' (by decide)
  · exact good_sound (a := 740) (b := 5394) sub' (by decide)
  · exact good_sound (a := 740) (b := 6418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_113 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s113 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s113 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 12760) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3079) (b := 12760) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3111) (b := 12760) sub' (by decide)
  · exact node_114 deg sub'
  · exact good_sound (a := 612) (b := 386) sub' (by decide)
  · exact good_sound (a := 740) (b := 258) sub' (by decide)
  · exact good_sound (a := 3591) (b := 12760) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12760) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12760) sub' (by decide)
  · exact node_115 deg sub'
  · exact node_117 deg sub'

private theorem node_112 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s112 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s112 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 265) sub' (by decide)
  · exact good_sound (a := 740) (b := 266) sub' (by decide)
  · exact node_113 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 456) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 740) (b := 1288) sub' (by decide)
  · exact good_sound (a := 740) (b := 2312) sub' (by decide)
  · exact good_sound (a := 3127) (b := 12744) sub' (by decide)
  · exact good_sound (a := 3127) (b := 8648) sub' (by decide)

private theorem node_111 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s111 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s111 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12310) (b := 297) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 44) (b := 12627) sub' (by decide)
  · exact good_sound (a := 12308) (b := 297) sub' (by decide)
  · exact good_sound (a := 36) (b := 12627) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 676) (b := 12627) sub' (by decide)
  · exact node_112 deg sub'
  · exact good_sound (a := 548) (b := 12627) sub' (by decide)
  · exact good_sound (a := 15382) (b := 297) sub' (by decide)
  · exact good_sound (a := 14358) (b := 297) sub' (by decide)
  · exact good_sound (a := 12292) (b := 297) sub' (by decide)
  · exact good_sound (a := 8196) (b := 297) sub' (by decide)

private def g_s119 : Graph := extend g_s110 13 9

private def g_s120 : Graph := extend g_s119 3 2

private def g_s121 : Graph := extend g_s120 1 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_87 : check 3 32 (extend g_s121 11 9) = true := by
  decide +kernel

private theorem node_121 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s121 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s121 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 13082) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 13082) sub' (by decide)
  · exact good_sound (a := 3085) (b := 13074) sub' (by decide)
  · exact good_sound (a := 3125) (b := 770) sub' (by decide)
  · exact good_sound (a := 3109) (b := 13074) sub' (by decide)
  · exact good_sound (a := 3141) (b := 13074) sub' (by decide)
  · exact good_sound (a := 3205) (b := 13074) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 32 _ sub' cert_87
  · exact good_sound (a := 3077) (b := 13082) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 770) sub' (by decide)
  · exact good_sound (a := 11269) (b := 770) sub' (by decide)

private def g_s122 : Graph := extend g_s120 1 12

private def g_s123 : Graph := extend g_s122 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_88 : check 2 55 (extend g_s123 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_89 : check 2 54 (extend g_s123 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_90 : check 2 53 (extend g_s123 5 11) = true := by
  decide +kernel

private theorem node_123 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s123 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s123 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 55 _ sub' cert_88
  · exact absurd (by decide) hn
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 15367) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3095) (b := 488) sub' (by decide)
  · exact good_sound (a := 3095) (b := 424) sub' (by decide)
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 3095) (b := 808) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_89
  · exact sound deg 2 53 _ sub' cert_90
  · exact good_sound (a := 3095) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3095) (b := 8488) sub' (by decide)

private theorem node_122 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s122 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s122 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 275) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact node_123 deg sub'
  · exact good_sound (a := 7207) (b := 280) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 472) sub' (by decide)
  · exact good_sound (a := 612) (b := 402) sub' (by decide)
  · exact good_sound (a := 740) (b := 274) sub' (by decide)
  · exact good_sound (a := 7207) (b := 792) sub' (by decide)
  · exact good_sound (a := 740) (b := 1298) sub' (by decide)
  · exact good_sound (a := 740) (b := 2322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 8984) sub' (by decide)

private def g_s124 : Graph := extend g_s120 1 13

private def g_s125 : Graph := extend g_s124 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_91 : check 2 52 (extend g_s125 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_92 : check 2 51 (extend g_s125 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_93 : check 2 50 (extend g_s125 5 11) = true := by
  decide +kernel

private theorem node_125 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s125 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s125 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 52 _ sub' cert_91
  · exact absurd (by decide) hn
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 11271) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7191) (b := 488) sub' (by decide)
  · exact good_sound (a := 7191) (b := 424) sub' (by decide)
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 7191) (b := 808) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_92
  · exact sound deg 2 50 _ sub' cert_93
  · exact good_sound (a := 11271) (b := 4392) sub' (by decide)
  · exact good_sound (a := 7191) (b := 8488) sub' (by decide)

private theorem node_124 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s124 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s124 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 4371) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact node_125 deg sub'
  · exact good_sound (a := 11271) (b := 4376) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11271) (b := 4568) sub' (by decide)
  · exact good_sound (a := 612) (b := 4498) sub' (by decide)
  · exact good_sound (a := 740) (b := 4370) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4888) sub' (by decide)
  · exact good_sound (a := 740) (b := 5394) sub' (by decide)
  · exact good_sound (a := 740) (b := 6418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_120 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s120 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s120 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3111) (b := 13080) sub' (by decide)
  · exact good_sound (a := 3143) (b := 13080) sub' (by decide)
  · exact good_sound (a := 612) (b := 386) sub' (by decide)
  · exact good_sound (a := 740) (b := 258) sub' (by decide)
  · exact node_121 deg sub'
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact good_sound (a := 3079) (b := 13080) sub' (by decide)
  · exact node_122 deg sub'
  · exact node_124 deg sub'

private theorem node_119 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s119 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s119 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 265) sub' (by decide)
  · exact good_sound (a := 740) (b := 266) sub' (by decide)
  · exact node_120 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 456) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 740) (b := 1288) sub' (by decide)
  · exact good_sound (a := 740) (b := 2312) sub' (by decide)
  · exact good_sound (a := 3127) (b := 13064) sub' (by decide)
  · exact good_sound (a := 3127) (b := 8968) sub' (by decide)

private theorem node_110 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s110 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s110 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 740) (b := 12563) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 740) (b := 12570) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_111 deg sub'
  · exact good_sound (a := 612) (b := 12690) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact node_119 deg sub'
  · exact good_sound (a := 740) (b := 13586) sub' (by decide)
  · exact good_sound (a := 740) (b := 14610) sub' (by decide)
  · exact good_sound (a := 740) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_99 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s99 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s99 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 13014) (b := 297) sub' (by decide)
  · exact good_sound (a := 708) (b := 297) sub' (by decide)
  · exact node_100 deg sub'
  · exact good_sound (a := 13012) (b := 297) sub' (by decide)
  · exact node_110 deg sub'
  · exact good_sound (a := 708) (b := 297) sub' (by decide)
  · exact good_sound (a := 708) (b := 297) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 16086) (b := 297) sub' (by decide)
  · exact good_sound (a := 15062) (b := 297) sub' (by decide)
  · exact good_sound (a := 12996) (b := 297) sub' (by decide)
  · exact good_sound (a := 8900) (b := 297) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12374) (b := 297) sub' (by decide)
  · exact good_sound (a := 68) (b := 297) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 12372) (b := 297) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_21 deg sub'
  · exact node_99 deg sub'
  · exact good_sound (a := 15446) (b := 297) sub' (by decide)
  · exact good_sound (a := 14422) (b := 297) sub' (by decide)
  · exact good_sound (a := 12356) (b := 297) sub' (by decide)
  · exact good_sound (a := 8260) (b := 297) sub' (by decide)

private def g_s126 : Graph := extend g_0 7 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_94 : check 2 29 (extend g_s126 1 2) = true := by
  decide +kernel

private def g_s127 : Graph := extend g_s126 1 6

private def g_s128 : Graph := extend g_s127 13 6

private def g_s129 : Graph := extend g_s128 8 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_95 : check 2 28 (extend g_s129 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_96 : check 2 27 (extend g_s129 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_97 : check 2 26 (extend g_s129 5 11) = true := by
  decide +kernel

private theorem node_129 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s129 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s129 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 28 _ sub' cert_95
  · exact absurd (by decide) hn
  · exact good_sound (a := 15383) (b := 296) sub' (by decide)
  · exact good_sound (a := 3143) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15383) (b := 488) sub' (by decide)
  · exact good_sound (a := 15383) (b := 424) sub' (by decide)
  · exact good_sound (a := 15383) (b := 296) sub' (by decide)
  · exact good_sound (a := 15383) (b := 808) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_96
  · exact sound deg 2 26 _ sub' cert_97
  · exact good_sound (a := 3143) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3143) (b := 8488) sub' (by decide)

private theorem node_128 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s128 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s128 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 252) (b := 257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_129 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3119) (b := 12752) sub' (by decide)
  · exact good_sound (a := 12508) (b := 289) sub' (by decide)
  · exact good_sound (a := 3135) (b := 448) sub' (by decide)
  · exact good_sound (a := 3135) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3135) (b := 768) sub' (by decide)
  · exact good_sound (a := 252) (b := 1280) sub' (by decide)
  · exact good_sound (a := 252) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3135) (b := 12736) sub' (by decide)
  · exact good_sound (a := 3135) (b := 8640) sub' (by decide)

private theorem node_127 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s127 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s127 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 236) (b := 12563) sub' (by decide)
  · exact good_sound (a := 236) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3143) (b := 12568) sub' (by decide)
  · exact good_sound (a := 236) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_128 deg sub'
  · exact good_sound (a := 3143) (b := 12696) sub' (by decide)
  · exact good_sound (a := 236) (b := 12562) sub' (by decide)
  · exact good_sound (a := 236) (b := 13074) sub' (by decide)
  · exact good_sound (a := 236) (b := 13586) sub' (by decide)
  · exact good_sound (a := 236) (b := 14610) sub' (by decide)
  · exact good_sound (a := 236) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private def g_s130 : Graph := extend g_s126 1 7

private def g_s131 : Graph := extend g_s130 11 7

private def g_s132 : Graph := extend g_s131 3 0

private def g_s133 : Graph := extend g_s132 9 3

private def g_s134 : Graph := extend g_s133 6 8

private def g_s135 : Graph := extend g_s134 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_98 : check 3 23 (extend g_s135 8 2) = true := by
  decide +kernel

private theorem node_135 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s135 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s135 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 252) (b := 257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 23 _ sub' cert_98
  · exact absurd (by decide) hn
  · exact good_sound (a := 3087) (b := 12688) sub' (by decide)
  · exact good_sound (a := 12508) (b := 289) sub' (by decide)
  · exact good_sound (a := 3087) (b := 320) sub' (by decide)
  · exact good_sound (a := 3087) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3087) (b := 768) sub' (by decide)
  · exact good_sound (a := 252) (b := 1280) sub' (by decide)
  · exact good_sound (a := 252) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3087) (b := 12672) sub' (by decide)
  · exact good_sound (a := 3087) (b := 8576) sub' (by decide)

private theorem node_134 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s134 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s134 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 236) (b := 12563) sub' (by decide)
  · exact good_sound (a := 3213) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3719) (b := 12568) sub' (by decide)
  · exact good_sound (a := 3213) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3213) (b := 12626) sub' (by decide)
  · exact node_135 deg sub'
  · exact good_sound (a := 3213) (b := 12562) sub' (by decide)
  · exact good_sound (a := 3213) (b := 13074) sub' (by decide)
  · exact good_sound (a := 236) (b := 13586) sub' (by decide)
  · exact good_sound (a := 236) (b := 14610) sub' (by decide)
  · exact good_sound (a := 3213) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_133 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s133 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s133 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 118) (b := 265) sub' (by decide)
  · exact good_sound (a := 68) (b := 386) sub' (by decide)
  · exact good_sound (a := 124) (b := 386) sub' (by decide)
  · exact good_sound (a := 116) (b := 386) sub' (by decide)
  · exact good_sound (a := 100) (b := 386) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_134 deg sub'
  · exact good_sound (a := 636) (b := 386) sub' (by decide)
  · exact good_sound (a := 3190) (b := 265) sub' (by decide)
  · exact good_sound (a := 2166) (b := 265) sub' (by decide)
  · exact good_sound (a := 4196) (b := 386) sub' (by decide)
  · exact good_sound (a := 8260) (b := 386) sub' (by decide)

private theorem node_132 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s132 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s132 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 710) (b := 265) sub' (by decide)
  · exact good_sound (a := 708) (b := 307) sub' (by decide)
  · exact node_133 deg sub'
  · exact good_sound (a := 756) (b := 265) sub' (by decide)
  · exact good_sound (a := 740) (b := 265) sub' (by decide)
  · exact good_sound (a := 708) (b := 307) sub' (by decide)
  · exact good_sound (a := 708) (b := 307) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 3780) (b := 307) sub' (by decide)
  · exact good_sound (a := 2756) (b := 307) sub' (by decide)
  · exact good_sound (a := 12996) (b := 307) sub' (by decide)
  · exact good_sound (a := 8900) (b := 307) sub' (by decide)

private theorem node_131 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s131 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s131 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_132 deg sub'
  · exact good_sound (a := 3717) (b := 266) sub' (by decide)
  · exact good_sound (a := 204) (b := 307) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 456) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 3276) (b := 307) sub' (by decide)
  · exact good_sound (a := 2252) (b := 307) sub' (by decide)
  · exact good_sound (a := 12492) (b := 307) sub' (by decide)
  · exact good_sound (a := 8396) (b := 307) sub' (by decide)

private theorem node_130 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s130 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s130 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 386) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 386) sub' (by decide)
  · exact good_sound (a := 3133) (b := 386) sub' (by decide)
  · exact good_sound (a := 3125) (b := 386) sub' (by decide)
  · exact good_sound (a := 3109) (b := 386) sub' (by decide)
  · exact good_sound (a := 3141) (b := 386) sub' (by decide)
  · exact node_131 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 386) sub' (by decide)
  · exact good_sound (a := 3077) (b := 386) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 386) sub' (by decide)
  · exact good_sound (a := 11269) (b := 386) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_99 : check 2 22 (extend g_s126 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_100 : check 2 21 (extend g_s126 1 13) = true := by
  decide +kernel

private theorem node_126 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s126 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s126 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 252) (b := 259) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 29 _ sub' cert_94
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12508) (b := 291) sub' (by decide)
  · exact node_127 deg sub'
  · exact node_130 deg sub'
  · exact good_sound (a := 252) (b := 258) sub' (by decide)
  · exact good_sound (a := 252) (b := 770) sub' (by decide)
  · exact good_sound (a := 252) (b := 1282) sub' (by decide)
  · exact good_sound (a := 252) (b := 2306) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_99
  · exact sound deg 2 21 _ sub' cert_100

private def g_s136 : Graph := extend g_0 7 5

private def g_s137 : Graph := extend g_s136 3 2

private def g_s138 : Graph := extend g_s137 9 5

private def g_s139 : Graph := extend g_s138 13 6

private def g_s140 : Graph := extend g_s139 2 8

private def g_s141 : Graph := extend g_s140 1 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_101 : check 2 20 (extend g_s141 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_102 : check 2 19 (extend g_s141 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_103 : check 2 18 (extend g_s141 5 11) = true := by
  decide +kernel

private theorem node_141 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s141 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s141 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 20 _ sub' cert_101
  · exact absurd (by decide) hn
  · exact good_sound (a := 15383) (b := 296) sub' (by decide)
  · exact good_sound (a := 3143) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15383) (b := 488) sub' (by decide)
  · exact good_sound (a := 15383) (b := 424) sub' (by decide)
  · exact good_sound (a := 15383) (b := 296) sub' (by decide)
  · exact good_sound (a := 15383) (b := 808) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_102
  · exact sound deg 2 18 _ sub' cert_103
  · exact good_sound (a := 3143) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3143) (b := 8488) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_104 : check 2 17 (extend g_s140 1 7) = true := by
  decide +kernel

private def g_s142 : Graph := extend g_s140 1 12

private def g_s143 : Graph := extend g_s142 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_105 : check 2 16 (extend g_s143 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_106 : check 2 15 (extend g_s143 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_107 : check 2 14 (extend g_s143 5 11) = true := by
  decide +kernel

private theorem node_143 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s143 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s143 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 16 _ sub' cert_105
  · exact absurd (by decide) hn
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 15367) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3095) (b := 488) sub' (by decide)
  · exact good_sound (a := 3095) (b := 424) sub' (by decide)
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 3095) (b := 808) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_106
  · exact sound deg 2 14 _ sub' cert_107
  · exact good_sound (a := 3095) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3095) (b := 8488) sub' (by decide)

private theorem node_142 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s142 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s142 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 228) (b := 275) sub' (by decide)
  · exact good_sound (a := 228) (b := 274) sub' (by decide)
  · exact node_143 deg sub'
  · exact good_sound (a := 7207) (b := 280) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 472) sub' (by decide)
  · exact good_sound (a := 7207) (b := 408) sub' (by decide)
  · exact good_sound (a := 228) (b := 274) sub' (by decide)
  · exact good_sound (a := 228) (b := 786) sub' (by decide)
  · exact good_sound (a := 228) (b := 1298) sub' (by decide)
  · exact good_sound (a := 228) (b := 2322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 8664) sub' (by decide)

private def g_s144 : Graph := extend g_s140 1 13

private def g_s145 : Graph := extend g_s144 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_108 : check 2 13 (extend g_s145 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_109 : check 2 12 (extend g_s145 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_110 : check 2 11 (extend g_s145 5 11) = true := by
  decide +kernel

private theorem node_145 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s145 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s145 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 13 _ sub' cert_108
  · exact absurd (by decide) hn
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 11271) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7191) (b := 488) sub' (by decide)
  · exact good_sound (a := 7191) (b := 424) sub' (by decide)
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 7191) (b := 808) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_109
  · exact sound deg 2 11 _ sub' cert_110
  · exact good_sound (a := 11271) (b := 4392) sub' (by decide)
  · exact good_sound (a := 7191) (b := 8488) sub' (by decide)

private theorem node_144 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s144 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s144 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 228) (b := 4371) sub' (by decide)
  · exact good_sound (a := 228) (b := 4370) sub' (by decide)
  · exact node_145 deg sub'
  · exact good_sound (a := 11271) (b := 4376) sub' (by decide)
  · exact good_sound (a := 228) (b := 4370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11271) (b := 4568) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4504) sub' (by decide)
  · exact good_sound (a := 228) (b := 4370) sub' (by decide)
  · exact good_sound (a := 228) (b := 4882) sub' (by decide)
  · exact good_sound (a := 228) (b := 5394) sub' (by decide)
  · exact good_sound (a := 228) (b := 6418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_140 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s140 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s140 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 12760) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3079) (b := 12760) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3111) (b := 12760) sub' (by decide)
  · exact node_141 deg sub'
  · exact sound deg 2 17 _ sub' cert_104
  · exact good_sound (a := 228) (b := 258) sub' (by decide)
  · exact good_sound (a := 228) (b := 770) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12760) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12760) sub' (by decide)
  · exact node_142 deg sub'
  · exact node_144 deg sub'

private theorem node_139 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s139 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s139 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12310) (b := 297) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12) (b := 307) sub' (by decide)
  · exact good_sound (a := 12308) (b := 297) sub' (by decide)
  · exact good_sound (a := 36) (b := 12627) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 164) (b := 12627) sub' (by decide)
  · exact node_140 deg sub'
  · exact good_sound (a := 548) (b := 12627) sub' (by decide)
  · exact good_sound (a := 15382) (b := 297) sub' (by decide)
  · exact good_sound (a := 14358) (b := 297) sub' (by decide)
  · exact good_sound (a := 12292) (b := 307) sub' (by decide)
  · exact good_sound (a := 8196) (b := 307) sub' (by decide)

private def g_s146 : Graph := extend g_s138 13 7

private def g_s147 : Graph := extend g_s146 6 8

private def g_s148 : Graph := extend g_s147 1 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_111 : check 3 8 (extend g_s148 11 7) = true := by
  decide +kernel

private theorem node_148 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s148 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s148 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 12698) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3077) (b := 12698) sub' (by decide)
  · exact good_sound (a := 3085) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3125) (b := 386) sub' (by decide)
  · exact good_sound (a := 3109) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3141) (b := 12690) sub' (by decide)
  · exact sound deg 3 8 _ sub' cert_111
  · exact absurd (by decide) hn
  · exact good_sound (a := 3589) (b := 12690) sub' (by decide)
  · exact good_sound (a := 3077) (b := 12698) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7205) (b := 386) sub' (by decide)
  · exact good_sound (a := 11269) (b := 386) sub' (by decide)

private def g_s149 : Graph := extend g_s147 1 12

private def g_s150 : Graph := extend g_s149 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_112 : check 2 7 (extend g_s150 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_113 : check 2 6 (extend g_s150 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_114 : check 2 5 (extend g_s150 5 11) = true := by
  decide +kernel

private theorem node_150 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s150 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s150 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 7 _ sub' cert_112
  · exact absurd (by decide) hn
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 15367) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3095) (b := 360) sub' (by decide)
  · exact good_sound (a := 3095) (b := 424) sub' (by decide)
  · exact good_sound (a := 3095) (b := 296) sub' (by decide)
  · exact good_sound (a := 3095) (b := 808) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_113
  · exact sound deg 2 5 _ sub' cert_114
  · exact good_sound (a := 3095) (b := 4392) sub' (by decide)
  · exact good_sound (a := 3095) (b := 8488) sub' (by decide)

private theorem node_149 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s149 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s149 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 228) (b := 275) sub' (by decide)
  · exact good_sound (a := 228) (b := 274) sub' (by decide)
  · exact node_150 deg sub'
  · exact good_sound (a := 7207) (b := 280) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 344) sub' (by decide)
  · exact good_sound (a := 7207) (b := 408) sub' (by decide)
  · exact good_sound (a := 228) (b := 274) sub' (by decide)
  · exact good_sound (a := 228) (b := 786) sub' (by decide)
  · exact good_sound (a := 228) (b := 1298) sub' (by decide)
  · exact good_sound (a := 228) (b := 2322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7207) (b := 8600) sub' (by decide)

private def g_s151 : Graph := extend g_s147 1 13

private def g_s152 : Graph := extend g_s151 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_115 : check 2 4 (extend g_s152 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_116 : check 2 3 (extend g_s152 5 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_117 : check 2 2 (extend g_s152 5 11) = true := by
  decide +kernel

private theorem node_152 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s152 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s152 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 4 _ sub' cert_115
  · exact absurd (by decide) hn
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 11271) (b := 312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7191) (b := 360) sub' (by decide)
  · exact good_sound (a := 7191) (b := 424) sub' (by decide)
  · exact good_sound (a := 7191) (b := 296) sub' (by decide)
  · exact good_sound (a := 7191) (b := 808) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_116
  · exact sound deg 2 2 _ sub' cert_117
  · exact good_sound (a := 11271) (b := 4392) sub' (by decide)
  · exact good_sound (a := 7191) (b := 8488) sub' (by decide)

private theorem node_151 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s151 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s151 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 228) (b := 4371) sub' (by decide)
  · exact good_sound (a := 228) (b := 4370) sub' (by decide)
  · exact node_152 deg sub'
  · exact good_sound (a := 11271) (b := 4376) sub' (by decide)
  · exact good_sound (a := 228) (b := 4370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11271) (b := 4440) sub' (by decide)
  · exact good_sound (a := 11271) (b := 4504) sub' (by decide)
  · exact good_sound (a := 228) (b := 4370) sub' (by decide)
  · exact good_sound (a := 228) (b := 4882) sub' (by decide)
  · exact good_sound (a := 228) (b := 5394) sub' (by decide)
  · exact good_sound (a := 228) (b := 6418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_147 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s147 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s147 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 12696) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3079) (b := 12696) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3111) (b := 12696) sub' (by decide)
  · exact good_sound (a := 3143) (b := 12696) sub' (by decide)
  · exact node_148 deg sub'
  · exact good_sound (a := 228) (b := 258) sub' (by decide)
  · exact good_sound (a := 228) (b := 770) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12696) sub' (by decide)
  · exact good_sound (a := 3079) (b := 12696) sub' (by decide)
  · exact node_149 deg sub'
  · exact node_151 deg sub'

private theorem node_146 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s146 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s146 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12374) (b := 297) sub' (by decide)
  · exact good_sound (a := 68) (b := 307) sub' (by decide)
  · exact good_sound (a := 76) (b := 307) sub' (by decide)
  · exact good_sound (a := 12372) (b := 297) sub' (by decide)
  · exact good_sound (a := 100) (b := 12690) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_147 deg sub'
  · exact good_sound (a := 612) (b := 12690) sub' (by decide)
  · exact good_sound (a := 15446) (b := 297) sub' (by decide)
  · exact good_sound (a := 14422) (b := 297) sub' (by decide)
  · exact good_sound (a := 12356) (b := 307) sub' (by decide)
  · exact good_sound (a := 8260) (b := 307) sub' (by decide)

private theorem node_138 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s138 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s138 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 228) (b := 12563) sub' (by decide)
  · exact good_sound (a := 228) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 228) (b := 12570) sub' (by decide)
  · exact good_sound (a := 228) (b := 12562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_139 deg sub'
  · exact node_146 deg sub'
  · exact good_sound (a := 228) (b := 12562) sub' (by decide)
  · exact good_sound (a := 228) (b := 13074) sub' (by decide)
  · exact good_sound (a := 228) (b := 13586) sub' (by decide)
  · exact good_sound (a := 228) (b := 14610) sub' (by decide)
  · exact good_sound (a := 228) (b := 12562) sub' (by decide)
  · exact absurd rfl hne

private theorem node_137 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s137 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s137 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 13014) (b := 297) sub' (by decide)
  · exact good_sound (a := 708) (b := 307) sub' (by decide)
  · exact good_sound (a := 716) (b := 307) sub' (by decide)
  · exact good_sound (a := 13012) (b := 297) sub' (by decide)
  · exact node_138 deg sub'
  · exact good_sound (a := 708) (b := 307) sub' (by decide)
  · exact good_sound (a := 708) (b := 307) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 16086) (b := 297) sub' (by decide)
  · exact good_sound (a := 15062) (b := 297) sub' (by decide)
  · exact good_sound (a := 12996) (b := 307) sub' (by decide)
  · exact good_sound (a := 8900) (b := 307) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_118 : check 2 1 (extend g_s136 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_119 : check 2 0 (extend g_s136 3 13) = true := by
  decide +kernel

private theorem node_136 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s136 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s136 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 228) (b := 265) sub' (by decide)
  · exact good_sound (a := 228) (b := 266) sub' (by decide)
  · exact node_137 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 456) sub' (by decide)
  · exact good_sound (a := 3127) (b := 392) sub' (by decide)
  · exact good_sound (a := 3127) (b := 264) sub' (by decide)
  · exact good_sound (a := 3127) (b := 776) sub' (by decide)
  · exact good_sound (a := 228) (b := 1288) sub' (by decide)
  · exact good_sound (a := 228) (b := 2312) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_118
  · exact sound deg 2 0 _ sub' cert_119

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 12502) (b := 297) sub' (by decide)
  · exact good_sound (a := 196) (b := 297) sub' (by decide)
  · exact node_126 deg sub'
  · exact good_sound (a := 12500) (b := 297) sub' (by decide)
  · exact node_136 deg sub'
  · exact good_sound (a := 196) (b := 297) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 15574) (b := 297) sub' (by decide)
  · exact good_sound (a := 14550) (b := 297) sub' (by decide)
  · exact good_sound (a := 12484) (b := 297) sub' (by decide)
  · exact good_sound (a := 8388) (b := 297) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29825

theorem PEqualNP.Outside.L_lib_29825 :
  let N : List (List ℕ) := [[8, 10], [3, 4], [0, 6], [4, 5], [5, 12], [0, 2], [0, 7], [8, 9], [1, 3], [0, 8], [8, 11], [1, 8], [5, 13], [2, 5]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29825.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
