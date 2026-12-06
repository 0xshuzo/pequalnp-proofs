import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30375

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 11], [0, 15], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 2], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 11 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [117, 0, 0, 117, 117, 117, 117, 117, 117, 117, 0, 1, 117, 117, 117, 3]), (11, [118, 119, 0, 120, 121, 122, 123, 124, 125, 126, 127, 0, 0, 2, 128, 129]), (14, [0, 130, 0, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 140, 0, 141]), (8, [142, 4, 0, 142, 142, 142, 142, 142, 0, 0, 41, 78, 142, 142, 142, 80]), (9, [143, 0, 5, 143, 143, 143, 143, 143, 143, 0, 0, 22, 143, 143, 143, 24]), (11, [6, 119, 0, 7, 8, 122, 123, 124, 144, 126, 145, 0, 0, 9, 21, 129]), (2, [0, 146, 0, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 156, 156, 0]), (15, [0, 0, 157, 158, 159, 160, 161, 162, 163, 164, 165, 158, 157, 157, 157, 0]), (15, [0, 0, 166, 158, 167, 167, 168, 169, 170, 171, 172, 167, 166, 166, 166, 0]), (14, [0, 130, 0, 10, 13, 133, 134, 135, 173, 137, 174, 139, 140, 140, 0, 141]), (0, [0, 0, 175, 0, 176, 177, 178, 179, 180, 181, 182, 11, 183, 183, 183, 184]), (1, [12, 0, 0, 185, 185, 185, 185, 185, 185, 185, 185, 0, 185, 185, 185, 185]), (15, [0, 0, 186, 187, 187, 187, 187, 187, 187, 187, 187, 186, 187, 187, 187, 0]), (15, [0, 0, 14, 188, 189, 189, 189, 189, 189, 189, 189, 190, 189, 189, 189, 0]), (1, [186, 0, 0, 186, 186, 186, 186, 186, 186, 186, 186, 0, 186, 186, 186, 15]), (2, [0, 191, 0, 192, 193, 194, 195, 196, 197, 198, 199, 200, 16, 201, 202, 0]), (3, [203, 0, 204, 0, 0, 17, 205, 206, 207, 208, 209, 204, 203, 203, 203, 210]), (4, [211, 212, 0, 211, 0, 0, 18, 213, 214, 215, 216, 217, 211, 211, 211, 212]), (5, [218, 0, 219, 218, 218, 0, 0, 19, 220, 221, 222, 219, 218, 218, 218, 223]), (6, [224, 225, 0, 224, 224, 224, 0, 0, 20, 226, 227, 228, 224, 224, 224, 225]), (7, [229, 0, 230, 229, 229, 229, 229, 0, 0, 231, 232, 230, 229, 229, 229, 233]), (2, [0, 191, 0, 234, 235, 236, 237, 238, 239, 240, 241, 155, 242, 243, 244, 0]), (11, [245, 119, 0, 246, 247, 122, 123, 124, 144, 248, 249, 0, 0, 23, 250, 129]), (14, [0, 130, 0, 251, 252, 133, 134, 135, 173, 253, 254, 139, 140, 140, 0, 141]), (11, [25, 119, 0, 26, 27, 122, 123, 124, 144, 126, 145, 0, 0, 28, 40, 129]), (2, [0, 255, 0, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 156, 156, 0]), (15, [0, 0, 157, 256, 159, 160, 161, 162, 163, 164, 165, 256, 157, 157, 157, 0]), (15, [0, 0, 166, 158, 257, 257, 168, 169, 170, 171, 172, 257, 166, 166, 166, 0]), (14, [0, 130, 0, 29, 32, 133, 134, 135, 173, 137, 174, 139, 140, 140, 0, 141]), (0, [0, 0, 175, 0, 176, 177, 178, 179, 180, 181, 182, 30, 183, 183, 183, 184]), (1, [31, 0, 0, 185, 185, 185, 185, 185, 185, 185, 185, 0, 185, 185, 185, 185]), (15, [0, 0, 186, 187, 187, 187, 187, 187, 187, 187, 187, 186, 187, 187, 187, 0])]
private def br_1 : List (Nat × List Nat) := [(15, [0, 0, 33, 188, 189, 189, 189, 189, 189, 189, 189, 258, 189, 189, 189, 0]), (1, [186, 0, 0, 186, 186, 186, 186, 186, 186, 186, 186, 0, 186, 186, 186, 34]), (2, [0, 191, 0, 192, 193, 194, 195, 196, 197, 259, 199, 200, 35, 201, 202, 0]), (3, [203, 0, 204, 0, 0, 36, 205, 206, 207, 260, 209, 204, 203, 203, 203, 210]), (4, [211, 212, 0, 211, 0, 0, 37, 213, 214, 215, 216, 217, 211, 211, 211, 212]), (5, [218, 0, 219, 218, 218, 0, 0, 38, 220, 261, 222, 219, 218, 218, 218, 223]), (6, [224, 225, 0, 224, 224, 224, 0, 0, 39, 226, 227, 228, 224, 224, 224, 225]), (7, [229, 0, 230, 229, 229, 229, 229, 0, 0, 262, 232, 230, 229, 229, 229, 233]), (2, [0, 191, 0, 234, 235, 236, 237, 238, 239, 240, 263, 155, 242, 243, 244, 0]), (9, [143, 0, 42, 143, 143, 143, 143, 143, 143, 0, 0, 59, 143, 143, 143, 61]), (11, [43, 119, 0, 44, 45, 122, 123, 124, 125, 264, 145, 0, 0, 46, 58, 129]), (2, [0, 146, 0, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 156, 156, 0]), (15, [0, 0, 157, 158, 159, 160, 161, 162, 163, 164, 165, 158, 157, 157, 157, 0]), (15, [0, 0, 166, 158, 167, 167, 168, 169, 170, 171, 172, 167, 166, 166, 166, 0]), (14, [0, 130, 0, 47, 50, 133, 134, 135, 136, 265, 174, 139, 140, 140, 0, 141]), (0, [0, 0, 175, 0, 176, 177, 178, 179, 180, 181, 182, 48, 183, 183, 183, 184]), (1, [49, 0, 0, 185, 185, 185, 185, 185, 185, 185, 185, 0, 185, 185, 185, 185]), (15, [0, 0, 186, 187, 187, 187, 187, 187, 187, 187, 187, 186, 187, 187, 187, 0]), (15, [0, 0, 51, 188, 189, 189, 189, 189, 189, 189, 189, 190, 189, 189, 189, 0]), (1, [186, 0, 0, 186, 186, 186, 186, 186, 186, 186, 186, 0, 186, 186, 186, 52]), (2, [0, 191, 0, 192, 193, 194, 195, 196, 197, 266, 199, 200, 53, 201, 202, 0]), (3, [203, 0, 204, 0, 0, 54, 205, 206, 207, 267, 209, 204, 203, 203, 203, 210]), (4, [211, 212, 0, 211, 0, 0, 55, 213, 214, 215, 216, 217, 211, 211, 211, 212]), (5, [218, 0, 219, 218, 218, 0, 0, 56, 220, 268, 222, 219, 218, 218, 218, 223]), (6, [224, 225, 0, 224, 224, 224, 0, 0, 57, 226, 227, 228, 224, 224, 224, 225]), (7, [229, 0, 230, 229, 229, 229, 229, 0, 0, 269, 232, 230, 229, 229, 229, 270]), (2, [0, 191, 0, 234, 235, 236, 237, 238, 239, 271, 241, 155, 242, 243, 244, 0]), (11, [245, 119, 0, 246, 247, 122, 123, 124, 272, 273, 249, 0, 0, 60, 250, 129]), (14, [0, 130, 0, 251, 252, 133, 134, 135, 274, 275, 254, 139, 140, 140, 0, 141]), (11, [62, 119, 0, 63, 64, 122, 123, 124, 125, 264, 145, 0, 0, 65, 77, 129]), (2, [0, 255, 0, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 156, 156, 0]), (15, [0, 0, 157, 256, 159, 160, 161, 162, 163, 164, 165, 256, 157, 157, 157, 0])]
private def br_2 : List (Nat × List Nat) := [(15, [0, 0, 166, 158, 257, 257, 168, 169, 170, 171, 172, 257, 166, 166, 166, 0]), (14, [0, 130, 0, 66, 69, 133, 134, 135, 136, 265, 174, 139, 140, 140, 0, 141]), (0, [0, 0, 175, 0, 176, 177, 178, 179, 180, 181, 182, 67, 183, 183, 183, 184]), (1, [68, 0, 0, 185, 185, 185, 185, 185, 185, 185, 185, 0, 185, 185, 185, 185]), (15, [0, 0, 186, 187, 187, 187, 187, 187, 187, 187, 187, 186, 187, 187, 187, 0]), (15, [0, 0, 70, 188, 189, 189, 189, 189, 189, 189, 189, 258, 189, 189, 189, 0]), (1, [186, 0, 0, 186, 186, 186, 186, 186, 186, 186, 186, 0, 186, 186, 186, 71]), (2, [0, 191, 0, 192, 193, 194, 195, 196, 197, 276, 199, 200, 72, 201, 202, 0]), (3, [203, 0, 204, 0, 0, 73, 205, 206, 207, 277, 209, 204, 203, 203, 203, 210]), (4, [211, 212, 0, 211, 0, 0, 74, 213, 214, 215, 216, 217, 211, 211, 211, 212]), (5, [218, 0, 219, 218, 218, 0, 0, 75, 220, 278, 222, 219, 218, 218, 218, 223]), (6, [224, 225, 0, 224, 224, 224, 0, 0, 76, 226, 227, 228, 224, 224, 224, 225]), (7, [229, 0, 230, 229, 229, 229, 229, 0, 0, 279, 232, 230, 229, 229, 229, 270]), (2, [0, 191, 0, 234, 235, 236, 237, 238, 239, 276, 263, 155, 242, 243, 244, 0]), (11, [280, 119, 0, 281, 282, 122, 123, 124, 283, 126, 249, 0, 0, 79, 284, 129]), (14, [0, 130, 0, 285, 286, 133, 134, 135, 287, 137, 254, 139, 140, 140, 0, 141]), (9, [143, 0, 81, 143, 143, 143, 143, 143, 143, 0, 0, 98, 143, 143, 143, 100]), (11, [82, 119, 0, 83, 84, 122, 123, 124, 125, 126, 145, 0, 0, 85, 97, 129]), (2, [0, 288, 0, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 156, 156, 0]), (15, [0, 0, 157, 289, 159, 160, 161, 162, 163, 164, 165, 289, 157, 157, 157, 0]), (15, [0, 0, 166, 158, 290, 290, 168, 169, 170, 171, 172, 290, 166, 166, 166, 0]), (14, [0, 130, 0, 86, 89, 133, 134, 135, 136, 137, 174, 139, 140, 140, 0, 141]), (0, [0, 0, 175, 0, 176, 177, 178, 179, 180, 181, 182, 87, 183, 183, 183, 184]), (1, [88, 0, 0, 185, 185, 185, 185, 185, 185, 185, 185, 0, 185, 185, 185, 185]), (15, [0, 0, 186, 187, 187, 187, 187, 187, 187, 187, 187, 186, 187, 187, 187, 0]), (15, [0, 0, 90, 188, 189, 189, 189, 189, 189, 189, 189, 291, 189, 189, 189, 0]), (1, [186, 0, 0, 186, 186, 186, 186, 186, 186, 186, 186, 0, 186, 186, 186, 91]), (2, [0, 191, 0, 192, 193, 194, 195, 196, 197, 198, 199, 200, 92, 201, 202, 0]), (3, [203, 0, 204, 0, 0, 93, 205, 206, 207, 208, 209, 204, 203, 203, 203, 210]), (4, [211, 212, 0, 211, 0, 0, 94, 213, 214, 215, 216, 217, 211, 211, 211, 212]), (5, [218, 0, 219, 218, 218, 0, 0, 95, 220, 221, 222, 219, 218, 218, 218, 223]), (6, [224, 225, 0, 224, 224, 224, 0, 0, 96, 226, 227, 228, 224, 224, 224, 225])]
private def br_3 : List (Nat × List Nat) := [(7, [229, 0, 230, 229, 229, 229, 229, 0, 0, 231, 232, 230, 229, 229, 229, 270]), (2, [0, 191, 0, 234, 235, 236, 237, 238, 239, 292, 293, 155, 242, 243, 244, 0]), (11, [245, 119, 0, 246, 247, 122, 123, 124, 272, 248, 249, 0, 0, 99, 250, 129]), (14, [0, 130, 0, 251, 252, 133, 134, 135, 274, 253, 254, 139, 140, 140, 0, 141]), (11, [101, 119, 0, 102, 103, 122, 123, 124, 125, 126, 145, 0, 0, 104, 116, 129]), (2, [0, 288, 0, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 156, 156, 0]), (15, [0, 0, 157, 289, 159, 160, 161, 162, 163, 164, 165, 289, 157, 157, 157, 0]), (15, [0, 0, 166, 158, 290, 290, 168, 169, 170, 171, 172, 290, 166, 166, 166, 0]), (14, [0, 130, 0, 105, 108, 133, 134, 135, 136, 137, 174, 139, 140, 140, 0, 141]), (0, [0, 0, 175, 0, 176, 177, 178, 179, 180, 181, 182, 106, 183, 183, 183, 184]), (1, [107, 0, 0, 185, 185, 185, 185, 185, 185, 185, 185, 0, 185, 185, 185, 185]), (15, [0, 0, 186, 187, 187, 187, 187, 187, 187, 187, 187, 186, 187, 187, 187, 0]), (15, [0, 0, 109, 188, 189, 189, 189, 189, 189, 189, 189, 291, 189, 189, 189, 0]), (1, [186, 0, 0, 186, 186, 186, 186, 186, 186, 186, 186, 0, 186, 186, 186, 110]), (2, [0, 191, 0, 192, 193, 194, 195, 196, 197, 294, 199, 200, 111, 201, 202, 0]), (3, [203, 0, 204, 0, 0, 112, 205, 206, 207, 260, 209, 204, 203, 203, 203, 210]), (4, [211, 212, 0, 211, 0, 0, 113, 213, 214, 215, 216, 217, 211, 211, 211, 212]), (5, [218, 0, 219, 218, 218, 0, 0, 114, 220, 261, 222, 219, 218, 218, 218, 223]), (6, [224, 225, 0, 224, 224, 224, 0, 0, 115, 226, 227, 228, 224, 224, 224, 225]), (7, [229, 0, 230, 229, 229, 229, 229, 0, 0, 262, 232, 230, 229, 229, 229, 270]), (2, [0, 191, 0, 234, 235, 236, 237, 238, 239, 294, 263, 155, 242, 243, 244, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(34822, 30713), (4089, 61446), (2050, 63485), (4088, 61447), (4080, 61455), (2082, 61469), (2242, 61469), (2178, 61565), (2818, 61565), (2562, 61949), (3072, 62463), (20473, 45062), (34818, 30717), (26626, 38909), (28664, 36871), (28656, 36879), (26658, 36893), (26818, 36893), (26754, 36989), (27394, 36989), (27138, 37373), (27648, 37887), (26624, 38911), (2055, 28672), (59394, 6141), (34822, 29177), (34822, 29689), (2306, 61565), (3074, 62461), (36857, 28678), (2051, 30716), (2051, 30708)]
private def lf_1 : List (Nat × Nat) := [(2051, 30692), (2051, 30660), (2051, 30596), (2051, 30468), (2051, 30212), (2051, 29700), (2052, 63481), (2051, 28676), (2058, 61444), (36856, 28679), (2058, 63476), (2058, 63460), (2058, 63428), (2058, 63364), (2058, 63236), (2058, 62980), (2058, 62468), (2098, 61444), (36848, 28687), (2098, 63428), (2098, 63364), (2098, 63236), (2098, 62980), (2098, 62468), (26882, 36989), (27650, 37885), (26634, 36869), (26634, 38901), (26634, 38885), (26634, 38853), (26634, 38789), (26634, 38661)]
private def lf_2 : List (Nat × Nat) := [(26634, 38405), (26634, 37893), (34822, 28673), (26634, 36865), (2053, 63482), (34820, 30715), (2053, 63480), (2055, 63480), (2055, 63472), (61424, 4111), (2054, 63481), (2076, 61443), (2068, 61451), (2148, 61451), (2116, 61499), (2436, 61499), (2308, 61691), (2564, 61947), (3076, 62459), (2052, 63483), (10244, 38907), (18436, 38907), (34820, 28681), (2061, 63474), (2125, 61490), (2445, 61490), (2317, 61682), (2573, 61938), (3085, 62450), (26674, 36877), (34820, 28697), (2157, 61458)]
private def lf_3 : List (Nat × Nat) := [(2157, 63378), (2157, 63250), (2157, 62994), (2157, 62482), (26640, 38895), (34820, 28729), (2093, 63442), (2349, 61650), (2605, 61906), (3117, 62418), (26834, 36909), (34820, 28793), (2477, 61522), (2477, 63058), (2477, 62546), (26704, 38831), (34820, 28921), (2221, 63314), (2733, 61778), (3245, 62290), (26962, 37037), (18435, 14332), (18435, 14324), (18435, 14308), (18435, 14276), (18435, 14212), (18435, 14084), (18435, 13828), (18435, 13316), (18435, 12292), (10244, 38905), (18436, 38905)]
private def lf_4 : List (Nat × Nat) := [(3065, 61446), (3064, 61447), (3056, 61455), (2560, 61951), (3074, 61949), (19449, 45062), (27640, 36871), (27632, 36879), (27136, 37375), (27650, 37373), (35833, 28678), (35832, 28679), (35824, 28687), (60400, 4111), (3588, 61947), (3597, 61938), (3629, 61906), (3757, 61778), (3076, 62457), (2562, 62973), (27138, 38397), (2564, 62971), (2573, 62962), (2605, 62930), (2733, 62802), (27474, 37037), (2564, 62969), (2816, 61695), (2560, 62975), (27392, 37119), (27136, 38399), (2566, 62969)]
private def lf_5 : List (Nat × Nat) := [(3597, 61682), (3629, 61650), (27986, 37549), (2553, 61446), (2552, 61447), (2544, 61455), (2304, 61695), (18937, 45062), (27128, 36871), (27120, 36879), (26880, 37119), (35321, 28678), (35320, 28679), (35312, 28687), (59888, 4111), (2564, 61945), (3076, 61945), (2566, 61945)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 117 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 117
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 1 (extend g_0 10 11) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 15

private def g_s2 : Graph := extend g_s1 8 1

private def g_s3 : Graph := extend g_s2 9 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 6 (extend g_s3 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 7 (extend g_s3 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 8 (extend g_s3 11 4) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 10 (extend g_s4 14 3) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 14 4

private def g_s6 : Graph := extend g_s5 15 2

private def g_s7 : Graph := extend g_s6 1 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 16 (extend g_s7 2 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2054) (b := 63481) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2076) (b := 61443) sub' (by decide)
  · exact good_sound (a := 2068) (b := 61451) sub' (by decide)
  · exact good_sound (a := 2148) (b := 61451) sub' (by decide)
  · exact good_sound (a := 2116) (b := 61499) sub' (by decide)
  · exact good_sound (a := 2436) (b := 61499) sub' (by decide)
  · exact good_sound (a := 2308) (b := 61691) sub' (by decide)
  · exact good_sound (a := 2564) (b := 61947) sub' (by decide)
  · exact good_sound (a := 3076) (b := 62459) sub' (by decide)
  · exact good_sound (a := 2052) (b := 63483) sub' (by decide)
  · exact sound deg 6 16 _ sub' cert_5
  · exact good_sound (a := 10244) (b := 38907) sub' (by decide)
  · exact good_sound (a := 18436) (b := 38907) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact node_7 deg sub'

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 2055) (b := 63480) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 61424) (b := 4111) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 26626) (b := 38909) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 10 _ sub' cert_4
  · exact node_5 deg sub'
  · exact good_sound (a := 26658) (b := 36893) sub' (by decide)
  · exact good_sound (a := 26818) (b := 36893) sub' (by decide)
  · exact good_sound (a := 26754) (b := 36989) sub' (by decide)
  · exact good_sound (a := 26882) (b := 36989) sub' (by decide)
  · exact good_sound (a := 27138) (b := 37373) sub' (by decide)
  · exact good_sound (a := 27650) (b := 37885) sub' (by decide)
  · exact good_sound (a := 26624) (b := 38911) sub' (by decide)
  · exact good_sound (a := 2055) (b := 28672) sub' (by decide)
  · exact good_sound (a := 2055) (b := 28672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 59394) (b := 6141) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 21 (extend g_s3 11 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 6 _ sub' cert_1
  · exact good_sound (a := 2050) (b := 63485) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 7 _ sub' cert_2
  · exact sound deg 2 8 _ sub' cert_3
  · exact good_sound (a := 2082) (b := 61469) sub' (by decide)
  · exact good_sound (a := 2242) (b := 61469) sub' (by decide)
  · exact good_sound (a := 2178) (b := 61565) sub' (by decide)
  · exact good_sound (a := 2306) (b := 61565) sub' (by decide)
  · exact good_sound (a := 2562) (b := 61949) sub' (by decide)
  · exact good_sound (a := 3074) (b := 62461) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact sound deg 2 21 _ sub' cert_6
  · exact good_sound (a := 34818) (b := 30717) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 22 (extend g_s2 9 11) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s2 9 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 25 (extend g_s8 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 26 (extend g_s8 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 27 (extend g_s8 11 4) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 29 (extend g_s9 14 3) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 14 4

private def g_s11 : Graph := extend g_s10 15 2

private def g_s12 : Graph := extend g_s11 1 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 35 (extend g_s12 2 12) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2054) (b := 63481) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2076) (b := 61443) sub' (by decide)
  · exact good_sound (a := 2068) (b := 61451) sub' (by decide)
  · exact good_sound (a := 2148) (b := 61451) sub' (by decide)
  · exact good_sound (a := 2116) (b := 61499) sub' (by decide)
  · exact good_sound (a := 2436) (b := 61499) sub' (by decide)
  · exact good_sound (a := 2308) (b := 61691) sub' (by decide)
  · exact good_sound (a := 3588) (b := 61947) sub' (by decide)
  · exact good_sound (a := 3076) (b := 62459) sub' (by decide)
  · exact good_sound (a := 2052) (b := 63483) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_12
  · exact good_sound (a := 10244) (b := 38907) sub' (by decide)
  · exact good_sound (a := 18436) (b := 38907) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact node_12 deg sub'

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 2055) (b := 63480) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 60400) (b := 4111) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact absurd rfl hne

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 26626) (b := 38909) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 29 _ sub' cert_11
  · exact node_10 deg sub'
  · exact good_sound (a := 26658) (b := 36893) sub' (by decide)
  · exact good_sound (a := 26818) (b := 36893) sub' (by decide)
  · exact good_sound (a := 26754) (b := 36989) sub' (by decide)
  · exact good_sound (a := 26882) (b := 36989) sub' (by decide)
  · exact good_sound (a := 27138) (b := 37373) sub' (by decide)
  · exact good_sound (a := 27650) (b := 37885) sub' (by decide)
  · exact good_sound (a := 26624) (b := 38911) sub' (by decide)
  · exact good_sound (a := 2055) (b := 28672) sub' (by decide)
  · exact good_sound (a := 2055) (b := 28672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 59394) (b := 6141) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 40 (extend g_s8 11 14) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 25 _ sub' cert_8
  · exact good_sound (a := 2050) (b := 63485) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 26 _ sub' cert_9
  · exact sound deg 2 27 _ sub' cert_10
  · exact good_sound (a := 2082) (b := 61469) sub' (by decide)
  · exact good_sound (a := 2242) (b := 61469) sub' (by decide)
  · exact good_sound (a := 2178) (b := 61565) sub' (by decide)
  · exact good_sound (a := 2306) (b := 61565) sub' (by decide)
  · exact good_sound (a := 2562) (b := 61949) sub' (by decide)
  · exact good_sound (a := 3074) (b := 62461) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact sound deg 2 40 _ sub' cert_13
  · exact good_sound (a := 34818) (b := 30717) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 22 _ sub' cert_7
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact node_8 deg sub'

private def g_s13 : Graph := extend g_s1 8 10

private def g_s14 : Graph := extend g_s13 9 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 43 (extend g_s14 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 44 (extend g_s14 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 45 (extend g_s14 11 4) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 4 47 (extend g_s15 14 3) = true := by
  decide +kernel

private def g_s16 : Graph := extend g_s15 14 4

private def g_s17 : Graph := extend g_s16 15 2

private def g_s18 : Graph := extend g_s17 1 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 53 (extend g_s18 2 12) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2054) (b := 63481) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2076) (b := 61443) sub' (by decide)
  · exact good_sound (a := 2068) (b := 61451) sub' (by decide)
  · exact good_sound (a := 2148) (b := 61451) sub' (by decide)
  · exact good_sound (a := 2116) (b := 61499) sub' (by decide)
  · exact good_sound (a := 2436) (b := 61499) sub' (by decide)
  · exact good_sound (a := 2308) (b := 61691) sub' (by decide)
  · exact good_sound (a := 2564) (b := 62971) sub' (by decide)
  · exact good_sound (a := 3076) (b := 62459) sub' (by decide)
  · exact good_sound (a := 2052) (b := 63483) sub' (by decide)
  · exact sound deg 6 53 _ sub' cert_18
  · exact good_sound (a := 10244) (b := 38907) sub' (by decide)
  · exact good_sound (a := 18436) (b := 38907) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_17 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact node_18 deg sub'

private theorem node_16 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_17 deg sub'
  · exact good_sound (a := 2055) (b := 63480) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 61424) (b := 4111) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact absurd rfl hne

private theorem node_15 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 26626) (b := 38909) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 47 _ sub' cert_17
  · exact node_16 deg sub'
  · exact good_sound (a := 26658) (b := 36893) sub' (by decide)
  · exact good_sound (a := 26818) (b := 36893) sub' (by decide)
  · exact good_sound (a := 26754) (b := 36989) sub' (by decide)
  · exact good_sound (a := 27394) (b := 36989) sub' (by decide)
  · exact good_sound (a := 27138) (b := 38397) sub' (by decide)
  · exact good_sound (a := 27650) (b := 37885) sub' (by decide)
  · exact good_sound (a := 26624) (b := 38911) sub' (by decide)
  · exact good_sound (a := 2055) (b := 28672) sub' (by decide)
  · exact good_sound (a := 2055) (b := 28672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 59394) (b := 6141) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 58 (extend g_s14 11 14) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 43 _ sub' cert_14
  · exact good_sound (a := 2050) (b := 63485) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 44 _ sub' cert_15
  · exact sound deg 2 45 _ sub' cert_16
  · exact good_sound (a := 2082) (b := 61469) sub' (by decide)
  · exact good_sound (a := 2242) (b := 61469) sub' (by decide)
  · exact good_sound (a := 2178) (b := 61565) sub' (by decide)
  · exact good_sound (a := 2818) (b := 61565) sub' (by decide)
  · exact good_sound (a := 2562) (b := 62973) sub' (by decide)
  · exact good_sound (a := 3074) (b := 62461) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_15 deg sub'
  · exact sound deg 2 58 _ sub' cert_19
  · exact good_sound (a := 34818) (b := 30717) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 59 (extend g_s13 9 11) = true := by
  decide +kernel

private def g_s19 : Graph := extend g_s13 9 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 62 (extend g_s19 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 63 (extend g_s19 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 64 (extend g_s19 11 4) = true := by
  decide +kernel

private def g_s20 : Graph := extend g_s19 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 4 66 (extend g_s20 14 3) = true := by
  decide +kernel

private def g_s21 : Graph := extend g_s20 14 4

private def g_s22 : Graph := extend g_s21 15 2

private def g_s23 : Graph := extend g_s22 1 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 6 72 (extend g_s23 2 12) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2054) (b := 63481) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2076) (b := 61443) sub' (by decide)
  · exact good_sound (a := 2068) (b := 61451) sub' (by decide)
  · exact good_sound (a := 2148) (b := 61451) sub' (by decide)
  · exact good_sound (a := 2116) (b := 61499) sub' (by decide)
  · exact good_sound (a := 2436) (b := 61499) sub' (by decide)
  · exact good_sound (a := 2308) (b := 61691) sub' (by decide)
  · exact good_sound (a := 2566) (b := 62969) sub' (by decide)
  · exact good_sound (a := 3076) (b := 62459) sub' (by decide)
  · exact good_sound (a := 2052) (b := 63483) sub' (by decide)
  · exact sound deg 6 72 _ sub' cert_25
  · exact good_sound (a := 10244) (b := 38907) sub' (by decide)
  · exact good_sound (a := 18436) (b := 38907) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_22 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact node_23 deg sub'

private theorem node_21 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_22 deg sub'
  · exact good_sound (a := 2055) (b := 63480) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 60400) (b := 4111) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact absurd rfl hne

private theorem node_20 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 26626) (b := 38909) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 66 _ sub' cert_24
  · exact node_21 deg sub'
  · exact good_sound (a := 26658) (b := 36893) sub' (by decide)
  · exact good_sound (a := 26818) (b := 36893) sub' (by decide)
  · exact good_sound (a := 26754) (b := 36989) sub' (by decide)
  · exact good_sound (a := 27394) (b := 36989) sub' (by decide)
  · exact good_sound (a := 27138) (b := 38397) sub' (by decide)
  · exact good_sound (a := 27650) (b := 37885) sub' (by decide)
  · exact good_sound (a := 26624) (b := 38911) sub' (by decide)
  · exact good_sound (a := 2055) (b := 28672) sub' (by decide)
  · exact good_sound (a := 2055) (b := 28672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 59394) (b := 6141) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 77 (extend g_s19 11 14) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 62 _ sub' cert_21
  · exact good_sound (a := 2050) (b := 63485) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 63 _ sub' cert_22
  · exact sound deg 2 64 _ sub' cert_23
  · exact good_sound (a := 2082) (b := 61469) sub' (by decide)
  · exact good_sound (a := 2242) (b := 61469) sub' (by decide)
  · exact good_sound (a := 2178) (b := 61565) sub' (by decide)
  · exact good_sound (a := 2818) (b := 61565) sub' (by decide)
  · exact good_sound (a := 2562) (b := 62973) sub' (by decide)
  · exact good_sound (a := 3074) (b := 62461) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_20 deg sub'
  · exact sound deg 2 77 _ sub' cert_26
  · exact good_sound (a := 34818) (b := 30717) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 59 _ sub' cert_20
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact node_19 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 3 78 (extend g_s1 8 11) = true := by
  decide +kernel

private def g_s24 : Graph := extend g_s1 8 15

private def g_s25 : Graph := extend g_s24 9 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 82 (extend g_s25 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 83 (extend g_s25 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 84 (extend g_s25 11 4) = true := by
  decide +kernel

private def g_s26 : Graph := extend g_s25 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 4 86 (extend g_s26 14 3) = true := by
  decide +kernel

private def g_s27 : Graph := extend g_s26 14 4

private def g_s28 : Graph := extend g_s27 15 2

private def g_s29 : Graph := extend g_s28 1 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 6 92 (extend g_s29 2 12) = true := by
  decide +kernel

private theorem node_29 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2054) (b := 63481) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2076) (b := 61443) sub' (by decide)
  · exact good_sound (a := 2068) (b := 61451) sub' (by decide)
  · exact good_sound (a := 2148) (b := 61451) sub' (by decide)
  · exact good_sound (a := 2116) (b := 61499) sub' (by decide)
  · exact good_sound (a := 2436) (b := 61499) sub' (by decide)
  · exact good_sound (a := 2308) (b := 61691) sub' (by decide)
  · exact good_sound (a := 2564) (b := 61947) sub' (by decide)
  · exact good_sound (a := 3076) (b := 62459) sub' (by decide)
  · exact good_sound (a := 2052) (b := 63483) sub' (by decide)
  · exact sound deg 6 92 _ sub' cert_32
  · exact good_sound (a := 10244) (b := 38907) sub' (by decide)
  · exact good_sound (a := 18436) (b := 38907) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_28 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact node_29 deg sub'

private theorem node_27 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_28 deg sub'
  · exact good_sound (a := 2055) (b := 63480) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 59888) (b := 4111) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact absurd rfl hne

private theorem node_26 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 26626) (b := 38909) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 86 _ sub' cert_31
  · exact node_27 deg sub'
  · exact good_sound (a := 26658) (b := 36893) sub' (by decide)
  · exact good_sound (a := 26818) (b := 36893) sub' (by decide)
  · exact good_sound (a := 26754) (b := 36989) sub' (by decide)
  · exact good_sound (a := 27394) (b := 36989) sub' (by decide)
  · exact good_sound (a := 27138) (b := 37373) sub' (by decide)
  · exact good_sound (a := 27650) (b := 37885) sub' (by decide)
  · exact good_sound (a := 26624) (b := 38911) sub' (by decide)
  · exact good_sound (a := 2055) (b := 28672) sub' (by decide)
  · exact good_sound (a := 2055) (b := 28672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 59394) (b := 6141) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 97 (extend g_s25 11 14) = true := by
  decide +kernel

private theorem node_25 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 82 _ sub' cert_28
  · exact good_sound (a := 2050) (b := 63485) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 83 _ sub' cert_29
  · exact sound deg 2 84 _ sub' cert_30
  · exact good_sound (a := 2082) (b := 61469) sub' (by decide)
  · exact good_sound (a := 2242) (b := 61469) sub' (by decide)
  · exact good_sound (a := 2178) (b := 61565) sub' (by decide)
  · exact good_sound (a := 2818) (b := 61565) sub' (by decide)
  · exact good_sound (a := 2562) (b := 61949) sub' (by decide)
  · exact good_sound (a := 3074) (b := 62461) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_26 deg sub'
  · exact sound deg 2 97 _ sub' cert_33
  · exact good_sound (a := 34818) (b := 30717) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 3 98 (extend g_s24 9 11) = true := by
  decide +kernel

private def g_s30 : Graph := extend g_s24 9 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 2 101 (extend g_s30 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 2 102 (extend g_s30 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 103 (extend g_s30 11 4) = true := by
  decide +kernel

private def g_s31 : Graph := extend g_s30 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 4 105 (extend g_s31 14 3) = true := by
  decide +kernel

private def g_s32 : Graph := extend g_s31 14 4

private def g_s33 : Graph := extend g_s32 15 2

private def g_s34 : Graph := extend g_s33 1 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 6 111 (extend g_s34 2 12) = true := by
  decide +kernel

private theorem node_34 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2054) (b := 63481) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2076) (b := 61443) sub' (by decide)
  · exact good_sound (a := 2068) (b := 61451) sub' (by decide)
  · exact good_sound (a := 2148) (b := 61451) sub' (by decide)
  · exact good_sound (a := 2116) (b := 61499) sub' (by decide)
  · exact good_sound (a := 2436) (b := 61499) sub' (by decide)
  · exact good_sound (a := 2308) (b := 61691) sub' (by decide)
  · exact good_sound (a := 2566) (b := 61945) sub' (by decide)
  · exact good_sound (a := 3076) (b := 62459) sub' (by decide)
  · exact good_sound (a := 2052) (b := 63483) sub' (by decide)
  · exact sound deg 6 111 _ sub' cert_39
  · exact good_sound (a := 10244) (b := 38907) sub' (by decide)
  · exact good_sound (a := 18436) (b := 38907) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_33 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact good_sound (a := 34820) (b := 30715) sub' (by decide)
  · exact node_34 deg sub'

private theorem node_32 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_33 deg sub'
  · exact good_sound (a := 2055) (b := 63480) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 59888) (b := 4111) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 63472) sub' (by decide)
  · exact absurd rfl hne

private theorem node_31 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 26626) (b := 38909) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 105 _ sub' cert_38
  · exact node_32 deg sub'
  · exact good_sound (a := 26658) (b := 36893) sub' (by decide)
  · exact good_sound (a := 26818) (b := 36893) sub' (by decide)
  · exact good_sound (a := 26754) (b := 36989) sub' (by decide)
  · exact good_sound (a := 27394) (b := 36989) sub' (by decide)
  · exact good_sound (a := 27138) (b := 37373) sub' (by decide)
  · exact good_sound (a := 27650) (b := 37885) sub' (by decide)
  · exact good_sound (a := 26624) (b := 38911) sub' (by decide)
  · exact good_sound (a := 2055) (b := 28672) sub' (by decide)
  · exact good_sound (a := 2055) (b := 28672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 59394) (b := 6141) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 2 116 (extend g_s30 11 14) = true := by
  decide +kernel

private theorem node_30 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 101 _ sub' cert_35
  · exact good_sound (a := 2050) (b := 63485) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 102 _ sub' cert_36
  · exact sound deg 2 103 _ sub' cert_37
  · exact good_sound (a := 2082) (b := 61469) sub' (by decide)
  · exact good_sound (a := 2242) (b := 61469) sub' (by decide)
  · exact good_sound (a := 2178) (b := 61565) sub' (by decide)
  · exact good_sound (a := 2818) (b := 61565) sub' (by decide)
  · exact good_sound (a := 2562) (b := 61949) sub' (by decide)
  · exact good_sound (a := 3074) (b := 62461) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_31 deg sub'
  · exact sound deg 2 116 _ sub' cert_40
  · exact good_sound (a := 34818) (b := 30717) sub' (by decide)

private theorem node_24 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_25 deg sub'
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 98 _ sub' cert_34
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29689) sub' (by decide)
  · exact node_30 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34822) (b := 29177) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 34822) (b := 29177) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29177) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29177) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29177) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29177) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact sound deg 3 78 _ sub' cert_27
  · exact good_sound (a := 34822) (b := 29177) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29177) sub' (by decide)
  · exact good_sound (a := 34822) (b := 29177) sub' (by decide)
  · exact node_24 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34822) (b := 30713) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 34822) (b := 30713) sub' (by decide)
  · exact good_sound (a := 34822) (b := 30713) sub' (by decide)
  · exact good_sound (a := 34822) (b := 30713) sub' (by decide)
  · exact good_sound (a := 34822) (b := 30713) sub' (by decide)
  · exact good_sound (a := 34822) (b := 30713) sub' (by decide)
  · exact good_sound (a := 34822) (b := 30713) sub' (by decide)
  · exact good_sound (a := 34822) (b := 30713) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 34822) (b := 30713) sub' (by decide)
  · exact good_sound (a := 34822) (b := 30713) sub' (by decide)
  · exact good_sound (a := 34822) (b := 30713) sub' (by decide)
  · exact node_1 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30375

theorem PEqualNP.Outside.L_lib_30375 : let N : List (List ℕ) := [[1, 3], [2, 11], [0, 15], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30375.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
