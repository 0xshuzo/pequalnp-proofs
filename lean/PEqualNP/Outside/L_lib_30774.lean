import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30774

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 11], [2, 12], [3, 4], [4, 13], [5, 6], [6, 14, 18], [7, 16], [8, 9], [9, 10], [0, 10], [0, 17], [1, 2], [2, 3], [4, 5], [6, 15], [6, 7], [7, 8], [0, 1], [6, 15]]

def dom0 : List Nat := [522236, 520185, 524259, 516071, 524175, 278592, 458559, 523391, 522495, 522750, 392190, 522233, 520179, 516047, 475071, 491327, 458367, 393212, 229311]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 19, ∃ w < 19, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 19) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 19).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 3 && b.testBit 10 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 19) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 19 ∧ s.testBit y = true}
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 3 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 10 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 60073, 464214, 0, 0), (0, 64169, 460118, 0, 0), (0, 322217, 202070, 0, 0), (0, 58024, 466263, 0, 0), (0, 62126, 462161, 0, 0), (0, 320168, 204119, 0, 0), (0, 193194, 331093, 0, 0), (0, 57512, 466775, 0, 0), (0, 61614, 462673, 0, 0), (0, 319656, 204631, 0, 0), (0, 192682, 331605, 0, 0), (0, 347132, 136195, 0, 0), (0, 281341, 201986, 0, 0), (0, 51901, 464194, 0, 0), (0, 297661, 218434, 0, 0), (0, 60077, 464210, 0, 0), (0, 65884, 458403, 0, 0), (0, 82268, 442019, 0, 0), (0, 328028, 196259, 0, 0), (0, 57384, 466903, 0, 0), (0, 61486, 462801, 0, 0), (0, 319528, 204759, 0, 0), (0, 192554, 331733, 0, 0), (0, 65628, 458659, 0, 0), (0, 82012, 442275, 0, 0), (0, 327772, 196515, 0, 0), (0, 347132, 132099, 0, 0), (0, 281341, 197890, 0, 0), (0, 51901, 460098, 0, 0), (0, 297661, 214338, 0, 0), (0, 60077, 460114, 0, 0), (0, 92, 524195, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 16476, 507811, 0, 0), (0, 262236, 262051, 0, 0), (0, 24616, 499671, 0, 0), (0, 28718, 495569, 0, 0), (0, 159786, 364501, 0, 0), (0, 270376, 253911, 0, 0), (0, 274478, 249809, 0, 0), (0, 405546, 118741, 0, 0), (0, 347132, 132097, 0, 0), (0, 390141, 134146, 0, 0), (0, 58025, 466262, 0, 0), (0, 60074, 464213, 0, 0), (0, 345080, 134145, 0, 0), (0, 345080, 138243, 0, 0), (0, 62121, 462166, 0, 0), (0, 320169, 204118, 0, 0), (0, 63658, 460629, 0, 0), (0, 63530, 460757, 0, 0), (0, 67677, 456610, 0, 0), (0, 67932, 456355, 0, 0), (0, 65885, 458402, 0, 0), (0, 192938, 331349, 0, 0), (0, 520314, 3969, 0, 0), (0, 520314, 1921, 0, 0), (0, 258090, 266197, 0, 0), (0, 30762, 493525, 0, 0), (0, 276522, 247765, 0, 0), (0, 2141, 522146, 0, 0), (0, 192938, 265813, 0, 0), (0, 345080, 138247, 0, 0), (0, 455162, 3589, 0, 0), (0, 346873, 136454, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 520314, 3973, 0, 0), (0, 12, 524275, 0, 0), (0, 4104, 520183, 0, 0), (0, 2061, 522226, 0, 0), (0, 14, 524273, 0, 0), (0, 131086, 393201, 0, 0), (0, 24, 524263, 0, 0), (0, 28, 524259, 0, 0), (0, 4120, 520167, 0, 0), (0, 2077, 522210, 0, 0), (0, 4122, 520165, 0, 0), (0, 135194, 389093, 0, 0), (0, 455146, 3605, 0, 0), (0, 520298, 3989, 0, 0), (0, 455162, 1536, 0, 0), (0, 344829, 1280, 0, 0), (0, 320251, 66816, 0, 0), (0, 520314, 1920, 0, 0), (0, 58043, 329024, 0, 0), (0, 303803, 83264, 0, 0), (0, 58027, 335188, 0, 0), (0, 8200, 516087, 0, 0), (0, 12302, 511985, 0, 0), (0, 14346, 509941, 0, 0), (0, 143374, 380913, 0, 0), (0, 345080, 132096, 0, 0), (0, 344829, 132352, 0, 0), (0, 320251, 197888, 0, 0), (0, 58043, 460096, 0, 0), (0, 303803, 214336, 0, 0), (0, 58027, 466260, 0, 0), (0, 281337, 201990, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 51897, 464198, 0, 0), (0, 66392, 457895, 0, 0), (0, 65752, 458535, 0, 0), (0, 49208, 460737, 0, 0), (0, 294968, 221127, 0, 0), (0, 68249, 456038, 0, 0), (0, 319512, 204775, 0, 0), (0, 319512, 67552, 0, 0), (0, 344312, 139011, 0, 0), (0, 49208, 466883, 0, 0), (0, 319512, 204771, 0, 0), (0, 68589, 455698, 0, 0), (0, 19405, 504882, 0, 0), (0, 265165, 259122, 0, 0), (0, 344312, 134915, 0, 0), (0, 49208, 462787, 0, 0), (0, 319512, 200675, 0, 0), (0, 69720, 454567, 0, 0), (0, 69722, 454565, 0, 0), (0, 200794, 323493, 0, 0), (0, 344312, 132864, 0, 0), (0, 385144, 132992, 0, 0), (0, 319512, 198624, 0, 0), (0, 4184, 520103, 0, 0), (0, 4186, 520101, 0, 0), (0, 135258, 389029, 0, 0), (0, 69976, 454311, 0, 0), (0, 69978, 454309, 0, 0), (0, 201050, 323237, 0, 0), (0, 352376, 171911, 0, 0), (0, 352376, 171907, 0, 0), (0, 35725, 488562, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 352376, 167811, 0, 0), (0, 352376, 165760, 0, 0), (0, 32792, 491495, 0, 0), (0, 49176, 475111, 0, 0), (0, 294936, 229351, 0, 0), (0, 8216, 378848, 0, 0), (0, 65752, 163623, 0, 0), (0, 989, 228386, 0, 0), (0, 65752, 409383, 0, 0), (0, 989, 474146, 0, 0), (0, 344312, 147207, 0, 0), (0, 279293, 212226, 0, 0), (0, 279229, 245058, 0, 0), (0, 49208, 475079, 0, 0), (0, 294968, 229319, 0, 0), (2, 13, 475079, 141, 142), (2, 13, 245058, 140, 143), (2, 13, 212226, 139, 144), (2, 13, 147207, 138, 145), (2, 18, 474146, 137, 146), (2, 18, 409383, 136, 147), (2, 14, 228386, 135, 148), (2, 14, 163623, 134, 149), (2, 10, 378848, 133, 150), (2, 4, 294936, 132, 151), (2, 4, 49176, 131, 152), (2, 4, 32792, 130, 153), (2, 17, 165760, 129, 154), (2, 1, 167811, 128, 155), (2, 3, 35725, 127, 156), (2, 12, 171907, 126, 157), (2, 2, 171911, 125, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 286840, 237447, 0, 0), (0, 352632, 171655, 0, 0), (0, 8216, 516071, 0, 0), (0, 8680, 515607, 0, 0), (0, 311320, 212963, 0, 0), (0, 11245, 513042, 0, 0), (2, 12, 212963, 164, 165), (2, 8, 8680, 163, 166), (2, 4, 8216, 162, 167), (2, 8, 352632, 161, 168), (2, 6, 286840, 160, 169), (0, 376936, 147351, 0, 0), (0, 8216, 516067, 0, 0), (0, 8216, 511971, 0, 0), (0, 8216, 509920, 0, 0), (0, 733, 228642, 0, 0), (0, 98392, 163751, 0, 0), (0, 733, 474402, 0, 0), (0, 98392, 409511, 0, 0), (0, 376952, 147335, 0, 0), (0, 278584, 245703, 0, 0), (2, 13, 475079, 141, 142), (2, 13, 245703, 180, 181), (2, 13, 147335, 179, 182), (2, 13, 212226, 139, 183), (2, 13, 147207, 138, 184), (2, 18, 409511, 178, 185), (2, 18, 474402, 177, 186), (2, 18, 409383, 136, 187), (2, 14, 163751, 176, 188), (2, 14, 228642, 175, 189), (2, 14, 163623, 134, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 378848, 133, 191), (2, 17, 509920, 174, 192), (2, 1, 511971, 173, 193), (2, 12, 516067, 172, 194), (2, 3, 376936, 171, 195), (2, 4, 294936, 132, 196), (2, 4, 49176, 131, 197), (2, 4, 32792, 130, 198), (2, 2, 171655, 170, 199), (2, 16, 352376, 159, 200), (2, 8, 201050, 124, 201), (2, 8, 69978, 123, 202), (2, 8, 69976, 122, 203), (2, 6, 135258, 121, 204), (2, 6, 4186, 120, 205), (2, 6, 4184, 119, 206), (2, 17, 198624, 118, 207), (2, 17, 132992, 117, 208), (2, 17, 132864, 116, 209), (2, 16, 200794, 115, 210), (2, 16, 69722, 114, 211), (2, 16, 69720, 113, 212), (2, 1, 200675, 112, 213), (2, 1, 462787, 111, 214), (2, 1, 134915, 110, 215), (2, 3, 265165, 109, 216), (2, 3, 19405, 108, 217), (2, 3, 68589, 107, 218), (2, 12, 204771, 106, 219), (2, 12, 466883, 105, 220), (2, 12, 139011, 104, 221), (2, 10, 67552, 103, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 204775, 102, 223), (2, 4, 68249, 101, 224), (2, 2, 221127, 100, 225), (2, 0, 460737, 99, 226), (2, 15, 458535, 98, 227), (2, 7, 457895, 97, 228), (2, 2, 464198, 96, 229), (0, 62142, 462145, 0, 0), (0, 12318, 511969, 0, 0), (0, 289513, 202006, 0, 0), (0, 311967, 77152, 0, 0), (0, 314013, 210274, 0, 0), (0, 314013, 206178, 0, 0), (0, 352380, 171907, 0, 0), (0, 77928, 446359, 0, 0), (0, 77930, 446357, 0, 0), (0, 209002, 315285, 0, 0), (0, 376920, 139139, 0, 0), (0, 376920, 135043, 0, 0), (0, 376920, 132992, 0, 0), (0, 311963, 208224, 0, 0), (0, 315550, 208737, 0, 0), (0, 344952, 171139, 0, 0), (0, 73960, 450327, 0, 0), (2, 7, 171139, 246, 247), (2, 7, 315550, 245, 248), (2, 17, 208224, 244, 249), (2, 17, 132992, 243, 250), (2, 1, 135043, 242, 251), (2, 12, 139139, 241, 252), (2, 16, 209002, 240, 253), (2, 16, 77930, 239, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 77928, 238, 255), (2, 16, 352380, 237, 256), (2, 1, 206178, 236, 257), (2, 12, 210274, 235, 258), (2, 10, 77152, 234, 259), (2, 4, 202006, 233, 260), (2, 4, 12318, 232, 261), (2, 9, 62142, 231, 262), (2, 11, 60089, 230, 263), (2, 2, 201990, 95, 264), (0, 455038, 69249, 0, 0), (0, 324350, 199937, 0, 0), (0, 290942, 233345, 0, 0), (0, 323710, 200577, 0, 0), (0, 125609, 398678, 0, 0), (2, 6, 323710, 269, 270), (2, 6, 290942, 268, 271), (2, 9, 324350, 267, 272), (2, 8, 455038, 266, 273), (2, 11, 322297, 265, 274), (2, 17, 466260, 94, 275), (2, 17, 214336, 93, 276), (2, 17, 460096, 92, 277), (2, 17, 197888, 91, 278), (2, 17, 132352, 90, 279), (2, 17, 132096, 89, 280), (2, 13, 143374, 88, 281), (2, 13, 14346, 87, 282), (2, 13, 12302, 86, 283), (2, 13, 8200, 85, 284), (2, 10, 335188, 84, 285), (2, 10, 83264, 83, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 329024, 82, 287), (2, 10, 1920, 81, 288), (2, 10, 66816, 80, 289), (2, 10, 1280, 79, 290), (2, 10, 1536, 78, 291), (2, 4, 3989, 77, 292), (2, 4, 3605, 76, 293), (2, 4, 135194, 75, 294), (2, 4, 4122, 74, 295), (2, 4, 2077, 73, 296), (2, 4, 4120, 72, 297), (2, 4, 28, 71, 298), (2, 4, 24, 70, 299), (2, 3, 131086, 69, 300), (2, 3, 14, 68, 301), (2, 3, 2061, 67, 302), (2, 3, 4104, 66, 303), (2, 3, 12, 65, 304), (2, 2, 3973, 64, 305), (2, 2, 136454, 63, 306), (2, 2, 3589, 62, 307), (2, 2, 138247, 61, 308), (2, 6, 265813, 60, 309), (2, 6, 2141, 59, 310), (2, 18, 276522, 58, 311), (2, 14, 30762, 57, 312), (2, 15, 258090, 56, 313), (2, 0, 1921, 55, 314), (2, 11, 3969, 54, 315), (2, 16, 331349, 53, 316), (2, 8, 65885, 52, 317), (2, 8, 67932, 51, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 67677, 50, 319), (2, 15, 63530, 49, 320), (2, 7, 63658, 48, 321), (2, 0, 320169, 47, 322), (2, 0, 62121, 46, 323), (2, 12, 138243, 45, 324), (2, 11, 134145, 44, 325), (2, 9, 60074, 43, 326), (2, 0, 58025, 42, 327), (2, 1, 134146, 41, 328), (2, 0, 132097, 40, 329), (2, 18, 405546, 39, 330), (2, 18, 274478, 38, 331), (2, 18, 270376, 37, 332), (2, 14, 159786, 36, 333), (2, 14, 28718, 35, 334), (2, 14, 24616, 34, 335), (2, 6, 262236, 33, 336), (2, 6, 16476, 32, 337), (2, 6, 92, 31, 338), (2, 1, 460114, 30, 339), (2, 1, 214338, 29, 340), (2, 1, 460098, 28, 341), (2, 1, 197890, 27, 342), (2, 1, 132099, 26, 343), (2, 16, 327772, 25, 344), (2, 16, 82012, 24, 345), (2, 16, 65628, 23, 346), (2, 15, 192554, 22, 347), (2, 15, 319528, 21, 348), (2, 15, 61486, 20, 349), (2, 15, 57384, 19, 350)]
private def nd_11 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 328028, 18, 351), (2, 8, 82268, 17, 352), (2, 8, 65884, 16, 353), (2, 12, 464210, 15, 354), (2, 12, 218434, 14, 355), (2, 12, 464194, 13, 356), (2, 12, 201986, 12, 357), (2, 12, 136195, 11, 358), (2, 7, 192682, 10, 359), (2, 7, 319656, 9, 360), (2, 7, 61614, 8, 361), (2, 7, 57512, 7, 362), (2, 9, 193194, 6, 363), (2, 9, 320168, 5, 364), (2, 9, 62126, 4, 365), (2, 9, 58024, 3, 366), (2, 11, 322217, 2, 367), (2, 11, 64169, 1, 368), (2, 11, 60073, 0, 369)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10, nd_11]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 19) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 19) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 19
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 19) (hI : Inv m d)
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
    (List.range 19).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 19).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 19).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 19) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 19, (∀ w ∈ m x, w < 19 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 150 370 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 150 370 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30774

theorem PEqualNP.Outside.L_lib_30774 : let N : List (List ℕ) := [[1, 11], [2, 12], [3, 4], [4, 13], [5, 6], [6, 14, 18], [7, 16], [8, 9], [9, 10], [0, 10], [0, 17], [1, 2], [2, 3], [4, 5], [6, 15], [6, 7], [7, 8], [0, 1], [6, 15]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30774.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
