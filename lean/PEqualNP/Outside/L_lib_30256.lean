import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30256

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 13], [5, 6], [0, 6], [0, 15], [1, 8], [1, 2], [2, 11], [3, 12], [2, 3], [3, 4], [4, 14], [4, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 13 ∧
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
  a.testBit 11 && b.testBit 13 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [70, 1, 70, 0, 0, 70, 22, 70, 70, 39, 70, 45, 0, 70, 70, 51]), (8, [71, 0, 0, 72, 73, 71, 73, 71, 0, 2, 10, 11, 21, 71, 71, 73]), (11, [74, 75, 0, 0, 76, 77, 78, 79, 80, 81, 82, 0, 83, 3, 84, 85]), (3, [86, 87, 4, 0, 0, 88, 89, 90, 91, 92, 5, 93, 7, 0, 94, 95]), (9, [96, 96, 0, 97, 96, 96, 96, 96, 96, 0, 98, 0, 99, 96, 96, 96]), (2, [100, 100, 0, 0, 100, 100, 100, 100, 100, 100, 0, 6, 101, 100, 100, 100]), (9, [102, 102, 0, 103, 102, 102, 102, 102, 102, 0, 103, 0, 103, 102, 102, 102]), (10, [104, 104, 104, 0, 104, 104, 104, 104, 104, 104, 0, 8, 0, 104, 104, 104]), (9, [105, 105, 0, 106, 105, 105, 105, 105, 105, 0, 9, 0, 106, 105, 105, 105]), (2, [107, 108, 0, 0, 109, 110, 111, 112, 113, 114, 0, 103, 115, 114, 116, 117]), (2, [118, 119, 0, 0, 120, 118, 121, 118, 118, 122, 0, 123, 124, 118, 118, 125]), (11, [126, 75, 0, 0, 76, 127, 78, 128, 129, 81, 82, 0, 83, 12, 130, 85]), (3, [131, 87, 13, 0, 0, 132, 89, 133, 134, 92, 15, 93, 17, 0, 135, 95]), (9, [96, 96, 0, 14, 96, 96, 96, 96, 96, 0, 98, 0, 99, 96, 96, 96]), (15, [0, 0, 136, 137, 138, 138, 138, 139, 140, 141, 142, 136, 143, 138, 138, 0]), (2, [100, 100, 0, 0, 100, 100, 100, 100, 100, 100, 0, 16, 101, 100, 100, 100]), (9, [102, 102, 0, 103, 102, 102, 102, 102, 102, 0, 103, 0, 103, 102, 102, 102]), (10, [104, 104, 104, 0, 104, 104, 104, 104, 104, 104, 0, 18, 0, 104, 104, 104]), (9, [105, 105, 0, 106, 105, 105, 105, 105, 105, 0, 19, 0, 106, 105, 105, 105]), (2, [107, 114, 0, 0, 114, 110, 114, 112, 113, 114, 0, 103, 20, 114, 116, 114]), (15, [0, 0, 144, 145, 146, 146, 146, 147, 148, 149, 150, 144, 145, 146, 146, 0]), (10, [151, 152, 153, 0, 154, 151, 155, 151, 151, 156, 0, 153, 0, 151, 151, 157]), (4, [23, 158, 27, 159, 0, 0, 0, 29, 32, 160, 35, 161, 37, 162, 162, 163]), (15, [0, 0, 164, 165, 24, 166, 166, 167, 168, 25, 169, 26, 170, 166, 166, 0]), (3, [171, 172, 138, 0, 0, 173, 89, 174, 175, 176, 177, 93, 178, 0, 179, 95]), (1, [180, 0, 0, 181, 182, 183, 183, 180, 180, 0, 184, 185, 186, 183, 183, 183]), (9, [187, 188, 0, 189, 190, 188, 188, 187, 187, 0, 191, 0, 192, 188, 188, 188]), (9, [193, 193, 0, 194, 28, 193, 193, 193, 193, 0, 195, 0, 196, 193, 193, 193]), (3, [197, 87, 96, 0, 0, 198, 199, 200, 201, 92, 202, 93, 203, 0, 204, 205]), (0, [0, 0, 206, 207, 208, 209, 210, 0, 211, 30, 212, 31, 213, 209, 209, 210]), (1, [214, 0, 0, 215, 216, 214, 214, 216, 216, 0, 217, 218, 219, 214, 214, 214]), (9, [220, 220, 0, 221, 222, 220, 220, 222, 222, 0, 223, 0, 224, 220, 220, 220])]
private def br_1 : List (Nat × List Nat) := [(7, [225, 0, 226, 227, 228, 225, 225, 0, 0, 33, 229, 34, 230, 225, 225, 225]), (1, [231, 0, 0, 232, 233, 231, 231, 231, 233, 0, 234, 235, 236, 231, 231, 231]), (9, [237, 237, 0, 238, 239, 237, 237, 237, 239, 0, 240, 0, 241, 237, 237, 237]), (2, [242, 243, 0, 0, 36, 244, 245, 246, 247, 248, 0, 249, 250, 251, 252, 253]), (3, [254, 255, 256, 0, 0, 257, 258, 259, 260, 261, 100, 93, 114, 0, 262, 263]), (3, [264, 265, 266, 0, 0, 267, 268, 269, 270, 271, 272, 93, 38, 0, 273, 274]), (10, [275, 276, 277, 0, 104, 278, 279, 280, 281, 282, 0, 277, 0, 104, 283, 284]), (1, [285, 0, 0, 286, 285, 285, 285, 285, 285, 0, 40, 287, 43, 285, 285, 285]), (3, [288, 87, 289, 0, 0, 290, 89, 291, 292, 293, 41, 93, 42, 0, 294, 95]), (2, [295, 100, 0, 0, 100, 296, 100, 297, 298, 299, 0, 300, 301, 100, 302, 100]), (2, [295, 114, 0, 0, 114, 296, 114, 297, 298, 299, 0, 300, 301, 114, 302, 114]), (3, [303, 87, 304, 0, 0, 305, 89, 306, 307, 308, 309, 93, 44, 0, 310, 95]), (10, [311, 104, 312, 0, 104, 313, 104, 314, 315, 316, 0, 312, 0, 104, 317, 104]), (9, [318, 318, 0, 319, 318, 318, 318, 318, 318, 0, 46, 0, 49, 318, 318, 318]), (3, [320, 87, 98, 0, 0, 321, 89, 322, 323, 92, 47, 93, 48, 0, 324, 95]), (2, [107, 100, 0, 0, 100, 110, 100, 112, 113, 100, 0, 103, 325, 100, 116, 100]), (2, [107, 114, 0, 0, 114, 110, 114, 112, 113, 114, 0, 103, 325, 114, 116, 114]), (3, [326, 87, 99, 0, 0, 327, 89, 328, 329, 92, 330, 93, 50, 0, 331, 95]), (10, [332, 104, 106, 0, 104, 333, 104, 334, 335, 104, 0, 106, 0, 104, 336, 104]), (6, [0, 337, 52, 338, 339, 339, 0, 58, 61, 340, 64, 341, 68, 339, 339, 0]), (11, [342, 75, 0, 0, 76, 343, 78, 344, 345, 81, 346, 0, 347, 53, 348, 349]), (8, [350, 0, 0, 351, 352, 350, 352, 350, 0, 54, 353, 55, 354, 350, 350, 355]), (9, [356, 356, 0, 357, 358, 356, 358, 356, 356, 0, 359, 0, 360, 356, 356, 361]), (9, [356, 356, 0, 357, 56, 356, 57, 356, 356, 0, 359, 0, 360, 356, 356, 361]), (3, [197, 87, 96, 0, 0, 198, 362, 200, 201, 92, 202, 93, 203, 0, 204, 363]), (3, [197, 87, 96, 0, 0, 198, 89, 200, 201, 92, 202, 93, 203, 0, 204, 363]), (0, [0, 0, 364, 365, 366, 367, 366, 0, 368, 59, 369, 60, 370, 367, 367, 371]), (1, [372, 0, 0, 373, 374, 372, 374, 374, 374, 0, 375, 376, 377, 372, 372, 378]), (9, [379, 379, 0, 380, 381, 379, 381, 381, 381, 0, 382, 0, 383, 379, 379, 384]), (7, [385, 0, 386, 387, 388, 385, 388, 0, 0, 62, 389, 63, 390, 385, 385, 391]), (1, [392, 0, 0, 393, 394, 392, 394, 392, 394, 0, 395, 396, 397, 392, 392, 398]), (9, [399, 399, 0, 400, 401, 399, 401, 399, 401, 0, 402, 0, 403, 399, 399, 404])]
private def br_2 : List (Nat × List Nat) := [(11, [405, 75, 0, 0, 406, 407, 406, 408, 409, 81, 406, 0, 406, 65, 410, 411]), (2, [412, 413, 0, 0, 66, 414, 67, 415, 416, 417, 0, 418, 419, 420, 421, 422]), (3, [423, 424, 425, 0, 0, 426, 427, 428, 429, 430, 100, 93, 114, 0, 431, 432]), (3, [423, 424, 425, 0, 0, 426, 89, 428, 429, 430, 100, 93, 114, 0, 431, 432]), (3, [433, 434, 435, 0, 0, 436, 89, 437, 438, 439, 440, 93, 69, 0, 441, 442]), (10, [443, 444, 445, 0, 104, 446, 104, 447, 448, 449, 0, 445, 0, 104, 450, 451])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(35418, 30117), (34910, 24993), (7174, 57849), (7174, 57841), (2945, 62590), (2562, 62973), (35410, 30125), (2977, 62558), (35394, 30141), (2944, 62591), (2816, 62719), (2560, 62975), (7682, 57853), (6658, 58877), (19361, 46174), (35330, 30205), (2953, 62582), (2570, 62965), (2985, 62550), (35402, 30133), (2952, 62583), (2824, 62711), (2568, 62967), (2056, 63479), (19369, 46166), (35338, 30197), (2060, 58355), (7174, 58361), (2060, 63475), (2060, 62451), (3080, 58359), (3080, 62455)]
private def lf_1 : List (Nat × Nat) := [(2052, 58355), (2052, 63483), (6152, 59383), (3076, 58355), (3076, 62459), (2437, 63098), (2054, 63481), (34902, 30633), (2469, 63066), (34886, 30649), (2436, 63099), (2308, 63227), (6152, 58359), (6150, 59385), (18853, 46682), (34822, 30713), (35418, 24997), (2054, 62969), (34902, 30121), (34886, 30137), (2564, 62969), (2052, 62969), (6150, 58873), (34822, 30201), (2433, 63102), (2465, 63070), (2432, 63103), (2304, 63231), (18849, 46686), (2441, 63094), (2473, 63062), (2440, 63095)]
private def lf_2 : List (Nat × Nat) := [(2312, 63223), (18857, 46678), (40020, 25515), (7174, 57464), (2060, 57456), (40404, 25131), (40276, 25259), (7174, 57976), (2060, 62576), (2060, 61552), (34908, 30627), (3076, 61560), (3076, 57456), (35292, 30243), (35164, 30371), (6150, 59000), (6150, 58488), (35418, 26021), (3078, 61945), (3076, 61945), (35926, 29097), (35910, 29113), (3588, 61945), (35846, 29177), (2586, 62949), (7239, 24600), (2584, 62951), (2072, 63463), (7239, 24592), (35354, 30181), (2587, 62564), (7191, 57448)]
private def lf_3 : List (Nat × Nat) := [(2079, 57440), (2587, 62948), (2587, 62820), (2079, 62560), (2079, 61536), (2063, 57456), (2062, 57456), (2095, 57424), (2190, 57456), (2316, 57456), (2572, 57456), (3084, 57456), (6156, 57456), (18479, 41040), (35420, 24995), (7573, 57450), (40516, 25011), (2461, 57442), (2461, 62562), (2075, 63076), (2461, 61538), (34908, 25507), (2461, 57954), (7573, 57962), (40004, 25523), (2461, 63074), (2461, 62050), (2076, 58339), (7188, 58347), (2076, 63459), (2076, 62435), (2445, 57970)]
private def lf_4 : List (Nat × Nat) := [(2477, 57938), (2635, 29716), (2444, 57971), (2316, 58099), (3084, 58355), (6156, 58355), (18861, 41554), (35339, 29716), (2714, 62565), (40022, 24617), (40006, 24625), (34910, 24609), (2206, 57441), (2714, 62821), (2206, 62561), (2206, 61537), (2460, 57443), (7572, 57451), (7749, 24978), (2460, 62563), (2202, 63077), (2460, 61539), (2460, 57955), (7572, 57963), (7237, 25490), (2460, 63075), (2460, 62051), (2332, 57569), (2842, 62693), (7444, 57577), (40006, 24753), (2332, 62689)]
private def lf_5 : List (Nat × Nat) := [(2332, 61665), (2332, 57571), (7444, 57579), (7877, 24850), (2332, 62691), (2330, 63205), (2332, 61667), (2332, 58083), (7444, 58091), (7365, 25362), (2332, 63203), (2332, 62179), (2055, 29720), (2054, 29720), (2087, 29720), (2119, 29720), (2182, 29720), (2308, 29720), (2564, 29720), (2052, 29720), (6215, 25624), (3096, 58343), (18471, 13336), (34822, 29720), (2063, 29712), (2062, 29712), (2060, 29712), (2095, 29712), (2127, 29712), (2190, 29712), (2316, 29712), (2572, 29712)]
private def lf_6 : List (Nat × Nat) := [(18479, 13328), (34830, 29712), (2063, 28688), (2062, 28688), (2060, 28688), (2095, 28688), (2127, 28688), (2190, 28688), (2316, 28688), (2572, 28688), (3084, 28688), (18479, 12304), (34830, 28688), (3079, 28696), (3078, 28696), (3076, 28696), (3111, 28696), (3143, 28696), (3206, 28696), (3332, 28696), (3588, 28696), (19495, 12312), (35846, 28696), (7684, 57843), (7684, 57851), (34906, 30629), (2445, 62578), (2060, 62963), (2477, 62546), (2444, 62579), (2316, 62707), (2572, 62963)]
private def lf_7 : List (Nat × Nat) := [(18861, 46162), (2437, 62586), (2469, 62554), (2436, 62587), (2308, 62715), (2564, 62971), (2052, 62971), (6660, 58875), (18853, 46170), (2445, 61554), (2060, 61939), (2477, 61522), (2444, 61555), (2316, 61683), (2572, 61939), (3084, 61939), (18861, 45138), (3461, 61562), (3076, 61947), (3493, 61530), (3460, 61563), (3332, 61691), (3588, 61947), (19877, 45146), (7172, 58355), (7172, 58363), (2445, 63090), (2477, 63058), (2444, 63091), (2316, 63219), (18861, 46674), (6148, 59387)]
private def lf_8 : List (Nat × Nat) := [(2445, 62066), (2477, 62034), (2444, 62067), (2316, 62195), (3084, 62451), (18861, 45650), (3461, 62074), (3493, 62042), (3460, 62075), (3332, 62203), (19877, 45658), (2650, 62885), (39942, 24696), (39942, 24688), (2648, 62887), (2136, 63399), (2563, 29820), (2595, 29788), (2690, 29820), (2818, 29820), (40530, 25005), (39506, 26029), (18979, 13404), (35331, 29820), (2140, 24993), (7252, 25001), (39942, 25073), (2140, 62881), (2140, 61857), (2140, 57761), (2140, 25507), (7252, 25515)]
private def lf_9 : List (Nat × Nat) := [(39942, 25585), (2140, 63395), (2140, 62371), (2140, 58275), (2124, 25523), (35339, 29812), (2778, 62501), (7382, 24617), (39942, 24689), (2270, 24609), (2778, 62757), (2270, 62497), (2270, 61473), (2270, 57377), (2524, 24611), (7636, 24619), (40453, 25074), (2524, 62499), (2266, 63013), (2524, 61475), (2524, 57379), (2524, 25123), (7636, 25131), (39941, 25586), (2524, 63011), (2524, 61987), (2524, 57891), (2396, 24737), (2906, 62629), (7508, 24745), (39942, 24817), (2396, 62625)]
private def lf_10 : List (Nat × Nat) := [(2396, 61601), (2396, 57505), (2396, 24739), (7508, 24747), (40581, 24946), (2396, 62627), (2394, 63141), (2396, 61603), (2396, 57507), (2396, 25251), (7508, 25259), (40069, 25458), (2396, 63139), (2396, 62115), (2396, 58019), (2563, 29816), (7248, 25519), (2595, 29784), (2690, 29816), (2818, 29816), (18979, 13400), (35331, 29816), (2055, 29816), (2054, 29816), (2087, 29784), (2182, 29816), (2308, 29816), (2564, 29816), (2052, 29816), (38918, 25720), (3160, 25511), (18471, 13400)]
private def lf_11 : List (Nat × Nat) := [(34822, 29816), (2063, 29808), (2062, 29808), (2060, 29808), (2095, 29776), (3144, 25527), (2190, 29808), (2316, 29808), (2572, 29808), (18479, 13392), (34830, 29808), (2063, 28784), (2062, 28784), (2060, 28784), (2095, 28752), (2190, 28784), (2316, 28784), (2572, 28784), (3084, 28784), (18479, 12368), (34830, 28784), (3079, 28792), (3078, 28792), (3076, 28792), (3111, 28760), (3206, 28792), (3332, 28792), (3588, 28792), (19495, 12376), (35846, 28792)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 70 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 70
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

private def g_s1 : Graph := extend g_0 12 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 8 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 10 (extend g_s1 8 10) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 12 (extend g_s2 11 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2433) (b := 63102) sub' (by decide)
  · exact good_sound (a := 2562) (b := 62973) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35410) (b := 30125) sub' (by decide)
  · exact good_sound (a := 2465) (b := 63070) sub' (by decide)
  · exact good_sound (a := 35394) (b := 30141) sub' (by decide)
  · exact good_sound (a := 2432) (b := 63103) sub' (by decide)
  · exact good_sound (a := 2304) (b := 63231) sub' (by decide)
  · exact good_sound (a := 2560) (b := 62975) sub' (by decide)
  · exact good_sound (a := 7682) (b := 57853) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6658) (b := 58877) sub' (by decide)
  · exact sound deg 6 12 _ sub' cert_2
  · exact good_sound (a := 18849) (b := 46686) sub' (by decide)
  · exact good_sound (a := 35330) (b := 30205) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 21 (extend g_s1 8 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34910) (b := 24993) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7174) (b := 57849) sub' (by decide)
  · exact good_sound (a := 7174) (b := 57841) sub' (by decide)
  · exact good_sound (a := 34910) (b := 24993) sub' (by decide)
  · exact good_sound (a := 7174) (b := 57841) sub' (by decide)
  · exact good_sound (a := 34910) (b := 24993) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 2 _ sub' cert_0
  · exact sound deg 2 10 _ sub' cert_1
  · exact node_2 deg sub'
  · exact sound deg 2 21 _ sub' cert_3
  · exact good_sound (a := 34910) (b := 24993) sub' (by decide)
  · exact good_sound (a := 34910) (b := 24993) sub' (by decide)
  · exact good_sound (a := 7174) (b := 57841) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 22 (extend g_0 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 39 (extend g_0 12 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 45 (extend g_0 12 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 51 (extend g_0 12 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35418) (b := 30117) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 35418) (b := 30117) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35418) (b := 30117) sub' (by decide)
  · exact sound deg 4 22 _ sub' cert_4
  · exact good_sound (a := 35418) (b := 30117) sub' (by decide)
  · exact good_sound (a := 35418) (b := 30117) sub' (by decide)
  · exact sound deg 4 39 _ sub' cert_5
  · exact good_sound (a := 35418) (b := 30117) sub' (by decide)
  · exact sound deg 4 45 _ sub' cert_6
  · exact absurd rfl hne
  · exact good_sound (a := 35418) (b := 30117) sub' (by decide)
  · exact good_sound (a := 35418) (b := 30117) sub' (by decide)
  · exact sound deg 6 51 _ sub' cert_7

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30256

theorem PEqualNP.Outside.L_lib_30256 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 13], [5, 6], [0, 6], [0, 15], [1, 8], [1, 2], [2, 11], [3, 12], [2, 3], [3, 4], [4, 14], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30256.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
