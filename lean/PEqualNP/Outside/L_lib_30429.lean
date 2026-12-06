import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30429

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 12], [0, 17], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 14], [2, 15], [0, 16], [0, 2], [0, 18], [1, 19], [0, 20], [1, 21], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 12 && b.testBit 21 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [78, 0, 0, 78, 78, 78, 78, 78, 78, 78, 78, 0, 79, 80, 81, 82, 83, 1, 52, 84, 85, 78]), (21, [0, 0, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 2, 51, 96, 97, 98, 99, 100, 101, 102, 0]), (10, [103, 3, 0, 103, 103, 103, 103, 103, 103, 103, 0, 0, 104, 105, 106, 107, 108, 19, 35, 109, 110, 103]), (16, [0, 111, 0, 4, 5, 112, 113, 114, 115, 116, 117, 118, 119, 119, 119, 119, 0, 120, 121, 122, 123, 12]), (0, [0, 0, 124, 0, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142]), (3, [143, 0, 144, 0, 0, 6, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 143]), (4, [160, 161, 0, 160, 0, 0, 7, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 160]), (5, [176, 0, 177, 176, 176, 0, 0, 8, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 176]), (6, [191, 192, 0, 191, 191, 191, 0, 0, 9, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 191]), (7, [205, 0, 206, 205, 205, 205, 205, 0, 0, 10, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 205]), (8, [218, 219, 0, 218, 218, 218, 218, 218, 0, 0, 11, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 218]), (9, [230, 0, 231, 230, 230, 230, 230, 230, 230, 0, 0, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 230]), (1, [13, 0, 0, 14, 15, 242, 243, 244, 245, 246, 247, 248, 0, 249, 250, 251, 252, 253, 254, 255, 256, 257]), (2, [0, 258, 0, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 0, 273, 274, 275, 276]), (0, [0, 0, 277, 0, 278, 279, 280, 281, 282, 283, 284, 285, 277, 286, 287, 288, 289, 290, 291, 292, 141, 142]), (3, [293, 0, 293, 0, 0, 16, 294, 295, 296, 297, 298, 299, 293, 300, 301, 302, 303, 304, 305, 306, 159, 143]), (4, [160, 307, 0, 160, 0, 0, 17, 308, 309, 310, 311, 312, 167, 313, 314, 315, 316, 317, 318, 319, 320, 307]), (2, [0, 258, 0, 18, 321, 322, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 0, 273, 274, 275, 276]), (0, [0, 0, 323, 0, 324, 325, 326, 327, 328, 329, 330, 331, 323, 332, 333, 334, 335, 336, 337, 338, 339, 340]), (16, [0, 111, 0, 20, 21, 112, 113, 114, 115, 116, 341, 118, 119, 119, 119, 119, 0, 120, 121, 122, 123, 28]), (0, [0, 0, 124, 0, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142]), (3, [143, 0, 144, 0, 0, 22, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 143]), (4, [160, 161, 0, 160, 0, 0, 23, 162, 163, 164, 342, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 160]), (5, [176, 0, 177, 176, 176, 0, 0, 24, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 176]), (6, [191, 192, 0, 191, 191, 191, 0, 0, 25, 193, 343, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 191]), (7, [205, 0, 206, 205, 205, 205, 205, 0, 0, 26, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 205]), (8, [218, 219, 0, 218, 218, 218, 218, 218, 0, 0, 27, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 218]), (9, [230, 0, 344, 230, 230, 230, 230, 230, 230, 0, 0, 345, 233, 234, 235, 236, 237, 346, 347, 240, 241, 230]), (1, [29, 0, 0, 30, 31, 242, 243, 244, 245, 246, 247, 248, 0, 249, 250, 251, 252, 253, 254, 255, 256, 257]), (2, [0, 258, 0, 259, 260, 261, 262, 263, 264, 265, 266, 348, 268, 269, 270, 271, 272, 0, 273, 274, 275, 349]), (0, [0, 0, 277, 0, 278, 279, 280, 281, 282, 283, 284, 350, 277, 286, 287, 288, 289, 290, 291, 292, 141, 142]), (3, [293, 0, 293, 0, 0, 32, 294, 295, 296, 297, 298, 351, 293, 300, 301, 302, 303, 304, 305, 306, 159, 143])]
private def br_1 : List (Nat × List Nat) := [(4, [160, 307, 0, 160, 0, 0, 33, 308, 309, 310, 311, 312, 167, 313, 314, 315, 316, 317, 318, 319, 320, 307]), (2, [0, 258, 0, 34, 321, 322, 262, 263, 264, 265, 266, 348, 268, 269, 270, 271, 272, 0, 273, 274, 275, 349]), (0, [0, 0, 323, 0, 324, 325, 326, 327, 328, 329, 330, 352, 323, 332, 333, 334, 335, 336, 337, 338, 339, 340]), (16, [0, 111, 0, 36, 37, 112, 113, 114, 115, 116, 341, 118, 119, 119, 119, 119, 0, 120, 121, 122, 123, 44]), (0, [0, 0, 124, 0, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142]), (3, [143, 0, 144, 0, 0, 38, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 143]), (4, [160, 161, 0, 160, 0, 0, 39, 162, 163, 164, 342, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 160]), (5, [176, 0, 177, 176, 176, 0, 0, 40, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 176]), (6, [191, 192, 0, 191, 191, 191, 0, 0, 41, 193, 343, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 191]), (7, [205, 0, 206, 205, 205, 205, 205, 0, 0, 42, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 205]), (8, [218, 219, 0, 218, 218, 218, 218, 218, 0, 0, 43, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 218]), (9, [230, 0, 344, 230, 230, 230, 230, 230, 230, 0, 0, 353, 233, 234, 235, 236, 237, 346, 347, 240, 241, 230]), (1, [45, 0, 0, 46, 47, 242, 243, 244, 245, 246, 247, 248, 0, 249, 250, 251, 252, 253, 254, 255, 256, 257]), (2, [0, 258, 0, 259, 260, 261, 262, 263, 264, 265, 266, 354, 268, 269, 270, 271, 272, 0, 273, 274, 275, 276]), (0, [0, 0, 277, 0, 278, 279, 280, 281, 282, 283, 284, 355, 277, 286, 287, 288, 289, 356, 291, 292, 141, 142]), (3, [293, 0, 293, 0, 0, 48, 294, 295, 296, 297, 298, 357, 293, 300, 301, 302, 303, 358, 305, 306, 159, 143]), (4, [160, 307, 0, 160, 0, 0, 49, 308, 309, 310, 311, 312, 167, 313, 314, 315, 316, 317, 318, 319, 320, 307]), (2, [0, 258, 0, 50, 321, 322, 262, 263, 264, 265, 266, 354, 268, 269, 270, 271, 272, 0, 273, 274, 275, 276]), (0, [0, 0, 323, 0, 324, 325, 326, 327, 328, 329, 330, 359, 323, 332, 333, 334, 335, 360, 337, 338, 339, 340]), (16, [0, 111, 0, 361, 362, 363, 364, 365, 366, 367, 368, 369, 119, 370, 370, 370, 0, 371, 372, 373, 374, 370]), (21, [0, 0, 86, 375, 376, 377, 378, 379, 380, 381, 382, 383, 53, 77, 96, 97, 98, 99, 100, 101, 102, 0]), (16, [0, 111, 0, 54, 55, 112, 113, 114, 115, 116, 341, 118, 119, 119, 119, 119, 0, 120, 121, 122, 123, 63]), (0, [0, 0, 124, 0, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142]), (3, [143, 0, 144, 0, 0, 56, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 143]), (4, [160, 161, 0, 160, 0, 0, 57, 162, 163, 164, 342, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 160]), (5, [176, 0, 177, 176, 176, 0, 0, 58, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 176]), (6, [191, 192, 0, 191, 191, 191, 0, 0, 59, 193, 343, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 191]), (7, [205, 0, 206, 205, 205, 205, 205, 0, 0, 60, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 205]), (8, [218, 219, 0, 218, 218, 218, 218, 218, 0, 0, 61, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 218]), (9, [230, 0, 344, 230, 230, 230, 230, 230, 230, 0, 0, 62, 233, 234, 235, 236, 237, 346, 347, 240, 241, 230]), (10, [103, 232, 0, 103, 103, 103, 103, 103, 103, 103, 0, 0, 384, 105, 106, 107, 108, 345, 353, 109, 110, 103]), (1, [64, 0, 0, 68, 69, 385, 386, 387, 388, 389, 390, 391, 0, 249, 250, 251, 252, 253, 254, 255, 256, 257])]
private def br_2 : List (Nat × List Nat) := [(17, [0, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 393, 403, 404, 405, 406, 0, 0, 65, 407, 408]), (18, [409, 0, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 410, 420, 421, 422, 423, 410, 0, 0, 66, 409]), (19, [0, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 425, 435, 436, 437, 438, 425, 439, 0, 0, 67]), (20, [440, 0, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 441, 451, 452, 453, 454, 441, 441, 455, 0, 0]), (0, [0, 0, 456, 0, 278, 279, 280, 281, 282, 283, 284, 457, 456, 458, 459, 460, 461, 356, 291, 462, 141, 142]), (3, [463, 0, 463, 0, 0, 70, 294, 295, 296, 297, 298, 464, 463, 465, 466, 467, 468, 358, 305, 469, 159, 143]), (4, [160, 307, 0, 160, 0, 0, 71, 470, 471, 472, 473, 474, 167, 313, 314, 315, 316, 317, 318, 319, 320, 307]), (5, [475, 0, 475, 475, 176, 0, 0, 72, 476, 477, 478, 479, 475, 480, 481, 482, 483, 484, 485, 486, 190, 176]), (6, [191, 487, 0, 191, 487, 191, 0, 0, 73, 488, 489, 490, 196, 491, 492, 493, 494, 495, 496, 497, 498, 487]), (7, [499, 0, 499, 499, 205, 499, 205, 0, 0, 74, 500, 501, 499, 502, 503, 504, 505, 506, 507, 508, 217, 205]), (8, [218, 509, 0, 218, 509, 218, 509, 218, 0, 0, 75, 510, 221, 511, 512, 513, 514, 515, 516, 517, 518, 509]), (9, [519, 0, 519, 519, 230, 519, 230, 519, 230, 0, 0, 76, 519, 520, 521, 522, 523, 524, 525, 526, 241, 230]), (10, [103, 527, 0, 103, 527, 103, 527, 103, 527, 103, 0, 0, 384, 528, 529, 530, 531, 532, 533, 534, 535, 527]), (16, [0, 111, 0, 536, 537, 538, 539, 540, 541, 542, 543, 544, 119, 370, 370, 370, 0, 371, 372, 373, 374, 370])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(397318, 2101241), (16377, 4063238), (397318, 2224121), (397318, 2215929), (397318, 2199545), (397318, 2166777), (397318, 3674105), (397318, 3149817), (12291, 4063236), (4103, 4067320), (4103, 4067312), (4103, 4067296), (4103, 4067264), (4103, 4067200), (4103, 4067072), (4103, 4066816), (4103, 4066304), (4103, 4065280), (12291, 4177924), (12291, 4161540), (12291, 4128772), (4103, 4063232), (4103, 3932160), (4103, 3670016), (4103, 3145728), (397318, 2099193), (14329, 4063238), (397318, 2222073), (397318, 2213881), (397318, 2197497), (397318, 2164729), (397318, 3672057)]
private def lf_1 : List (Nat × Nat) := [(397318, 3147769), (126978, 4067325), (127010, 4063261), (127170, 4063261), (127106, 4063357), (127746, 4063357), (127490, 4063741), (128002, 4063741), (129026, 4065277), (126976, 4067327), (520194, 2101245), (389122, 2232317), (1699842, 2232317), (1175554, 3018749), (126986, 4063237), (126986, 4067317), (126986, 4067301), (126986, 4067269), (126986, 4067205), (126986, 4067077), (126986, 4066821), (126986, 4066309), (126986, 4065285), (12289, 4063238), (397318, 2220033), (397318, 2211841), (397318, 2195457), (397318, 2162689), (126986, 4063233), (126986, 3932161), (397318, 3670017), (397318, 3145729)]
private def lf_2 : List (Nat × Nat) := [(397318, 2097153), (397318, 2097161), (127026, 4063245), (127026, 4067277), (127026, 4067213), (127026, 4067085), (127026, 4066829), (127026, 4066317), (127026, 4065293), (12297, 4063238), (397318, 2220041), (397318, 2211849), (397318, 2195465), (397318, 2162697), (127026, 4063241), (127026, 3932169), (397318, 3670025), (397318, 3145737), (397318, 2097177), (126994, 4067309), (127122, 4063341), (127762, 4063341), (127506, 4063725), (128018, 4063725), (129042, 4065261), (12313, 4063238), (397318, 2220057), (397318, 2211865), (397318, 2195481), (397318, 2162713), (520210, 2101229), (389138, 2232301)]
private def lf_3 : List (Nat × Nat) := [(397318, 3670041), (397318, 3145753), (397318, 2097209), (127186, 4063277), (127186, 4067117), (127186, 4066861), (127186, 4066349), (127186, 4065325), (12329, 4063238), (397318, 2220089), (397318, 2211897), (397318, 2195513), (397318, 2162745), (127186, 4063273), (127186, 3932201), (397318, 3670073), (397318, 3145785), (397318, 2097273), (127058, 4067245), (127570, 4063661), (128082, 4063661), (129106, 4065197), (12377, 4063238), (397318, 2220153), (397318, 2211961), (397318, 2195577), (397318, 2162809), (520274, 2101165), (389202, 2232237), (397318, 3670137), (397318, 3145849), (397318, 2097401)]
private def lf_4 : List (Nat × Nat) := [(127826, 4063405), (127826, 4066477), (127826, 4065453), (12473, 4063238), (397318, 2220281), (397318, 2212089), (397318, 2195705), (397318, 2162937), (127826, 4063401), (127826, 3932329), (397318, 3670265), (397318, 3145977), (397318, 2097657), (127314, 4066989), (129362, 4064941), (12665, 4063238), (397318, 2220537), (397318, 2212345), (397318, 2195961), (397318, 2163193), (520530, 2100909), (389458, 2231981), (397318, 3670521), (397318, 3146233), (397318, 2098169), (128338, 4063917), (128338, 4065965), (13049, 4063238), (397318, 2221049), (397318, 2212857), (397318, 2196473), (397318, 2163705)]
private def lf_5 : List (Nat × Nat) := [(128338, 4063913), (128338, 3932841), (397318, 3671033), (397318, 3146745), (4125, 4067298), (4125, 4067266), (4125, 4067202), (4125, 4067074), (4125, 4066818), (4125, 4066306), (4125, 4065282), (4125, 2220034), (4125, 2211842), (4125, 2195458), (4125, 2162690), (4125, 4063234), (4125, 3932162), (4125, 3670018), (4125, 3145730), (4125, 2097154), (4102, 4067321), (4124, 2097155), (4116, 2097163), (4196, 2097163), (4164, 2097211), (4484, 2097211), (4356, 2097403), (5636, 2097403), (5124, 2098171), (6148, 2099195), (4100, 4067323), (28676, 4067323)]
private def lf_6 : List (Nat × Nat) := [(20484, 4067323), (102404, 4067323), (69636, 4067323), (266246, 2232313), (1576966, 2232313), (1052678, 3018745), (147449, 2097158), (4101, 4067322), (4117, 2097162), (4197, 2097162), (4165, 2097210), (4485, 2097210), (4357, 2097402), (5637, 2097402), (5125, 2098170), (6149, 2099194), (12293, 4067322), (20485, 4067322), (36869, 4067322), (69637, 4067322), (135173, 2101242), (790533, 2101242), (528389, 2494458), (4109, 4067314), (4173, 2097202), (4493, 2097202), (4365, 2097394), (5645, 2097394), (5133, 2098162), (6157, 2099186), (12301, 4067314), (20493, 4067314)]
private def lf_7 : List (Nat × Nat) := [(36877, 4067314), (69645, 4067314), (135181, 2101234), (790541, 2101234), (528397, 2494450), (4205, 2097170), (4205, 4067218), (4205, 4067090), (4205, 4066834), (4205, 4066322), (4205, 4065298), (4205, 2220050), (4205, 2211858), (4205, 2195474), (4205, 2162706), (4205, 4063250), (4205, 3932178), (4205, 3670034), (4205, 3145746), (4116, 4067305), (4134, 4067289), (4101, 4067314), (4110, 4067313), (4110, 4067297), (4165, 2097202), (4485, 2097202), (4357, 2097394), (5637, 2097394), (5125, 2098162), (6149, 2099186), (12293, 4067314), (20485, 4067314)]
private def lf_8 : List (Nat × Nat) := [(36869, 4067314), (69637, 4067314), (135173, 2101234), (790533, 2101234), (528389, 2494450), (4110, 3145729), (4110, 2097153), (130050, 4063741), (130066, 4063725), (130130, 4063661), (130386, 4063917), (521554, 2099885), (130386, 4063913), (130386, 3932841), (6148, 4065275), (145401, 2097158), (6149, 4065274), (6157, 4065266), (6149, 4065266), (390482, 2230957), (6148, 3934203), (6149, 3934202), (135173, 3936250), (6157, 3934194), (135181, 3936242), (6149, 3934194), (135173, 3936242), (4103, 4190200), (4103, 4190192), (4103, 4190176), (4103, 4190144), (4103, 4190080)]
private def lf_9 : List (Nat × Nat) := [(4103, 4189952), (4103, 4189696), (4103, 4189184), (4103, 4188160), (4103, 2220032), (4103, 4186112), (4103, 4055040), (4103, 3792896), (4103, 3268608), (4103, 3936248), (4103, 3936240), (4103, 3936224), (4103, 3936192), (4103, 3936128), (4103, 3936000), (4103, 3935744), (4103, 3935232), (4103, 3934208), (13817, 4063238), (4125, 3936226), (4125, 3936194), (4125, 3936130), (4125, 3936002), (4125, 3935746), (4125, 3935234), (4125, 3934210), (135174, 3936249), (135172, 3936251), (135196, 2097155), (135188, 2097163), (135268, 2097163), (135236, 2097211)]
private def lf_10 : List (Nat × Nat) := [(135556, 2097211), (135428, 2097403), (136708, 2097403), (136196, 2098171), (137220, 2098171), (159748, 3936251), (151556, 3936251), (233476, 3936251), (200708, 3936251), (1183750, 2887673), (802809, 2228230), (1708038, 2363385), (397316, 2101243), (397340, 2097155), (397332, 2097163), (397412, 2097163), (397380, 2097211), (397700, 2097211), (397572, 2097403), (398852, 2097403), (398340, 2098171), (399364, 2098171), (421892, 2101243), (413700, 2101243), (495620, 2101243), (462852, 2101243), (659462, 3411961), (659460, 3411963), (921628, 2097155), (921620, 2097163), (921700, 2097163), (921668, 2097211)]
private def lf_11 : List (Nat × Nat) := [(921988, 2097211), (921860, 2097403), (923140, 2097403), (922628, 2098171), (923652, 2098171), (946180, 2101243), (937988, 2101243), (1019908, 2101243), (987140, 2101243), (921604, 2101243), (1327097, 2752518), (1445892, 2101243), (1970204, 2097155), (1970196, 2097163), (1970276, 2097163), (1970244, 2097211), (1970564, 2097211), (1970436, 2097403), (1971716, 2097403), (1971204, 2098171), (1972228, 2098171), (1994756, 2101243), (1986564, 2101243), (2068484, 2101243), (2035716, 2101243), (1970180, 2101243), (4101, 3936250), (6149, 2098170), (12293, 3936250), (20485, 3936250), (36869, 3936250), (69637, 3936250)]
private def lf_12 : List (Nat × Nat) := [(528389, 2363386), (4109, 3936242), (6157, 2098162), (12301, 3936242), (20493, 3936242), (36877, 3936242), (69645, 3936242), (528397, 2363378), (4205, 3936146), (4205, 3936018), (4205, 3935762), (4205, 3935250), (4205, 3934226), (4141, 3936210), (4397, 2097362), (5677, 2097362), (5165, 2098130), (6189, 2098130), (12333, 3936210), (20525, 3936210), (36909, 3936210), (69677, 3936210), (135213, 3936210), (790573, 2101202), (528429, 2363346), (4525, 2097234), (4525, 3935826), (4525, 3935314), (4525, 3934290), (4525, 2220114), (4525, 2211922), (4525, 2195538)]
private def lf_13 : List (Nat × Nat) := [(4525, 2162770), (4525, 4063314), (4525, 3932242), (4525, 3670098), (4525, 3145810), (4269, 3936082), (5293, 2098002), (6317, 2098002), (12461, 3936082), (20653, 3936082), (37037, 3936082), (69805, 3936082), (135341, 3936082), (790701, 2101074), (528557, 2363218), (5805, 2097490), (5805, 3934546), (5805, 2220370), (5805, 2212178), (5805, 2195794), (5805, 2163026), (5805, 4063570), (5805, 3932498), (5805, 3670354), (5805, 3146066), (4781, 3935570), (12973, 3935570), (21165, 3935570), (37549, 3935570), (70317, 3935570), (135853, 3935570), (791213, 2100562)]
private def lf_14 : List (Nat × Nat) := [(529069, 2362706), (6829, 2098514), (6829, 2221394), (6829, 2213202), (6829, 2196818), (6829, 2164050), (6829, 4064594), (6829, 3933522), (6829, 3671378), (6829, 3147090), (4103, 4059128), (4103, 4059120), (4103, 4059104), (4103, 4059072), (4103, 4059008), (4103, 4058880), (4103, 4058624), (4103, 4058112), (4103, 4057088)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 78 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 78
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 11 17

private def g_s2 : Graph := extend g_s1 21 12

private def g_s3 : Graph := extend g_s2 10 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 4 (extend g_s3 16 3) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 16 4

private def g_s5 : Graph := extend g_s4 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 7 (extend g_s5 4 6) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)
  · exact good_sound (a := 126994) (b := 4067309) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 7 _ sub' cert_1
  · exact good_sound (a := 127122) (b := 4063341) sub' (by decide)
  · exact good_sound (a := 127762) (b := 4063341) sub' (by decide)
  · exact good_sound (a := 127506) (b := 4063725) sub' (by decide)
  · exact good_sound (a := 128018) (b := 4063725) sub' (by decide)
  · exact good_sound (a := 129042) (b := 4065261) sub' (by decide)
  · exact good_sound (a := 12313) (b := 4063238) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2220057) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2211865) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2195481) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2162713) sub' (by decide)
  · exact good_sound (a := 520210) (b := 2101229) sub' (by decide)
  · exact good_sound (a := 389138) (b := 2232301) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3670041) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3145753) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397318) (b := 2097161) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 127026) (b := 4063245) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 127026) (b := 4067277) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4067213) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4067085) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4066829) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4066317) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4065293) sub' (by decide)
  · exact good_sound (a := 12297) (b := 4063238) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2220041) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2211849) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2195465) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2162697) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4063241) sub' (by decide)
  · exact good_sound (a := 127026) (b := 3932169) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3670025) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3145737) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097161) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 12 (extend g_s3 16 21) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 126978) (b := 4067325) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 4 _ sub' cert_0
  · exact node_4 deg sub'
  · exact good_sound (a := 127010) (b := 4063261) sub' (by decide)
  · exact good_sound (a := 127170) (b := 4063261) sub' (by decide)
  · exact good_sound (a := 127106) (b := 4063357) sub' (by decide)
  · exact good_sound (a := 127746) (b := 4063357) sub' (by decide)
  · exact good_sound (a := 127490) (b := 4063741) sub' (by decide)
  · exact good_sound (a := 128002) (b := 4063741) sub' (by decide)
  · exact good_sound (a := 129026) (b := 4065277) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 520194) (b := 2101245) sub' (by decide)
  · exact good_sound (a := 389122) (b := 2232317) sub' (by decide)
  · exact good_sound (a := 1699842) (b := 2232317) sub' (by decide)
  · exact good_sound (a := 1175554) (b := 3018749) sub' (by decide)
  · exact sound deg 6 12 _ sub' cert_2

private def g_s6 : Graph := extend g_s2 10 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 20 (extend g_s6 16 3) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 16 4

private def g_s8 : Graph := extend g_s7 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 23 (extend g_s8 4 6) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)
  · exact good_sound (a := 126994) (b := 4067309) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 23 _ sub' cert_4
  · exact good_sound (a := 127122) (b := 4063341) sub' (by decide)
  · exact good_sound (a := 127762) (b := 4063341) sub' (by decide)
  · exact good_sound (a := 127506) (b := 4063725) sub' (by decide)
  · exact good_sound (a := 130066) (b := 4063725) sub' (by decide)
  · exact good_sound (a := 129042) (b := 4065261) sub' (by decide)
  · exact good_sound (a := 12313) (b := 4063238) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2220057) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2211865) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2195481) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2162713) sub' (by decide)
  · exact good_sound (a := 520210) (b := 2101229) sub' (by decide)
  · exact good_sound (a := 389138) (b := 2232301) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3670041) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3145753) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397318) (b := 2097161) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 127026) (b := 4063245) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 127026) (b := 4067277) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4067213) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4067085) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4066829) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4066317) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4065293) sub' (by decide)
  · exact good_sound (a := 12297) (b := 4063238) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2220041) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2211849) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2195465) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2162697) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4063241) sub' (by decide)
  · exact good_sound (a := 127026) (b := 3932169) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3670025) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3145737) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097161) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 28 (extend g_s6 16 21) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 126978) (b := 4067325) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 20 _ sub' cert_3
  · exact node_7 deg sub'
  · exact good_sound (a := 127010) (b := 4063261) sub' (by decide)
  · exact good_sound (a := 127170) (b := 4063261) sub' (by decide)
  · exact good_sound (a := 127106) (b := 4063357) sub' (by decide)
  · exact good_sound (a := 127746) (b := 4063357) sub' (by decide)
  · exact good_sound (a := 127490) (b := 4063741) sub' (by decide)
  · exact good_sound (a := 130050) (b := 4063741) sub' (by decide)
  · exact good_sound (a := 129026) (b := 4065277) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 520194) (b := 2101245) sub' (by decide)
  · exact good_sound (a := 389122) (b := 2232317) sub' (by decide)
  · exact good_sound (a := 1699842) (b := 2232317) sub' (by decide)
  · exact good_sound (a := 1175554) (b := 3018749) sub' (by decide)
  · exact sound deg 6 28 _ sub' cert_5

private def g_s9 : Graph := extend g_s2 10 18

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 36 (extend g_s9 16 3) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 16 4

private def g_s11 : Graph := extend g_s10 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 39 (extend g_s11 4 6) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)
  · exact good_sound (a := 126994) (b := 4067309) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 39 _ sub' cert_7
  · exact good_sound (a := 127122) (b := 4063341) sub' (by decide)
  · exact good_sound (a := 127762) (b := 4063341) sub' (by decide)
  · exact good_sound (a := 127506) (b := 4063725) sub' (by decide)
  · exact good_sound (a := 130066) (b := 4063725) sub' (by decide)
  · exact good_sound (a := 129042) (b := 4065261) sub' (by decide)
  · exact good_sound (a := 12313) (b := 4063238) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2220057) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2211865) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2195481) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2162713) sub' (by decide)
  · exact good_sound (a := 520210) (b := 2101229) sub' (by decide)
  · exact good_sound (a := 389138) (b := 2232301) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3670041) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3145753) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397318) (b := 2097161) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 127026) (b := 4063245) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 127026) (b := 4067277) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4067213) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4067085) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4066829) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4066317) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4065293) sub' (by decide)
  · exact good_sound (a := 12297) (b := 4063238) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2220041) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2211849) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2195465) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2162697) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4063241) sub' (by decide)
  · exact good_sound (a := 127026) (b := 3932169) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3670025) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3145737) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097161) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 44 (extend g_s9 16 21) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 126978) (b := 4067325) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 36 _ sub' cert_6
  · exact node_10 deg sub'
  · exact good_sound (a := 127010) (b := 4063261) sub' (by decide)
  · exact good_sound (a := 127170) (b := 4063261) sub' (by decide)
  · exact good_sound (a := 127106) (b := 4063357) sub' (by decide)
  · exact good_sound (a := 127746) (b := 4063357) sub' (by decide)
  · exact good_sound (a := 127490) (b := 4063741) sub' (by decide)
  · exact good_sound (a := 130050) (b := 4063741) sub' (by decide)
  · exact good_sound (a := 129026) (b := 4065277) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 520194) (b := 2101245) sub' (by decide)
  · exact good_sound (a := 389122) (b := 2232317) sub' (by decide)
  · exact good_sound (a := 1699842) (b := 2232317) sub' (by decide)
  · exact good_sound (a := 1175554) (b := 3018749) sub' (by decide)
  · exact sound deg 6 44 _ sub' cert_8

private theorem node_2 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397318) (b := 2099193) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 397318) (b := 2099193) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2099193) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2099193) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2099193) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2099193) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2099193) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2099193) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 14329) (b := 4063238) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2222073) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2213881) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2197497) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2164729) sub' (by decide)
  · exact node_6 deg sub'
  · exact node_9 deg sub'
  · exact good_sound (a := 397318) (b := 3672057) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3147769) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2099193) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 51 (extend g_s1 21 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 21 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12291) (b := 4063236) sub' (by decide)
  · exact good_sound (a := 4103) (b := 4067320) sub' (by decide)
  · exact good_sound (a := 4103) (b := 4067312) sub' (by decide)
  · exact good_sound (a := 4103) (b := 4067296) sub' (by decide)
  · exact good_sound (a := 4103) (b := 4067264) sub' (by decide)
  · exact good_sound (a := 4103) (b := 4067200) sub' (by decide)
  · exact good_sound (a := 4103) (b := 4067072) sub' (by decide)
  · exact good_sound (a := 4103) (b := 4066816) sub' (by decide)
  · exact good_sound (a := 4103) (b := 4066304) sub' (by decide)
  · exact good_sound (a := 4103) (b := 4065280) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 2 51 _ sub' cert_9
  · exact good_sound (a := 12291) (b := 4177924) sub' (by decide)
  · exact good_sound (a := 12291) (b := 4161540) sub' (by decide)
  · exact good_sound (a := 12291) (b := 4128772) sub' (by decide)
  · exact good_sound (a := 4103) (b := 4063232) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3932160) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3670016) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3145728) sub' (by decide)
  · exact absurd rfl hne

private def g_s12 : Graph := extend g_0 11 18

private def g_s13 : Graph := extend g_s12 21 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 54 (extend g_s13 16 3) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 16 4

private def g_s15 : Graph := extend g_s14 3 5

private def g_s16 : Graph := extend g_s15 4 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 58 (extend g_s16 5 7) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397318) (b := 2097209) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 127186) (b := 4063277) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097209) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097209) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 58 _ sub' cert_11
  · exact good_sound (a := 127186) (b := 4067117) sub' (by decide)
  · exact good_sound (a := 127186) (b := 4066861) sub' (by decide)
  · exact good_sound (a := 127186) (b := 4066349) sub' (by decide)
  · exact good_sound (a := 127186) (b := 4065325) sub' (by decide)
  · exact good_sound (a := 12329) (b := 4063238) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2220089) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2211897) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2195513) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2162745) sub' (by decide)
  · exact good_sound (a := 127186) (b := 4063273) sub' (by decide)
  · exact good_sound (a := 127186) (b := 3932201) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3670073) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3145785) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097209) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)
  · exact good_sound (a := 126994) (b := 4067309) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 127122) (b := 4063341) sub' (by decide)
  · exact good_sound (a := 127762) (b := 4063341) sub' (by decide)
  · exact good_sound (a := 127506) (b := 4063725) sub' (by decide)
  · exact good_sound (a := 130066) (b := 4063725) sub' (by decide)
  · exact good_sound (a := 129042) (b := 4065261) sub' (by decide)
  · exact good_sound (a := 12313) (b := 4063238) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2220057) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2211865) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2195481) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2162713) sub' (by decide)
  · exact good_sound (a := 520210) (b := 2101229) sub' (by decide)
  · exact good_sound (a := 389138) (b := 2232301) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3670041) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3145753) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397318) (b := 2097161) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 127026) (b := 4063245) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_15 deg sub'
  · exact good_sound (a := 127026) (b := 4067277) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4067213) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4067085) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4066829) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4066317) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4065293) sub' (by decide)
  · exact good_sound (a := 12297) (b := 4063238) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2220041) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2211849) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2195465) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2162697) sub' (by decide)
  · exact good_sound (a := 127026) (b := 4063241) sub' (by decide)
  · exact good_sound (a := 127026) (b := 3932169) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3670025) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3145737) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097161) sub' (by decide)

private def g_s17 : Graph := extend g_s13 16 21

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 64 (extend g_s17 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 68 (extend g_s17 1 3) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s17 1 4

private def g_s19 : Graph := extend g_s18 3 5

private def g_s20 : Graph := extend g_s19 4 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 72 (extend g_s20 5 7) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4141) (b := 3936210) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4141) (b := 3936210) sub' (by decide)
  · exact good_sound (a := 4141) (b := 3936210) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097209) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 72 _ sub' cert_14
  · exact good_sound (a := 4397) (b := 2097362) sub' (by decide)
  · exact good_sound (a := 5677) (b := 2097362) sub' (by decide)
  · exact good_sound (a := 5165) (b := 2098130) sub' (by decide)
  · exact good_sound (a := 6189) (b := 2098130) sub' (by decide)
  · exact good_sound (a := 4141) (b := 3936210) sub' (by decide)
  · exact good_sound (a := 12333) (b := 3936210) sub' (by decide)
  · exact good_sound (a := 20525) (b := 3936210) sub' (by decide)
  · exact good_sound (a := 36909) (b := 3936210) sub' (by decide)
  · exact good_sound (a := 69677) (b := 3936210) sub' (by decide)
  · exact good_sound (a := 135213) (b := 3936210) sub' (by decide)
  · exact good_sound (a := 790573) (b := 2101202) sub' (by decide)
  · exact good_sound (a := 528429) (b := 2363346) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3145785) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097209) sub' (by decide)

private theorem node_19 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)
  · exact good_sound (a := 4205) (b := 2097170) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 397318) (b := 2097177) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_20 deg sub'
  · exact good_sound (a := 4205) (b := 3936146) sub' (by decide)
  · exact good_sound (a := 4205) (b := 3936018) sub' (by decide)
  · exact good_sound (a := 4205) (b := 3935762) sub' (by decide)
  · exact good_sound (a := 4205) (b := 3935250) sub' (by decide)
  · exact good_sound (a := 4205) (b := 3934226) sub' (by decide)
  · exact good_sound (a := 12313) (b := 4063238) sub' (by decide)
  · exact good_sound (a := 4205) (b := 2220050) sub' (by decide)
  · exact good_sound (a := 4205) (b := 2211858) sub' (by decide)
  · exact good_sound (a := 4205) (b := 2195474) sub' (by decide)
  · exact good_sound (a := 4205) (b := 2162706) sub' (by decide)
  · exact good_sound (a := 4205) (b := 4063250) sub' (by decide)
  · exact good_sound (a := 4205) (b := 3932178) sub' (by decide)
  · exact good_sound (a := 4205) (b := 3670034) sub' (by decide)
  · exact good_sound (a := 4205) (b := 3145746) sub' (by decide)
  · exact good_sound (a := 4205) (b := 2097170) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4109) (b := 3936242) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4109) (b := 3936242) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_19 deg sub'
  · exact good_sound (a := 4173) (b := 2097202) sub' (by decide)
  · exact good_sound (a := 4493) (b := 2097202) sub' (by decide)
  · exact good_sound (a := 4365) (b := 2097394) sub' (by decide)
  · exact good_sound (a := 5645) (b := 2097394) sub' (by decide)
  · exact good_sound (a := 5133) (b := 2098162) sub' (by decide)
  · exact good_sound (a := 6157) (b := 2098162) sub' (by decide)
  · exact good_sound (a := 4109) (b := 3936242) sub' (by decide)
  · exact good_sound (a := 12301) (b := 3936242) sub' (by decide)
  · exact good_sound (a := 20493) (b := 3936242) sub' (by decide)
  · exact good_sound (a := 36877) (b := 3936242) sub' (by decide)
  · exact good_sound (a := 69645) (b := 3936242) sub' (by decide)
  · exact good_sound (a := 135181) (b := 3936242) sub' (by decide)
  · exact good_sound (a := 790541) (b := 2101234) sub' (by decide)
  · exact good_sound (a := 528397) (b := 2363378) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3145737) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2097161) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 64 _ sub' cert_12
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 68 _ sub' cert_13
  · exact node_18 deg sub'
  · exact good_sound (a := 4125) (b := 3936226) sub' (by decide)
  · exact good_sound (a := 4125) (b := 3936194) sub' (by decide)
  · exact good_sound (a := 4125) (b := 3936130) sub' (by decide)
  · exact good_sound (a := 4125) (b := 3936002) sub' (by decide)
  · exact good_sound (a := 4125) (b := 3935746) sub' (by decide)
  · exact good_sound (a := 4125) (b := 3935234) sub' (by decide)
  · exact good_sound (a := 4125) (b := 3934210) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4125) (b := 2220034) sub' (by decide)
  · exact good_sound (a := 4125) (b := 2211842) sub' (by decide)
  · exact good_sound (a := 4125) (b := 2195458) sub' (by decide)
  · exact good_sound (a := 4125) (b := 2162690) sub' (by decide)
  · exact good_sound (a := 4125) (b := 4063234) sub' (by decide)
  · exact good_sound (a := 4125) (b := 3932162) sub' (by decide)
  · exact good_sound (a := 4125) (b := 3670018) sub' (by decide)
  · exact good_sound (a := 4125) (b := 3145730) sub' (by decide)
  · exact good_sound (a := 4125) (b := 2097154) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 126978) (b := 4067325) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 54 _ sub' cert_10
  · exact node_14 deg sub'
  · exact good_sound (a := 127010) (b := 4063261) sub' (by decide)
  · exact good_sound (a := 127170) (b := 4063261) sub' (by decide)
  · exact good_sound (a := 127106) (b := 4063357) sub' (by decide)
  · exact good_sound (a := 127746) (b := 4063357) sub' (by decide)
  · exact good_sound (a := 127490) (b := 4063741) sub' (by decide)
  · exact good_sound (a := 130050) (b := 4063741) sub' (by decide)
  · exact good_sound (a := 129026) (b := 4065277) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact good_sound (a := 126976) (b := 4067327) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 520194) (b := 2101245) sub' (by decide)
  · exact good_sound (a := 389122) (b := 2232317) sub' (by decide)
  · exact good_sound (a := 1699842) (b := 2232317) sub' (by decide)
  · exact good_sound (a := 1175554) (b := 3018749) sub' (by decide)
  · exact node_17 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 77 (extend g_s12 21 13) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 21 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12291) (b := 4063236) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3936248) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3936240) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3936224) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3936192) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3936128) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3936000) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3935744) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3935232) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3934208) sub' (by decide)
  · exact node_13 deg sub'
  · exact sound deg 2 77 _ sub' cert_15
  · exact good_sound (a := 12291) (b := 4177924) sub' (by decide)
  · exact good_sound (a := 12291) (b := 4161540) sub' (by decide)
  · exact good_sound (a := 12291) (b := 4128772) sub' (by decide)
  · exact good_sound (a := 4103) (b := 4063232) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3932160) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3670016) sub' (by decide)
  · exact good_sound (a := 4103) (b := 3145728) sub' (by decide)
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397318) (b := 2101241) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 397318) (b := 2101241) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2101241) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2101241) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2101241) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2101241) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2101241) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2101241) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2101241) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16377) (b := 4063238) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2224121) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2215929) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2199545) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2166777) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_12 deg sub'
  · exact good_sound (a := 397318) (b := 3674105) sub' (by decide)
  · exact good_sound (a := 397318) (b := 3149817) sub' (by decide)
  · exact good_sound (a := 397318) (b := 2101241) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30429

theorem PEqualNP.Outside.L_lib_30429 : let N : List (List ℕ) := [[1, 3], [2, 12], [0, 17], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 14], [2, 15], [0, 16], [0, 2], [0, 18], [1, 19], [0, 20], [1, 21], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30429.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
