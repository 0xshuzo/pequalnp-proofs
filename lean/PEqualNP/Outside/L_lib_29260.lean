import Mathlib

namespace PEqualNP.Outside.L_lib_29260

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [6, 7], [7, 17], [8, 9], [9, 18], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [7, 8], [9, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 9 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(10, [0, 582, 583, 584, 349, 585, 349, 586, 349, 587, 0, 588, 589, 590, 591, 592, 593, 593, 349, 0]), (1, [571, 0, 0, 572, 573, 574, 573, 575, 573, 576, 573, 577, 578, 0, 579, 580, 581, 581, 573, 576]), (8, [557, 558, 559, 560, 561, 561, 561, 561, 0, 0, 562, 563, 564, 565, 566, 567, 568, 569, 0, 570]), (17, [538, 538, 538, 506, 264, 506, 264, 0, 0, 538, 539, 538, 540, 541, 538, 538, 542, 0, 4, 556]), (8, [543, 544, 545, 546, 547, 547, 547, 547, 0, 0, 548, 549, 550, 551, 552, 553, 554, 530, 0, 555]), (8, [526, 527, 528, 529, 216, 216, 530, 216, 0, 0, 531, 532, 533, 534, 535, 536, 530, 530, 0, 537]), (16, [509, 509, 509, 509, 148, 0, 0, 510, 244, 509, 511, 509, 512, 513, 509, 514, 0, 7, 524, 525]), (6, [515, 516, 409, 157, 250, 250, 0, 0, 517, 518, 519, 520, 521, 256, 257, 258, 518, 0, 522, 523]), (5, [467, 468, 469, 484, 485, 0, 0, 0, 9, 473, 500, 501, 502, 503, 504, 479, 505, 506, 507, 508]), (7, [486, 487, 488, 190, 489, 489, 489, 0, 0, 0, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499]), (5, [467, 468, 469, 470, 471, 0, 0, 0, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483]), (10, [0, 462, 463, 348, 349, 350, 349, 351, 349, 352, 0, 464, 465, 355, 466, 357, 349, 349, 358, 0]), (3, [413, 286, 413, 0, 0, 0, 458, 451, 459, 413, 414, 415, 413, 416, 413, 417, 460, 461, 419, 420]), (3, [413, 286, 413, 0, 0, 0, 454, 451, 455, 413, 414, 415, 413, 416, 413, 417, 456, 457, 419, 420]), (3, [413, 286, 413, 0, 0, 0, 450, 451, 406, 413, 414, 415, 413, 416, 413, 417, 452, 453, 419, 420]), (7, [399, 400, 401, 16, 198, 198, 198, 0, 0, 0, 403, 404, 405, 443, 444, 445, 446, 447, 448, 449]), (15, [186, 186, 186, 0, 0, 441, 188, 442, 190, 186, 191, 186, 192, 193, 186, 0, 194, 195, 196, 197]), (5, [435, 395, 435, 172, 173, 0, 0, 0, 436, 435, 396, 397, 435, 437, 321, 435, 438, 435, 439, 440]), (16, [292, 293, 294, 295, 296, 0, 0, 425, 426, 427, 428, 301, 302, 303, 304, 305, 0, 19, 433, 434]), (6, [154, 389, 390, 157, 158, 158, 0, 0, 429, 430, 391, 308, 309, 310, 311, 312, 313, 0, 431, 432]), (3, [413, 286, 413, 0, 0, 0, 423, 361, 362, 413, 414, 415, 413, 416, 413, 417, 418, 424, 419, 420]), (7, [118, 382, 383, 384, 122, 122, 123, 0, 0, 0, 385, 273, 274, 275, 276, 129, 277, 131, 421, 422]), (3, [111, 111, 272, 0, 0, 0, 371, 372, 373, 111, 374, 111, 375, 111, 376, 377, 378, 379, 380, 381]), (3, [413, 98, 413, 0, 0, 0, 360, 361, 362, 413, 414, 415, 413, 416, 413, 417, 418, 368, 419, 420]), (16, [142, 142, 142, 142, 148, 0, 0, 243, 244, 142, 245, 142, 246, 247, 142, 248, 0, 25, 261, 262]), (6, [154, 408, 409, 157, 250, 250, 0, 0, 251, 252, 410, 411, 412, 256, 257, 258, 252, 0, 259, 260]), (3, [134, 134, 134, 0, 0, 0, 234, 235, 27, 134, 138, 134, 139, 140, 134, 141, 241, 242, 144, 145]), (7, [236, 400, 401, 407, 198, 198, 198, 0, 0, 0, 403, 404, 405, 202, 203, 204, 205, 206, 207, 208]), (3, [134, 134, 134, 0, 0, 0, 209, 210, 406, 134, 138, 134, 139, 140, 134, 141, 212, 213, 144, 145]), (7, [399, 400, 401, 30, 198, 198, 198, 0, 0, 0, 403, 404, 405, 202, 203, 204, 205, 206, 207, 208]), (15, [186, 186, 186, 0, 0, 402, 188, 189, 190, 186, 191, 186, 192, 193, 186, 0, 194, 195, 196, 197]), (5, [394, 395, 394, 172, 173, 0, 0, 0, 174, 394, 396, 397, 398, 178, 179, 394, 180, 394, 181, 182])],
    [(16, [146, 146, 146, 388, 148, 0, 0, 149, 150, 146, 151, 146, 152, 153, 146, 146, 0, 33, 168, 169]), (6, [154, 389, 390, 157, 158, 158, 0, 0, 159, 160, 391, 392, 393, 164, 165, 160, 160, 0, 166, 167]), (7, [118, 382, 383, 384, 122, 122, 123, 0, 0, 0, 385, 386, 387, 127, 128, 129, 130, 131, 132, 133]), (3, [111, 111, 105, 0, 0, 0, 371, 372, 373, 111, 374, 111, 375, 111, 376, 377, 378, 379, 380, 381]), (3, [359, 98, 359, 0, 0, 0, 360, 361, 362, 359, 363, 364, 359, 365, 359, 366, 367, 368, 369, 370]), (10, [0, 346, 347, 348, 349, 350, 349, 351, 349, 352, 0, 353, 354, 355, 356, 357, 349, 349, 358, 0]), (3, [271, 280, 272, 0, 0, 0, 336, 337, 345, 280, 280, 284, 285, 286, 287, 288, 338, 339, 340, 280]), (3, [271, 280, 272, 0, 0, 0, 341, 337, 342, 280, 280, 284, 285, 286, 287, 288, 343, 344, 340, 280]), (3, [271, 280, 272, 0, 0, 0, 336, 337, 211, 280, 280, 284, 285, 286, 287, 288, 338, 339, 340, 280]), (7, [183, 184, 185, 42, 198, 198, 198, 0, 0, 0, 199, 327, 328, 329, 330, 331, 332, 333, 334, 335]), (15, [186, 186, 186, 0, 0, 325, 188, 326, 190, 186, 191, 186, 192, 193, 186, 0, 194, 195, 196, 197]), (5, [318, 171, 318, 172, 173, 0, 0, 0, 319, 318, 175, 176, 318, 320, 321, 318, 322, 318, 323, 324]), (16, [292, 293, 294, 295, 296, 0, 0, 297, 298, 299, 300, 301, 302, 303, 304, 305, 0, 45, 316, 317]), (6, [154, 155, 156, 157, 158, 158, 0, 0, 306, 307, 161, 308, 309, 310, 311, 312, 313, 0, 314, 315]), (3, [271, 280, 272, 0, 0, 0, 281, 282, 283, 280, 280, 284, 285, 286, 287, 288, 289, 290, 291, 280]), (7, [118, 119, 120, 121, 122, 122, 123, 0, 0, 0, 124, 273, 274, 275, 276, 129, 277, 131, 278, 279]), (3, [104, 104, 272, 0, 0, 0, 106, 107, 108, 104, 109, 104, 110, 111, 112, 113, 114, 115, 116, 117]), (3, [271, 91, 272, 0, 0, 0, 93, 94, 95, 91, 91, 96, 97, 98, 99, 100, 101, 102, 103, 91]), (17, [263, 263, 263, 263, 264, 263, 264, 0, 0, 263, 265, 263, 266, 267, 263, 268, 264, 0, 269, 270]), (16, [142, 142, 142, 142, 148, 0, 0, 243, 244, 142, 245, 142, 246, 247, 142, 248, 0, 52, 261, 262]), (6, [154, 155, 249, 157, 250, 250, 0, 0, 251, 252, 253, 254, 255, 256, 257, 258, 252, 0, 259, 260]), (3, [134, 134, 134, 0, 0, 0, 234, 235, 54, 134, 138, 134, 139, 140, 134, 141, 241, 242, 144, 145]), (7, [236, 237, 185, 238, 198, 198, 198, 0, 0, 0, 199, 239, 240, 202, 203, 204, 205, 206, 207, 208]), (3, [222, 222, 222, 0, 0, 0, 223, 224, 225, 222, 226, 222, 227, 228, 222, 229, 230, 231, 232, 233]), (3, [134, 134, 134, 0, 0, 0, 218, 210, 219, 134, 138, 134, 139, 140, 134, 141, 220, 221, 144, 145]), (3, [134, 134, 134, 0, 0, 0, 214, 210, 215, 134, 138, 134, 139, 140, 134, 141, 216, 217, 144, 145]), (3, [134, 134, 134, 0, 0, 0, 209, 210, 211, 134, 138, 134, 139, 140, 134, 141, 212, 213, 144, 145]), (7, [183, 184, 185, 60, 198, 198, 198, 0, 0, 0, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208]), (15, [186, 186, 186, 0, 0, 187, 188, 189, 190, 186, 191, 186, 192, 193, 186, 0, 194, 195, 196, 197]), (5, [170, 171, 170, 172, 173, 0, 0, 0, 174, 170, 175, 176, 177, 178, 179, 170, 180, 170, 181, 182]), (16, [146, 146, 146, 147, 148, 0, 0, 149, 150, 146, 151, 146, 152, 153, 146, 146, 0, 63, 168, 169]), (6, [154, 155, 156, 157, 158, 158, 0, 0, 159, 160, 161, 162, 163, 164, 165, 160, 160, 0, 166, 167])],
    [(3, [134, 134, 134, 0, 0, 0, 135, 136, 137, 134, 138, 134, 139, 140, 134, 141, 142, 143, 144, 145]), (7, [118, 119, 120, 121, 122, 122, 123, 0, 0, 0, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133]), (3, [104, 104, 105, 0, 0, 0, 106, 107, 108, 104, 109, 104, 110, 111, 112, 113, 114, 115, 116, 117]), (3, [90, 91, 92, 0, 0, 0, 93, 94, 95, 91, 91, 96, 97, 98, 99, 100, 101, 102, 103, 91]), (13, [81, 81, 0, 0, 82, 83, 82, 84, 82, 81, 85, 81, 86, 0, 87, 88, 82, 82, 82, 89]), (19, [0, 0, 70, 71, 72, 73, 72, 74, 72, 75, 75, 76, 77, 78, 79, 80, 72, 72, 72, 0])]]

def leaves : List (List (Nat × Nat)) := [
  [(1000788, 12971), (475478, 525992), (984400, 12971), (475478, 525984), (409974, 525952), (279030, 525824), (1002836, 12971), (1004884, 10923), (475478, 534184), (1000784, 12971), (475478, 558760), (262648, 10755), (992594, 37549), (459096, 10915), (393592, 10883), (262648, 11779), (262648, 14851), (1008978, 37549), (1025362, 21165), (262648, 535043), (496, 4619), (18485, 525834), (496, 37389), (18485, 526026), (18485, 525962), (18485, 526090), (20533, 527882), (18485, 529930), (18485, 534026), (34869, 542218), (18485, 558602), (18485, 591370)],
  [(18485, 657034), (18485, 787978), (16436, 2571), (496, 35343), (16436, 2763), (16436, 2699), (16436, 2827), (16436, 3595), (16436, 6667), (16436, 10763), (32820, 18955), (16436, 35339), (16436, 68107), (16436, 133771), (16436, 264715), (16436, 526859), (84183, 525856), (82134, 525856), (82132, 2603), (65752, 10787), (176, 183111), (65744, 18991), (525488, 168773), (2234, 168773), (4282, 166725), (8368, 183111), (16560, 166727), (98512, 525856), (65712, 183111), (196816, 525856), (262320, 183111), (524464, 183111)],
  [(496, 18959), (32816, 150351), (131184, 19087), (131184, 19215), (496, 19983), (496, 23055), (496, 27151), (496, 51727), (496, 84495), (32816, 150287), (496, 281103), (496, 543247), (496, 117255), (65560, 141923), (65552, 150127), (131184, 117383), (131184, 117511), (496, 118279), (496, 121351), (496, 125447), (84055, 525984), (82006, 525984), (82004, 2731), (120, 248455), (112, 248455), (368, 248455), (432, 117319), (525424, 234245), (2170, 234245), (4218, 232197), (8304, 248583), (16496, 232199)],
  [(262256, 248583), (524400, 248583), (496, 379399), (496, 641543), (853466, 168485), (58, 166533), (56, 182919), (48, 182919), (304, 182919), (525360, 168709), (2106, 168709), (4154, 166661), (8240, 183047), (16432, 166663), (65584, 183047), (262192, 183047), (524336, 183047), (18677, 526090), (8434, 35597), (16628, 2827), (248, 51719), (984410, 37541), (184, 182855), (131440, 51847), (248, 51975), (248, 52743), (248, 55815), (248, 59911), (184, 248391), (248, 182791), (248, 313863), (248, 576007)],
  [(240, 19215), (525552, 4875), (18676, 4875), (20724, 2827), (8432, 19215), (16624, 35599), (33008, 19215), (65776, 19215), (131312, 19215), (262384, 19215), (524528, 19215), (432, 151119), (131440, 19087), (656496, 4875), (432, 216655), (496, 151055), (432, 412239), (393328, 19215), (432, 477775), (496, 412175), (432, 674383), (655472, 19215), (432, 739919), (496, 674319), (48, 18959), (48, 19151), (48, 19087), (48, 19215), (48, 19983), (48, 23055), (48, 27151), (48, 51727)],
  [(48, 84687), (48, 150159), (48, 281103), (48, 543247), (262448, 19151), (393584, 19087), (84183, 526112), (82134, 526112), (65752, 11043), (84182, 526112), (86230, 526112), (262448, 84687), (262448, 150159), (65936, 150127), (131184, 84751), (496, 85519), (496, 88591), (496, 92687), (496, 117263), (16500, 199307), (112, 215695), (262512, 215695), (432, 84559), (525424, 201483), (18548, 201483), (20596, 199435), (8304, 215823), (16496, 232207), (32880, 215823), (262256, 215823), (524400, 215823), (496, 346639)],
  [(496, 608783), (66000, 150063), (196688, 19119), (66000, 151087), (66000, 154159), (66000, 158255), (66000, 182831), (66000, 412207), (66000, 674351), (525808, 4619), (525808, 37389), (84182, 525856), (86230, 525856), (90324, 525856), (82128, 525856), (65744, 525856), (262320, 168773), (524464, 168773), (262640, 525834), (32816, 657226), (131184, 525962), (131184, 526090), (262640, 527882), (262640, 529930), (262640, 534026), (262640, 542218), (262640, 558602), (262640, 591370), (32816, 657162), (131184, 787978), (83991, 656992), (81942, 656992)],
  [(81940, 656992), (65560, 656992), (65552, 656992), (131184, 103045), (131184, 103173), (525808, 102917), (262640, 103941), (83990, 656992), (86038, 656992), (90132, 656992), (81936, 656992), (98320, 656992), (525680, 234117), (525744, 102981), (84054, 525984), (86102, 525984), (90196, 525984), (82000, 525984), (98384, 525984), (65616, 525984), (262256, 234245), (524400, 234245), (525808, 365061), (262640, 627205), (591322, 168485), (525616, 168581), (8240, 168709), (16432, 168709), (65584, 168709), (262192, 168709), (524336, 168709), (722266, 37541)],
  [(656752, 37509), (18676, 526090), (20724, 526090), (8432, 526090), (16624, 526090), (33008, 526090), (65776, 526090), (131312, 526090), (262384, 526090), (524528, 4875), (262576, 656970), (393584, 525962), (262576, 722506), (262640, 656906), (525808, 266763), (525744, 397899), (393328, 526090), (525744, 463435), (525808, 397835), (655472, 4875), (739669, 1706), (476500, 4779), (739671, 1704), (460112, 19119), (739671, 1696), (393584, 1664), (262640, 1536), (478548, 4779), (739669, 5802), (739671, 9896), (476496, 4779), (739671, 34472)],
  [(524784, 263680), (496, 21005), (18485, 534218), (131184, 21133), (131184, 21261), (496, 22029), (496, 18957), (496, 29197), (496, 53773), (496, 86541), (18485, 665226), (496, 283149), (496, 545293), (16436, 10955), (16436, 10891), (16436, 11019), (16436, 11787), (16436, 14859), (32820, 27147), (16436, 43531), (16436, 76299), (16436, 141963), (16436, 272907), (16436, 535051), (178, 183109), (82132, 2595), (65752, 2595), (525488, 185157), (2226, 185157), (4274, 183109), (65560, 133731), (114, 248453)],
  [(82004, 2723), (525424, 250629), (2162, 250629), (4210, 248581), (861658, 168485), (50, 182917), (525360, 185093), (2098, 185093), (4146, 183045), (18677, 534282), (242, 19213), (16628, 11019), (992602, 37541), (525552, 21261), (2290, 21261), (4338, 19213), (656496, 21261), (65752, 2851), (114, 215693), (16500, 207499), (525424, 217869), (2162, 217869), (4210, 215821), (525808, 21005), (262640, 22029), (525808, 18957), (525808, 29197), (525808, 53773), (525808, 86541), (525808, 283149), (262640, 545293), (262320, 185157)],
  [(524464, 185157), (32816, 152397), (32816, 152333), (131184, 119429), (131184, 119557), (525808, 119301), (262640, 120325), (525680, 250501), (525744, 119365), (262256, 250629), (524400, 250629), (525808, 381445), (262640, 643589), (599514, 168485), (525616, 184965), (8240, 185093), (65584, 185093), (262192, 185093), (524336, 185093), (730458, 37541), (656752, 53893), (8432, 21261), (16624, 37645), (33008, 21261), (65776, 21261), (131312, 21261), (262384, 21261), (524528, 21261), (262576, 153165), (656752, 21133), (262576, 218701), (262640, 153101)],
  [(525744, 414285), (393328, 21261), (525744, 479821), (525808, 414221), (262576, 676429), (655472, 21261), (262576, 741965), (262640, 676365), (739669, 1698), (476500, 4771), (478548, 4771), (739669, 5794), (476496, 4771), (328144, 12843), (328144, 10795), (328144, 35375), (56, 51911), (48, 51911), (795962, 37573), (328144, 18991), (328144, 20015), (10298, 168773), (328144, 23087), (328144, 27183), (16432, 166727), (328144, 51759), (65584, 183111), (927034, 37573), (795706, 168773), (328144, 543279), (56, 51975), (48, 51975)],
  [(84181, 534314), (8442, 35589), (82132, 11051), (240, 51975), (533754, 37637), (84180, 13099), (86228, 11051), (8440, 35591), (16624, 35591), (98512, 19247), (65776, 51975), (131312, 51975), (262384, 51975), (532730, 37637), (533562, 37637), (10298, 37637), (12346, 35589), (8248, 35591), (16432, 35591), (65584, 51975), (328144, 150063), (795706, 37637), (532538, 37637), (262640, 84495), (328080, 150127), (262640, 85519), (262640, 88591), (262640, 92687), (262640, 117263), (18549, 730762), (262576, 76363), (796018, 234125)],
  [(262576, 84559), (533618, 234253), (18548, 209675), (20596, 207627), (795762, 234253), (532594, 234253), (131184, 346639), (262640, 608783), (18869, 992842), (8626, 494157), (16820, 469579), (440, 510535), (196944, 19119), (533938, 496205), (18868, 471627), (20916, 469579), (8624, 477775), (16816, 494159), (33200, 477775), (532914, 496205), (262640, 182791), (262640, 183815), (262640, 186887), (262640, 190983), (262640, 248327), (84437, 927274), (8698, 428549), (82388, 404011), (504, 444935), (496, 444935), (534010, 430597), (84436, 406059)],
  [(86484, 404011), (8696, 428551), (16880, 428551), (98768, 412207), (66032, 444935), (532986, 430597), (262640, 707079), (215381, 534186), (8698, 297477), (213332, 10923), (504, 313863), (496, 313863), (534010, 299525), (215380, 12971), (217428, 10923), (8696, 297479), (16880, 297479), (229712, 19119), (66032, 313863), (131568, 313863), (532986, 299525), (287220, 4611), (483668, 525994), (984402, 21165), (483668, 525986), (418164, 525954), (287220, 525826), (986450, 37549), (287220, 529922), (1000786, 37549), (483668, 558762), (984402, 37549)],
  [(1001813, 9898), (476500, 12971), (1001815, 1704), (1001815, 1696), (936311, 1664), (805367, 1536), (478548, 12971), (1001813, 13994), (1001815, 9896), (476496, 12971), (1001815, 34472), (460112, 12971)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 70 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 70
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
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
private theorem cert_0 : check 2 69 (extend g_0 18 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 68 (extend g_0 18 3) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 18 5

private def g_s2 : Graph := extend g_s1 13 5

private def g_s3 : Graph := extend g_s2 1 3

private def g_s4 : Graph := extend g_s3 19 5

private def g_s5 : Graph := extend g_s4 8 5

private def g_s6 : Graph := extend g_s5 17 5

private def g_s7 : Graph := extend g_s6 15 6

private def g_s8 : Graph := extend g_s7 16 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 67 (extend g_s8 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 66 (extend g_s8 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 65 (extend g_s8 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 64 (extend g_s8 5 15) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 67 _ sub' cert_2
  · exact good_sound (a := 58) (b := 35525) sub' (by decide)
  · exact sound deg 2 66 _ sub' cert_3
  · exact good_sound (a := 56) (b := 51911) sub' (by decide)
  · exact good_sound (a := 48) (b := 51911) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 304) (b := 51911) sub' (by decide)
  · exact sound deg 2 65 _ sub' cert_4
  · exact good_sound (a := 525360) (b := 168773) sub' (by decide)
  · exact good_sound (a := 2106) (b := 168773) sub' (by decide)
  · exact good_sound (a := 4154) (b := 166725) sub' (by decide)
  · exact good_sound (a := 8240) (b := 183111) sub' (by decide)
  · exact good_sound (a := 16432) (b := 166727) sub' (by decide)
  · exact sound deg 2 64 _ sub' cert_5
  · exact good_sound (a := 65584) (b := 183111) sub' (by decide)
  · exact good_sound (a := 131120) (b := 51911) sub' (by decide)
  · exact good_sound (a := 262192) (b := 183111) sub' (by decide)
  · exact good_sound (a := 524336) (b := 183111) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 83991) (b := 656992) sub' (by decide)
  · exact good_sound (a := 65562) (b := 166725) sub' (by decide)
  · exact good_sound (a := 81940) (b := 133739) sub' (by decide)
  · exact good_sound (a := 65560) (b := 183111) sub' (by decide)
  · exact good_sound (a := 65552) (b := 183111) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 853402) (b := 168549) sub' (by decide)
  · exact good_sound (a := 853274) (b := 168549) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 590874) (b := 168773) sub' (by decide)
  · exact good_sound (a := 67610) (b := 168773) sub' (by decide)
  · exact good_sound (a := 69658) (b := 166725) sub' (by decide)
  · exact good_sound (a := 73752) (b := 166727) sub' (by decide)
  · exact good_sound (a := 81936) (b := 166727) sub' (by decide)
  · exact good_sound (a := 98320) (b := 150127) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 984346) (b := 37573) sub' (by decide)
  · exact good_sound (a := 853018) (b := 168773) sub' (by decide)
  · exact good_sound (a := 589850) (b := 168773) sub' (by decide)

private def g_s9 : Graph := extend g_s6 15 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 62 (extend g_s9 4 9) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18455) (b := 526048) sub' (by decide)
  · exact good_sound (a := 16406) (b := 526048) sub' (by decide)
  · exact good_sound (a := 16404) (b := 2795) sub' (by decide)
  · exact good_sound (a := 24) (b := 117479) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 918874) (b := 103077) sub' (by decide)
  · exact good_sound (a := 787866) (b := 234085) sub' (by decide)
  · exact good_sound (a := 787738) (b := 234085) sub' (by decide)
  · exact sound deg 3 62 _ sub' cert_6
  · exact good_sound (a := 525338) (b := 234309) sub' (by decide)
  · exact good_sound (a := 2074) (b := 234309) sub' (by decide)
  · exact good_sound (a := 4122) (b := 232261) sub' (by decide)
  · exact good_sound (a := 8216) (b := 232263) sub' (by decide)
  · exact good_sound (a := 16400) (b := 232263) sub' (by decide)
  · exact good_sound (a := 32784) (b := 150127) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 918810) (b := 103077) sub' (by decide)
  · exact good_sound (a := 787482) (b := 234309) sub' (by decide)
  · exact good_sound (a := 524314) (b := 234309) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 61 (extend g_s6 15 17) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 984410) (b := 37541) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 131184) (b := 51847) sub' (by decide)
  · exact good_sound (a := 131184) (b := 51975) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 52743) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 55815) sub' (by decide)
  · exact good_sound (a := 496) (b := 59911) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact absurd rfl hne
  · exact node_9 deg sub'
  · exact sound deg 2 61 _ sub' cert_7
  · exact good_sound (a := 496) (b := 313863) sub' (by decide)
  · exact good_sound (a := 496) (b := 576007) sub' (by decide)

private def g_s10 : Graph := extend g_s5 17 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 59 (extend g_s10 3 8) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 432) (b := 150095) sub' (by decide)
  · exact good_sound (a := 131440) (b := 19087) sub' (by decide)
  · exact sound deg 3 59 _ sub' cert_8
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 19983) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 23055) sub' (by decide)
  · exact good_sound (a := 496) (b := 27151) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 51727) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 496) (b := 150031) sub' (by decide)
  · exact good_sound (a := 496) (b := 281103) sub' (by decide)
  · exact good_sound (a := 496) (b := 543247) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 58 (extend g_s5 17 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 57 (extend g_s5 17 18) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 56 (extend g_s5 17 19) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 215127) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213078) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213076) (b := 2731) sub' (by decide)
  · exact good_sound (a := 196696) (b := 10915) sub' (by decide)
  · exact good_sound (a := 196688) (b := 19119) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 196688) (b := 19119) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_10 deg sub'
  · exact sound deg 2 58 _ sub' cert_9
  · exact good_sound (a := 215126) (b := 525984) sub' (by decide)
  · exact good_sound (a := 217174) (b := 525984) sub' (by decide)
  · exact good_sound (a := 221268) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213072) (b := 525984) sub' (by decide)
  · exact good_sound (a := 229456) (b := 525984) sub' (by decide)
  · exact good_sound (a := 196688) (b := 19119) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 57 _ sub' cert_10
  · exact sound deg 2 56 _ sub' cert_11

private def g_s11 : Graph := extend g_s4 8 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 55 (extend g_s11 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 53 (extend g_s11 5 8) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 5 16

private def g_s13 : Graph := extend g_s12 3 16

private def g_s14 : Graph := extend g_s13 15 16

private def g_s15 : Graph := extend g_s14 4 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 51 (extend g_s15 17 5) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 196688) (b := 19119) sub' (by decide)
  · exact sound deg 3 51 _ sub' cert_14
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 432) (b := 216655) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 432) (b := 219727) sub' (by decide)
  · exact good_sound (a := 432) (b := 223823) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 432) (b := 248399) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 432) (b := 477775) sub' (by decide)
  · exact good_sound (a := 432) (b := 739919) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18455) (b := 526048) sub' (by decide)
  · exact good_sound (a := 16406) (b := 526048) sub' (by decide)
  · exact good_sound (a := 16404) (b := 2795) sub' (by decide)
  · exact good_sound (a := 24) (b := 117287) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 464) (b := 84527) sub' (by decide)
  · exact good_sound (a := 400) (b := 84527) sub' (by decide)
  · exact good_sound (a := 400) (b := 84527) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 525338) (b := 102949) sub' (by decide)
  · exact good_sound (a := 18454) (b := 591392) sub' (by decide)
  · exact good_sound (a := 20502) (b := 591392) sub' (by decide)
  · exact good_sound (a := 24596) (b := 68139) sub' (by decide)
  · exact good_sound (a := 16400) (b := 100911) sub' (by decide)
  · exact good_sound (a := 32784) (b := 84527) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 131472) (b := 84527) sub' (by decide)
  · exact good_sound (a := 787482) (b := 102949) sub' (by decide)
  · exact good_sound (a := 524314) (b := 102949) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 984410) (b := 37541) sub' (by decide)
  · exact good_sound (a := 65584) (b := 183111) sub' (by decide)
  · exact good_sound (a := 393584) (b := 51847) sub' (by decide)
  · exact good_sound (a := 65584) (b := 51975) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 52743) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 55815) sub' (by decide)
  · exact good_sound (a := 496) (b := 59911) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact absurd rfl hne
  · exact node_14 deg sub'
  · exact good_sound (a := 65584) (b := 183047) sub' (by decide)
  · exact good_sound (a := 496) (b := 313863) sub' (by decide)
  · exact good_sound (a := 496) (b := 576007) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 65584) (b := 150351) sub' (by decide)
  · exact good_sound (a := 393584) (b := 19087) sub' (by decide)
  · exact good_sound (a := 65584) (b := 19215) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 19983) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 23055) sub' (by decide)
  · exact good_sound (a := 496) (b := 27151) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 51727) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 65584) (b := 150287) sub' (by decide)
  · exact good_sound (a := 496) (b := 281103) sub' (by decide)
  · exact good_sound (a := 496) (b := 543247) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 50 (extend g_s11 5 17) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 66000) (b := 4651) sub' (by decide)
  · exact good_sound (a := 66000) (b := 2603) sub' (by decide)
  · exact good_sound (a := 66000) (b := 35375) sub' (by decide)
  · exact good_sound (a := 66000) (b := 18991) sub' (by decide)
  · exact sound deg 2 55 _ sub' cert_12
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 53 _ sub' cert_13
  · exact good_sound (a := 66000) (b := 18991) sub' (by decide)
  · exact good_sound (a := 66000) (b := 20015) sub' (by decide)
  · exact good_sound (a := 66000) (b := 18991) sub' (by decide)
  · exact good_sound (a := 66000) (b := 23087) sub' (by decide)
  · exact good_sound (a := 66000) (b := 27183) sub' (by decide)
  · exact good_sound (a := 66000) (b := 18991) sub' (by decide)
  · exact good_sound (a := 66000) (b := 51759) sub' (by decide)
  · exact node_12 deg sub'
  · exact sound deg 2 50 _ sub' cert_15
  · exact good_sound (a := 66000) (b := 281135) sub' (by decide)
  · exact good_sound (a := 66000) (b := 543279) sub' (by decide)

private def g_s16 : Graph := extend g_s4 8 10

private def g_s17 : Graph := extend g_s16 17 5

private def g_s18 : Graph := extend g_s17 15 6

private def g_s19 : Graph := extend g_s18 16 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 49 (extend g_s19 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 48 (extend g_s19 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 47 (extend g_s19 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 46 (extend g_s19 5 15) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 49 _ sub' cert_16
  · exact good_sound (a := 58) (b := 35525) sub' (by decide)
  · exact sound deg 2 48 _ sub' cert_17
  · exact good_sound (a := 56) (b := 51911) sub' (by decide)
  · exact good_sound (a := 48) (b := 51911) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 525616) (b := 37573) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_18
  · exact good_sound (a := 525360) (b := 168773) sub' (by decide)
  · exact good_sound (a := 2106) (b := 168773) sub' (by decide)
  · exact good_sound (a := 4154) (b := 166725) sub' (by decide)
  · exact good_sound (a := 8240) (b := 168773) sub' (by decide)
  · exact good_sound (a := 16432) (b := 168773) sub' (by decide)
  · exact sound deg 2 46 _ sub' cert_19
  · exact good_sound (a := 65584) (b := 168773) sub' (by decide)
  · exact good_sound (a := 131120) (b := 37573) sub' (by decide)
  · exact good_sound (a := 262192) (b := 168773) sub' (by decide)
  · exact good_sound (a := 524336) (b := 168773) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 83991) (b := 656992) sub' (by decide)
  · exact good_sound (a := 81942) (b := 656992) sub' (by decide)
  · exact good_sound (a := 81940) (b := 656992) sub' (by decide)
  · exact good_sound (a := 65560) (b := 656992) sub' (by decide)
  · exact good_sound (a := 65552) (b := 656992) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 591258) (b := 168549) sub' (by decide)
  · exact good_sound (a := 591130) (b := 168549) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 590874) (b := 168773) sub' (by decide)
  · exact good_sound (a := 83990) (b := 656992) sub' (by decide)
  · exact good_sound (a := 86038) (b := 656992) sub' (by decide)
  · exact good_sound (a := 90132) (b := 656992) sub' (by decide)
  · exact good_sound (a := 81936) (b := 656992) sub' (by decide)
  · exact good_sound (a := 98320) (b := 656992) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 722202) (b := 37573) sub' (by decide)
  · exact good_sound (a := 853018) (b := 168773) sub' (by decide)
  · exact good_sound (a := 589850) (b := 168773) sub' (by decide)

private def g_s20 : Graph := extend g_s17 15 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 44 (extend g_s20 4 9) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18455) (b := 526048) sub' (by decide)
  · exact good_sound (a := 16406) (b := 526048) sub' (by decide)
  · exact good_sound (a := 16404) (b := 2795) sub' (by decide)
  · exact good_sound (a := 24) (b := 117479) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 656730) (b := 103077) sub' (by decide)
  · exact good_sound (a := 525722) (b := 234085) sub' (by decide)
  · exact good_sound (a := 525594) (b := 234085) sub' (by decide)
  · exact sound deg 3 44 _ sub' cert_20
  · exact good_sound (a := 525338) (b := 234309) sub' (by decide)
  · exact good_sound (a := 18454) (b := 656992) sub' (by decide)
  · exact good_sound (a := 20502) (b := 656992) sub' (by decide)
  · exact good_sound (a := 24596) (b := 656992) sub' (by decide)
  · exact good_sound (a := 16400) (b := 656992) sub' (by decide)
  · exact good_sound (a := 32784) (b := 656992) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 656666) (b := 103077) sub' (by decide)
  · exact good_sound (a := 787482) (b := 234309) sub' (by decide)
  · exact good_sound (a := 524314) (b := 234309) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 43 (extend g_s17 15 17) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 525808) (b := 37381) sub' (by decide)
  · exact good_sound (a := 525808) (b := 35335) sub' (by decide)
  · exact good_sound (a := 525808) (b := 37381) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 722266) (b := 37541) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 131184) (b := 37509) sub' (by decide)
  · exact good_sound (a := 131184) (b := 37637) sub' (by decide)
  · exact good_sound (a := 525808) (b := 37381) sub' (by decide)
  · exact good_sound (a := 262640) (b := 38405) sub' (by decide)
  · exact good_sound (a := 525808) (b := 35333) sub' (by decide)
  · exact good_sound (a := 525808) (b := 37381) sub' (by decide)
  · exact good_sound (a := 525808) (b := 45573) sub' (by decide)
  · exact good_sound (a := 525808) (b := 53765) sub' (by decide)
  · exact absurd rfl hne
  · exact node_20 deg sub'
  · exact sound deg 2 43 _ sub' cert_21
  · exact good_sound (a := 525808) (b := 299525) sub' (by decide)
  · exact good_sound (a := 262640) (b := 561669) sub' (by decide)

private def g_s21 : Graph := extend g_s16 17 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 41 (extend g_s21 3 8) = true := by
  decide +kernel

private theorem node_21 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 525808) (b := 4619) sub' (by decide)
  · exact good_sound (a := 262640) (b := 525834) sub' (by decide)
  · exact good_sound (a := 525808) (b := 37389) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 262576) (b := 656970) sub' (by decide)
  · exact good_sound (a := 393584) (b := 525962) sub' (by decide)
  · exact sound deg 3 41 _ sub' cert_22
  · exact good_sound (a := 262640) (b := 525834) sub' (by decide)
  · exact good_sound (a := 262640) (b := 525834) sub' (by decide)
  · exact good_sound (a := 262640) (b := 527882) sub' (by decide)
  · exact good_sound (a := 262640) (b := 529930) sub' (by decide)
  · exact good_sound (a := 262640) (b := 534026) sub' (by decide)
  · exact good_sound (a := 262640) (b := 542218) sub' (by decide)
  · exact good_sound (a := 262640) (b := 558602) sub' (by decide)
  · exact good_sound (a := 262576) (b := 722506) sub' (by decide)
  · exact good_sound (a := 262640) (b := 656906) sub' (by decide)
  · exact good_sound (a := 525808) (b := 266763) sub' (by decide)
  · exact good_sound (a := 262640) (b := 525834) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 40 (extend g_s16 17 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 39 (extend g_s16 17 18) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 38 (extend g_s16 17 19) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 215127) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213078) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213076) (b := 525984) sub' (by decide)
  · exact good_sound (a := 196696) (b := 525984) sub' (by decide)
  · exact good_sound (a := 196688) (b := 525984) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 196688) (b := 525984) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_21 deg sub'
  · exact sound deg 2 40 _ sub' cert_23
  · exact good_sound (a := 215126) (b := 525984) sub' (by decide)
  · exact good_sound (a := 217174) (b := 525984) sub' (by decide)
  · exact good_sound (a := 221268) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213072) (b := 525984) sub' (by decide)
  · exact good_sound (a := 229456) (b := 525984) sub' (by decide)
  · exact good_sound (a := 196688) (b := 525984) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 39 _ sub' cert_24
  · exact sound deg 2 38 _ sub' cert_25

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 37 (extend g_s4 8 19) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 215383) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213334) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213332) (b := 2731) sub' (by decide)
  · exact good_sound (a := 196952) (b := 10915) sub' (by decide)
  · exact good_sound (a := 196944) (b := 19119) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 196944) (b := 19119) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 215382) (b := 525984) sub' (by decide)
  · exact good_sound (a := 217430) (b := 525984) sub' (by decide)
  · exact good_sound (a := 221524) (b := 2731) sub' (by decide)
  · exact good_sound (a := 213328) (b := 35503) sub' (by decide)
  · exact good_sound (a := 229712) (b := 19119) sub' (by decide)
  · exact good_sound (a := 196944) (b := 19119) sub' (by decide)
  · exact good_sound (a := 196944) (b := 19119) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 37 _ sub' cert_26

private theorem node_3 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1000788) (b := 4779) sub' (by decide)
  · exact good_sound (a := 984408) (b := 12963) sub' (by decide)
  · exact good_sound (a := 984400) (b := 4779) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 984400) (b := 4779) sub' (by decide)
  · exact good_sound (a := 393584) (b := 525952) sub' (by decide)
  · exact good_sound (a := 984400) (b := 4779) sub' (by decide)
  · exact good_sound (a := 262640) (b := 525824) sub' (by decide)
  · exact good_sound (a := 262640) (b := 525824) sub' (by decide)
  · exact good_sound (a := 1002836) (b := 4779) sub' (by decide)
  · exact good_sound (a := 1004884) (b := 2731) sub' (by decide)
  · exact good_sound (a := 1008980) (b := 4779) sub' (by decide)
  · exact good_sound (a := 1000784) (b := 4779) sub' (by decide)
  · exact good_sound (a := 1017168) (b := 4779) sub' (by decide)
  · exact good_sound (a := 984400) (b := 4779) sub' (by decide)
  · exact good_sound (a := 984400) (b := 4779) sub' (by decide)
  · exact good_sound (a := 984400) (b := 4779) sub' (by decide)
  · exact absurd rfl hne

private def g_s22 : Graph := extend g_s2 1 5

private def g_s23 : Graph := extend g_s22 19 5

private def g_s24 : Graph := extend g_s23 8 5

private def g_s25 : Graph := extend g_s24 17 5

private def g_s26 : Graph := extend g_s25 15 6

private def g_s27 : Graph := extend g_s26 16 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 36 (extend g_s27 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 35 (extend g_s27 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 34 (extend g_s27 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 64 (extend g_s27 5 15) = true := by
  decide +kernel

private theorem node_27 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 36 _ sub' cert_27
  · exact good_sound (a := 50) (b := 51909) sub' (by decide)
  · exact sound deg 2 35 _ sub' cert_28
  · exact good_sound (a := 56) (b := 51911) sub' (by decide)
  · exact good_sound (a := 48) (b := 51911) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 304) (b := 51911) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_29
  · exact good_sound (a := 525360) (b := 185157) sub' (by decide)
  · exact good_sound (a := 2098) (b := 185157) sub' (by decide)
  · exact good_sound (a := 4146) (b := 183109) sub' (by decide)
  · exact good_sound (a := 8240) (b := 183111) sub' (by decide)
  · exact good_sound (a := 16432) (b := 166727) sub' (by decide)
  · exact sound deg 2 64 _ sub' cert_30
  · exact good_sound (a := 65584) (b := 183111) sub' (by decide)
  · exact good_sound (a := 131120) (b := 51911) sub' (by decide)
  · exact good_sound (a := 262192) (b := 183111) sub' (by decide)
  · exact good_sound (a := 524336) (b := 183111) sub' (by decide)

private theorem node_26 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 83991) (b := 656992) sub' (by decide)
  · exact good_sound (a := 73754) (b := 166725) sub' (by decide)
  · exact good_sound (a := 81940) (b := 133731) sub' (by decide)
  · exact good_sound (a := 65560) (b := 183111) sub' (by decide)
  · exact good_sound (a := 65552) (b := 183111) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 861594) (b := 168549) sub' (by decide)
  · exact good_sound (a := 861466) (b := 168549) sub' (by decide)
  · exact node_27 deg sub'
  · exact good_sound (a := 599066) (b := 168773) sub' (by decide)
  · exact good_sound (a := 75802) (b := 168773) sub' (by decide)
  · exact good_sound (a := 77850) (b := 166725) sub' (by decide)
  · exact good_sound (a := 73752) (b := 166727) sub' (by decide)
  · exact good_sound (a := 81936) (b := 166727) sub' (by decide)
  · exact good_sound (a := 98320) (b := 150127) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 992538) (b := 37573) sub' (by decide)
  · exact good_sound (a := 861210) (b := 168773) sub' (by decide)
  · exact good_sound (a := 598042) (b := 168773) sub' (by decide)

private def g_s28 : Graph := extend g_s25 15 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 3 32 (extend g_s28 4 9) = true := by
  decide +kernel

private theorem node_28 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18455) (b := 526048) sub' (by decide)
  · exact good_sound (a := 16406) (b := 526048) sub' (by decide)
  · exact good_sound (a := 16404) (b := 2787) sub' (by decide)
  · exact good_sound (a := 24) (b := 117479) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 927066) (b := 103077) sub' (by decide)
  · exact good_sound (a := 796058) (b := 234085) sub' (by decide)
  · exact good_sound (a := 795930) (b := 234085) sub' (by decide)
  · exact sound deg 3 32 _ sub' cert_31
  · exact good_sound (a := 533530) (b := 234309) sub' (by decide)
  · exact good_sound (a := 10266) (b := 234309) sub' (by decide)
  · exact good_sound (a := 12314) (b := 232261) sub' (by decide)
  · exact good_sound (a := 8216) (b := 232263) sub' (by decide)
  · exact good_sound (a := 16400) (b := 232263) sub' (by decide)
  · exact good_sound (a := 32784) (b := 150127) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 927002) (b := 103077) sub' (by decide)
  · exact good_sound (a := 795674) (b := 234309) sub' (by decide)
  · exact good_sound (a := 532506) (b := 234309) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 31 (extend g_s25 15 17) = true := by
  decide +kernel

private theorem node_25 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 992602) (b := 37541) sub' (by decide)
  · exact node_26 deg sub'
  · exact good_sound (a := 131184) (b := 51847) sub' (by decide)
  · exact good_sound (a := 131184) (b := 51975) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 52743) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 55815) sub' (by decide)
  · exact good_sound (a := 496) (b := 59911) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact absurd rfl hne
  · exact node_28 deg sub'
  · exact sound deg 2 31 _ sub' cert_32
  · exact good_sound (a := 496) (b := 313863) sub' (by decide)
  · exact good_sound (a := 496) (b := 576007) sub' (by decide)

private def g_s29 : Graph := extend g_s24 17 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 3 29 (extend g_s29 3 8) = true := by
  decide +kernel

private theorem node_29 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 432) (b := 150095) sub' (by decide)
  · exact good_sound (a := 131440) (b := 19087) sub' (by decide)
  · exact sound deg 3 29 _ sub' cert_33
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 19983) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 23055) sub' (by decide)
  · exact good_sound (a := 496) (b := 27151) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 51727) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 496) (b := 150031) sub' (by decide)
  · exact good_sound (a := 496) (b := 281103) sub' (by decide)
  · exact good_sound (a := 496) (b := 543247) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 28 (extend g_s24 17 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 2 57 (extend g_s24 17 18) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 2 56 (extend g_s24 17 19) = true := by
  decide +kernel

private theorem node_24 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 215127) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213078) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213076) (b := 2723) sub' (by decide)
  · exact good_sound (a := 196696) (b := 2723) sub' (by decide)
  · exact good_sound (a := 196688) (b := 19119) sub' (by decide)
  · exact node_25 deg sub'
  · exact good_sound (a := 196688) (b := 19119) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_29 deg sub'
  · exact sound deg 2 28 _ sub' cert_34
  · exact good_sound (a := 215126) (b := 525984) sub' (by decide)
  · exact good_sound (a := 217174) (b := 525984) sub' (by decide)
  · exact good_sound (a := 221268) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213072) (b := 525984) sub' (by decide)
  · exact good_sound (a := 229456) (b := 525984) sub' (by decide)
  · exact good_sound (a := 196688) (b := 19119) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 57 _ sub' cert_35
  · exact sound deg 2 56 _ sub' cert_36

private def g_s30 : Graph := extend g_s23 8 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 55 (extend g_s30 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 3 26 (extend g_s30 5 8) = true := by
  decide +kernel

private def g_s31 : Graph := extend g_s30 5 16

private def g_s32 : Graph := extend g_s31 3 16

private def g_s33 : Graph := extend g_s32 15 16

private def g_s34 : Graph := extend g_s33 4 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 3 24 (extend g_s34 17 5) = true := by
  decide +kernel

private theorem node_34 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 196688) (b := 19119) sub' (by decide)
  · exact sound deg 3 24 _ sub' cert_39
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 432) (b := 216655) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 432) (b := 219727) sub' (by decide)
  · exact good_sound (a := 432) (b := 223823) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact good_sound (a := 432) (b := 248399) sub' (by decide)
  · exact good_sound (a := 432) (b := 215631) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 432) (b := 477775) sub' (by decide)
  · exact good_sound (a := 432) (b := 739919) sub' (by decide)

private theorem node_33 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18455) (b := 526048) sub' (by decide)
  · exact good_sound (a := 16406) (b := 526048) sub' (by decide)
  · exact good_sound (a := 16404) (b := 2787) sub' (by decide)
  · exact good_sound (a := 24) (b := 117287) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 464) (b := 84527) sub' (by decide)
  · exact good_sound (a := 400) (b := 84527) sub' (by decide)
  · exact good_sound (a := 400) (b := 84527) sub' (by decide)
  · exact node_34 deg sub'
  · exact good_sound (a := 533530) (b := 102949) sub' (by decide)
  · exact good_sound (a := 18454) (b := 591392) sub' (by decide)
  · exact good_sound (a := 20502) (b := 591392) sub' (by decide)
  · exact good_sound (a := 24596) (b := 68131) sub' (by decide)
  · exact good_sound (a := 16400) (b := 100911) sub' (by decide)
  · exact good_sound (a := 32784) (b := 84527) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 131472) (b := 84527) sub' (by decide)
  · exact good_sound (a := 795674) (b := 102949) sub' (by decide)
  · exact good_sound (a := 532506) (b := 102949) sub' (by decide)

private theorem node_32 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 992602) (b := 37541) sub' (by decide)
  · exact good_sound (a := 65584) (b := 183111) sub' (by decide)
  · exact good_sound (a := 393584) (b := 51847) sub' (by decide)
  · exact good_sound (a := 65584) (b := 51975) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 52743) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact good_sound (a := 496) (b := 55815) sub' (by decide)
  · exact good_sound (a := 496) (b := 59911) sub' (by decide)
  · exact good_sound (a := 496) (b := 51719) sub' (by decide)
  · exact absurd rfl hne
  · exact node_33 deg sub'
  · exact good_sound (a := 65584) (b := 183047) sub' (by decide)
  · exact good_sound (a := 496) (b := 313863) sub' (by decide)
  · exact good_sound (a := 496) (b := 576007) sub' (by decide)

private theorem node_31 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 65584) (b := 150351) sub' (by decide)
  · exact good_sound (a := 393584) (b := 19087) sub' (by decide)
  · exact good_sound (a := 65584) (b := 19215) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 19983) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 23055) sub' (by decide)
  · exact good_sound (a := 496) (b := 27151) sub' (by decide)
  · exact good_sound (a := 496) (b := 18959) sub' (by decide)
  · exact good_sound (a := 496) (b := 51727) sub' (by decide)
  · exact node_32 deg sub'
  · exact good_sound (a := 65584) (b := 150287) sub' (by decide)
  · exact good_sound (a := 496) (b := 281103) sub' (by decide)
  · exact good_sound (a := 496) (b := 543247) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 2 50 (extend g_s30 5 17) = true := by
  decide +kernel

private theorem node_30 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 66000) (b := 21037) sub' (by decide)
  · exact good_sound (a := 66000) (b := 18991) sub' (by decide)
  · exact good_sound (a := 66000) (b := 35375) sub' (by decide)
  · exact good_sound (a := 66000) (b := 18991) sub' (by decide)
  · exact sound deg 2 55 _ sub' cert_37
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 26 _ sub' cert_38
  · exact good_sound (a := 66000) (b := 18991) sub' (by decide)
  · exact good_sound (a := 66000) (b := 20015) sub' (by decide)
  · exact good_sound (a := 66000) (b := 18991) sub' (by decide)
  · exact good_sound (a := 66000) (b := 23087) sub' (by decide)
  · exact good_sound (a := 66000) (b := 27183) sub' (by decide)
  · exact good_sound (a := 66000) (b := 18991) sub' (by decide)
  · exact good_sound (a := 66000) (b := 51759) sub' (by decide)
  · exact node_31 deg sub'
  · exact sound deg 2 50 _ sub' cert_40
  · exact good_sound (a := 66000) (b := 281135) sub' (by decide)
  · exact good_sound (a := 66000) (b := 543279) sub' (by decide)

private def g_s35 : Graph := extend g_s23 8 10

private def g_s36 : Graph := extend g_s35 17 5

private def g_s37 : Graph := extend g_s36 15 6

private def g_s38 : Graph := extend g_s37 16 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_41 : check 2 23 (extend g_s38 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_42 : check 2 22 (extend g_s38 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_43 : check 2 21 (extend g_s38 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_44 : check 2 20 (extend g_s38 5 15) = true := by
  decide +kernel

private theorem node_38 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s38 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s38 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 23 _ sub' cert_41
  · exact good_sound (a := 50) (b := 51909) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_42
  · exact good_sound (a := 56) (b := 51911) sub' (by decide)
  · exact good_sound (a := 48) (b := 51911) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 525616) (b := 53957) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_43
  · exact good_sound (a := 525360) (b := 185157) sub' (by decide)
  · exact good_sound (a := 2098) (b := 185157) sub' (by decide)
  · exact good_sound (a := 4146) (b := 183109) sub' (by decide)
  · exact good_sound (a := 8240) (b := 185157) sub' (by decide)
  · exact good_sound (a := 16432) (b := 168773) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_44
  · exact good_sound (a := 65584) (b := 185157) sub' (by decide)
  · exact good_sound (a := 131120) (b := 53957) sub' (by decide)
  · exact good_sound (a := 262192) (b := 185157) sub' (by decide)
  · exact good_sound (a := 524336) (b := 185157) sub' (by decide)

private theorem node_37 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s37 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s37 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 83991) (b := 656992) sub' (by decide)
  · exact good_sound (a := 81942) (b := 656992) sub' (by decide)
  · exact good_sound (a := 81940) (b := 656992) sub' (by decide)
  · exact good_sound (a := 65560) (b := 656992) sub' (by decide)
  · exact good_sound (a := 65552) (b := 656992) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 599450) (b := 168549) sub' (by decide)
  · exact good_sound (a := 599322) (b := 168549) sub' (by decide)
  · exact node_38 deg sub'
  · exact good_sound (a := 599066) (b := 168773) sub' (by decide)
  · exact good_sound (a := 83990) (b := 656992) sub' (by decide)
  · exact good_sound (a := 86038) (b := 656992) sub' (by decide)
  · exact good_sound (a := 90132) (b := 656992) sub' (by decide)
  · exact good_sound (a := 81936) (b := 656992) sub' (by decide)
  · exact good_sound (a := 98320) (b := 656992) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 730394) (b := 37573) sub' (by decide)
  · exact good_sound (a := 861210) (b := 168773) sub' (by decide)
  · exact good_sound (a := 598042) (b := 168773) sub' (by decide)

private def g_s39 : Graph := extend g_s36 15 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_45 : check 3 18 (extend g_s39 4 9) = true := by
  decide +kernel

private theorem node_39 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s39 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s39 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18455) (b := 526048) sub' (by decide)
  · exact good_sound (a := 16406) (b := 526048) sub' (by decide)
  · exact good_sound (a := 16404) (b := 2787) sub' (by decide)
  · exact good_sound (a := 24) (b := 117479) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 664922) (b := 103077) sub' (by decide)
  · exact good_sound (a := 533914) (b := 234085) sub' (by decide)
  · exact good_sound (a := 533786) (b := 234085) sub' (by decide)
  · exact sound deg 3 18 _ sub' cert_45
  · exact good_sound (a := 533530) (b := 234309) sub' (by decide)
  · exact good_sound (a := 18454) (b := 656992) sub' (by decide)
  · exact good_sound (a := 20502) (b := 656992) sub' (by decide)
  · exact good_sound (a := 24596) (b := 656992) sub' (by decide)
  · exact good_sound (a := 16400) (b := 656992) sub' (by decide)
  · exact good_sound (a := 32784) (b := 656992) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 664858) (b := 103077) sub' (by decide)
  · exact good_sound (a := 795674) (b := 234309) sub' (by decide)
  · exact good_sound (a := 532506) (b := 234309) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_46 : check 2 17 (extend g_s36 15 17) = true := by
  decide +kernel

private theorem node_36 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s36 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s36 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 525808) (b := 53765) sub' (by decide)
  · exact good_sound (a := 525808) (b := 35335) sub' (by decide)
  · exact good_sound (a := 525808) (b := 53765) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 730458) (b := 37541) sub' (by decide)
  · exact node_37 deg sub'
  · exact good_sound (a := 131184) (b := 53893) sub' (by decide)
  · exact good_sound (a := 131184) (b := 54021) sub' (by decide)
  · exact good_sound (a := 525808) (b := 53765) sub' (by decide)
  · exact good_sound (a := 262640) (b := 54789) sub' (by decide)
  · exact good_sound (a := 525808) (b := 51717) sub' (by decide)
  · exact good_sound (a := 525808) (b := 53765) sub' (by decide)
  · exact good_sound (a := 525808) (b := 61957) sub' (by decide)
  · exact good_sound (a := 525808) (b := 53765) sub' (by decide)
  · exact absurd rfl hne
  · exact node_39 deg sub'
  · exact sound deg 2 17 _ sub' cert_46
  · exact good_sound (a := 525808) (b := 315909) sub' (by decide)
  · exact good_sound (a := 262640) (b := 578053) sub' (by decide)

private def g_s40 : Graph := extend g_s35 17 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_47 : check 3 15 (extend g_s40 3 8) = true := by
  decide +kernel

private theorem node_40 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s40 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s40 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 525808) (b := 21005) sub' (by decide)
  · exact good_sound (a := 262640) (b := 534026) sub' (by decide)
  · exact good_sound (a := 525808) (b := 21005) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 525744) (b := 152141) sub' (by decide)
  · exact good_sound (a := 656752) (b := 21133) sub' (by decide)
  · exact sound deg 3 15 _ sub' cert_47
  · exact good_sound (a := 525808) (b := 21005) sub' (by decide)
  · exact good_sound (a := 262640) (b := 22029) sub' (by decide)
  · exact good_sound (a := 525808) (b := 18957) sub' (by decide)
  · exact good_sound (a := 525808) (b := 21005) sub' (by decide)
  · exact good_sound (a := 525808) (b := 29197) sub' (by decide)
  · exact good_sound (a := 525808) (b := 21005) sub' (by decide)
  · exact good_sound (a := 525808) (b := 53773) sub' (by decide)
  · exact good_sound (a := 525744) (b := 217677) sub' (by decide)
  · exact good_sound (a := 525808) (b := 152077) sub' (by decide)
  · exact good_sound (a := 525808) (b := 283149) sub' (by decide)
  · exact good_sound (a := 262640) (b := 545293) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_48 : check 2 14 (extend g_s35 17 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_49 : check 2 13 (extend g_s35 17 18) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_50 : check 2 12 (extend g_s35 17 19) = true := by
  decide +kernel

private theorem node_35 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s35 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s35 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 215127) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213078) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213076) (b := 525984) sub' (by decide)
  · exact good_sound (a := 196696) (b := 525984) sub' (by decide)
  · exact good_sound (a := 196688) (b := 525984) sub' (by decide)
  · exact node_36 deg sub'
  · exact good_sound (a := 196688) (b := 525984) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_40 deg sub'
  · exact sound deg 2 14 _ sub' cert_48
  · exact good_sound (a := 215126) (b := 525984) sub' (by decide)
  · exact good_sound (a := 217174) (b := 525984) sub' (by decide)
  · exact good_sound (a := 221268) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213072) (b := 525984) sub' (by decide)
  · exact good_sound (a := 229456) (b := 525984) sub' (by decide)
  · exact good_sound (a := 196688) (b := 525984) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 13 _ sub' cert_49
  · exact sound deg 2 12 _ sub' cert_50

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_51 : check 2 11 (extend g_s23 8 19) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 215383) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213334) (b := 525984) sub' (by decide)
  · exact good_sound (a := 213332) (b := 2723) sub' (by decide)
  · exact good_sound (a := 196952) (b := 2723) sub' (by decide)
  · exact good_sound (a := 196944) (b := 19119) sub' (by decide)
  · exact node_24 deg sub'
  · exact good_sound (a := 196944) (b := 19119) sub' (by decide)
  · exact node_30 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_35 deg sub'
  · exact good_sound (a := 215382) (b := 525984) sub' (by decide)
  · exact good_sound (a := 217430) (b := 525984) sub' (by decide)
  · exact good_sound (a := 221524) (b := 2723) sub' (by decide)
  · exact good_sound (a := 213328) (b := 35503) sub' (by decide)
  · exact good_sound (a := 229712) (b := 19119) sub' (by decide)
  · exact good_sound (a := 196944) (b := 19119) sub' (by decide)
  · exact good_sound (a := 196944) (b := 19119) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 11 _ sub' cert_51

private theorem node_22 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1000788) (b := 4771) sub' (by decide)
  · exact good_sound (a := 984408) (b := 4771) sub' (by decide)
  · exact good_sound (a := 984400) (b := 4771) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 984400) (b := 4771) sub' (by decide)
  · exact good_sound (a := 393584) (b := 525952) sub' (by decide)
  · exact good_sound (a := 984400) (b := 4771) sub' (by decide)
  · exact good_sound (a := 262640) (b := 525824) sub' (by decide)
  · exact good_sound (a := 262640) (b := 525824) sub' (by decide)
  · exact good_sound (a := 1002836) (b := 4771) sub' (by decide)
  · exact good_sound (a := 1004884) (b := 2723) sub' (by decide)
  · exact good_sound (a := 1008980) (b := 4771) sub' (by decide)
  · exact good_sound (a := 1000784) (b := 4771) sub' (by decide)
  · exact good_sound (a := 1017168) (b := 4771) sub' (by decide)
  · exact good_sound (a := 984400) (b := 4771) sub' (by decide)
  · exact good_sound (a := 984400) (b := 4771) sub' (by decide)
  · exact good_sound (a := 984400) (b := 4771) sub' (by decide)
  · exact absurd rfl hne

private theorem node_2 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 262640) (b := 2563) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 984402) (b := 21165) sub' (by decide)
  · exact node_22 deg sub'
  · exact good_sound (a := 984402) (b := 21165) sub' (by decide)
  · exact good_sound (a := 393584) (b := 2691) sub' (by decide)
  · exact good_sound (a := 984402) (b := 21165) sub' (by decide)
  · exact good_sound (a := 262640) (b := 2563) sub' (by decide)
  · exact good_sound (a := 262640) (b := 3587) sub' (by decide)
  · exact good_sound (a := 262640) (b := 2563) sub' (by decide)
  · exact good_sound (a := 262640) (b := 6659) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1000786) (b := 37549) sub' (by decide)
  · exact good_sound (a := 1017170) (b := 21165) sub' (by decide)
  · exact good_sound (a := 984402) (b := 21165) sub' (by decide)
  · exact good_sound (a := 984402) (b := 21165) sub' (by decide)
  · exact good_sound (a := 984402) (b := 21165) sub' (by decide)
  · exact good_sound (a := 262640) (b := 526851) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 262640) (b := 10755) sub' (by decide)
  · exact good_sound (a := 262640) (b := 10755) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 992594) (b := 37549) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 992594) (b := 37549) sub' (by decide)
  · exact good_sound (a := 393584) (b := 10883) sub' (by decide)
  · exact good_sound (a := 992594) (b := 37549) sub' (by decide)
  · exact good_sound (a := 262640) (b := 10755) sub' (by decide)
  · exact good_sound (a := 262640) (b := 11779) sub' (by decide)
  · exact good_sound (a := 262640) (b := 10755) sub' (by decide)
  · exact good_sound (a := 262640) (b := 14851) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1008978) (b := 37549) sub' (by decide)
  · exact good_sound (a := 1025362) (b := 21165) sub' (by decide)
  · exact good_sound (a := 992594) (b := 37549) sub' (by decide)
  · exact good_sound (a := 992594) (b := 37549) sub' (by decide)
  · exact good_sound (a := 992594) (b := 37549) sub' (by decide)
  · exact good_sound (a := 262640) (b := 535043) sub' (by decide)

private def g_s41 : Graph := extend g_0 18 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_52 : check 2 10 (extend g_s41 15 6) = true := by
  decide +kernel

private def g_s42 : Graph := extend g_s41 15 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_53 : check 3 8 (extend g_s42 17 9) = true := by
  decide +kernel

private theorem node_42 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s42 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s42 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 215125) (b := 534186) sub' (by decide)
  · exact good_sound (a := 139386) (b := 35589) sub' (by decide)
  · exact good_sound (a := 213076) (b := 10923) sub' (by decide)
  · exact good_sound (a := 131192) (b := 51975) sub' (by decide)
  · exact good_sound (a := 131184) (b := 51975) sub' (by decide)
  · exact good_sound (a := 131184) (b := 51975) sub' (by decide)
  · exact good_sound (a := 131184) (b := 51975) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 8 _ sub' cert_53
  · exact good_sound (a := 664698) (b := 37637) sub' (by decide)
  · exact good_sound (a := 141434) (b := 37637) sub' (by decide)
  · exact good_sound (a := 143482) (b := 35589) sub' (by decide)
  · exact good_sound (a := 139384) (b := 35591) sub' (by decide)
  · exact good_sound (a := 147568) (b := 35591) sub' (by decide)
  · exact good_sound (a := 229456) (b := 534186) sub' (by decide)
  · exact good_sound (a := 196720) (b := 51975) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 926842) (b := 37637) sub' (by decide)
  · exact good_sound (a := 663674) (b := 37637) sub' (by decide)

private def g_s43 : Graph := extend g_s41 15 16

private def g_s44 : Graph := extend g_s43 5 16

private def g_s45 : Graph := extend g_s44 3 16

private def g_s46 : Graph := extend g_s45 4 9

private def g_s47 : Graph := extend g_s46 13 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_54 : check 3 6 (extend g_s47 17 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_55 : check 2 5 (extend g_s47 17 18) = true := by
  decide +kernel

private theorem node_47 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s47 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s47 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 262576) (b := 215631) sub' (by decide)
  · exact good_sound (a := 262576) (b := 215631) sub' (by decide)
  · exact good_sound (a := 262576) (b := 215631) sub' (by decide)
  · exact good_sound (a := 262576) (b := 215631) sub' (by decide)
  · exact good_sound (a := 196688) (b := 19119) sub' (by decide)
  · exact sound deg 3 6 _ sub' cert_54
  · exact good_sound (a := 262576) (b := 215631) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 262576) (b := 215631) sub' (by decide)
  · exact good_sound (a := 262576) (b := 216655) sub' (by decide)
  · exact good_sound (a := 262576) (b := 215631) sub' (by decide)
  · exact good_sound (a := 262576) (b := 219727) sub' (by decide)
  · exact good_sound (a := 262576) (b := 223823) sub' (by decide)
  · exact good_sound (a := 262576) (b := 215631) sub' (by decide)
  · exact good_sound (a := 262576) (b := 248399) sub' (by decide)
  · exact good_sound (a := 262576) (b := 215631) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 5 _ sub' cert_55
  · exact good_sound (a := 262576) (b := 739919) sub' (by decide)

private theorem node_46 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s46 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s46 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 262640) (b := 10755) sub' (by decide)
  · exact good_sound (a := 262640) (b := 10755) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 992594) (b := 37549) sub' (by decide)
  · exact node_47 deg sub'
  · exact good_sound (a := 65584) (b := 142147) sub' (by decide)
  · exact good_sound (a := 65584) (b := 534146) sub' (by decide)
  · exact good_sound (a := 65584) (b := 11011) sub' (by decide)
  · exact good_sound (a := 262640) (b := 10755) sub' (by decide)
  · exact good_sound (a := 262640) (b := 11779) sub' (by decide)
  · exact good_sound (a := 262640) (b := 10755) sub' (by decide)
  · exact good_sound (a := 262640) (b := 14851) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1008978) (b := 37549) sub' (by decide)
  · exact good_sound (a := 1025362) (b := 21165) sub' (by decide)
  · exact good_sound (a := 992594) (b := 37549) sub' (by decide)
  · exact good_sound (a := 65584) (b := 142083) sub' (by decide)
  · exact good_sound (a := 65584) (b := 272899) sub' (by decide)
  · exact good_sound (a := 262640) (b := 535043) sub' (by decide)

private theorem node_45 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s45 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s45 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18453) (b := 534250) sub' (by decide)
  · exact good_sound (a := 8218) (b := 100901) sub' (by decide)
  · exact good_sound (a := 16404) (b := 10987) sub' (by decide)
  · exact good_sound (a := 24) (b := 117287) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 262608) (b := 84527) sub' (by decide)
  · exact good_sound (a := 262544) (b := 84527) sub' (by decide)
  · exact good_sound (a := 262544) (b := 84527) sub' (by decide)
  · exact node_46 deg sub'
  · exact good_sound (a := 533530) (b := 102949) sub' (by decide)
  · exact good_sound (a := 18452) (b := 78379) sub' (by decide)
  · exact good_sound (a := 20500) (b := 76331) sub' (by decide)
  · exact good_sound (a := 8216) (b := 100903) sub' (by decide)
  · exact good_sound (a := 16400) (b := 100911) sub' (by decide)
  · exact good_sound (a := 32784) (b := 84527) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 393616) (b := 84527) sub' (by decide)
  · exact good_sound (a := 262544) (b := 84527) sub' (by decide)
  · exact good_sound (a := 532506) (b := 102949) sub' (by decide)

private theorem node_44 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s44 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s44 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 262640) (b := 18959) sub' (by decide)
  · exact good_sound (a := 262640) (b := 18959) sub' (by decide)
  · exact good_sound (a := 262640) (b := 18959) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 65584) (b := 150351) sub' (by decide)
  · exact good_sound (a := 65584) (b := 534154) sub' (by decide)
  · exact good_sound (a := 65584) (b := 19215) sub' (by decide)
  · exact good_sound (a := 262640) (b := 18959) sub' (by decide)
  · exact good_sound (a := 262640) (b := 19983) sub' (by decide)
  · exact good_sound (a := 262640) (b := 18959) sub' (by decide)
  · exact good_sound (a := 262640) (b := 23055) sub' (by decide)
  · exact good_sound (a := 262640) (b := 27151) sub' (by decide)
  · exact good_sound (a := 262640) (b := 18959) sub' (by decide)
  · exact good_sound (a := 262640) (b := 51727) sub' (by decide)
  · exact node_45 deg sub'
  · exact good_sound (a := 65584) (b := 150287) sub' (by decide)
  · exact good_sound (a := 65584) (b := 281103) sub' (by decide)
  · exact good_sound (a := 262640) (b := 543247) sub' (by decide)

private theorem node_43 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s43 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s43 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 328144) (b := 12843) sub' (by decide)
  · exact good_sound (a := 328144) (b := 10795) sub' (by decide)
  · exact good_sound (a := 328144) (b := 35375) sub' (by decide)
  · exact good_sound (a := 56) (b := 117447) sub' (by decide)
  · exact good_sound (a := 48) (b := 117447) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 795962) (b := 103109) sub' (by decide)
  · exact good_sound (a := 328144) (b := 18991) sub' (by decide)
  · exact good_sound (a := 328144) (b := 20015) sub' (by decide)
  · exact good_sound (a := 10298) (b := 234309) sub' (by decide)
  · exact good_sound (a := 328144) (b := 23087) sub' (by decide)
  · exact good_sound (a := 328144) (b := 27183) sub' (by decide)
  · exact good_sound (a := 16432) (b := 232263) sub' (by decide)
  · exact good_sound (a := 328144) (b := 51759) sub' (by decide)
  · exact node_44 deg sub'
  · exact good_sound (a := 927034) (b := 103109) sub' (by decide)
  · exact good_sound (a := 795706) (b := 234309) sub' (by decide)
  · exact good_sound (a := 328144) (b := 543279) sub' (by decide)

private def g_s48 : Graph := extend g_s41 15 17

private def g_s49 : Graph := extend g_s48 5 17

private def g_s50 : Graph := extend g_s49 6 9

private def g_s51 : Graph := extend g_s50 7 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_56 : check 3 3 (extend g_s51 16 9) = true := by
  decide +kernel

private theorem node_51 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s51 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s51 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 83989) (b := 665386) sub' (by decide)
  · exact good_sound (a := 73754) (b := 166661) sub' (by decide)
  · exact good_sound (a := 81940) (b := 142123) sub' (by decide)
  · exact good_sound (a := 65560) (b := 183047) sub' (by decide)
  · exact good_sound (a := 65552) (b := 150319) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 328080) (b := 19055) sub' (by decide)
  · exact good_sound (a := 861466) (b := 168581) sub' (by decide)
  · exact sound deg 3 3 _ sub' cert_56
  · exact good_sound (a := 599066) (b := 168709) sub' (by decide)
  · exact good_sound (a := 83988) (b := 144171) sub' (by decide)
  · exact good_sound (a := 86036) (b := 142123) sub' (by decide)
  · exact good_sound (a := 73752) (b := 166663) sub' (by decide)
  · exact good_sound (a := 81936) (b := 166703) sub' (by decide)
  · exact good_sound (a := 98320) (b := 150319) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 196752) (b := 19055) sub' (by decide)
  · exact good_sound (a := 861210) (b := 168709) sub' (by decide)
  · exact good_sound (a := 598042) (b := 168709) sub' (by decide)

private theorem node_50 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s50 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s50 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 84181) (b := 665386) sub' (by decide)
  · exact good_sound (a := 8442) (b := 166661) sub' (by decide)
  · exact good_sound (a := 82132) (b := 142123) sub' (by decide)
  · exact good_sound (a := 248) (b := 183047) sub' (by decide)
  · exact good_sound (a := 240) (b := 183047) sub' (by decide)
  · exact good_sound (a := 240) (b := 183047) sub' (by decide)
  · exact good_sound (a := 240) (b := 183047) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 533754) (b := 168709) sub' (by decide)
  · exact good_sound (a := 84180) (b := 144171) sub' (by decide)
  · exact good_sound (a := 86228) (b := 142123) sub' (by decide)
  · exact good_sound (a := 8440) (b := 166663) sub' (by decide)
  · exact good_sound (a := 16624) (b := 166663) sub' (by decide)
  · exact good_sound (a := 98512) (b := 150319) sub' (by decide)
  · exact good_sound (a := 65776) (b := 183047) sub' (by decide)
  · exact node_51 deg sub'
  · exact good_sound (a := 262384) (b := 183047) sub' (by decide)
  · exact good_sound (a := 532730) (b := 168709) sub' (by decide)

private theorem node_49 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s49 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s49 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 84053) (b := 534186) sub' (by decide)
  · exact good_sound (a := 8314) (b := 166533) sub' (by decide)
  · exact good_sound (a := 82004) (b := 10923) sub' (by decide)
  · exact good_sound (a := 120) (b := 182919) sub' (by decide)
  · exact good_sound (a := 112) (b := 182919) sub' (by decide)
  · exact good_sound (a := 112) (b := 182919) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 796026) (b := 168581) sub' (by decide)
  · exact node_50 deg sub'
  · exact good_sound (a := 533626) (b := 168709) sub' (by decide)
  · exact good_sound (a := 84052) (b := 144171) sub' (by decide)
  · exact good_sound (a := 86100) (b := 142123) sub' (by decide)
  · exact good_sound (a := 8312) (b := 166663) sub' (by decide)
  · exact good_sound (a := 16496) (b := 166663) sub' (by decide)
  · exact good_sound (a := 98384) (b := 150319) sub' (by decide)
  · exact good_sound (a := 65648) (b := 183047) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 795770) (b := 168709) sub' (by decide)
  · exact good_sound (a := 532602) (b := 168709) sub' (by decide)

private theorem node_48 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s48 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s48 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 328144) (b := 12843) sub' (by decide)
  · exact good_sound (a := 328144) (b := 10795) sub' (by decide)
  · exact good_sound (a := 328144) (b := 35375) sub' (by decide)
  · exact good_sound (a := 56) (b := 182919) sub' (by decide)
  · exact good_sound (a := 48) (b := 182919) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 795962) (b := 168581) sub' (by decide)
  · exact good_sound (a := 328144) (b := 18991) sub' (by decide)
  · exact good_sound (a := 328144) (b := 20015) sub' (by decide)
  · exact good_sound (a := 10298) (b := 168709) sub' (by decide)
  · exact good_sound (a := 328144) (b := 23087) sub' (by decide)
  · exact good_sound (a := 328144) (b := 27183) sub' (by decide)
  · exact good_sound (a := 16432) (b := 166663) sub' (by decide)
  · exact good_sound (a := 328144) (b := 51759) sub' (by decide)
  · exact good_sound (a := 65584) (b := 183047) sub' (by decide)
  · exact node_49 deg sub'
  · exact good_sound (a := 795706) (b := 168709) sub' (by decide)
  · exact good_sound (a := 328144) (b := 543279) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_57 : check 2 2 (extend g_s41 15 18) = true := by
  decide +kernel

private theorem node_41 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s41 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s41 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 262640) (b := 51719) sub' (by decide)
  · exact good_sound (a := 262640) (b := 51719) sub' (by decide)
  · exact good_sound (a := 262640) (b := 51719) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 992602) (b := 37541) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_52
  · exact good_sound (a := 927098) (b := 37509) sub' (by decide)
  · exact node_42 deg sub'
  · exact good_sound (a := 262640) (b := 51719) sub' (by decide)
  · exact good_sound (a := 262640) (b := 52743) sub' (by decide)
  · exact good_sound (a := 262640) (b := 51719) sub' (by decide)
  · exact good_sound (a := 262640) (b := 55815) sub' (by decide)
  · exact good_sound (a := 262640) (b := 59911) sub' (by decide)
  · exact good_sound (a := 262640) (b := 51719) sub' (by decide)
  · exact absurd rfl hne
  · exact node_43 deg sub'
  · exact node_48 deg sub'
  · exact sound deg 2 2 _ sub' cert_57
  · exact good_sound (a := 262640) (b := 576007) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_58 : check 2 1 (extend g_0 18 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_59 : check 2 0 (extend g_0 18 19) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 477525) (b := 534186) sub' (by decide)
  · exact sound deg 2 69 _ sub' cert_0
  · exact good_sound (a := 475476) (b := 10923) sub' (by decide)
  · exact sound deg 2 68 _ sub' cert_1
  · exact good_sound (a := 459088) (b := 19119) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 459088) (b := 19119) sub' (by decide)
  · exact node_41 deg sub'
  · exact good_sound (a := 459088) (b := 19119) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 477524) (b := 534186) sub' (by decide)
  · exact good_sound (a := 479572) (b := 534186) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_58
  · exact good_sound (a := 475472) (b := 534186) sub' (by decide)
  · exact good_sound (a := 491856) (b := 534186) sub' (by decide)
  · exact good_sound (a := 459088) (b := 534186) sub' (by decide)
  · exact good_sound (a := 459088) (b := 534186) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 0 _ sub' cert_59

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29260

theorem PEqualNP.Outside.L_lib_29260 :
  let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [6, 7], [7, 17], [8, 9], [9, 18], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [7, 8], [9, 10], [0, 1]]
  ∀ M : List (List ℕ), M.length = 20 →
    (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29260.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
