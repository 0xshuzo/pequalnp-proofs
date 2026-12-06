import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31005

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 3], [4, 5], [2, 4], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [0, 21], [0, 1]]

def dom0 : List Nat := [4194292, 4194289, 4194251, 4194275, 4194191, 4194079, 4193855, 4193407, 4192511, 4190719, 4187135, 4179967, 4165631, 4136959, 4079615, 3964927, 3735551, 3276799, 2359295, 524287, 1048574, 2097148]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 22, ∃ w < 22, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 22) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 22).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 3 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 22) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 22 ∧ s.testBit y = true}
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 3 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2796199, 1398104, 0, 0), (0, 1747623, 349528, 0, 0), (0, 2534055, 87384, 0, 0), (0, 3779239, 21848, 0, 0), (0, 3795623, 5464, 0, 0), (0, 3799719, 1368, 0, 0), (0, 3800743, 344, 0, 0), (0, 3800999, 88, 0, 0), (0, 1048577, 3145726, 0, 0), (0, 2097153, 2097150, 0, 0), (0, 1398097, 2796206, 0, 0), (0, 1747621, 2446682, 0, 0), (0, 2796197, 1398106, 0, 0), (0, 699045, 3495258, 0, 0), (0, 1747621, 2184538, 0, 0), (0, 1747621, 2119002, 0, 0), (0, 1747621, 2102618, 0, 0), (0, 1747621, 2098522, 0, 0), (0, 1747621, 2097498, 0, 0), (0, 1747621, 2097242, 0, 0), (0, 1747621, 2097162, 0, 0), (0, 3, 4194300, 0, 0), (0, 2097155, 2097148, 0, 0), (0, 2097139, 12, 0, 0), (0, 4194247, 56, 0, 0), (0, 4194087, 216, 0, 0), (0, 4193447, 856, 0, 0), (0, 4190887, 3416, 0, 0), (0, 4180647, 13656, 0, 0), (0, 4139687, 54616, 0, 0), (0, 3975847, 218456, 0, 0), (0, 3320487, 873816, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 699047, 3495256, 0, 0), (0, 1048579, 3145724, 0, 0), (0, 1398099, 2796204, 0, 0), (0, 699043, 349532, 0, 0), (0, 699043, 1398108, 0, 0), (0, 699043, 3495260, 0, 0), (0, 1398103, 2796200, 0, 0), (0, 699043, 87388, 0, 0), (0, 699043, 21852, 0, 0), (0, 699043, 5468, 0, 0), (0, 699043, 1372, 0, 0), (0, 699043, 348, 0, 0), (0, 699043, 92, 0, 0), (0, 7, 4194296, 0, 0), (0, 1048583, 3145720, 0, 0), (0, 2097159, 2097144, 0, 0), (0, 1398087, 2796216, 0, 0), (0, 699015, 349560, 0, 0), (0, 699015, 1398136, 0, 0), (0, 699015, 3495288, 0, 0), (0, 1398131, 2796172, 0, 0), (0, 1398129, 2796174, 0, 0), (0, 699015, 87416, 0, 0), (0, 699015, 21880, 0, 0), (0, 699015, 5496, 0, 0), (0, 699015, 1400, 0, 0), (0, 699015, 376, 0, 0), (0, 699015, 120, 0, 0), (0, 39, 4194264, 0, 0), (0, 1048615, 3145688, 0, 0), (0, 2097191, 2097112, 0, 0), (0, 1398055, 2796248, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 698919, 349656, 0, 0), (0, 698919, 1398232, 0, 0), (0, 698919, 3495384, 0, 0), (0, 1398211, 2796092, 0, 0), (0, 1398215, 2796088, 0, 0), (0, 1398183, 2796120, 0, 0), (0, 1398209, 2796094, 0, 0), (0, 698919, 87512, 0, 0), (0, 1397879, 2796424, 0, 0), (0, 698919, 21976, 0, 0), (0, 698919, 5592, 0, 0), (0, 698919, 1496, 0, 0), (0, 698919, 472, 0, 0), (0, 167, 4194136, 0, 0), (0, 1048743, 3145560, 0, 0), (0, 2097319, 2096984, 0, 0), (0, 1397927, 2796376, 0, 0), (0, 698535, 350040, 0, 0), (0, 698535, 1398616, 0, 0), (0, 698535, 3495768, 0, 0), (0, 1398531, 2795772, 0, 0), (0, 1398535, 2795768, 0, 0), (0, 1398567, 2795736, 0, 0), (0, 1398439, 2795864, 0, 0), (0, 1398529, 2795774, 0, 0), (0, 1397159, 2797144, 0, 0), (0, 698535, 87896, 0, 0), (0, 1397239, 2797064, 0, 0), (0, 698535, 22360, 0, 0), (0, 698535, 5976, 0, 0), (0, 698535, 1880, 0, 0), (0, 679, 4193624, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1049255, 3145048, 0, 0), (0, 2097831, 2096472, 0, 0), (0, 1397415, 2796888, 0, 0), (0, 696999, 351576, 0, 0), (0, 696999, 1400152, 0, 0), (0, 696999, 3497304, 0, 0), (0, 1399811, 2794492, 0, 0), (0, 1399815, 2794488, 0, 0), (0, 1399847, 2794456, 0, 0), (0, 1399975, 2794328, 0, 0), (0, 1399463, 2794840, 0, 0), (0, 1399809, 2794494, 0, 0), (0, 1394599, 2799704, 0, 0), (0, 1394343, 2799960, 0, 0), (0, 696999, 89432, 0, 0), (0, 1394679, 2799624, 0, 0), (0, 696999, 23896, 0, 0), (0, 696999, 7512, 0, 0), (0, 2727, 4191576, 0, 0), (0, 1051303, 3143000, 0, 0), (0, 2099879, 2094424, 0, 0), (0, 1395367, 2798936, 0, 0), (0, 690855, 357720, 0, 0), (0, 690855, 1406296, 0, 0), (0, 690855, 3503448, 0, 0), (0, 1404931, 2789372, 0, 0), (0, 1404935, 2789368, 0, 0), (0, 1404967, 2789336, 0, 0), (0, 1405095, 2789208, 0, 0), (0, 1405607, 2788696, 0, 0), (0, 1403559, 2790744, 0, 0), (0, 1404929, 2789374, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1384359, 2809944, 0, 0), (0, 1384103, 2810200, 0, 0), (0, 1383079, 2811224, 0, 0), (0, 688131, 98300, 0, 0), (0, 1376375, 2817928, 0, 0), (0, 688131, 32764, 0, 0), (0, 688131, 16380, 0, 0), (0, 10919, 4183384, 0, 0), (0, 1059495, 3134808, 0, 0), (0, 2108071, 2086232, 0, 0), (0, 1387175, 2807128, 0, 0), (0, 666279, 382296, 0, 0), (0, 666279, 1430872, 0, 0), (0, 666279, 3528024, 0, 0), (0, 1425411, 2768892, 0, 0), (0, 1425415, 2768888, 0, 0), (0, 1425447, 2768856, 0, 0), (0, 1425575, 2768728, 0, 0), (0, 1426087, 2768216, 0, 0), (0, 1428135, 2766168, 0, 0), (0, 1419943, 2774360, 0, 0), (0, 1425409, 2768894, 0, 0), (0, 1343399, 2850904, 0, 0), (0, 1343143, 2851160, 0, 0), (0, 1342119, 2852184, 0, 0), (0, 1338023, 2856280, 0, 0), (0, 655367, 131064, 0, 0), (0, 1310839, 2883464, 0, 0), (0, 655367, 65528, 0, 0), (0, 1703941, 2162682, 0, 0), (0, 655363, 65532, 0, 0), (0, 43687, 4150616, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1092263, 3102040, 0, 0), (0, 1354407, 2839896, 0, 0), (0, 567975, 480600, 0, 0), (0, 567975, 1529176, 0, 0), (0, 2271911, 1922392, 0, 0), (0, 1223333, 2970970, 0, 0), (0, 436903, 1660248, 0, 0), (0, 98215, 4096088, 0, 0), (0, 97959, 4096344, 0, 0), (0, 96935, 4097368, 0, 0), (0, 92839, 4101464, 0, 0), (0, 109223, 4085080, 0, 0), (0, 2555907, 1638396, 0, 0), (0, 2555911, 1638392, 0, 0), (0, 2555943, 1638360, 0, 0), (0, 2556071, 1638232, 0, 0), (0, 2556583, 1637720, 0, 0), (0, 2558631, 1635672, 0, 0), (0, 2566823, 1627480, 0, 0), (0, 524291, 3670012, 0, 0), (0, 1223335, 2970968, 0, 0), (2, 21, 3670012, 179, 180), (2, 13, 2566823, 178, 181), (2, 11, 2558631, 177, 182), (2, 9, 2556583, 176, 183), (2, 7, 2556071, 175, 184), (2, 5, 2555943, 174, 185), (2, 2, 2555911, 173, 186), (2, 1, 2555907, 172, 187), (2, 14, 4085080, 171, 188), (2, 12, 4101464, 170, 189), (2, 10, 4097368, 169, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 4096344, 168, 191), (2, 6, 4096088, 167, 192), (2, 16, 1660248, 166, 193), (2, 0, 1223333, 165, 194), (2, 17, 2271911, 164, 195), (2, 20, 1529176, 163, 196), (2, 18, 480600, 162, 197), (2, 15, 1354407, 161, 198), (2, 15, 1092263, 160, 199), (2, 15, 43687, 159, 200), (2, 15, 65532, 158, 201), (2, 15, 2162682, 157, 202), (2, 15, 65528, 156, 203), (2, 3, 2883464, 155, 204), (2, 16, 131064, 154, 205), (2, 12, 2856280, 153, 206), (2, 10, 2852184, 152, 207), (2, 8, 2851160, 151, 208), (2, 6, 2850904, 150, 209), (2, 0, 1425409, 149, 210), (2, 14, 2774360, 148, 211), (2, 11, 1428135, 147, 212), (2, 9, 1426087, 146, 213), (2, 7, 1425575, 145, 214), (2, 5, 1425447, 144, 215), (2, 2, 1425415, 143, 216), (2, 1, 1425411, 142, 217), (2, 21, 3528024, 141, 218), (2, 20, 1430872, 140, 219), (2, 18, 382296, 139, 220), (2, 13, 1387175, 138, 221), (2, 13, 2108071, 137, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 1059495, 136, 223), (2, 13, 10919, 135, 224), (2, 13, 16380, 134, 225), (2, 14, 32764, 133, 226), (2, 3, 2817928, 132, 227), (2, 16, 98300, 131, 228), (2, 10, 2811224, 130, 229), (2, 8, 2810200, 129, 230), (2, 6, 2809944, 128, 231), (2, 0, 1404929, 127, 232), (2, 12, 2790744, 126, 233), (2, 9, 1405607, 125, 234), (2, 7, 1405095, 124, 235), (2, 5, 1404967, 123, 236), (2, 2, 1404935, 122, 237), (2, 1, 1404931, 121, 238), (2, 21, 3503448, 120, 239), (2, 20, 1406296, 119, 240), (2, 18, 357720, 118, 241), (2, 11, 1395367, 117, 242), (2, 11, 2099879, 116, 243), (2, 11, 1051303, 115, 244), (2, 11, 2727, 114, 245), (2, 12, 7512, 113, 246), (2, 14, 23896, 112, 247), (2, 3, 2799624, 111, 248), (2, 16, 89432, 110, 249), (2, 8, 2799960, 109, 250), (2, 6, 2799704, 108, 251), (2, 0, 1399809, 107, 252), (2, 10, 2794840, 106, 253), (2, 7, 1399975, 105, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 1399847, 104, 255), (2, 2, 1399815, 103, 256), (2, 1, 1399811, 102, 257), (2, 21, 3497304, 101, 258), (2, 20, 1400152, 100, 259), (2, 18, 351576, 99, 260), (2, 9, 1397415, 98, 261), (2, 9, 2097831, 97, 262), (2, 9, 1049255, 96, 263), (2, 9, 679, 95, 264), (2, 10, 1880, 94, 265), (2, 12, 5976, 93, 266), (2, 14, 22360, 92, 267), (2, 3, 2797064, 91, 268), (2, 16, 87896, 90, 269), (2, 6, 2797144, 89, 270), (2, 0, 1398529, 88, 271), (2, 8, 2795864, 87, 272), (2, 5, 1398567, 86, 273), (2, 2, 1398535, 85, 274), (2, 1, 1398531, 84, 275), (2, 21, 3495768, 83, 276), (2, 20, 1398616, 82, 277), (2, 18, 350040, 81, 278), (2, 7, 1397927, 80, 279), (2, 7, 2097319, 79, 280), (2, 7, 1048743, 78, 281), (2, 7, 167, 77, 282), (2, 8, 472, 76, 283), (2, 10, 1496, 75, 284), (2, 12, 5592, 74, 285), (2, 14, 21976, 73, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 2796424, 72, 287), (2, 16, 87512, 71, 288), (2, 0, 1398209, 70, 289), (2, 6, 2796120, 69, 290), (2, 2, 1398215, 68, 291), (2, 1, 1398211, 67, 292), (2, 21, 3495384, 66, 293), (2, 20, 1398232, 65, 294), (2, 18, 349656, 64, 295), (2, 5, 1398055, 63, 296), (2, 5, 2097191, 62, 297), (2, 5, 1048615, 61, 298), (2, 5, 39, 60, 299), (2, 6, 120, 59, 300), (2, 8, 376, 58, 301), (2, 10, 1400, 57, 302), (2, 12, 5496, 56, 303), (2, 14, 21880, 55, 304), (2, 16, 87416, 54, 305), (2, 0, 1398129, 53, 306), (2, 1, 1398131, 52, 307), (2, 21, 3495288, 51, 308), (2, 20, 1398136, 50, 309), (2, 18, 349560, 49, 310), (2, 2, 1398087, 48, 311), (2, 2, 2097159, 47, 312), (2, 2, 1048583, 46, 313), (2, 2, 7, 45, 314), (2, 6, 92, 44, 315), (2, 8, 348, 43, 316), (2, 10, 1372, 42, 317), (2, 12, 5468, 41, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 21852, 40, 319), (2, 16, 87388, 39, 320), (2, 3, 2796200, 38, 321), (2, 21, 3495260, 37, 322), (2, 20, 1398108, 36, 323), (2, 18, 349532, 35, 324), (2, 1, 1398099, 34, 325), (2, 1, 1048579, 33, 326), (2, 21, 3495256, 32, 327), (2, 19, 873816, 31, 328), (2, 17, 218456, 30, 329), (2, 15, 54616, 29, 330), (2, 13, 13656, 28, 331), (2, 11, 3416, 27, 332), (2, 9, 856, 26, 333), (2, 7, 216, 25, 334), (2, 5, 56, 24, 335), (2, 2, 12, 23, 336), (2, 1, 2097155, 22, 337), (2, 1, 3, 21, 338), (2, 3, 2097162, 20, 339), (2, 6, 2097242, 19, 340), (2, 8, 2097498, 18, 341), (2, 10, 2098522, 17, 342), (2, 12, 2102618, 16, 343), (2, 14, 2119002, 15, 344), (2, 16, 2184538, 14, 345), (2, 19, 699045, 13, 346), (2, 20, 1398106, 12, 347), (2, 18, 2446682, 11, 348), (2, 0, 1398097, 10, 349), (2, 0, 2097153, 9, 350)]
private def nd_11 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 1048577, 8, 351), (2, 6, 88, 7, 352), (2, 8, 344, 6, 353), (2, 10, 1368, 5, 354), (2, 12, 5464, 4, 355), (2, 14, 21848, 3, 356), (2, 16, 87384, 2, 357), (2, 18, 349528, 1, 358), (2, 20, 1398104, 0, 359)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10, nd_11]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 22) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 22) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 22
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 22) (hI : Inv m d)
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
    (List.range 22).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 22).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 22).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 22) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 22, (∀ w ∈ m x, w < 22 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 182 360 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 182 360 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31005

theorem PEqualNP.Outside.L_lib_31005 : let N : List (List ℕ) := [[1, 3], [2, 3], [4, 5], [2, 4], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [0, 21], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31005.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
