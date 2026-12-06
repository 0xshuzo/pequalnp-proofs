import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31249

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 10], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [0, 2], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]

def dom0 : List Nat := [4294967284, 4294967161, 4294966266, 4294967269, 4294967243, 4294967197, 4294967225, 4294966907, 4294966526, 4294966778, 4294964222, 4294961149, 4294955006, 4294942717, 4294918142, 4294868989, 4294770686, 4294574077, 4294180862, 4293394429, 4291821566, 4288675837, 4282384382, 4269801469, 4244635646, 4194303997, 4093640702, 3892314109, 3489660926, 2684354557, 1073741822, 2147483644]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 22 ∧ q 0 = 26 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 32, ∃ w < 32, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 32) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 32).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 22 && b.testBit 26 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 22 < 32) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 26 < 32) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4194333, 4290772962, 0, 0), (0, 14680962, 4280286333, 0, 0), (0, 4194333, 4290772450, 0, 0), (0, 14680450, 4280286845, 0, 0), (0, 4194333, 4290772194, 0, 0), (0, 14680194, 4280287101, 0, 0), (0, 4194333, 4290772066, 0, 0), (0, 14680066, 4280287229, 0, 0), (0, 4194311, 4286578688, 0, 0), (0, 4194311, 2139095040, 0, 0), (0, 4194311, 1065353216, 0, 0), (0, 4194425, 4290772870, 0, 0), (0, 4194681, 4290772614, 0, 0), (0, 4195193, 4290772102, 0, 0), (0, 4198521, 4290768774, 0, 0), (0, 4210809, 4290756486, 0, 0), (0, 4259961, 4290707334, 0, 0), (0, 4456569, 4290510726, 0, 0), (0, 5243001, 4289724294, 0, 0), (0, 7340153, 4287627142, 0, 0), (0, 20971641, 4273995654, 0, 0), (0, 272629881, 4022337414, 0, 0), (0, 1077936249, 3217031046, 0, 0), (0, 3225419897, 1069547398, 0, 0), (0, 4195321, 4290771974, 0, 0), (0, 4223097, 4290744198, 0, 0), (0, 4309113, 4290658182, 0, 0), (0, 4653177, 4290314118, 0, 0), (0, 6029433, 4288937862, 0, 0), (0, 29360249, 4265607046, 0, 0), (0, 1883242617, 2411724678, 0, 0), (0, 12585990, 4280284153, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4201593, 4290765702, 0, 0), (0, 14680070, 4280287225, 0, 0), (0, 4194311, 528482304, 0, 0), (0, 4194361, 4290772934, 0, 0), (0, 4194617, 4290772678, 0, 0), (0, 4195129, 4290772166, 0, 0), (0, 4198457, 4290768838, 0, 0), (0, 4210745, 4290756550, 0, 0), (0, 4259897, 4290707398, 0, 0), (0, 4456505, 4290510790, 0, 0), (0, 5242937, 4289724358, 0, 0), (0, 7340089, 4287627206, 0, 0), (0, 20971577, 4273995718, 0, 0), (0, 272629817, 4022337478, 0, 0), (0, 1077936185, 3217031110, 0, 0), (0, 3225419833, 1069547462, 0, 0), (0, 4195257, 4290772038, 0, 0), (0, 4223033, 4290744262, 0, 0), (0, 4309049, 4290658246, 0, 0), (0, 4653113, 4290314182, 0, 0), (0, 6029369, 4288937926, 0, 0), (0, 29360185, 4265607110, 0, 0), (0, 1883242553, 2411724742, 0, 0), (0, 12585990, 4280284089, 0, 0), (0, 4194311, 260046848, 0, 0), (0, 4194329, 4290772966, 0, 0), (0, 4194585, 4290772710, 0, 0), (0, 4195097, 4290772198, 0, 0), (0, 4198425, 4290768870, 0, 0), (0, 4210713, 4290756582, 0, 0), (0, 4259865, 4290707430, 0, 0), (0, 4456473, 4290510822, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 5242905, 4289724390, 0, 0), (0, 7340057, 4287627238, 0, 0), (0, 20971545, 4273995750, 0, 0), (0, 272629785, 4022337510, 0, 0), (0, 1077936153, 3217031142, 0, 0), (0, 3225419801, 1069547494, 0, 0), (0, 4195225, 4290772070, 0, 0), (0, 4223001, 4290744294, 0, 0), (0, 4309017, 4290658278, 0, 0), (0, 4653081, 4290314214, 0, 0), (0, 6029337, 4288937958, 0, 0), (0, 29360153, 4265607142, 0, 0), (0, 1883242521, 2411724774, 0, 0), (0, 12585990, 4280284057, 0, 0), (0, 62914560, 4232052735, 0, 0), (0, 65011712, 4229955583, 0, 0), (0, 67107844, 4227859451, 0, 0), (0, 67107868, 4227859427, 0, 0), (0, 67107892, 4227859403, 0, 0), (0, 67107904, 4227859391, 0, 0), (0, 67107972, 4227859323, 0, 0), (0, 67108728, 4227858567, 0, 0), (0, 4194311, 125829120, 0, 0), (0, 4194313, 4290772982, 0, 0), (0, 4194569, 4290772726, 0, 0), (0, 4195081, 4290772214, 0, 0), (0, 4198409, 4290768886, 0, 0), (0, 4210697, 4290756598, 0, 0), (0, 4259849, 4290707446, 0, 0), (0, 4456457, 4290510838, 0, 0), (0, 5242889, 4289724406, 0, 0), (0, 7340041, 4287627254, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 20971529, 4273995766, 0, 0), (0, 272629769, 4022337526, 0, 0), (0, 1077936137, 3217031158, 0, 0), (0, 3225419785, 1069547510, 0, 0), (0, 4194697, 4290772598, 0, 0), (0, 4222985, 4290744310, 0, 0), (0, 4309001, 4290658294, 0, 0), (0, 4653065, 4290314230, 0, 0), (0, 6029321, 4288937974, 0, 0), (0, 29360137, 4265607158, 0, 0), (0, 1883242505, 2411724790, 0, 0), (0, 12585990, 4280284041, 0, 0), (0, 29360128, 4265607167, 0, 0), (0, 31457280, 4263510015, 0, 0), (0, 33553412, 4261413883, 0, 0), (0, 33553436, 4261413859, 0, 0), (0, 33553460, 4261413835, 0, 0), (0, 33553472, 4261413823, 0, 0), (0, 33553540, 4261413755, 0, 0), (0, 33554296, 4261412999, 0, 0), (0, 4194305, 4290772990, 0, 0), (0, 4194309, 4290772986, 0, 0), (0, 4194561, 4290772734, 0, 0), (0, 4194817, 4290772478, 0, 0), (0, 4195329, 4290771966, 0, 0), (0, 4198401, 4290768894, 0, 0), (0, 4210689, 4290756606, 0, 0), (0, 4259841, 4290707454, 0, 0), (0, 4456449, 4290510846, 0, 0), (0, 5242881, 4289724414, 0, 0), (0, 7340033, 4287627262, 0, 0), (0, 20971521, 4273995774, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 272629761, 4022337534, 0, 0), (0, 1077936129, 3217031166, 0, 0), (0, 3225419777, 1069547518, 0, 0), (0, 4201541, 4290765754, 0, 0), (0, 4194689, 4290772606, 0, 0), (0, 4222977, 4290744318, 0, 0), (0, 4308993, 4290658302, 0, 0), (0, 4653057, 4290314238, 0, 0), (0, 6029313, 4288937982, 0, 0), (0, 29360129, 4265607166, 0, 0), (0, 14680970, 4280286325, 0, 0), (0, 14680458, 4280286837, 0, 0), (0, 4201581, 4290765714, 0, 0), (0, 14680202, 4280287093, 0, 0), (0, 14680074, 4280287221, 0, 0), (0, 4194317, 4290772978, 0, 0), (0, 4195341, 4290771954, 0, 0), (0, 4201549, 4290765746, 0, 0), (0, 4201517, 4290765778, 0, 0), (0, 4194413, 4290772882, 0, 0), (2, 4, 4290765778, 146, 147), (2, 3, 4201549, 145, 148), (2, 3, 4195341, 144, 149), (2, 3, 4194317, 143, 150), (2, 1, 14680074, 142, 151), (2, 7, 14680202, 141, 152), (2, 4, 4290765714, 140, 153), (2, 8, 14680458, 139, 154), (2, 9, 14680970, 138, 155), (2, 0, 29360129, 137, 156), (2, 0, 6029313, 136, 157), (2, 0, 4653057, 135, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 4308993, 134, 159), (2, 0, 4222977, 133, 160), (2, 0, 4194689, 132, 161), (2, 0, 4201541, 131, 162), (2, 0, 3225419777, 130, 163), (2, 0, 1077936129, 129, 164), (2, 0, 272629761, 128, 165), (2, 0, 20971521, 127, 166), (2, 0, 7340033, 126, 167), (2, 0, 5242881, 125, 168), (2, 0, 4456449, 124, 169), (2, 0, 4259841, 123, 170), (2, 0, 4210689, 122, 171), (2, 0, 4198401, 121, 172), (2, 0, 4195329, 120, 173), (2, 0, 4194817, 119, 174), (2, 0, 4194561, 118, 175), (2, 0, 4194309, 117, 176), (2, 0, 4194305, 116, 177), (2, 24, 33554296, 115, 178), (2, 24, 33553540, 114, 179), (2, 24, 33553472, 113, 180), (2, 24, 33553460, 112, 181), (2, 24, 33553436, 111, 182), (2, 24, 33553412, 110, 183), (2, 24, 31457280, 109, 184), (2, 24, 29360128, 108, 185), (2, 3, 4280284041, 107, 186), (2, 3, 1883242505, 106, 187), (2, 3, 29360137, 105, 188), (2, 3, 6029321, 104, 189), (2, 3, 4653065, 103, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 4309001, 102, 191), (2, 3, 4222985, 101, 192), (2, 3, 4194697, 100, 193), (2, 3, 3225419785, 99, 194), (2, 3, 1077936137, 98, 195), (2, 3, 272629769, 97, 196), (2, 3, 20971529, 96, 197), (2, 3, 7340041, 95, 198), (2, 3, 5242889, 94, 199), (2, 3, 4456457, 93, 200), (2, 3, 4259849, 92, 201), (2, 3, 4210697, 91, 202), (2, 3, 4198409, 90, 203), (2, 3, 4195081, 89, 204), (2, 3, 4194569, 88, 205), (2, 3, 4194313, 87, 206), (2, 26, 125829120, 86, 207), (2, 25, 67108728, 85, 208), (2, 25, 67107972, 84, 209), (2, 25, 67107904, 83, 210), (2, 25, 67107892, 82, 211), (2, 25, 67107868, 81, 212), (2, 25, 67107844, 80, 213), (2, 25, 65011712, 79, 214), (2, 25, 62914560, 78, 215), (2, 4, 4280284057, 77, 216), (2, 4, 1883242521, 76, 217), (2, 4, 29360153, 75, 218), (2, 4, 6029337, 74, 219), (2, 4, 4653081, 73, 220), (2, 4, 4309017, 72, 221), (2, 4, 4223001, 71, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 4195225, 70, 223), (2, 4, 3225419801, 69, 224), (2, 4, 1077936153, 68, 225), (2, 4, 272629785, 67, 226), (2, 4, 20971545, 66, 227), (2, 4, 7340057, 65, 228), (2, 4, 5242905, 64, 229), (2, 4, 4456473, 63, 230), (2, 4, 4259865, 62, 231), (2, 4, 4210713, 61, 232), (2, 4, 4198425, 60, 233), (2, 4, 4195097, 59, 234), (2, 4, 4194585, 58, 235), (2, 4, 4194329, 57, 236), (2, 27, 260046848, 56, 237), (2, 5, 4280284089, 55, 238), (2, 5, 1883242553, 54, 239), (2, 5, 29360185, 53, 240), (2, 5, 6029369, 52, 241), (2, 5, 4653113, 51, 242), (2, 5, 4309049, 50, 243), (2, 5, 4223033, 49, 244), (2, 5, 4195257, 48, 245), (2, 5, 3225419833, 47, 246), (2, 5, 1077936185, 46, 247), (2, 5, 272629817, 45, 248), (2, 5, 20971577, 44, 249), (2, 5, 7340089, 43, 250), (2, 5, 5242937, 42, 251), (2, 5, 4456505, 41, 252), (2, 5, 4259897, 40, 253), (2, 5, 4210745, 39, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 4198457, 38, 255), (2, 5, 4195129, 37, 256), (2, 5, 4194617, 36, 257), (2, 5, 4194361, 35, 258), (2, 28, 528482304, 34, 259), (2, 2, 14680070, 33, 260), (2, 2, 4290765702, 32, 261), (2, 6, 4280284153, 31, 262), (2, 6, 1883242617, 30, 263), (2, 6, 29360249, 29, 264), (2, 6, 6029433, 28, 265), (2, 6, 4653177, 27, 266), (2, 6, 4309113, 26, 267), (2, 6, 4223097, 25, 268), (2, 6, 4195321, 24, 269), (2, 6, 3225419897, 23, 270), (2, 6, 1077936249, 22, 271), (2, 6, 272629881, 21, 272), (2, 6, 20971641, 20, 273), (2, 6, 7340153, 19, 274), (2, 6, 5243001, 18, 275), (2, 6, 4456569, 17, 276), (2, 6, 4259961, 16, 277), (2, 6, 4210809, 15, 278), (2, 6, 4198521, 14, 279), (2, 6, 4195193, 13, 280), (2, 6, 4194681, 12, 281), (2, 6, 4194425, 11, 282), (2, 29, 1065353216, 10, 283), (2, 30, 2139095040, 9, 284), (2, 31, 4286578688, 8, 285), (2, 1, 14680066, 7, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 4290772066, 6, 287), (2, 7, 14680194, 5, 288), (2, 7, 4290772194, 4, 289), (2, 8, 14680450, 3, 290), (2, 8, 4290772450, 2, 291), (2, 9, 14680962, 1, 292), (2, 9, 4290772962, 0, 293)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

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
private theorem cert_dom : checkD 149 294 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 32, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 149 294 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31249

theorem PEqualNP.Outside.L_lib_31249 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 10], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [0, 2], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 22 ∧ q 0 = 26 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31249.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
