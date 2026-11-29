import Mathlib
import PEqualNP.Defs
namespace WeightedPacking
open Finset
abbrev V := Fin 31
abbrev K := Fin 17
abbrev W := Fin 62
abbrev G := Fin 79
def rowTag (v : V) : W := ⟨v.val, by omega⟩
def colTag (v : V) : W := ⟨31 + v.val, by omega⟩
def blank (i j : V) := ((#[1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736] : Array Nat)[i.val]!).testBit j.val = false
def ar (k : K) (i : V) := ((#[1619034128, 281608487, 541068162, 205914684, 286791024, 134861416, 269559504, 304532228, 719340640, 2032474113, 76832834, 1077018888, 50364559, 688808961, 101328896, 86064262, 72618629] : Array Nat)[k.val]!).testBit i.val = true
def bc (k : K) (j : V) := ((#[76784259, 17376260, 1121452546, 136069152, 544211012, 1493303360, 304349313, 1140852772, 8946112, 2118400, 276908112, 1078339859, 34050056, 671124482, 406858424, 620757016, 8393769] : Array Nat)[k.val]!).testBit j.val = true
def active (g : G) (w : W) := ((#[642, 642, 163848, 262150, 1118208, 1118208, 1118208, 3014656, 671089152, 2148007936, 9663676416, 9663676416, 9663676416, 17179869216, 17716740096, 17716740096, 34363932672, 34363932672, 34363932672, 68727865344, 68736253952, 68736253952, 274877906948, 274877906948, 274894684160, 549755814016, 549755846656, 549755846656, 1099511627840, 1099511627840, 1099511627840, 2199056809984, 2199056809984, 2199056809984, 8796093022224, 8796093022224, 8796093022224, 17592186045440, 17592186045440, 17592186045440, 70369012613120, 70369012613120, 70369012613120, 140737488357376, 140737488357376, 140737488357376, 281475043819520, 281475043819520, 281475043819520, 2256202155163648, 2256202155163648, 2814749769990144, 4503599627370504, 4503599635759104, 4503599635759104, 9007199254757376, 9007199254757376, 9007199254757376, 18018800850960384, 18577350610386944, 18577350610386944, 72057594038059008, 72057594172145664, 72057594172145664, 144115188075855880, 144115188075855904, 144115188075855904, 288230376151712000, 288230376151712000, 288230376151712000, 576460752303423489, 576460752303423489, 576460752303423489, 1190076338971607040, 1190076338971607040, 1190076338971607040, 2305843009213702144, 2305843009213702144, 2305843009213702144] : Array Nat)[g.val]!).testBit w.val = true
def targetR (g : G) : V := ![7, 7, 3, 2, 12, 12, 12, 17, 27, 19, 30, 30, 30, 5, 29, 29, 22, 22, 22, 23, 24, 24, 2, 2, 24, 7, 15, 15, 6, 6, 6, 25, 25, 25, 4, 4, 4, 10, 10, 10, 28, 28, 28, 11, 11, 11, 26, 26, 26, 16, 16, 14, 3, 23, 23, 14, 14, 14, 16, 19, 19, 17, 27, 27, 3, 5, 5, 8, 8, 8, 0, 0, 0, 30, 30, 30, 13, 13, 13] g
def targetC (g : G) : V := ![8, 8, 21, 7, 15, 15, 15, 25, 4, 0, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 12, 12, 12, 13, 13, 13, 15, 15, 15, 16, 16, 16, 17, 17, 17, 1, 1, 25, 21, 21, 21, 22, 22, 22, 1, 0, 0, 25, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 24, 24, 24, 30, 30, 30] g
instance (i j : V) : Decidable (blank i j) := by unfold blank; infer_instance
instance (k : K) (p : V) : Decidable (ar k p) := by unfold ar; infer_instance
instance (k : K) (p : V) : Decidable (bc k p) := by unfold bc; infer_instance
instance (g : G) (w : W) : Decidable (active g w) := by unfold active; infer_instance
def prevent (g : G) (k : K) : Prop :=
  (active g (rowTag (targetR g)) ∧ ¬ ar k (targetR g)) ∨
  (active g (colTag (targetC g)) ∧ ¬ bc k (targetC g)) ∨
  (∃ p : V, active g (rowTag p) ∧ ar k p ∧ ¬blank p (targetC g)) ∨
  (∃ q : V, active g (colTag q) ∧ bc k q ∧ ¬blank (targetR g) q)
instance (g : G) (k : K) : Decidable (prevent g k) := by unfold prevent; infer_instance
def owner (w : W) (z : Fin 3) : Nat :=
  if z = 0 then (#[70, 0, 3, 2, 34, 13, 28, 0, 67, 0, 37, 43, 4, 76, 55, 2, 4, 2, 3, 7, 4, 7, 16, 19, 20, 31, 46, 8, 40, 8, 10, 9, 49, 10, 13, 16, 19, 73, 22, 25, 28, 31, 49, 34, 37, 99, 40, 43, 46, 51, 73, 49, 52, 55, 58, 73, 61, 64, 67, 70, 73, 76] : Array Nat)[w.val]! else if z = 1 then (#[71, 1, 22, 52, 35, 65, 29, 1, 68, 1, 38, 44, 5, 77, 56, 26, 5, 7, 7, 9, 5, 51, 17, 53, 21, 32, 47, 62, 41, 14, 11, 59, 50, 11, 14, 17, 20, 74, 23, 26, 29, 32, 50, 35, 38, 99, 41, 44, 47, 59, 74, 50, 53, 56, 59, 74, 62, 65, 68, 71, 74, 77] : Array Nat)[w.val]! else (#[72, 3, 23, 64, 36, 66, 30, 25, 69, 8, 39, 45, 6, 78, 57, 27, 6, 61, 51, 51, 6, 99, 18, 54, 24, 33, 48, 63, 42, 15, 12, 60, 58, 12, 15, 18, 21, 75, 24, 27, 30, 33, 58, 36, 39, 99, 42, 45, 48, 60, 75, 51, 54, 57, 60, 75, 63, 66, 69, 72, 75, 78] : Array Nat)[w.val]!
def ticket (g : G) (w : W) : Fin 3 :=
  if owner w 0 = g.val then 0 else if owner w 1 = g.val then 1 else 2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem valid : ∀ g : G, blank (targetR g) (targetC g) ∧ ∀ k : K, prevent g k := by
  intro g; fin_cases g <;> decide +kernel
theorem own : ∀ g : G, ∀ w : W, active g w → owner w (ticket g w) = g.val := by
  intro g; fin_cases g <;> decide +kernel

theorem physical (a b : K → V → Prop) (U : Finset W)
    (legal : ∀ k i j, a k i → b k j → blank i j)
    (cover : ∀ i j, blank i j → ∃ k, a k i ∧ b k j)
    (hr : ∀ k i, rowTag i ∉ U → (a k i ↔ ar k i))
    (hc : ∀ k j, colTag j ∉ U → (b k j ↔ bc k j)) : 27 ≤ U.card := by
  classical
  have every (g : G) : ∃ w : W, active g w ∧ w ∈ U := by
    by_contra! none
    obtain ⟨k,ha,hb⟩ := cover _ _ (valid g).1
    rcases (valid g).2 k with ⟨f,n⟩ | ⟨f,n⟩ | ⟨p,f,hp,n⟩ | ⟨q,f,hq,n⟩
    · exact n ((hr k _ (none _ f)).mp ha)
    · exact n ((hc k _ (none _ f)).mp hb)
    · exact n (legal k _ _ ((hr k _ (none _ f)).mpr hp) hb)
    · exact n (legal k _ _ ha ((hc k _ (none _ f)).mpr hq))
  choose z hz using every
  let f : G → ↥U × Fin 3 := fun g => (⟨z g, (hz g).2⟩, ticket g (z g))
  have inject : Function.Injective f := by
    intro g h eq
    have same : z g = z h := congrArg (fun p : ↥U × Fin 3 => p.1.val) eq
    have color : ticket g (z g) = ticket h (z h) := congrArg Prod.snd eq
    have tab : owner (z g) (ticket g (z g)) = owner (z h) (ticket h (z h)) := congrArg₂ owner same color
    apply Fin.ext
    exact (own g (z g) (hz g).1).symm.trans (tab.trans (own h (z h) (hz h).1))
  have bound : 79 ≤ U.card * 3 := by simpa using Fintype.card_le_of_injective f inject
  omega
end WeightedPacking
