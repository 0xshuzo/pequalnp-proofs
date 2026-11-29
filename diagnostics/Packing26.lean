import Mathlib
import PEqualNP.Defs
namespace JointPacking
open Finset
abbrev V := Fin 31
abbrev K := Fin 17
abbrev W := Fin 62
abbrev G := Fin 26
def rowTag (v : V) : W := ⟨v.val, by omega⟩
def colTag (v : V) : W := ⟨31 + v.val, by omega⟩
def blank (i j : V) := ((#[1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736] : Array Nat)[i.val]!).testBit j.val = false
def ar (k : K) (i : V) := ((#[1619034128, 281608487, 541068162, 205914684, 286791024, 134861416, 269559504, 304532228, 719340640, 2032474113, 76832834, 1077018888, 50364559, 688808961, 101328896, 86064262, 72618629] : Array Nat)[k.val]!).testBit i.val = true
def bc (k : K) (j : V) := ((#[76784259, 17376260, 1121452546, 136069152, 544211012, 1493303360, 304349313, 1140852772, 8946112, 2118400, 276908112, 1078339859, 34050056, 671124482, 406858424, 620757016, 8393769] : Array Nat)[k.val]!).testBit j.val = true
def active (g : G) (w : W) := ((#[576460752303423489, 281475043819520, 72057594038059008, 1099511627840, 70369012613120, 68727865344, 549755846656, 17592186045440, 18577350610386944, 2305843009213702144, 8796093022224, 2256202155163648, 144115188075855904, 288230376151712000, 4503599627370500, 274894684160, 2199056809984, 9663676416, 17716740096, 140737488357376, 9007199254757376, 34363932672, 642, 1118208, 137101312, 1190076338971607040] : Array Nat)[g.val]!).testBit w.val = true
def targetR (g : G) : V := ![0, 26, 17, 6, 28, 23, 15, 10, 19, 13, 4, 16, 5, 8, 2, 24, 25, 30, 29, 11, 14, 22, 7, 12, 27, 30] g
def targetC (g : G) : V := ![28, 17, 25, 9, 15, 5, 8, 13, 0, 30, 12, 1, 26, 27, 21, 7, 10, 2, 3, 16, 22, 4, 8, 15, 25, 24] g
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
def owner (w : W) : Nat := (#[0, 22, 14, 99, 10, 12, 3, 22, 13, 22, 7, 19, 23, 9, 20, 6, 23, 2, 24, 24, 23, 24, 21, 5, 15, 16, 1, 24, 4, 18, 17, 8, 11, 17, 18, 21, 5, 25, 15, 6, 3, 16, 11, 10, 7, 99, 4, 19, 1, 8, 25, 11, 14, 20, 8, 25, 2, 12, 13, 0, 25, 9] : Array Nat)[w.val]!
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem valid : ∀ g : G, blank (targetR g) (targetC g) ∧ ∀ k : K, prevent g k := by
  intro g; fin_cases g <;> decide +kernel
theorem own : ∀ g : G, ∀ w : W, active g w → owner w = g.val := by
  intro g; fin_cases g <;> decide +kernel

theorem physical (a b : K → V → Prop) (U : Finset W)
    (legal : ∀ k i j, a k i → b k j → blank i j)
    (cover : ∀ i j, blank i j → ∃ k, a k i ∧ b k j)
    (hr : ∀ k i, rowTag i ∉ U → (a k i ↔ ar k i))
    (hc : ∀ k j, colTag j ∉ U → (b k j ↔ bc k j)) : 26 ≤ U.card := by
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
  let f : G → ↥U := fun g => ⟨z g, (hz g).2⟩
  have inject : Function.Injective f := by
    intro g h eq
    have same : z g = z h := congrArg Subtype.val eq
    apply Fin.ext
    exact (own g (z g) (hz g).1).symm.trans (same.symm ▸ own h (z h) (hz h).1)
  simpa using Fintype.card_le_of_injective f inject
end JointPacking
