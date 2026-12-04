import PEqualNP.Defs
import Std.Tactic.BVDecide
namespace PEqualNP.Outside.L_meta_9755_aux.MuxEndgames
abbrev X := BitVec 10
def graph (x : X) : Bool := ((x &&& 17) == 17) || ((x &&& 33) == 33) || ((x &&& 6) == 6) || ((x &&& 66) == 66) || ((x &&& 12) == 12) || ((x &&& 132) == 132) || ((x &&& 24) == 24) || ((x &&& 264) == 264) || ((x &&& 528) == 528) || ((x &&& 160) == 160) || ((x &&& 288) == 288) || ((x &&& 320) == 320) || ((x &&& 576) == 576) || ((x &&& 640) == 640)
def x (i : Fin 8) : X := #[256,512,8,512,8,128,128,256][i.val]!
def y (i : Fin 8) : X := #[4,4,32,8,64,8,16,16][i.val]!
def z (i : Fin 8) : X := #[512,256,512,32,128,64,256,128][i.val]!
def w (i : Fin 8) : X := #[548,276,548,104,208,104,276,208][i.val]!

def head (i : Fin 8) (v : X) := ((v &&& x i) != 0) || (((v &&& y i) != 0) && ((v &&& z i) != 0))

/-- The selected word and its one-bit extension both enter the upper data arm
in each remaining crossing chart and require opposite outputs. -/
theorem crossing : ∀ i : Fin 8, head i (w i) = true ∧ head i ((w i) ||| (x i)) = true ∧
    graph (w i) = false ∧ graph ((w i) ||| (x i)) = true := by decide +kernel

/-- Deleting at least one of the proposed product pins preserves every true
word in those eight charts. Removing one of these pins leaves the singleton
selector pin untouched. -/
theorem positive_drop (i : Fin 8) (v : X) :
    graph v = true → (graph (v &&& ~~~(y i)) || graph (v &&& ~~~(z i))) = true := by
  fin_cases i <;> simp only [y,z] <;> simp [graph] <;> bv_decide

/-- When a common parent enters the last two data gates, the switched
output can be recomputed with at most four binary gates and free phases. -/
theorem shared_root (s p q r : Bool) :
    ((if s then (p && q) else (p && r)) = (p && (if s then q else r))) ∧
    ((if s then (p || q) else (p || r)) = (p || (if s then q else r))) ∧
    ((if s then (p && q) else (p || r)) = ((p && ((!s) || q)) || ((!s) && r))) := by
  cases s <;> cases p <;> cases q <;> cases r <;> decide

/-- Pull a sound selector product outside the whole decoder. The interior
can then replace that product by false and the OR selector by its raw pin. -/
theorem factor_sound (e x : Bool) (a b : Bool → Bool → Bool)
    (sound : e = true → (if x || e then b e (x || e) else a e (x || e)) = true) :
    (if x || e then b e (x || e) else a e (x || e)) =
      (e || (if x then b false x else a false x)) := by
  cases e <;> cases x <;> simp_all
theorem edge0 (v : X) : (v &&& 264) = 264 → graph v = true := by
  simp only [graph]
  bv_decide
theorem edge1 (v : X) : (v &&& 640) = 640 → graph v = true := by
  simp only [graph]
  bv_decide
theorem edge2 (v : X) : (v &&& 264) = 264 → graph v = true := by
  simp only [graph]
  bv_decide
theorem edge3 (v : X) : (v &&& 640) = 640 → graph v = true := by
  simp only [graph]
  bv_decide
end PEqualNP.Outside.L_meta_9755_aux.MuxEndgames
