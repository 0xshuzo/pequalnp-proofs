import PEqualNP.Defs
import Std.Tactic.BVDecide
namespace PEqualNP.Outside.L_meta_9755_aux.CubeMeeting
abbrev X := BitVec 10
structure Six where
  a : X
  b : X
  c : X
  d : X
  e : X
  f : X
def contains (s : Six) (x : X) : Bool :=
  ((s.a &&& s.c &&& s.e) == x) ||
  ((s.a &&& s.c &&& s.f) == x) ||
  ((s.a &&& s.d &&& s.e) == x) ||
  ((s.a &&& s.d &&& s.f) == x) ||
  ((s.b &&& s.c &&& s.e) == x) ||
  ((s.b &&& s.c &&& s.f) == x) ||
  ((s.b &&& s.d &&& s.e) == x) ||
  ((s.b &&& s.d &&& s.f) == x)
def covers (s t : Six) : Bool :=
  (contains s 50 || contains t 50) &&
  (contains s 69 || contains t 69) &&
  (contains s 104 || contains t 104) &&
  (contains s 116 || contains t 116) &&
  (contains s 139 || contains t 139) &&
  (contains s 201 || contains t 201) &&
  (contains s 208 || contains t 208) &&
  (contains s 276 || contains t 276) &&
  (contains s 387 || contains t 387) &&
  (contains s 402 || contains t 402) &&
  (contains s 523 || contains t 523) &&
  (contains s 548 || contains t 548) &&
  (contains s 554 || contains t 554) &&
  (contains s 771 || contains t 771) &&
  (contains s 773 || contains t 773)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem obstruction (s t : Six) : covers s t = false := by
  rcases s with ⟨a,b,c,d,e,f⟩
  rcases t with ⟨g,h,i,j,k,l⟩
  simp only [covers,contains]
  bv_decide (config := {timeout := 240})

def fires (p n x : X) : Bool := ((p &&& x) != 0) || ((n &&& ~~~x) != 0)
def side (p n : Six) (x : X) : Bool :=
  (fires p.a n.a x && fires p.b n.b x) || (fires p.c n.c x && fires p.d n.d x) ||
    (fires p.e n.e x && fires p.f n.f x)
def invert (p : Six) : Six := ⟨~~~p.a,~~~p.b,~~~p.c,~~~p.d,~~~p.e,~~~p.f⟩
def bit (i : Fin 10) : X := 1 <<< i.val
def rises (f : X → Bool) (x : X) : Prop := ∀ i : Fin 10, x &&& bit i = 0 → f (x ||| bit i) = true
instance (f : X → Bool) (x : X) : Decidable (rises f x) := inferInstanceAs (Decidable (∀ i : Fin 10, x &&& bit i = 0 → f (x ||| bit i) = true))
def graph (x : X) : Bool := ((x &&& 17) == 17) || ((x &&& 33) == 33) || ((x &&& 6) == 6) || ((x &&& 66) == 66) || ((x &&& 12) == 12) || ((x &&& 132) == 132) || ((x &&& 24) == 24) || ((x &&& 264) == 264) || ((x &&& 528) == 528) || ((x &&& 160) == 160) || ((x &&& 288) == 288) || ((x &&& 320) == 320) || ((x &&& 576) == 576) || ((x &&& 640) == 640)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem collect (p n : Six) (m : X) (h : side p n m = false) (u : rises (side p n) m) :
    contains (invert p) m = true := by
  rcases p with ⟨pa,pb,pc,pd,pe,pf⟩
  rcases n with ⟨na,nb,nc,nd,ne,nf⟩
  have h0 := u 0
  have h1 := u 1
  have h2 := u 2
  have h3 := u 3
  have h4 := u 4
  have h5 := u 5
  have h6 := u 6
  have h7 := u 7
  have h8 := u 8
  have h9 := u 9
  clear u
  simp only [contains,invert,side,fires,bit] at *
  bv_decide (config := {timeout := 120})

theorem noSigned (p n q w : Six) : ¬ (∀ x, (side p n x && side q w x) = graph x) := by
  intro good
  have both : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true := by decide
  have left : ∀ a b : Bool, a = true → (a || b) = true := by decide
  have right : ∀ a b : Bool, b = true → (a || b) = true := by decide
  have atMask (m : X) (test : graph m = false ∧ rises graph m) :
      (contains (invert p) m || contains (invert q) m) = true := by
    have on (i : Fin 10) (h : m &&& bit i = 0) := (good (m ||| bit i)).trans (test.2 i h)
    have off := (good m).trans test.1
    cases h : side p n m with
    | false => exact left _ _ (collect p n m h (fun i hi => (both _ _ (on i hi)).1))
    | true =>
      have hr : side q w m = false := by simpa [h] using off
      exact right _ _ (collect q w m hr (fun i hi => (both _ _ (on i hi)).2))
  have h50 := atMask 50 (by decide +kernel)
  have h69 := atMask 69 (by decide +kernel)
  have h104 := atMask 104 (by decide +kernel)
  have h116 := atMask 116 (by decide +kernel)
  have h139 := atMask 139 (by decide +kernel)
  have h201 := atMask 201 (by decide +kernel)
  have h208 := atMask 208 (by decide +kernel)
  have h276 := atMask 276 (by decide +kernel)
  have h387 := atMask 387 (by decide +kernel)
  have h402 := atMask 402 (by decide +kernel)
  have h523 := atMask 523 (by decide +kernel)
  have h548 := atMask 548 (by decide +kernel)
  have h554 := atMask 554 (by decide +kernel)
  have h771 := atMask 771 (by decide +kernel)
  have h773 := atMask 773 (by decide +kernel)
  have hc : covers (invert p) (invert q) = true := by
    rw [covers,h50,h69,h104,h116,h139,h201,h208,h276,h387,h402,h523,h548,h554,h771,h773]
    rfl
  rw [obstruction] at hc
  contradiction

end PEqualNP.Outside.L_meta_9755_aux.CubeMeeting
