import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace PEqualNP.Outside.L_meta_9755_aux.MajorityTwoB
abbrev X := BitVec 10
def rectangle (u v x : X) : Bool := ((u &&& x) != 0) && ((v &&& x) != 0)
def maj (a b c : Bool) : Bool := (a && b) || (c && (a || b))
def program (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 x : X) : Bool :=
  maj (rectangle a0 a1 x || rectangle a2 a3 x) (rectangle b0 b1 x || rectangle b2 b3 x) (rectangle c0 c1 x || rectangle c2 c3 x)
def graph (x : X) : Bool := ((x &&& 17) == 17) || ((x &&& 33) == 33) || ((x &&& 6) == 6) || ((x &&& 66) == 66) || ((x &&& 12) == 12) || ((x &&& 132) == 132) || ((x &&& 24) == 24) || ((x &&& 264) == 264) || ((x &&& 528) == 528) || ((x &&& 160) == 160) || ((x &&& 288) == 288) || ((x &&& 320) == 320) || ((x &&& 576) == 576) || ((x &&& 640) == 640)

abbrev R := X × X
abbrev A := R × R
def rr (r : R) (x : X) := rectangle r.1 r.2 x
def arm (a : A) (x : X) := rr a.1 x || rr a.2 x
def key (a : A) := a.1.1
def orderR (r : R) : R := if r.1 ≤ r.2 then r else (r.2,r.1)
def joinR (r s : R) : A := if r.1 ≤ s.1 then (r,s) else (s,r)
def normalize (a : A) := joinR (orderR a.1) (orderR a.2)
def Rgood (r : R) : Prop := r.1 ≤ r.2
def Agood (a : A) : Prop := Rgood a.1 ∧ Rgood a.2 ∧ a.1.1 ≤ a.2.1
private theorem flip (x y : X) (h : ¬ x ≤ y) : y ≤ x := by bv_decide
private theorem rg (r : R) : Rgood (orderR r) := by
  rcases r with ⟨u,v⟩
  by_cases h : u≤v
  · simpa [Rgood,orderR,h] using h
  · simpa [Rgood,orderR,h] using flip u v h
private theorem reval (r : R) (x : X) : rr (orderR r) x = rr r x := by
  rcases r with ⟨u,v⟩
  by_cases h : u≤v <;> simp [orderR,h,rr,rectangle,Bool.and_comm]
private theorem ag (a : A) : Agood (normalize a) := by
  unfold normalize joinR
  split
  next h => exact ⟨rg _,rg _,h⟩
  next h => exact ⟨rg _,rg _,flip _ _ h⟩
private theorem aeval (a : A) (x : X) : arm (normalize a) x = arm a x := by
  unfold normalize joinR
  split <;> simp [arm,reval,Bool.or_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ordered (a b c : A) (ga : Agood a) (gb : Agood b) (gc : Agood c)
    (ab : key a ≤ key b) (bc : key b ≤ key c)
    (h : ∀ x, maj (arm a x) (arm b x) (arm c x) = graph x) : False := by
  rcases a with ⟨⟨a0,a1⟩,⟨a2,a3⟩⟩
  rcases b with ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩
  rcases c with ⟨⟨c0,c1⟩,⟨c2,c3⟩⟩
  have h17 := h 17
  have h33 := h 33
  have h6 := h 6
  have h66 := h 66
  have h12 := h 12
  have h132 := h 132
  have h24 := h 24
  have h264 := h 264
  have h528 := h 528
  have h160 := h 160
  have h288 := h 288
  have h320 := h 320
  have h576 := h 576
  have h640 := h 640
  have h50 := h 50
  have h69 := h 69
  have h104 := h 104
  have h116 := h 116
  have h139 := h 139
  have h201 := h 201
  have h208 := h 208
  have h276 := h 276
  have h387 := h 387
  have h402 := h 402
  have h523 := h 523
  have h548 := h 548
  have h554 := h 554
  have h771 := h 771
  have h773 := h 773
  clear h
  simp only [Agood,Rgood,key,arm,rr,rectangle,maj,graph] at *
  bv_decide (config := {timeout := 180})

theorem obstruction (a b c : A) (h : ∀ x, maj (arm a x) (arm b x) (arm c x) = graph x) : False := by
  have habc (x : X) : maj (arm (normalize a) x) (arm (normalize b) x) (arm (normalize c) x) = graph x := by
    rw [aeval,aeval,aeval,←h x]
  have hacb (x : X) : maj (arm (normalize a) x) (arm (normalize c) x) (arm (normalize b) x) = graph x := by
    rw [aeval,aeval,aeval,←h x]
    generalize arm a x = va
    generalize arm b x = vb
    generalize arm c x = vc
    cases va <;> cases vb <;> cases vc <;> rfl
  have hbac (x : X) : maj (arm (normalize b) x) (arm (normalize a) x) (arm (normalize c) x) = graph x := by
    rw [aeval,aeval,aeval,←h x]
    generalize arm a x = va
    generalize arm b x = vb
    generalize arm c x = vc
    cases va <;> cases vb <;> cases vc <;> rfl
  have hbca (x : X) : maj (arm (normalize b) x) (arm (normalize c) x) (arm (normalize a) x) = graph x := by
    rw [aeval,aeval,aeval,←h x]
    generalize arm a x = va
    generalize arm b x = vb
    generalize arm c x = vc
    cases va <;> cases vb <;> cases vc <;> rfl
  have hcab (x : X) : maj (arm (normalize c) x) (arm (normalize a) x) (arm (normalize b) x) = graph x := by
    rw [aeval,aeval,aeval,←h x]
    generalize arm a x = va
    generalize arm b x = vb
    generalize arm c x = vc
    cases va <;> cases vb <;> cases vc <;> rfl
  have hcba (x : X) : maj (arm (normalize c) x) (arm (normalize b) x) (arm (normalize a) x) = graph x := by
    rw [aeval,aeval,aeval,←h x]
    generalize arm a x = va
    generalize arm b x = vb
    generalize arm c x = vc
    cases va <;> cases vb <;> cases vc <;> rfl
  by_cases ab : key (normalize a) ≤ key (normalize b)
  · by_cases bc : key (normalize b) ≤ key (normalize c)
    · exact ordered _ _ _ (ag a) (ag b) (ag c) ab bc habc
    · by_cases ac : key (normalize a) ≤ key (normalize c)
      · exact ordered _ _ _ (ag a) (ag c) (ag b) ac (flip _ _ bc) hacb
      · exact ordered _ _ _ (ag c) (ag a) (ag b) (flip _ _ ac) ab hcab
  · by_cases ac : key (normalize a) ≤ key (normalize c)
    · exact ordered _ _ _ (ag b) (ag a) (ag c) (flip _ _ ab) ac hbac
    · by_cases bc : key (normalize b) ≤ key (normalize c)
      · exact ordered _ _ _ (ag b) (ag c) (ag a) bc (flip _ _ ac) hbca
      · exact ordered _ _ _ (ag c) (ag b) (ag a) (flip _ _ bc) (flip _ _ ab) hcba
end PEqualNP.Outside.L_meta_9755_aux.MajorityTwoB
