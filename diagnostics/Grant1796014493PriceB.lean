import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8528.Price
def small (z:Nat):Nat := if z≤2 then z else 0
def huge (z:Nat):Nat := if 7≤z then z else 0
def single (z:Nat):Nat := if z=1 then 1 else 0
def kst (a b q:Nat):Nat := (a*(a-1)+q*(q+1)*b)/(2*q)
def cap (a b:Nat):Nat := min (min (a*b) (min (5*a) (5*b))) (min (kst a b 1) (min (kst a b 2) (min (kst a b 3) (min (kst a b 4) (min (kst b a 1) (min (kst b a 2) (min (kst b a 3) (min (kst b a 4) (105)))))))))
def birth (a b x y:Nat):Nat := min (cap a b) (min (if x=1 then b else 105)
 (min (if y=1 then a else 105) (if x+y=2 then 1 else 105)))
def price (a b x y:Nat) : Bool :=
 decide (a+b>42 ∨ huge a+huge b>34 ∨ (x=1 ∧ a≠2) ∨ (y=1 ∧ b≠2) ∨
 160*birth a b x y+182*(small a+small b)+173*(single a+single b)+160*(x+y)
 ≤169*(a+b)+173*(huge a+huge b)+532)
def follows (a:Nat):Bool := (List.range 43).all fun b =>
 (List.range 2).all fun x => (List.range 2).all fun y=>price a b x y
set_option maxRecDepth 10000
theorem row0 : follows 0 = true := by decide +kernel
theorem row1 : follows 1 = true := by decide +kernel
theorem row2 : follows 2 = true := by decide +kernel
theorem row3 : follows 3 = true := by decide +kernel
theorem row4 : follows 4 = true := by decide +kernel
theorem row5 : follows 5 = true := by decide +kernel
theorem row6 : follows 6 = true := by decide +kernel
theorem row7 : follows 7 = true := by decide +kernel
theorem row8 : follows 8 = true := by decide +kernel
theorem row9 : follows 9 = true := by decide +kernel
theorem row10 : follows 10 = true := by decide +kernel
theorem row11 : follows 11 = true := by decide +kernel
theorem row12 : follows 12 = true := by decide +kernel
theorem row13 : follows 13 = true := by decide +kernel
theorem row14 : follows 14 = true := by decide +kernel
theorem row15 : follows 15 = true := by decide +kernel
theorem row16 : follows 16 = true := by decide +kernel
theorem row17 : follows 17 = true := by decide +kernel
theorem row18 : follows 18 = true := by decide +kernel
theorem row19 : follows 19 = true := by decide +kernel
theorem row20 : follows 20 = true := by decide +kernel
theorem row21 : follows 21 = true := by decide +kernel
theorem row22 : follows 22 = true := by decide +kernel
theorem row23 : follows 23 = true := by decide +kernel
theorem row24 : follows 24 = true := by decide +kernel
theorem row25 : follows 25 = true := by decide +kernel
theorem row26 : follows 26 = true := by decide +kernel
theorem row27 : follows 27 = true := by decide +kernel
theorem row28 : follows 28 = true := by decide +kernel
theorem row29 : follows 29 = true := by decide +kernel
theorem row30 : follows 30 = true := by decide +kernel
theorem row31 : follows 31 = true := by decide +kernel
theorem row32 : follows 32 = true := by decide +kernel
theorem row33 : follows 33 = true := by decide +kernel
theorem row34 : follows 34 = true := by decide +kernel
theorem row35 : follows 35 = true := by decide +kernel
theorem row36 : follows 36 = true := by decide +kernel
theorem row37 : follows 37 = true := by decide +kernel
theorem row38 : follows 38 = true := by decide +kernel
theorem row39 : follows 39 = true := by decide +kernel
theorem row40 : follows 40 = true := by decide +kernel
theorem row41 : follows 41 = true := by decide +kernel
theorem row42 : follows 42 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem physicalPrice (a b : Fin 43) (x y:Fin 2) (total:a.val+b.val≤42)
 (wide:huge a.val+huge b.val≤34) (mx:x.val=1 → a.val=2) (my:y.val=1 → b.val=2) :
 160*birth a.val b.val x.val y.val + 182*(small a.val+small b.val) +
 173*(single a.val+single b.val)+160*(x.val+y.val) ≤
 169*(a.val+b.val)+173*(huge a.val+huge b.val)+532 := by
 have h : follows a.val = true := by
  fin_cases a
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
 unfold follows at h
 have hb := List.all_eq_true.mp h b.val (List.mem_range.mpr b.isLt)
 have hx := List.all_eq_true.mp hb x.val (List.mem_range.mpr x.isLt)
 have hy := List.all_eq_true.mp hx y.val (List.mem_range.mpr y.isLt)
 unfold price at hy
 rw [decide_eq_true_eq] at hy
 rcases hy with h|h|⟨h,h'⟩|⟨h,h'⟩|h
 · omega
 · omega
 · exact (h' (mx h)).elim
 · exact (h' (my h)).elim
 · exact h

theorem aggregated (edge total sm singles big marks:Nat)
 (cover:105≤edge) (volume:total≤84) (forceSmall:42≤sm)
 (debt:big≤singles) (four:4≤marks)
 (pricing:160*edge+182*sm+173*singles+160*marks≤169*total+173*big+532*20):False := by omega
end PEqualNP.Outside.L_meta_8528.Price
