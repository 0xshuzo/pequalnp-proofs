import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace PEqualNP.Outside.L_meta_9755_aux.SplitBounds
abbrev X := BitVec 10
structure Trio where
  a : X
  b : X
  c : X
  d : X
  e : X
  f : X
def term (a b x : X) : Bool := ((a &&& x) != 0) && ((b &&& x) != 0)
def side (s : Trio) (x : X) : Bool := term s.a s.b x || term s.c s.d x || term s.e s.f x
def positives (s : Trio) : Bool := side s 17 && side s 33 && side s 6 && side s 66 && side s 12 && side s 132 && side s 24 && side s 264 && side s 528 && side s 160 && side s 288 && side s 320 && side s 576 && side s 640
def cut0 (f : X → Bool) : Bool := f 50 || f 69 || f 116 || f 201 || f 276
private theorem cut0_sound (s : Trio) (h : positives s = true) : cut0 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut0,side,term] at h ⊢
  bv_decide
def cut1 (f : X → Bool) : Bool := f 50 || f 139 || f 208 || f 387
private theorem cut1_sound (s : Trio) (h : positives s = true) : cut1 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut1,side,term] at h ⊢
  bv_decide
def cut2 (f : X → Bool) : Bool := f 69 || f 139 || f 208 || f 387
private theorem cut2_sound (s : Trio) (h : positives s = true) : cut2 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut2,side,term] at h ⊢
  bv_decide
def cut3 (f : X → Bool) : Bool := f 50 || f 69 || f 104 || f 116 || f 402
private theorem cut3_sound (s : Trio) (h : positives s = true) : cut3 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut3,side,term] at h ⊢
  bv_decide
def cut4 (f : X → Bool) : Bool := f 50 || f 104 || f 139 || f 523
private theorem cut4_sound (s : Trio) (h : positives s = true) : cut4 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut4,side,term] at h ⊢
  bv_decide
def cut5 (f : X → Bool) : Bool := f 69 || f 139 || f 201 || f 276 || f 523
private theorem cut5_sound (s : Trio) (h : positives s = true) : cut5 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut5,side,term] at h ⊢
  bv_decide
def cut6 (f : X → Bool) : Bool := f 104 || f 201 || f 387 || f 523
private theorem cut6_sound (s : Trio) (h : positives s = true) : cut6 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut6,side,term] at h ⊢
  bv_decide
def cut7 (f : X → Bool) : Bool := f 116 || f 201 || f 387 || f 523
private theorem cut7_sound (s : Trio) (h : positives s = true) : cut7 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut7,side,term] at h ⊢
  bv_decide
def cut8 (f : X → Bool) : Bool := f 50 || f 139 || f 387 || f 402 || f 548
private theorem cut8_sound (s : Trio) (h : positives s = true) : cut8 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut8,side,term] at h ⊢
  bv_decide
def cut9 (f : X → Bool) : Bool := f 139 || f 201 || f 387 || f 402 || f 548
private theorem cut9_sound (s : Trio) (h : positives s = true) : cut9 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut9,side,term] at h ⊢
  bv_decide
def cut10 (f : X → Bool) : Bool := f 50 || f 69 || f 276 || f 523 || f 548
private theorem cut10_sound (s : Trio) (h : positives s = true) : cut10 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut10,side,term] at h ⊢
  bv_decide
def cut11 (f : X → Bool) : Bool := f 69 || f 104 || f 116 || f 208 || f 554
private theorem cut11_sound (s : Trio) (h : positives s = true) : cut11 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut11,side,term] at h ⊢
  bv_decide
def cut12 (f : X → Bool) : Bool := f 69 || f 104 || f 116 || f 402 || f 554
private theorem cut12_sound (s : Trio) (h : positives s = true) : cut12 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut12,side,term] at h ⊢
  bv_decide
def cut13 (f : X → Bool) : Bool := f 201 || f 387 || f 402 || f 554
private theorem cut13_sound (s : Trio) (h : positives s = true) : cut13 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut13,side,term] at h ⊢
  bv_decide
def cut14 (f : X → Bool) : Bool := f 139 || f 201 || f 276 || f 523 || f 554
private theorem cut14_sound (s : Trio) (h : positives s = true) : cut14 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut14,side,term] at h ⊢
  bv_decide
def cut15 (f : X → Bool) : Bool := f 201 || f 402 || f 523 || f 554
private theorem cut15_sound (s : Trio) (h : positives s = true) : cut15 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut15,side,term] at h ⊢
  bv_decide
def cut16 (f : X → Bool) : Bool := f 208 || f 276 || f 402 || f 523 || f 554
private theorem cut16_sound (s : Trio) (h : positives s = true) : cut16 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut16,side,term] at h ⊢
  bv_decide
def cut17 (f : X → Bool) : Bool := f 116 || f 387 || f 402 || f 523 || f 554
private theorem cut17_sound (s : Trio) (h : positives s = true) : cut17 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut17,side,term] at h ⊢
  bv_decide
def cut18 (f : X → Bool) : Bool := f 50 || f 116 || f 201 || f 548 || f 554
private theorem cut18_sound (s : Trio) (h : positives s = true) : cut18 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut18,side,term] at h ⊢
  bv_decide
def cut19 (f : X → Bool) : Bool := f 116 || f 208 || f 276 || f 548 || f 554
private theorem cut19_sound (s : Trio) (h : positives s = true) : cut19 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut19,side,term] at h ⊢
  bv_decide
def cut20 (f : X → Bool) : Bool := f 104 || f 201 || f 387 || f 548 || f 554
private theorem cut20_sound (s : Trio) (h : positives s = true) : cut20 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut20,side,term] at h ⊢
  bv_decide
def cut21 (f : X → Bool) : Bool := f 104 || f 116 || f 402 || f 548 || f 554
private theorem cut21_sound (s : Trio) (h : positives s = true) : cut21 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut21,side,term] at h ⊢
  bv_decide
def cut22 (f : X → Bool) : Bool := f 104 || f 387 || f 402 || f 548 || f 554
private theorem cut22_sound (s : Trio) (h : positives s = true) : cut22 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut22,side,term] at h ⊢
  bv_decide
def cut23 (f : X → Bool) : Bool := f 50 || f 69 || f 104 || f 276 || f 771
private theorem cut23_sound (s : Trio) (h : positives s = true) : cut23 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut23,side,term] at h ⊢
  bv_decide
def cut24 (f : X → Bool) : Bool := f 50 || f 276 || f 387 || f 771
private theorem cut24_sound (s : Trio) (h : positives s = true) : cut24 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut24,side,term] at h ⊢
  bv_decide
def cut25 (f : X → Bool) : Bool := f 116 || f 139 || f 402 || f 771
private theorem cut25_sound (s : Trio) (h : positives s = true) : cut25 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut25,side,term] at h ⊢
  bv_decide
def cut26 (f : X → Bool) : Bool := f 50 || f 201 || f 402 || f 771
private theorem cut26_sound (s : Trio) (h : positives s = true) : cut26 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut26,side,term] at h ⊢
  bv_decide
def cut27 (f : X → Bool) : Bool := f 139 || f 276 || f 402 || f 771
private theorem cut27_sound (s : Trio) (h : positives s = true) : cut27 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut27,side,term] at h ⊢
  bv_decide
def cut28 (f : X → Bool) : Bool := f 50 || f 523 || f 548 || f 771
private theorem cut28_sound (s : Trio) (h : positives s = true) : cut28 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut28,side,term] at h ⊢
  bv_decide
def cut29 (f : X → Bool) : Bool := f 69 || f 523 || f 548 || f 771
private theorem cut29_sound (s : Trio) (h : positives s = true) : cut29 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut29,side,term] at h ⊢
  bv_decide
def cut30 (f : X → Bool) : Bool := f 69 || f 139 || f 554 || f 771
private theorem cut30_sound (s : Trio) (h : positives s = true) : cut30 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut30,side,term] at h ⊢
  bv_decide
def cut31 (f : X → Bool) : Bool := f 104 || f 139 || f 554 || f 771
private theorem cut31_sound (s : Trio) (h : positives s = true) : cut31 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut31,side,term] at h ⊢
  bv_decide
def cut32 (f : X → Bool) : Bool := f 116 || f 139 || f 554 || f 771
private theorem cut32_sound (s : Trio) (h : positives s = true) : cut32 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut32,side,term] at h ⊢
  bv_decide
def cut33 (f : X → Bool) : Bool := f 50 || f 201 || f 554 || f 771
private theorem cut33_sound (s : Trio) (h : positives s = true) : cut33 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut33,side,term] at h ⊢
  bv_decide
def cut34 (f : X → Bool) : Bool := f 139 || f 208 || f 554 || f 771
private theorem cut34_sound (s : Trio) (h : positives s = true) : cut34 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut34,side,term] at h ⊢
  bv_decide
def cut35 (f : X → Bool) : Bool := f 50 || f 69 || f 104 || f 116 || f 773
private theorem cut35_sound (s : Trio) (h : positives s = true) : cut35 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut35,side,term] at h ⊢
  bv_decide
def cut36 (f : X → Bool) : Bool := f 50 || f 116 || f 201 || f 208 || f 773
private theorem cut36_sound (s : Trio) (h : positives s = true) : cut36 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut36,side,term] at h ⊢
  bv_decide
def cut37 (f : X → Bool) : Bool := f 104 || f 116 || f 208 || f 276 || f 773
private theorem cut37_sound (s : Trio) (h : positives s = true) : cut37 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut37,side,term] at h ⊢
  bv_decide
def cut38 (f : X → Bool) : Bool := f 104 || f 139 || f 201 || f 387 || f 773
private theorem cut38_sound (s : Trio) (h : positives s = true) : cut38 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut38,side,term] at h ⊢
  bv_decide
def cut39 (f : X → Bool) : Bool := f 50 || f 139 || f 402 || f 773
private theorem cut39_sound (s : Trio) (h : positives s = true) : cut39 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut39,side,term] at h ⊢
  bv_decide
def cut40 (f : X → Bool) : Bool := f 139 || f 201 || f 276 || f 523 || f 773
private theorem cut40_sound (s : Trio) (h : positives s = true) : cut40 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut40,side,term] at h ⊢
  bv_decide
def cut41 (f : X → Bool) : Bool := f 50 || f 387 || f 523 || f 773
private theorem cut41_sound (s : Trio) (h : positives s = true) : cut41 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut41,side,term] at h ⊢
  bv_decide
def cut42 (f : X → Bool) : Bool := f 116 || f 387 || f 523 || f 773
private theorem cut42_sound (s : Trio) (h : positives s = true) : cut42 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut42,side,term] at h ⊢
  bv_decide
def cut43 (f : X → Bool) : Bool := f 104 || f 208 || f 402 || f 523 || f 773
private theorem cut43_sound (s : Trio) (h : positives s = true) : cut43 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut43,side,term] at h ⊢
  bv_decide
def cut44 (f : X → Bool) : Bool := f 139 || f 201 || f 276 || f 548 || f 773
private theorem cut44_sound (s : Trio) (h : positives s = true) : cut44 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut44,side,term] at h ⊢
  bv_decide
def cut45 (f : X → Bool) : Bool := f 104 || f 201 || f 402 || f 548 || f 773
private theorem cut45_sound (s : Trio) (h : positives s = true) : cut45 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut45,side,term] at h ⊢
  bv_decide
def cut46 (f : X → Bool) : Bool := f 139 || f 201 || f 523 || f 548 || f 773
private theorem cut46_sound (s : Trio) (h : positives s = true) : cut46 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut46,side,term] at h ⊢
  bv_decide
def cut47 (f : X → Bool) : Bool := f 50 || f 139 || f 554 || f 773
private theorem cut47_sound (s : Trio) (h : positives s = true) : cut47 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut47,side,term] at h ⊢
  bv_decide
def cut48 (f : X → Bool) : Bool := f 69 || f 387 || f 554 || f 773
private theorem cut48_sound (s : Trio) (h : positives s = true) : cut48 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut48,side,term] at h ⊢
  bv_decide
def cut49 (f : X → Bool) : Bool := f 276 || f 387 || f 554 || f 773
private theorem cut49_sound (s : Trio) (h : positives s = true) : cut49 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut49,side,term] at h ⊢
  bv_decide
def cut50 (f : X → Bool) : Bool := f 50 || f 201 || f 402 || f 554 || f 773
private theorem cut50_sound (s : Trio) (h : positives s = true) : cut50 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut50,side,term] at h ⊢
  bv_decide
def cut51 (f : X → Bool) : Bool := f 402 || f 523 || f 554 || f 773
private theorem cut51_sound (s : Trio) (h : positives s = true) : cut51 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut51,side,term] at h ⊢
  bv_decide
def cut52 (f : X → Bool) : Bool := f 116 || f 139 || f 201 || f 771 || f 773
private theorem cut52_sound (s : Trio) (h : positives s = true) : cut52 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut52,side,term] at h ⊢
  bv_decide
def cut53 (f : X → Bool) : Bool := f 104 || f 201 || f 208 || f 771 || f 773
private theorem cut53_sound (s : Trio) (h : positives s = true) : cut53 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut53,side,term] at h ⊢
  bv_decide
def cut54 (f : X → Bool) : Bool := f 104 || f 276 || f 387 || f 771 || f 773
private theorem cut54_sound (s : Trio) (h : positives s = true) : cut54 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut54,side,term] at h ⊢
  bv_decide
def cut55 (f : X → Bool) : Bool := f 201 || f 402 || f 771 || f 773
private theorem cut55_sound (s : Trio) (h : positives s = true) : cut55 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut55,side,term] at h ⊢
  bv_decide
def cut56 (f : X → Bool) : Bool := f 69 || f 387 || f 548 || f 771 || f 773
private theorem cut56_sound (s : Trio) (h : positives s = true) : cut56 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut56,side,term] at h ⊢
  bv_decide
def cut57 (f : X → Bool) : Bool := f 208 || f 523 || f 548 || f 771 || f 773
private theorem cut57_sound (s : Trio) (h : positives s = true) : cut57 (side s) = true := by
  rcases s with ⟨a,b,c,d,e,f⟩
  simp only [positives,cut57,side,term] at h ⊢
  bv_decide
private theorem meeting (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 : Bool)
    (lh0 : (l0 || l1 || l3 || l5 || l7) = true)
    (rh0 : (r0 || r1 || r3 || r5 || r7) = true)
    (lh1 : (l0 || l4 || l6 || l8) = true)
    (rh1 : (r0 || r4 || r6 || r8) = true)
    (lh2 : (l1 || l4 || l6 || l8) = true)
    (rh2 : (r1 || r4 || r6 || r8) = true)
    (lh3 : (l0 || l1 || l2 || l3 || l9) = true)
    (rh3 : (r0 || r1 || r2 || r3 || r9) = true)
    (lh4 : (l0 || l2 || l4 || l10) = true)
    (rh4 : (r0 || r2 || r4 || r10) = true)
    (lh5 : (l1 || l4 || l5 || l7 || l10) = true)
    (rh5 : (r1 || r4 || r5 || r7 || r10) = true)
    (lh6 : (l2 || l5 || l8 || l10) = true)
    (rh6 : (r2 || r5 || r8 || r10) = true)
    (lh7 : (l3 || l5 || l8 || l10) = true)
    (rh7 : (r3 || r5 || r8 || r10) = true)
    (lh8 : (l0 || l4 || l8 || l9 || l11) = true)
    (rh8 : (r0 || r4 || r8 || r9 || r11) = true)
    (lh9 : (l4 || l5 || l8 || l9 || l11) = true)
    (rh9 : (r4 || r5 || r8 || r9 || r11) = true)
    (lh10 : (l0 || l1 || l7 || l10 || l11) = true)
    (rh10 : (r0 || r1 || r7 || r10 || r11) = true)
    (lh11 : (l1 || l2 || l3 || l6 || l12) = true)
    (rh11 : (r1 || r2 || r3 || r6 || r12) = true)
    (lh12 : (l1 || l2 || l3 || l9 || l12) = true)
    (rh12 : (r1 || r2 || r3 || r9 || r12) = true)
    (lh13 : (l5 || l8 || l9 || l12) = true)
    (rh13 : (r5 || r8 || r9 || r12) = true)
    (lh14 : (l4 || l5 || l7 || l10 || l12) = true)
    (rh14 : (r4 || r5 || r7 || r10 || r12) = true)
    (lh15 : (l5 || l9 || l10 || l12) = true)
    (rh15 : (r5 || r9 || r10 || r12) = true)
    (lh16 : (l6 || l7 || l9 || l10 || l12) = true)
    (rh16 : (r6 || r7 || r9 || r10 || r12) = true)
    (lh17 : (l3 || l8 || l9 || l10 || l12) = true)
    (rh17 : (r3 || r8 || r9 || r10 || r12) = true)
    (lh18 : (l0 || l3 || l5 || l11 || l12) = true)
    (rh18 : (r0 || r3 || r5 || r11 || r12) = true)
    (lh19 : (l3 || l6 || l7 || l11 || l12) = true)
    (rh19 : (r3 || r6 || r7 || r11 || r12) = true)
    (lh20 : (l2 || l5 || l8 || l11 || l12) = true)
    (rh20 : (r2 || r5 || r8 || r11 || r12) = true)
    (lh21 : (l2 || l3 || l9 || l11 || l12) = true)
    (rh21 : (r2 || r3 || r9 || r11 || r12) = true)
    (lh22 : (l2 || l8 || l9 || l11 || l12) = true)
    (rh22 : (r2 || r8 || r9 || r11 || r12) = true)
    (lh23 : (l0 || l1 || l2 || l7 || l13) = true)
    (rh23 : (r0 || r1 || r2 || r7 || r13) = true)
    (lh24 : (l0 || l7 || l8 || l13) = true)
    (rh24 : (r0 || r7 || r8 || r13) = true)
    (lh25 : (l3 || l4 || l9 || l13) = true)
    (rh25 : (r3 || r4 || r9 || r13) = true)
    (lh26 : (l0 || l5 || l9 || l13) = true)
    (rh26 : (r0 || r5 || r9 || r13) = true)
    (lh27 : (l4 || l7 || l9 || l13) = true)
    (rh27 : (r4 || r7 || r9 || r13) = true)
    (lh28 : (l0 || l10 || l11 || l13) = true)
    (rh28 : (r0 || r10 || r11 || r13) = true)
    (lh29 : (l1 || l10 || l11 || l13) = true)
    (rh29 : (r1 || r10 || r11 || r13) = true)
    (lh30 : (l1 || l4 || l12 || l13) = true)
    (rh30 : (r1 || r4 || r12 || r13) = true)
    (lh31 : (l2 || l4 || l12 || l13) = true)
    (rh31 : (r2 || r4 || r12 || r13) = true)
    (lh32 : (l3 || l4 || l12 || l13) = true)
    (rh32 : (r3 || r4 || r12 || r13) = true)
    (lh33 : (l0 || l5 || l12 || l13) = true)
    (rh33 : (r0 || r5 || r12 || r13) = true)
    (lh34 : (l4 || l6 || l12 || l13) = true)
    (rh34 : (r4 || r6 || r12 || r13) = true)
    (lh35 : (l0 || l1 || l2 || l3 || l14) = true)
    (rh35 : (r0 || r1 || r2 || r3 || r14) = true)
    (lh36 : (l0 || l3 || l5 || l6 || l14) = true)
    (rh36 : (r0 || r3 || r5 || r6 || r14) = true)
    (lh37 : (l2 || l3 || l6 || l7 || l14) = true)
    (rh37 : (r2 || r3 || r6 || r7 || r14) = true)
    (lh38 : (l2 || l4 || l5 || l8 || l14) = true)
    (rh38 : (r2 || r4 || r5 || r8 || r14) = true)
    (lh39 : (l0 || l4 || l9 || l14) = true)
    (rh39 : (r0 || r4 || r9 || r14) = true)
    (lh40 : (l4 || l5 || l7 || l10 || l14) = true)
    (rh40 : (r4 || r5 || r7 || r10 || r14) = true)
    (lh41 : (l0 || l8 || l10 || l14) = true)
    (rh41 : (r0 || r8 || r10 || r14) = true)
    (lh42 : (l3 || l8 || l10 || l14) = true)
    (rh42 : (r3 || r8 || r10 || r14) = true)
    (lh43 : (l2 || l6 || l9 || l10 || l14) = true)
    (rh43 : (r2 || r6 || r9 || r10 || r14) = true)
    (lh44 : (l4 || l5 || l7 || l11 || l14) = true)
    (rh44 : (r4 || r5 || r7 || r11 || r14) = true)
    (lh45 : (l2 || l5 || l9 || l11 || l14) = true)
    (rh45 : (r2 || r5 || r9 || r11 || r14) = true)
    (lh46 : (l4 || l5 || l10 || l11 || l14) = true)
    (rh46 : (r4 || r5 || r10 || r11 || r14) = true)
    (lh47 : (l0 || l4 || l12 || l14) = true)
    (rh47 : (r0 || r4 || r12 || r14) = true)
    (lh48 : (l1 || l8 || l12 || l14) = true)
    (rh48 : (r1 || r8 || r12 || r14) = true)
    (lh49 : (l7 || l8 || l12 || l14) = true)
    (rh49 : (r7 || r8 || r12 || r14) = true)
    (lh50 : (l0 || l5 || l9 || l12 || l14) = true)
    (rh50 : (r0 || r5 || r9 || r12 || r14) = true)
    (lh51 : (l9 || l10 || l12 || l14) = true)
    (rh51 : (r9 || r10 || r12 || r14) = true)
    (lh52 : (l3 || l4 || l5 || l13 || l14) = true)
    (rh52 : (r3 || r4 || r5 || r13 || r14) = true)
    (lh53 : (l2 || l5 || l6 || l13 || l14) = true)
    (rh53 : (r2 || r5 || r6 || r13 || r14) = true)
    (lh54 : (l2 || l7 || l8 || l13 || l14) = true)
    (rh54 : (r2 || r7 || r8 || r13 || r14) = true)
    (lh55 : (l5 || l9 || l13 || l14) = true)
    (rh55 : (r5 || r9 || r13 || r14) = true)
    (lh56 : (l1 || l8 || l11 || l13 || l14) = true)
    (rh56 : (r1 || r8 || r11 || r13 || r14) = true)
    (lh57 : (l6 || l10 || l11 || l13 || l14) = true)
    (rh57 : (r6 || r10 || r11 || r13 || r14) = true)
    : ((l0 && r0) || (l1 && r1) || (l2 && r2) || (l3 && r3) || (l4 && r4) || (l5 && r5) || (l6 && r6) || (l7 && r7) || (l8 && r8) || (l9 && r9) || (l10 && r10) || (l11 && r11) || (l12 && r12) || (l13 && r13) || (l14 && r14)) = true := by
  bv_decide
theorem obstruction (u v : Trio) (hu : positives u = true) (hv : positives v = true) :
    ((side u 50 && side v 50) || (side u 69 && side v 69) || (side u 104 && side v 104) || (side u 116 && side v 116) || (side u 139 && side v 139) || (side u 201 && side v 201) || (side u 208 && side v 208) || (side u 276 && side v 276) || (side u 387 && side v 387) || (side u 402 && side v 402) || (side u 523 && side v 523) || (side u 548 && side v 548) || (side u 554 && side v 554) || (side u 771 && side v 771) || (side u 773 && side v 773)) = true := by
  exact meeting
    (side u 50) (side u 69) (side u 104) (side u 116) (side u 139) (side u 201) (side u 208) (side u 276) (side u 387) (side u 402) (side u 523) (side u 548) (side u 554) (side u 771) (side u 773)
    (side v 50) (side v 69) (side v 104) (side v 116) (side v 139) (side v 201) (side v 208) (side v 276) (side v 387) (side v 402) (side v 523) (side v 548) (side v 554) (side v 771) (side v 773)
    (cut0_sound u hu) (cut0_sound v hv)
    (cut1_sound u hu) (cut1_sound v hv)
    (cut2_sound u hu) (cut2_sound v hv)
    (cut3_sound u hu) (cut3_sound v hv)
    (cut4_sound u hu) (cut4_sound v hv)
    (cut5_sound u hu) (cut5_sound v hv)
    (cut6_sound u hu) (cut6_sound v hv)
    (cut7_sound u hu) (cut7_sound v hv)
    (cut8_sound u hu) (cut8_sound v hv)
    (cut9_sound u hu) (cut9_sound v hv)
    (cut10_sound u hu) (cut10_sound v hv)
    (cut11_sound u hu) (cut11_sound v hv)
    (cut12_sound u hu) (cut12_sound v hv)
    (cut13_sound u hu) (cut13_sound v hv)
    (cut14_sound u hu) (cut14_sound v hv)
    (cut15_sound u hu) (cut15_sound v hv)
    (cut16_sound u hu) (cut16_sound v hv)
    (cut17_sound u hu) (cut17_sound v hv)
    (cut18_sound u hu) (cut18_sound v hv)
    (cut19_sound u hu) (cut19_sound v hv)
    (cut20_sound u hu) (cut20_sound v hv)
    (cut21_sound u hu) (cut21_sound v hv)
    (cut22_sound u hu) (cut22_sound v hv)
    (cut23_sound u hu) (cut23_sound v hv)
    (cut24_sound u hu) (cut24_sound v hv)
    (cut25_sound u hu) (cut25_sound v hv)
    (cut26_sound u hu) (cut26_sound v hv)
    (cut27_sound u hu) (cut27_sound v hv)
    (cut28_sound u hu) (cut28_sound v hv)
    (cut29_sound u hu) (cut29_sound v hv)
    (cut30_sound u hu) (cut30_sound v hv)
    (cut31_sound u hu) (cut31_sound v hv)
    (cut32_sound u hu) (cut32_sound v hv)
    (cut33_sound u hu) (cut33_sound v hv)
    (cut34_sound u hu) (cut34_sound v hv)
    (cut35_sound u hu) (cut35_sound v hv)
    (cut36_sound u hu) (cut36_sound v hv)
    (cut37_sound u hu) (cut37_sound v hv)
    (cut38_sound u hu) (cut38_sound v hv)
    (cut39_sound u hu) (cut39_sound v hv)
    (cut40_sound u hu) (cut40_sound v hv)
    (cut41_sound u hu) (cut41_sound v hv)
    (cut42_sound u hu) (cut42_sound v hv)
    (cut43_sound u hu) (cut43_sound v hv)
    (cut44_sound u hu) (cut44_sound v hv)
    (cut45_sound u hu) (cut45_sound v hv)
    (cut46_sound u hu) (cut46_sound v hv)
    (cut47_sound u hu) (cut47_sound v hv)
    (cut48_sound u hu) (cut48_sound v hv)
    (cut49_sound u hu) (cut49_sound v hv)
    (cut50_sound u hu) (cut50_sound v hv)
    (cut51_sound u hu) (cut51_sound v hv)
    (cut52_sound u hu) (cut52_sound v hv)
    (cut53_sound u hu) (cut53_sound v hv)
    (cut54_sound u hu) (cut54_sound v hv)
    (cut55_sound u hu) (cut55_sound v hv)
    (cut56_sound u hu) (cut56_sound v hv)
    (cut57_sound u hu) (cut57_sound v hv)
end PEqualNP.Outside.L_meta_9755_aux.SplitBounds
