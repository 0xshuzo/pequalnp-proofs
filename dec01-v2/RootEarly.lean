import Mathlib

namespace ParityTree.Six
abbrev Mask := BitVec 32
def pop (m : Mask) : Mask :=
  let a := m-((m >>> 1) &&& 1431655765)
  let b := (a &&& 858993459)+((a >>> 2) &&& 858993459)
  let c := (b+(b >>> 4)) &&& 252645135
  let e := c+(c >>> 8)
  (e+(e >>> 16)) &&& 63

def sw0 (r : Mask) : Mask := ((r &&& 1431655765) <<< 1) ||| ((r &&& 2863311530) >>> 1)
def sw1 (r : Mask) : Mask := ((r &&& 858993459) <<< 2) ||| ((r &&& 3435973836) >>> 2)
def sw2 (r : Mask) : Mask := ((r &&& 252645135) <<< 4) ||| ((r &&& 4042322160) >>> 4)
def sw3 (r : Mask) : Mask := ((r &&& 16711935) <<< 8) ||| ((r &&& 4278255360) >>> 8)
def sw4 (r : Mask) : Mask := ((r &&& 65535) <<< 16) ||| ((r &&& 4294901760) >>> 16)

def splitFits (r s : Mask) : Bool :=
  let dual01 := r &&& (sw0 r)
  let dual02 := r &&& (sw1 r)
  let dual03 := r &&& (sw2 r)
  let dual04 := r &&& (sw3 r)
  let dual05 := r &&& (sw4 r)
  let dual12 := r &&& (sw1 (sw0 r))
  let dual13 := r &&& (sw2 (sw0 r))
  let dual14 := r &&& (sw3 (sw0 r))
  let dual15 := r &&& (sw4 (sw0 r))
  let dual23 := r &&& (sw2 (sw1 r))
  let dual24 := r &&& (sw3 (sw1 r))
  let dual25 := r &&& (sw4 (sw1 r))
  let dual34 := r &&& (sw3 (sw2 r))
  let dual35 := r &&& (sw4 (sw2 r))
  let dual45 := r &&& (sw4 (sw3 r))
  (((((((s &&& 5) != 0 || (r &&& 1091834945) == 0 || (dual01 &&& 679641640) == 0) && (((s &&& 9) != 0 || (r &&& 679641640) == 0 || (dual01 &&& 1091834945) == 0) && ((s &&& 6) != 0 || (r &&& 339820820) == 0 || (dual01 &&& 2183669890) == 0))) && ((((s &&& 10) != 0 || (r &&& 2183669890) == 0 || (dual01 &&& 339820820) == 0) && ((s &&& 17) != 0 || (r &&& 554832417) == 0 || (dual02 &&& 1216644168) == 0)) && (((s &&& 33) != 0 || (r &&& 1216644168) == 0 || (dual02 &&& 554832417) == 0) && ((s &&& 18) != 0 || (r &&& 304161042) == 0 || (dual02 &&& 2219329668) == 0)))) && (((((s &&& 34) != 0 || (r &&& 2219329668) == 0 || (dual02 &&& 304161042) == 0) && ((s &&& 65) != 0 || (r &&& 151389705) == 0 || (dual03 &&& 1620086880) == 0)) && (((s &&& 129) != 0 || (r &&& 1620086880) == 0 || (dual03 &&& 151389705) == 0) && ((s &&& 66) != 0 || (r &&& 101255430) == 0 || (dual03 &&& 2422235280) == 0))) && ((((s &&& 130) != 0 || (r &&& 2422235280) == 0 || (dual03 &&& 101255430) == 0) && ((s &&& 257) != 0 || (r &&& 9830505) == 0 || (dual04 &&& 1761646080) == 0)) && (((s &&& 513) != 0 || (r &&& 1761646080) == 0 || (dual04 &&& 9830505) == 0) && ((s &&& 258) != 0 || (r &&& 6881430) == 0 || (dual04 &&& 2516609280) == 0))))) && (((((s &&& 514) != 0 || (r &&& 2516609280) == 0 || (dual04 &&& 6881430) == 0) && (((s &&& 1025) != 0 || (r &&& 38505) == 0 || (dual05 &&& 1771438080) == 0) && ((s &&& 2049) != 0 || (r &&& 1771438080) == 0 || (dual05 &&& 38505) == 0))) && ((((s &&& 1026) != 0 || (r &&& 27030) == 0 || (dual05 &&& 2523463680) == 0) && ((s &&& 2050) != 0 || (r &&& 2523463680) == 0 || (dual05 &&& 27030) == 0)) && (((s &&& 20) != 0 || (r &&& 286331153) == 0 || (dual12 &&& 1145324612) == 0) && ((s &&& 36) != 0 || (r &&& 1145324612) == 0 || (dual12 &&& 286331153) == 0)))) && (((((s &&& 24) != 0 || (r &&& 572662306) == 0 || (dual12 &&& 2290649224) == 0) && ((s &&& 40) != 0 || (r &&& 2290649224) == 0 || (dual12 &&& 572662306) == 0)) && (((s &&& 68) != 0 || (r &&& 84215045) == 0 || (dual13 &&& 1347440720) == 0) && ((s &&& 132) != 0 || (r &&& 1347440720) == 0 || (dual13 &&& 84215045) == 0))) && ((((s &&& 72) != 0 || (r &&& 168430090) == 0 || (dual13 &&& 2694881440) == 0) && ((s &&& 136) != 0 || (r &&& 2694881440) == 0 || (dual13 &&& 168430090) == 0)) && (((s &&& 260) != 0 || (r &&& 5570645) == 0 || (dual14 &&& 1426085120) == 0) && ((s &&& 516) != 0 || (r &&& 1426085120) == 0 || (dual14 &&& 5570645) == 0)))))) && ((((((s &&& 264) != 0 || (r &&& 11141290) == 0 || (dual14 &&& 2852170240) == 0) && (((s &&& 520) != 0 || (r &&& 2852170240) == 0 || (dual14 &&& 11141290) == 0) && ((s &&& 1028) != 0 || (r &&& 21845) == 0 || (dual15 &&& 1431633920) == 0))) && ((((s &&& 2052) != 0 || (r &&& 1431633920) == 0 || (dual15 &&& 21845) == 0) && ((s &&& 1032) != 0 || (r &&& 43690) == 0 || (dual15 &&& 2863267840) == 0)) && (((s &&& 2056) != 0 || (r &&& 2863267840) == 0 || (dual15 &&& 43690) == 0) && ((s &&& 80) != 0 || (r &&& 50529027) == 0 || (dual23 &&& 808464432) == 0)))) && (((((s &&& 144) != 0 || (r &&& 808464432) == 0 || (dual23 &&& 50529027) == 0) && ((s &&& 96) != 0 || (r &&& 202116108) == 0 || (dual23 &&& 3233857728) == 0)) && (((s &&& 160) != 0 || (r &&& 3233857728) == 0 || (dual23 &&& 202116108) == 0) && ((s &&& 272) != 0 || (r &&& 3342387) == 0 || (dual24 &&& 855651072) == 0))) && ((((s &&& 528) != 0 || (r &&& 855651072) == 0 || (dual24 &&& 3342387) == 0) && ((s &&& 288) != 0 || (r &&& 13369548) == 0 || (dual24 &&& 3422604288) == 0)) && (((s &&& 544) != 0 || (r &&& 3422604288) == 0 || (dual24 &&& 13369548) == 0) && ((s &&& 1040) != 0 || (r &&& 13107) == 0 || (dual25 &&& 858980352) == 0))))) && (((((s &&& 2064) != 0 || (r &&& 858980352) == 0 || (dual25 &&& 13107) == 0) && (((s &&& 1056) != 0 || (r &&& 52428) == 0 || (dual25 &&& 3435921408) == 0) && ((s &&& 2080) != 0 || (r &&& 3435921408) == 0 || (dual25 &&& 52428) == 0))) && ((((s &&& 320) != 0 || (r &&& 983055) == 0 || (dual34 &&& 251662080) == 0) && ((s &&& 576) != 0 || (r &&& 251662080) == 0 || (dual34 &&& 983055) == 0)) && (((s &&& 384) != 0 || (r &&& 15728880) == 0 || (dual34 &&& 4026593280) == 0) && ((s &&& 640) != 0 || (r &&& 4026593280) == 0 || (dual34 &&& 15728880) == 0)))) && (((((s &&& 1088) != 0 || (r &&& 3855) == 0 || (dual35 &&& 252641280) == 0) && ((s &&& 2112) != 0 || (r &&& 252641280) == 0 || (dual35 &&& 3855) == 0)) && (((s &&& 1152) != 0 || (r &&& 61680) == 0 || (dual35 &&& 4042260480) == 0) && ((s &&& 2176) != 0 || (r &&& 4042260480) == 0 || (dual35 &&& 61680) == 0))) && ((((s &&& 1280) != 0 || (r &&& 255) == 0 || (dual45 &&& 16711680) == 0) && ((s &&& 2304) != 0 || (r &&& 16711680) == 0 || (dual45 &&& 255) == 0)) && (((s &&& 1536) != 0 || (r &&& 65280) == 0 || (dual45 &&& 4278190080) == 0) && ((s &&& 2560) != 0 || (r &&& 4278190080) == 0 || (dual45 &&& 65280) == 0)))))))
def activeCount (r : Mask) : Mask :=
  (if r &&& 1771476585 = 0 then 0 else 1) + (if r &&& 2523490710 = 0 then 0 else 1) + (if r &&& 1431655765 = 0 then 0 else 1) + (if r &&& 2863311530 = 0 then 0 else 1) + (if r &&& 858993459 = 0 then 0 else 1) + (if r &&& 3435973836 = 0 then 0 else 1) + (if r &&& 252645135 = 0 then 0 else 1) + (if r &&& 4042322160 = 0 then 0 else 1) + (if r &&& 16711935 = 0 then 0 else 1) + (if r &&& 4278255360 = 0 then 0 else 1) + (if r &&& 65535 = 0 then 0 else 1) + (if r &&& 4294901760 = 0 then 0 else 1)

theorem exclude1 (r s : Mask) (w : pop r=1) (h : splitFits r s=true) : 3<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude2 (r s : Mask) (w : pop r=2) (h : splitFits r s=true) : 5<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude3 (r s : Mask) (w : pop r=3) (h : splitFits r s=true) : 6<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude4 (r s : Mask) (w : pop r=4) (h : splitFits r s=true) : 7<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude5 (r s : Mask) (w : pop r=5) (h : splitFits r s=true) : 8<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude6 (r s : Mask) (w : pop r=6) (h : splitFits r s=true) : 9<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude7 (r s : Mask) (w : pop r=7) (h : splitFits r s=true) : 10<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude8 (r s : Mask) (w : pop r=8) (h : splitFits r s=true) : 11<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
end ParityTree.Six
