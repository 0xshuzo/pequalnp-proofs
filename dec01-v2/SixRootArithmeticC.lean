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
theorem cap9 (r s : Mask) (h : splitFits r s=true) (n : pop (s &&& 4095)≤9) : pop r≤24 := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at n ⊢
  bv_decide (config := {timeout := 180})
theorem cap8 (r s : Mask) (h : splitFits r s=true) (n : pop (s &&& 4095)≤8) : pop r≤16 := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at n ⊢
  bv_decide (config := {timeout := 180})

theorem cap3 (r s : Mask) (h : splitFits r s=true) (n : pop (s &&& 4095)≤3) : pop r≤8 := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at n ⊢
  bv_decide (config := {timeout := 180})
theorem cap4 (r s : Mask) (h : splitFits r s=true) (n : pop (s &&& 4095)≤4) : pop r≤10 := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at n ⊢
  bv_decide (config := {timeout := 180})
theorem cap5 (r s : Mask) (h : splitFits r s=true) (n : pop (s &&& 4095)≤5) : pop r≤12 := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at n ⊢
  bv_decide (config := {timeout := 180})

def activeCount (r : Mask) : Mask :=
  (if r &&& 1771476585 = 0 then 0 else 1) + (if r &&& 2523490710 = 0 then 0 else 1) + (if r &&& 1431655765 = 0 then 0 else 1) + (if r &&& 2863311530 = 0 then 0 else 1) + (if r &&& 858993459 = 0 then 0 else 1) + (if r &&& 3435973836 = 0 then 0 else 1) + (if r &&& 252645135 = 0 then 0 else 1) + (if r &&& 4042322160 = 0 then 0 else 1) + (if r &&& 16711935 = 0 then 0 else 1) + (if r &&& 4278255360 = 0 then 0 else 1) + (if r &&& 65535 = 0 then 0 else 1) + (if r &&& 4294901760 = 0 then 0 else 1)


def freq (r : Mask) : Nat → Mask
  | 0 => pop (r &&& 2523490710)
  | 1 => pop (r &&& 2863311530)
  | 2 => pop (r &&& 3435973836)
  | 3 => pop (r &&& 4042322160)
  | 4 => pop (r &&& 4278255360)
  | 5 => pop (r &&& 4294901760)
  | _ => 0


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

theorem exclude9 (r s : Mask) (w : pop r=9) (h : splitFits r s=true) : 12<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude10 (r s : Mask) (w : pop r=10) (h : splitFits r s=true) : 14<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude11 (r s : Mask) (w : pop r=11) (h : splitFits r s=true) : 15<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude12 (r s : Mask) (w : pop r=12) (h : splitFits r s=true) : 16<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})
theorem exclude13 (r s : Mask) (w : pop r=13) (h : splitFits r s=true) : 17<activeCount r+pop (s &&& 4095) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold pop at w
  unfold activeCount pop
  bv_decide (config := {timeout := 180})

theorem profile14 (r s : Mask) (w : pop r=14) (h : splitFits r s=true) (cheap : activeCount r+pop (s &&& 4095)≤18) : (6≤freq r 0 ∧ freq r 0≤8) ∧ (6≤freq r 1 ∧ freq r 1≤8) ∧ (6≤freq r 2 ∧ freq r 2≤8) ∧ (6≤freq r 3 ∧ freq r 3≤8) ∧ (6≤freq r 4 ∧ freq r 4≤8) ∧ (6≤freq r 5 ∧ freq r 5≤8) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold activeCount pop at cheap
  unfold pop at w
  simp only [freq,pop]
  bv_decide (config := {timeout := 180})

theorem profile15 (r s : Mask) (w : pop r=15) (h : splitFits r s=true) (cheap : activeCount r+pop (s &&& 4095)≤18) : (7≤freq r 0 ∧ freq r 0≤8) ∧ (7≤freq r 1 ∧ freq r 1≤8) ∧ (7≤freq r 2 ∧ freq r 2≤8) ∧ (7≤freq r 3 ∧ freq r 3≤8) ∧ (7≤freq r 4 ∧ freq r 4≤8) ∧ (7≤freq r 5 ∧ freq r 5≤8) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold activeCount pop at cheap
  unfold pop at w
  simp only [freq,pop]
  bv_decide (config := {timeout := 180})

theorem profile16 (r s : Mask) (w : pop r=16) (h : splitFits r s=true) (cheap : activeCount r+pop (s &&& 4095)≤19) : 5≤(if freq r 0=8 then (1:Mask) else 0)+(if freq r 1=8 then (1:Mask) else 0)+(if freq r 2=8 then (1:Mask) else 0)+(if freq r 3=8 then (1:Mask) else 0)+(if freq r 4=8 then (1:Mask) else 0)+(if freq r 5=8 then (1:Mask) else 0) := by
  unfold splitFits at h
  simp only [sw0,sw1,sw2,sw3,sw4] at h
  unfold activeCount pop at cheap
  unfold pop at w
  simp only [freq,pop]
  bv_decide (config := {timeout := 180})

structure Plausible (r s : Mask) (l : Nat) : Prop where
  fit : splitFits r s=true
  area : 17*(pop r).toNat ≤ 15*l
  base : (activeCount r).toNat+(pop (s &&& 4095)).toNat ≤ l
  fifteen : pop r=15 → ((7 ≤ freq r 0 ∧ freq r 0 ≤ 8) ∧ (7 ≤ freq r 1 ∧ freq r 1 ≤ 8) ∧ (7 ≤ freq r 2 ∧ freq r 2 ≤ 8) ∧ (7 ≤ freq r 3 ∧ freq r 3 ≤ 8) ∧ (7 ≤ freq r 4 ∧ freq r 4 ≤ 8) ∧ (7 ≤ freq r 5 ∧ freq r 5 ≤ 8)) → 19 ≤ l
  sixteen : pop r=16 → (5 ≤ (if freq r 0=8 then (1:Mask) else 0)+(if freq r 1=8 then (1:Mask) else 0)+(if freq r 2=8 then (1:Mask) else 0)+(if freq r 3=8 then (1:Mask) else 0)+(if freq r 4=8 then (1:Mask) else 0)+(if freq r 5=8 then (1:Mask) else 0)) → 20 ≤ l
  eighteen : pop r=18 → ((8 ≤ freq r 0 ∧ freq r 0 ≤ 10) ∧ (8 ≤ freq r 1 ∧ freq r 1 ≤ 10) ∧ (8 ≤ freq r 2 ∧ freq r 2 ≤ 10) ∧ (8 ≤ freq r 3 ∧ freq r 3 ≤ 10) ∧ (8 ≤ freq r 4 ∧ freq r 4 ≤ 10) ∧ (8 ≤ freq r 5 ∧ freq r 5 ≤ 10)) → 22 ≤ l

private theorem farCount (r : Mask) : pop r + pop (~~~r) = 32 := by unfold pop; bv_decide
private theorem rangePop (r : Mask) : pop r ≤ 32 := by unfold pop; bv_decide
private theorem fullActive (r : Mask) (h : 16<pop r) : activeCount r=12 := by
  unfold pop at h; unfold activeCount; bv_decide
private theorem project14 (r : Mask) (p : (6 ≤ freq r 0 ∧ freq r 0 ≤ 8) ∧ (6 ≤ freq r 1 ∧ freq r 1 ≤ 8) ∧ (6 ≤ freq r 2 ∧ freq r 2 ≤ 8) ∧ (6 ≤ freq r 3 ∧ freq r 3 ≤ 8) ∧ (6 ≤ freq r 4 ∧ freq r 4 ≤ 8) ∧ (6 ≤ freq r 5 ∧ freq r 5 ≤ 8)) :
    activeCount r=12 ∧ ((8 ≤ freq (~~~r) 0 ∧ freq (~~~r) 0 ≤ 10) ∧ (8 ≤ freq (~~~r) 1 ∧ freq (~~~r) 1 ≤ 10) ∧ (8 ≤ freq (~~~r) 2 ∧ freq (~~~r) 2 ≤ 10) ∧ (8 ≤ freq (~~~r) 3 ∧ freq (~~~r) 3 ≤ 10) ∧ (8 ≤ freq (~~~r) 4 ∧ freq (~~~r) 4 ≤ 10) ∧ (8 ≤ freq (~~~r) 5 ∧ freq (~~~r) 5 ≤ 10)) := by
  simp only [freq,pop] at p; simp only [activeCount,freq,pop]; bv_decide

private theorem noWrap (r : Mask) : (pop r).toNat+(pop (~~~r)).toNat=32 := by
  have h := congrArg BitVec.toNat (farCount r)
  rw [BitVec.toNat_add] at h
  have a : (pop r).toNat ≤ 32 := rangePop r
  have b : (pop (~~~r)).toNat ≤ 32 := rangePop (~~~r)
  have ht : (pop r).toNat+(pop (~~~r)).toNat<2^32 := by omega
  rw [Nat.mod_eq_of_lt ht] at h
  exact h

private theorem splitMin (r s : Mask) (h : splitFits r s=true) (sz : (pop r).toNat>16) :
    9 ≤ (pop (s &&& 4095)).toNat := by
  by_contra! low
  have b : pop (s &&& 4095) ≤ 8 := show (pop (s &&& 4095)).toNat ≤ 8 by omega
  have u : (pop r).toNat ≤ 16 := cap8 r s h b
  omega

private theorem splitTen (r s : Mask) (h : splitFits r s=true) (sz : (pop r).toNat>24) :
    10 ≤ (pop (s &&& 4095)).toNat := by
  by_contra! low
  have b : pop (s &&& 4095) ≤ 9 := show (pop (s &&& 4095)).toNat ≤ 9 by omega
  have u : (pop r).toNat ≤ 24 := cap9 r s h b
  omega

private theorem affordable (r s : Mask) (l k : Nat) (h : Plausible r s l) (le : l ≤ k) :
    (activeCount r+pop (s &&& 4095)).toNat ≤ k := by
  rw [BitVec.toNat_add]; exact (Nat.mod_le _ _).trans (h.base.trans le)

/-- No pair of first-query subprotocols can meet the 39-leaf budget under these
    exact, independently checked arithmetic and finite-profile conditions. -/
theorem root_budget (r s t : Mask) (u v : Nat) (c : Plausible r s u)
    (d : Plausible (~~~r) t v) (nr : 0<(pop r).toNat) (small : (pop r).toNat ≤ 16)
    (tie : (pop r).toNat=16 → u ≤ v) : 40 ≤ u+v := by
  by_contra! short
  have total := noWrap r
  have areaD := d.area
  by_cases half : (pop r).toNat=16
  · have w : pop r=16 := BitVec.eq_of_toNat_eq half
    have h := tie half
    have price : activeCount r+pop (s &&& 4095) ≤ 19 := affordable r s u 19 c (by omega)
    have ans := c.sixteen w (profile16 r s w c.fit price)
    omega
  have over : 16<(pop (~~~r)).toNat := by omega
  have act : activeCount (~~~r)=12 := fullActive (~~~r) over
  have ba:=d.base
  rw [act] at ba
  change 12+(pop (t &&& 4095)).toNat ≤ v at ba
  have nin:=splitMin _ _ d.fit over
  have cases : (pop r).toNat=1 ∨ (pop r).toNat=2 ∨ (pop r).toNat=3 ∨ (pop r).toNat=4 ∨ (pop r).toNat=5 ∨ (pop r).toNat=6 ∨ (pop r).toNat=7 ∨ (pop r).toNat=8 ∨ (pop r).toNat=9 ∨ (pop r).toNat=10 ∨ (pop r).toNat=11 ∨ (pop r).toNat=12 ∨ (pop r).toNat=13 ∨ (pop r).toNat=14 ∨ (pop r).toNat=15 := by omega
  rcases cases with ne|ne|ne|ne|ne|ne|ne|ne|ne|ne|ne|ne|ne|ne|ne
  · have w : pop r=1 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 3 := affordable r s u 3 c (by omega)
    exact (not_lt_of_ge price) (exclude1 r s w c.fit)
  · have w : pop r=2 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 5 := affordable r s u 5 c (by omega)
    exact (not_lt_of_ge price) (exclude2 r s w c.fit)
  · have w : pop r=3 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 6 := affordable r s u 6 c (by omega)
    exact (not_lt_of_ge price) (exclude3 r s w c.fit)
  · have w : pop r=4 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 7 := affordable r s u 7 c (by omega)
    exact (not_lt_of_ge price) (exclude4 r s w c.fit)
  · have w : pop r=5 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 8 := affordable r s u 8 c (by omega)
    exact (not_lt_of_ge price) (exclude5 r s w c.fit)
  · have w : pop r=6 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 9 := affordable r s u 9 c (by omega)
    exact (not_lt_of_ge price) (exclude6 r s w c.fit)
  · have w : pop r=7 := BitVec.eq_of_toNat_eq ne
    have ten := splitTen _ _ d.fit (by omega)
    have price : activeCount r+pop (s &&& 4095) ≤ 10 := affordable r s u 10 c (by omega)
    exact (not_lt_of_ge price) (exclude7 r s w c.fit)
  · have w : pop r=8 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 11 := affordable r s u 11 c (by omega)
    exact (not_lt_of_ge price) (exclude8 r s w c.fit)
  · have w : pop r=9 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 12 := affordable r s u 12 c (by omega)
    exact (not_lt_of_ge price) (exclude9 r s w c.fit)
  · have w : pop r=10 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 14 := affordable r s u 14 c (by omega)
    exact (not_lt_of_ge price) (exclude10 r s w c.fit)
  · have w : pop r=11 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 15 := affordable r s u 15 c (by omega)
    exact (not_lt_of_ge price) (exclude11 r s w c.fit)
  · have w : pop r=12 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 16 := affordable r s u 16 c (by omega)
    exact (not_lt_of_ge price) (exclude12 r s w c.fit)
  · have w : pop r=13 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 17 := affordable r s u 17 c (by omega)
    exact (not_lt_of_ge price) (exclude13 r s w c.fit)
  · have w : pop r=14 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 18 := affordable r s u 18 c (by omega)
    obtain ⟨ac,fp⟩ := project14 r (profile14 r s w c.fit price)
    have fw : pop (~~~r)=18 := BitVec.eq_of_toNat_eq (by change (pop (~~~r)).toNat=18; omega)
    have fv:=d.eighteen fw fp
    have ba:=c.base
    rw [ac] at ba
    change 12+(pop (s &&& 4095)).toNat ≤ u at ba
    have cut : pop (s &&& 4095) ≤ 5 := show (pop (s &&& 4095)).toNat ≤ 5 by omega
    have a : (pop r).toNat ≤ 12 := cap5 _ _ c.fit cut
    omega
  · have w : pop r=15 := BitVec.eq_of_toNat_eq ne
    have price : activeCount r+pop (s &&& 4095) ≤ 18 := affordable r s u 18 c (by omega)
    have ans:=c.fifteen w (profile15 r s w c.fit price)
    omega
end ParityTree.Six
