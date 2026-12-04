import PEqualNP.Defs
namespace Extension163
abbrev W := BitVec 4
structure Skeleton where
  gates : List Nat
  pos : Nat
  neg : Nat
def a (g : Nat) := g/64
def b (g : Nat) := g%32
def runGate (g : Nat) (x y : W) := if (g/32)%2=1 then x ||| y else x &&& y
def initial : Array W := #[1,2,4,0,0,0]
def ports (s : Skeleton) : List Nat :=
  (s.gates.flatMap (fun g => [a g,b g]))++[s.pos,s.neg]
def subsets (qs : List Nat) : List Nat :=
  qs.foldl (fun (ms : List Nat) j => ms ++ ms.map (fun x => x+2^j)) [0]
def choices (s : Skeleton) : List Nat :=
  (List.range (6+s.gates.length)).flatMap fun w =>
    subsets ((List.range (ports s).length).filter fun j => (ports s).getD j 0 == w)
def switched (w : Array W) (u j mask : Nat) (extra : W) :=
  if mask.testBit j then w[u]! ||| extra else w[u]!
def values (s : Skeleton) (mask : Nat) (extra : W) : Array W := Id.run do
  let mut w := initial
  let mut k:=0
  for g in s.gates do
    let x := switched w (a g) (2*k) mask extra
    let y := switched w (b g) (2*k+1) mask extra
    w:=w.push (runGate g x y)
    k:=k+1
  return w
def emitted (s : Skeleton) (mask : Nat) (extra : W) :=
  let w:=values s mask extra
  (switched w s.pos (2*s.gates.length) mask extra, switched w s.neg (2*s.gates.length+1) mask extra)
def check (s : Skeleton) : Bool :=
  let masks:=choices s
  (masks.all fun m => masks.all fun k => emitted s (m ||| k) 15 != (7,0)) &&
  (masks.all fun m => (values s 0 0).toList.all fun x => emitted s m x != (7,0))
theorem two (s : Skeleton) (h : check s=true) (p q : Nat) (hp : p∈choices s) (hq : q∈choices s) :
    emitted s (p ||| q) 15 ≠ (7,0) := by
  simpa only [bne_iff_ne] using List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 p hp) q hq
theorem splice (s : Skeleton) (h : check s=true) (p : Nat) (x : W) (hp : p∈choices s) (hx : x∈(values s 0 0).toList) :
    emitted s p x ≠ (7,0) := by
  simpa only [bne_iff_ne] using List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 p hp) x hx
def core0 : Skeleton := ⟨[3, 68, 102, 35, 296, 133, 165, 588, 493, 620, 655, 1067],14,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked0 : check core0=true := by decide +kernel
def core1 : Skeleton := ⟨[3, 102, 263, 35, 295, 133, 165, 588, 557, 620, 655, 1067],14,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked1 : check core1=true := by decide +kernel
def core2 : Skeleton := ⟨[3, 68, 102, 35, 296, 133, 683, 165, 589, 494, 621, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked2 : check core2=true := by decide +kernel
def core3 : Skeleton := ⟨[3, 102, 263, 35, 295, 133, 683, 165, 589, 558, 621, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked3 : check core3=true := by decide +kernel
def core4 : Skeleton := ⟨[3, 68, 102, 35, 133, 554, 299, 165, 589, 494, 621, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked4 : check core4=true := by decide +kernel
def core5 : Skeleton := ⟨[3, 102, 263, 35, 133, 490, 299, 165, 589, 558, 621, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked5 : check core5=true := by decide +kernel
def core6 : Skeleton := ⟨[3, 102, 35, 133, 489, 266, 298, 165, 525, 750, 557, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked6 : check core6=true := by decide +kernel
def core7 : Skeleton := ⟨[3, 68, 102, 35, 133, 298, 555, 165, 589, 494, 621, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked7 : check core7=true := by decide +kernel
def core8 : Skeleton := ⟨[3, 102, 35, 133, 297, 74, 490, 165, 525, 750, 557, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked8 : check core8=true := by decide +kernel
def core9 : Skeleton := ⟨[3, 102, 263, 35, 133, 298, 491, 165, 589, 558, 621, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked9 : check core9=true := by decide +kernel
def core10 : Skeleton := ⟨[3, 102, 35, 133, 297, 458, 490, 165, 525, 750, 557, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked10 : check core10=true := by decide +kernel
def core11 : Skeleton := ⟨[3, 68, 35, 294, 105, 133, 165, 524, 493, 556, 655, 1067],14,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked11 : check core11=true := by decide +kernel
def core12 : Skeleton := ⟨[3, 35, 294, 72, 104, 133, 165, 460, 621, 492, 655, 1067],14,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked12 : check core12=true := by decide +kernel
def core13 : Skeleton := ⟨[3, 68, 35, 294, 105, 133, 683, 165, 525, 494, 557, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked13 : check core13=true := by decide +kernel
def core14 : Skeleton := ⟨[3, 35, 294, 72, 104, 133, 683, 165, 461, 622, 493, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked14 : check core14=true := by decide +kernel
def core15 : Skeleton := ⟨[3, 68, 35, 294, 133, 618, 107, 165, 525, 494, 557, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked15 : check core15=true := by decide +kernel
def core16 : Skeleton := ⟨[3, 35, 294, 72, 133, 554, 107, 165, 461, 622, 493, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked16 : check core16=true := by decide +kernel
def core17 : Skeleton := ⟨[3, 35, 294, 133, 553, 74, 106, 165, 461, 750, 493, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked17 : check core17=true := by decide +kernel
def core18 : Skeleton := ⟨[3, 68, 35, 100, 133, 165, 523, 492, 555, 590, 431, 1066],13,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked18 : check core18=true := by decide +kernel
def core19 : Skeleton := ⟨[3, 68, 35, 100, 133, 426, 165, 524, 493, 556, 591, 1067],14,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked19 : check core19=true := by decide +kernel
def core20 : Skeleton := ⟨[3, 68, 35, 100, 425, 133, 165, 524, 493, 556, 655, 1067],14,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked20 : check core20=true := by decide +kernel
def core21 : Skeleton := ⟨[3, 68, 35, 100, 425, 133, 683, 165, 525, 494, 557, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked21 : check core21=true := by decide +kernel
def core22 : Skeleton := ⟨[3, 68, 35, 100, 133, 426, 619, 165, 525, 494, 557, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked22 : check core22=true := by decide +kernel
def core23 : Skeleton := ⟨[3, 68, 35, 133, 425, 106, 299, 165, 525, 494, 557, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked23 : check core23=true := by decide +kernel
def core24 : Skeleton := ⟨[3, 35, 133, 424, 105, 266, 298, 165, 461, 750, 493, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked24 : check core24=true := by decide +kernel
def core25 : Skeleton := ⟨[3, 68, 35, 133, 425, 298, 107, 165, 525, 494, 557, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked25 : check core25=true := by decide +kernel
def core26 : Skeleton := ⟨[3, 35, 133, 424, 297, 74, 106, 165, 461, 750, 493, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked26 : check core26=true := by decide +kernel
def core27 : Skeleton := ⟨[5, 68, 423, 131, 553, 100, 37, 716, 237, 748, 174, 976],10,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked27 : check core27=true := by decide +kernel
def core28 : Skeleton := ⟨[5, 68, 423, 100, 37, 586, 235, 140, 557, 618, 172, 976],14,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked28 : check core28=true := by decide +kernel
def core29 : Skeleton := ⟨[5, 68, 423, 131, 553, 100, 37, 716, 748, 163, 911, 880],10,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked29 : check core29=true := by decide +kernel
def core30 : Skeleton := ⟨[5, 68, 423, 131, 553, 100, 37, 716, 748, 163, 879, 912],10,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked30 : check core30=true := by decide +kernel
def core31 : Skeleton := ⟨[5, 68, 423, 131, 553, 100, 37, 716, 748, 173, 239, 912],10,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked31 : check core31=true := by decide +kernel
def core32 : Skeleton := ⟨[5, 68, 423, 100, 37, 586, 618, 171, 205, 558, 237, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked32 : check core32=true := by decide +kernel
def core33 : Skeleton := ⟨[5, 68, 423, 131, 553, 100, 163, 716, 45, 366, 748, 976],10,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked33 : check core33=true := by decide +kernel
def core34 : Skeleton := ⟨[68, 131, 100, 163, 521, 42, 331, 806, 871, 363, 553, 976],14,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked34 : check core34=true := by decide +kernel
def core35 : Skeleton := ⟨[5, 68, 423, 131, 553, 100, 37, 163, 717, 749, 783, 944],10,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked35 : check core35=true := by decide +kernel
def core36 : Skeleton := ⟨[5, 68, 423, 131, 553, 100, 37, 163, 717, 940, 749, 976],10,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked36 : check core36=true := by decide +kernel
def core37 : Skeleton := ⟨[5, 68, 423, 131, 553, 100, 163, 716, 365, 46, 748, 976],10,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked37 : check core37=true := by decide +kernel
def core38 : Skeleton := ⟨[68, 131, 100, 163, 521, 362, 11, 806, 871, 43, 553, 976],14,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked38 : check core38=true := by decide +kernel
def core39 : Skeleton := ⟨[5, 99, 100, 37, 521, 234, 553, 164, 461, 430, 171, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked39 : check core39=true := by decide +kernel
def core40 : Skeleton := ⟨[5, 99, 100, 37, 521, 553, 163, 716, 685, 164, 463, 432],17,14⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked40 : check core40=true := by decide +kernel
def core41 : Skeleton := ⟨[5, 99, 100, 37, 521, 553, 163, 164, 461, 430, 684, 720],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked41 : check core41=true := by decide +kernel
def core42 : Skeleton := ⟨[5, 99, 100, 37, 521, 553, 164, 460, 429, 170, 239, 720],14,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked42 : check core42=true := by decide +kernel
def core43 : Skeleton := ⟨[5, 99, 100, 163, 521, 42, 363, 164, 461, 430, 493, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked43 : check core43=true := by decide +kernel
def core44 : Skeleton := ⟨[99, 100, 163, 456, 41, 330, 362, 164, 397, 750, 429, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked44 : check core44=true := by decide +kernel
def core45 : Skeleton := ⟨[5, 99, 100, 163, 521, 42, 363, 164, 461, 430, 553, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked45 : check core45=true := by decide +kernel
def core46 : Skeleton := ⟨[99, 100, 163, 456, 41, 330, 362, 164, 397, 750, 488, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked46 : check core46=true := by decide +kernel
def core47 : Skeleton := ⟨[5, 99, 100, 37, 163, 522, 164, 460, 429, 492, 591, 752],14,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked47 : check core47=true := by decide +kernel
def core48 : Skeleton := ⟨[5, 99, 100, 37, 163, 522, 164, 460, 429, 554, 591, 752],14,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked48 : check core48=true := by decide +kernel
def core49 : Skeleton := ⟨[5, 99, 100, 37, 163, 522, 745, 164, 461, 430, 493, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked49 : check core49=true := by decide +kernel
def core50 : Skeleton := ⟨[5, 99, 100, 37, 163, 522, 745, 164, 461, 430, 554, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked50 : check core50=true := by decide +kernel
def core51 : Skeleton := ⟨[5, 99, 100, 163, 521, 362, 43, 164, 461, 430, 493, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked51 : check core51=true := by decide +kernel
def core52 : Skeleton := ⟨[99, 100, 163, 456, 361, 10, 42, 164, 397, 750, 429, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked52 : check core52=true := by decide +kernel
def core53 : Skeleton := ⟨[5, 99, 100, 163, 521, 362, 43, 164, 461, 430, 553, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked53 : check core53=true := by decide +kernel
def core54 : Skeleton := ⟨[99, 100, 163, 456, 361, 10, 42, 164, 397, 750, 488, 784],15,17⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked54 : check core54=true := by decide +kernel
end Extension163
