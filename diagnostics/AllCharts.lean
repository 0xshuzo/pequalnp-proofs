import PEqualNP.Outside.L_meta_9752

namespace PEqualNP.Outside.L_meta_9750.DeletionPrices
open PEqualNP.Outside.L_meta_9752.Engine

def names (xs : List (Nat × Nat × Nat)) : List (Sig × Row × Row) :=
  xs.map (fun x => (inputs.getD x.1 zero,Fin.ofNat 2048 x.2.1,Fin.ofNat 2048 x.2.2))
theorem priced (T : Sig) (mask q prior L off on : Nat) (swaps : List Nat)
    (xs : List (Nat × Nat × Nat)) (lower : Face true q prior)
    (valid : checkLift (swaps.map swapRows ++ fixRows off on) T (varsX mask)
      (varsX q) (graphGoal q) (names xs)=true)
    (pt : properB T=true) (pg : properB (graphGoal q)=true)
    (fee : L ≤ prior + ((names xs).map Prod.fst).toFinset.card) :
    Lower true (varsX mask) T L := by
  intro p bank reached hit
  exact fee.trans (lift_ok valid (proper_of _ pt) (proper_of _ pg) lower p bank reached hit)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def mappedGraph (p : List Sig) : Sig :=
 let x (i : Nat) := p.getD i zero
 (x 1 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7) ||| (x 3 &&& x 8) ||| (x 4 &&& x 8) ||| (x 2 &&& x 9) ||| (x 3 &&& x 9) ||| (x 5 &&& x 9) ||| (x 1 &&& x 10) ||| (x 2 &&& x 10) ||| (x 4 &&& x 10) ||| (x 0 &&& x 11) ||| (x 1 &&& x 11) ||| (x 3 &&& x 11)
theorem supportCost (G : Sig) (xs : List (Nat × Nat × Nat)) (L : Nat)
    (pg : properB G=true)
    (h : checkEssential G (varsX 2047) (names xs)=true)
    (le : L ≤ ((names xs).map Prod.fst).toFinset.card-1) :
    Lower true (varsX 2047) G L := by
  intro p bank hr hit
  exact le.trans (lower_count (u:=true) (proper_of _ pg) (names xs) h p bank hr hit)

def colPin (i : Nat) : Sig :=
  if i=22 then zero else if i=23 then one else
    let w := inputs.getD (i/2) zero
    if i%2=1 then neg w else w
def mapped (p : List Nat) := mappedGraph (p.map colPin)
def layout0 : List Nat := [22, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20]
theorem chart0 : Lower true (varsX 2047) (mapped layout0) 17 :=
  priced _ 2047 2047 17 17 0 0 [] [] h4063_17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout1 : List Nat := [0, 2, 22, 4, 6, 8, 10, 12, 14, 16, 18, 20]
theorem chart1 : Lower true (varsX 2047) (mapped layout1) 17 :=
  priced _ 2047 2047 17 17 0 0 [16, 50, 134, 169] [] h4063_17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout2 : List Nat := [0, 2, 4, 6, 8, 10, 22, 12, 14, 16, 18, 20]
theorem chart2 : Lower true (varsX 2047) (mapped layout2) 17 :=
  priced _ 2047 2047 17 17 0 0 [80, 97, 114, 131, 148, 165, 166, 167, 168, 169] [] h4063_17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout3 : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 22, 16, 18, 20]
theorem chart3 : Lower true (varsX 2047) (mapped layout3) 17 :=
  priced _ 2047 2047 17 17 0 0 [80, 129, 114, 99, 164, 149, 134, 151] [] h4063_17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout4 : List Nat := [0, 22, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20]
theorem chart4 : Lower true (varsX 2047) (mapped layout4) 16 :=
  priced _ 2047 1023 15 16 32 0 [32, 33, 50, 67, 165, 134, 135, 152, 169] [(5, 16, 48)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout5 : List Nat := [0, 2, 4, 6, 8, 22, 10, 12, 14, 16, 18, 20]
theorem chart5 : Lower true (varsX 2047) (mapped layout5) 16 :=
  priced _ 2047 1023 15 16 32 0 [165, 166, 167, 168, 169] [(5, 2, 34)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout6 : List Nat := [0, 2, 4, 6, 22, 8, 10, 12, 14, 16, 18, 20]
theorem chart6 : Lower true (varsX 2047) (mapped layout6) 16 :=
  priced _ 2047 1023 15 16 128 0 [49, 101, 167, 169] [(7, 8, 136)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout7 : List Nat := [0, 2, 4, 22, 6, 8, 10, 12, 14, 16, 18, 20]
theorem chart7 : Lower true (varsX 2047) (mapped layout7) 16 :=
  priced _ 2047 1023 15 16 128 0 [32, 49, 101, 134, 167] [(7, 8, 136)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout8 : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22]
theorem chart8 : Lower true (varsX 2047) (mapped layout8) 16 :=
  priced _ 2047 1023 15 16 1 0 [160, 161, 162, 163, 164, 165, 166, 167, 168, 169] [(0, 128, 129)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout9 : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 20]
theorem chart9 : Lower true (varsX 2047) (mapped layout9) 16 :=
  priced _ 2047 1023 15 16 4 0 [16, 162, 164, 165, 166, 135, 169] [(2, 512, 516)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout10 : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 22, 18, 20]
theorem chart10 : Lower true (varsX 2047) (mapped layout10) 16 :=
  priced _ 2047 1023 15 16 4 0 [16, 49, 162, 165, 118, 135, 168, 169] [(2, 512, 516)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout11 : List Nat := [0, 2, 4, 6, 8, 10, 12, 22, 14, 16, 18, 20]
theorem chart11 : Lower true (varsX 2047) (mapped layout11) 16 :=
  priced _ 2047 1023 15 16 1 0 [160, 49, 50, 67, 164, 165, 118, 167] [(0, 1024, 1025)] h2015_15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout14 : List Nat := [23, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20]
theorem chart14 : Lower true (varsX 2047) (mapped layout14) 15 :=
  priced _ 2047 959 13 15 1088 0 [] [(6, 0, 64), (10, 0, 1024)] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout15 : List Nat := [0, 2, 23, 4, 6, 8, 10, 12, 14, 16, 18, 20]
theorem chart15 : Lower true (varsX 2047) (mapped layout15) 15 :=
  priced _ 2047 959 13 15 768 0 [16, 50, 134, 169] [(8, 0, 256), (9, 0, 512)] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout16 : List Nat := [0, 2, 4, 6, 8, 10, 23, 12, 14, 16, 18, 20]
theorem chart16 : Lower true (varsX 2047) (mapped layout16) 15 :=
  priced _ 2047 959 13 15 34 0 [80, 97, 114, 131, 148, 165, 166, 167, 168, 169] [(1, 0, 2), (5, 0, 32)] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout17 : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 23, 16, 18, 20]
theorem chart17 : Lower true (varsX 2047) (mapped layout17) 15 :=
  priced _ 2047 959 13 15 24 0 [80, 129, 114, 99, 164, 149, 134, 151] [(3, 0, 8), (4, 0, 16)] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout20 : List Nat := [0, 22, 2, 4, 6, 8, 10, 12, 14, 16, 18, 22]
theorem chart20 : Lower true (varsX 2047) (mapped layout20) 14 :=
  priced _ 2047 895 13 14 1025 0 [112, 81, 98, 147, 132, 101, 151] [(0, 64, 65)] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout22 : List Nat := [0, 2, 4, 22, 6, 8, 10, 12, 14, 16, 18, 22]
theorem chart22 : Lower true (varsX 2047) (mapped layout22) 14 :=
  priced _ 2047 895 13 14 1025 0 [112, 81, 98, 131, 148, 117, 118] [(0, 64, 65)] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout24 : List Nat := [0, 22, 2, 4, 6, 8, 10, 12, 14, 16, 22, 18]
theorem chart24 : Lower true (varsX 2047) (mapped layout24) 14 :=
  priced _ 2047 895 13 14 1026 0 [80, 113, 146, 99, 132, 149, 134, 135] [(1, 256, 258)] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout26 : List Nat := [0, 2, 4, 6, 22, 8, 10, 12, 14, 16, 22, 18]
theorem chart26 : Lower true (varsX 2047) (mapped layout26) 14 :=
  priced _ 2047 895 13 14 1028 0 [80, 97, 114, 131, 148, 133, 134] [(2, 256, 260)] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout28 : List Nat := [0, 2, 4, 6, 8, 22, 10, 12, 14, 22, 16, 18]
theorem chart28 : Lower true (varsX 2047) (mapped layout28) 14 :=
  priced _ 2047 895 13 14 1028 0 [80, 129, 114, 99, 148, 117, 118] [(2, 256, 260)] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout29 : List Nat := [0, 2, 4, 22, 6, 8, 10, 12, 14, 22, 16, 18]
theorem chart29 : Lower true (varsX 2047) (mapped layout29) 14 :=
  priced _ 2047 895 13 14 1028 0 [80, 145, 114, 131, 100, 133, 152] [(2, 256, 260)] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout30 : List Nat := [0, 2, 4, 6, 8, 22, 10, 22, 12, 14, 16, 18]
theorem chart30 : Lower true (varsX 2047) (mapped layout30) 14 :=
  priced _ 2047 895 13 14 1025 0 [112, 129, 82, 147, 100, 150, 152] [(0, 512, 513)] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout32 : List Nat := [0, 2, 4, 6, 22, 8, 10, 22, 12, 14, 16, 18]
theorem chart32 : Lower true (varsX 2047) (mapped layout32) 14 :=
  priced _ 2047 895 13 14 1025 0 [112, 145, 82, 131, 100, 133, 134, 135] [(0, 512, 513)] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout33 : List Nat := [0, 22, 2, 4, 6, 8, 23, 10, 12, 14, 16, 18]
theorem chart33 : Lower true (varsX 2047) (mapped layout33) 14 :=
  priced _ 2047 959 13 14 1040 0 [80, 113, 130, 147, 100, 118, 135, 152] [(4, 0, 16)] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout37 : List Nat := [0, 2, 4, 6, 22, 8, 10, 12, 23, 14, 16, 18]
theorem chart37 : Lower true (varsX 2047) (mapped layout37) 14 :=
  priced _ 2047 959 13 14 1032 0 [80, 129, 114, 99, 148, 133, 134, 135] [(3, 0, 8)] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout40 : List Nat := [0, 2, 4, 22, 6, 8, 10, 12, 23, 14, 16, 18]
theorem chart40 : Lower true (varsX 2047) (mapped layout40) 14 :=
  priced _ 2047 959 13 14 1032 0 [80, 129, 114, 99, 148, 133, 134, 135] [(3, 0, 8)] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout44 : List Nat := [0, 2, 4, 6, 8, 22, 10, 12, 14, 16, 18, 22]
theorem chart44 : Lower true (varsX 2047) (mapped layout44) 13 :=
  priced _ 2047 509 11 13 1058 0 [149, 150, 151, 152] [(1, 32, 34), (5, 2, 34)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout45 : List Nat := [0, 2, 4, 6, 22, 8, 10, 12, 14, 16, 18, 22]
theorem chart45 : Lower true (varsX 2047) (mapped layout45) 13 :=
  priced _ 2047 509 11 13 1160 0 [49, 101, 151] [(3, 128, 136), (7, 8, 136)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout49 : List Nat := [0, 2, 4, 6, 8, 22, 10, 12, 14, 16, 22, 18]
theorem chart49 : Lower true (varsX 2047) (mapped layout49) 13 :=
  priced _ 2047 509 11 13 1058 0 [32, 67, 149, 118, 152] [(1, 32, 34), (5, 2, 34)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout50 : List Nat := [0, 2, 4, 22, 6, 8, 10, 12, 14, 16, 22, 18]
theorem chart50 : Lower true (varsX 2047) (mapped layout50) 13 :=
  priced _ 2047 509 11 13 1160 0 [32, 49, 101, 134, 151] [(3, 64, 72), (7, 8, 136)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout54 : List Nat := [0, 22, 2, 4, 6, 8, 10, 12, 14, 22, 16, 18]
theorem chart54 : Lower true (varsX 2047) (mapped layout54) 13 :=
  priced _ 2047 509 11 13 1072 0 [48, 49, 67, 149, 135, 152] [(4, 32, 48), (5, 16, 48)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout55 : List Nat := [0, 2, 4, 6, 22, 8, 10, 12, 14, 22, 16, 18]
theorem chart55 : Lower true (varsX 2047) (mapped layout55) 13 :=
  priced _ 2047 509 11 13 1160 0 [32, 65, 67, 101, 118, 151, 152] [(3, 128, 136), (7, 8, 136)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout59 : List Nat := [0, 22, 2, 4, 6, 8, 10, 22, 12, 14, 16, 18]
theorem chart59 : Lower true (varsX 2047) (mapped layout59) 13 :=
  priced _ 2047 509 11 13 1072 0 [33, 66, 149, 135] [(4, 32, 48), (5, 16, 48)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout60 : List Nat := [0, 2, 4, 22, 6, 8, 10, 22, 12, 14, 16, 18]
theorem chart60 : Lower true (varsX 2047) (mapped layout60) 13 :=
  priced _ 2047 509 11 13 1096 0 [65, 67, 101, 150] [(3, 64, 72), (6, 8, 72)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout63 : List Nat := [0, 23, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20]
theorem chart63 : Lower true (varsX 2047) (mapped layout63) 13 :=
  priced _ 2047 831 10 13 1568 0 [32, 49, 67, 101, 134, 135, 152] [(5, 0, 32), (9, 0, 512), (10, 0, 1024)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout64 : List Nat := [0, 2, 4, 6, 8, 23, 10, 12, 14, 16, 18, 20]
theorem chart64 : Lower true (varsX 2047) (mapped layout64) 13 :=
  priced _ 2047 831 10 13 352 0 [48, 101, 118, 168, 169] [(5, 0, 32), (6, 0, 64), (8, 0, 256)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout65 : List Nat := [0, 2, 4, 6, 23, 8, 10, 12, 14, 16, 18, 20]
theorem chart65 : Lower true (varsX 2047) (mapped layout65) 13 :=
  priced _ 2047 831 10 13 704 0 [48, 49, 169] [(6, 0, 64), (7, 0, 128), (9, 0, 512)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout66 : List Nat := [0, 2, 4, 23, 6, 8, 10, 12, 14, 16, 18, 20]
theorem chart66 : Lower true (varsX 2047) (mapped layout66) 13 :=
  priced _ 2047 831 10 13 1408 0 [32, 33, 50, 134, 135] [(7, 0, 128), (8, 0, 256), (10, 0, 1024)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout67 : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 23]
theorem chart67 : Lower true (varsX 2047) (mapped layout67) 13 :=
  priced _ 2047 831 10 13 11 0 [96, 113, 82, 163, 132, 149, 166, 152, 169] [(0, 0, 1), (1, 0, 2), (3, 0, 8)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout68 : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 23, 20]
theorem chart68 : Lower true (varsX 2047) (mapped layout68) 13 :=
  priced _ 2047 831 10 13 22 0 [80, 97, 114, 131, 164, 149, 134, 151, 152] [(1, 0, 2), (2, 0, 4), (4, 0, 16)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout69 : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 23, 18, 20]
theorem chart69 : Lower true (varsX 2047) (mapped layout69) 13 :=
  priced _ 2047 831 10 13 44 0 [80, 129, 98, 115, 148, 165, 167, 168, 169] [(2, 0, 4), (3, 0, 8), (5, 0, 32)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout70 : List Nat := [0, 2, 4, 6, 8, 10, 12, 23, 14, 16, 18, 20]
theorem chart70 : Lower true (varsX 2047) (mapped layout70) 13 :=
  priced _ 2047 831 10 13 49 0 [96, 129, 82, 147, 116, 165, 166, 151, 168] [(0, 0, 1), (4, 0, 16), (5, 0, 32)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout74 : List Nat := [0, 22, 2, 4, 6, 22, 8, 10, 12, 14, 16, 18]
theorem chart74 : Lower true (varsX 2047) (mapped layout74) 13 :=
  priced _ 2047 959 13 13 1040 0 [80, 113, 130, 147, 100, 118, 135, 152] [] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout76 : List Nat := [0, 22, 2, 4, 22, 6, 8, 10, 12, 14, 16, 18]
theorem chart76 : Lower true (varsX 2047) (mapped layout76) 13 :=
  priced _ 2047 509 11 13 1104 0 [112, 81, 98, 131, 84, 101, 150, 151, 152] [(4, 8, 24), (6, 4, 68)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout77 : List Nat := [0, 2, 4, 6, 22, 22, 8, 10, 12, 14, 16, 18]
theorem chart77 : Lower true (varsX 2047) (mapped layout77) 13 :=
  priced _ 2047 510 11 13 1072 0 [16, 33, 50, 67, 149, 150, 151, 152] [(4, 2, 18), (5, 1, 33)] h990_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout80 : List Nat := [0, 22, 2, 22, 4, 6, 8, 10, 12, 14, 16, 18]
theorem chart80 : Lower true (varsX 2047) (mapped layout80) 13 :=
  priced _ 2047 509 11 13 1104 0 [80, 113, 98, 131, 116, 117, 150, 151] [(4, 8, 24), (6, 4, 68)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout81 : List Nat := [0, 2, 4, 22, 6, 22, 8, 10, 12, 14, 16, 18]
theorem chart81 : Lower true (varsX 2047) (mapped layout81) 13 :=
  priced _ 2047 509 11 13 1104 0 [112, 97, 82, 131, 100, 150, 152] [(4, 2, 18), (6, 8, 72)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout82 : List Nat := [0, 2, 4, 22, 22, 6, 8, 10, 12, 14, 16, 18]
theorem chart82 : Lower true (varsX 2047) (mapped layout82) 13 :=
  priced _ 2047 959 13 13 1088 0 [80, 129, 114, 147, 132, 151, 152] [] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout88 : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 22]
theorem chart88 : Lower true (varsX 2047) (mapped layout88) 13 :=
  priced _ 2047 510 11 13 1027 0 [145, 146, 147, 148, 149, 150, 151, 152] [(0, 128, 129), (1, 64, 66)] h990_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout91 : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 22, 18, 22]
theorem chart91 : Lower true (varsX 2047) (mapped layout91) 13 :=
  priced _ 2047 509 11 13 1029 0 [16, 33, 146, 147, 149, 118, 152] [(0, 128, 129), (2, 512, 516)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout92 : List Nat := [0, 2, 4, 6, 8, 10, 12, 14, 16, 22, 22, 18]
theorem chart92 : Lower true (varsX 2047) (mapped layout92) 13 :=
  priced _ 2047 959 13 13 1028 0 [16, 98, 100, 101, 135] [] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout95 : List Nat := [0, 2, 4, 6, 8, 10, 12, 22, 14, 16, 18, 22]
theorem chart95 : Lower true (varsX 2047) (mapped layout95) 13 :=
  priced _ 2047 959 13 13 1025 0 [96, 97, 98, 99, 100, 101] [] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout96 : List Nat := [0, 2, 4, 6, 8, 10, 12, 22, 14, 16, 22, 18]
theorem chart96 : Lower true (varsX 2047) (mapped layout96) 13 :=
  priced _ 2047 509 11 13 1029 0 [16, 33, 146, 67, 148, 149, 118, 151, 152] [(0, 512, 513), (2, 256, 260)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout97 : List Nat := [0, 2, 4, 6, 8, 10, 12, 22, 14, 22, 16, 18]
theorem chart97 : Lower true (varsX 2047) (mapped layout97) 13 :=
  priced _ 2047 509 11 13 1029 0 [16, 65, 146, 147, 148, 149, 150, 152] [(0, 512, 513), (2, 256, 260)] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout98 : List Nat := [0, 22, 2, 4, 6, 22, 23, 8, 10, 12, 14, 16]
theorem chart98 : Lower true (varsX 2047) (mapped layout98) 13 :=
  priced _ 2047 959 13 13 1536 0 [80, 113, 130, 147, 84, 117, 134, 151, 152] [] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout99 : List Nat := [0, 2, 4, 22, 22, 6, 8, 10, 23, 12, 14, 16]
theorem chart99 : Lower true (varsX 2047) (mapped layout99) 13 :=
  priced _ 2047 959 13 13 1536 0 [80, 129, 114, 147, 132, 150] [] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout109 : List Nat := [0, 2, 23, 4, 6, 8, 10, 12, 14, 22, 22, 16]
theorem chart109 : Lower true (varsX 2047) (mapped layout109) 13 :=
  priced _ 2047 959 13 13 1536 0 [16, 50, 134, 152] [] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout112 : List Nat := [23, 0, 2, 4, 6, 8, 10, 22, 12, 14, 16, 22]
theorem chart112 : Lower true (varsX 2047) (mapped layout112) 13 :=
  priced _ 2047 959 13 13 1536 0 [118, 135, 152] [] h1887_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout113 : List Nat := [0, 22, 2, 4, 6, 8, 10, 12, 14, 16, 18, 23]
theorem chart113 : Lower true (varsX 2047) (mapped layout113) 12 :=
  priced _ 2047 831 10 12 1029 0 [96, 81, 114, 131, 148, 133, 134] [(0, 0, 1), (2, 0, 4)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout114 : List Nat := [0, 22, 2, 4, 6, 8, 10, 12, 14, 16, 23, 18]
theorem chart114 : Lower true (varsX 2047) (mapped layout114) 12 :=
  priced _ 2047 831 10 12 1034 0 [80, 97, 130, 115, 148, 117, 118, 135] [(1, 0, 2), (3, 0, 8)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout118 : List Nat := [0, 2, 4, 6, 8, 22, 10, 12, 14, 23, 16, 18]
theorem chart118 : Lower true (varsX 2047) (mapped layout118) 12 :=
  priced _ 2047 831 10 12 1036 0 [80, 129, 98, 115, 148, 101] [(2, 0, 4), (3, 0, 8)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout119 : List Nat := [0, 2, 4, 6, 8, 22, 10, 23, 12, 14, 16, 18]
theorem chart119 : Lower true (varsX 2047) (mapped layout119) 12 :=
  priced _ 2047 831 10 12 1041 0 [96, 129, 82, 147, 116, 150, 151, 152] [(0, 0, 1), (4, 0, 16)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout122 : List Nat := [0, 2, 4, 6, 22, 8, 10, 12, 14, 16, 23, 18]
theorem chart122 : Lower true (varsX 2047) (mapped layout122) 12 :=
  priced _ 2047 831 10 12 1030 0 [80, 97, 114, 131, 148, 133, 134] [(1, 0, 2), (2, 0, 4)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout123 : List Nat := [0, 2, 4, 6, 22, 8, 10, 23, 12, 14, 16, 18]
theorem chart123 : Lower true (varsX 2047) (mapped layout123) 12 :=
  priced _ 2047 831 10 12 1041 0 [96, 129, 82, 147, 116, 150, 151, 152] [(0, 0, 1), (4, 0, 16)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout124 : List Nat := [0, 2, 4, 22, 6, 8, 10, 12, 14, 16, 18, 23]
theorem chart124 : Lower true (varsX 2047) (mapped layout124) 12 :=
  priced _ 2047 831 10 12 1027 0 [96, 113, 82, 131, 148, 133, 118, 135] [(0, 0, 1), (1, 0, 2)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout125 : List Nat := [0, 2, 4, 22, 6, 8, 10, 12, 14, 23, 16, 18]
theorem chart125 : Lower true (varsX 2047) (mapped layout125) 12 :=
  priced _ 2047 831 10 12 1044 0 [80, 129, 98, 147, 116, 101, 151] [(2, 0, 4), (4, 0, 16)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout127 : List Nat := [0, 23, 2, 4, 6, 8, 10, 12, 14, 16, 18, 22]
theorem chart127 : Lower true (varsX 2047) (mapped layout127) 12 :=
  priced _ 2047 831 10 12 1568 0 [32, 49, 67, 101, 134, 135, 152] [(5, 0, 32), (9, 0, 512)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout128 : List Nat := [0, 2, 4, 23, 6, 8, 10, 12, 14, 16, 18, 22]
theorem chart128 : Lower true (varsX 2047) (mapped layout128) 12 :=
  priced _ 2047 831 10 12 1408 0 [32, 33, 50, 134, 135] [(7, 0, 128), (8, 0, 256)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout130 : List Nat := [0, 23, 2, 4, 6, 8, 10, 12, 14, 16, 22, 18]
theorem chart130 : Lower true (varsX 2047) (mapped layout130) 12 :=
  priced _ 2047 831 10 12 1568 0 [32, 49, 67, 101, 134, 135, 152] [(5, 0, 32), (9, 0, 512)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout131 : List Nat := [0, 2, 4, 6, 23, 8, 10, 12, 14, 16, 22, 18]
theorem chart131 : Lower true (varsX 2047) (mapped layout131) 12 :=
  priced _ 2047 831 10 12 1216 0 [48, 49] [(6, 0, 64), (7, 0, 128)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout132 : List Nat := [0, 2, 4, 6, 8, 23, 10, 12, 14, 22, 16, 18]
theorem chart132 : Lower true (varsX 2047) (mapped layout132) 12 :=
  priced _ 2047 831 10 12 1120 0 [48, 101, 118] [(5, 0, 32), (6, 0, 64)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout133 : List Nat := [0, 2, 4, 23, 6, 8, 10, 12, 14, 22, 16, 18]
theorem chart133 : Lower true (varsX 2047) (mapped layout133) 12 :=
  priced _ 2047 831 10 12 1664 0 [32, 33, 50, 134, 135, 152] [(7, 0, 128), (9, 0, 512)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout134 : List Nat := [0, 2, 4, 6, 8, 23, 10, 22, 12, 14, 16, 18]
theorem chart134 : Lower true (varsX 2047) (mapped layout134) 12 :=
  priced _ 2047 831 10 12 1184 0 [48, 101] [(5, 0, 32), (7, 0, 128)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout135 : List Nat := [0, 2, 4, 6, 23, 8, 10, 22, 12, 14, 16, 18]
theorem chart135 : Lower true (varsX 2047) (mapped layout135) 12 :=
  priced _ 2047 831 10 12 1344 0 [48, 49, 135] [(6, 0, 64), (8, 0, 256)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout136 : List Nat := [0, 22, 2, 22, 4, 6, 8, 10, 12, 14, 16, 22]
theorem chart136 : Lower true (varsX 2047) (mapped layout136) 12 :=
  priced _ 2047 510 11 12 1552 0 [16, 49, 66, 67, 133, 134] [(4, 8, 24)] h990_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout138 : List Nat := [0, 22, 2, 4, 6, 8, 10, 12, 14, 16, 22, 22]
theorem chart138 : Lower true (varsX 2047) (mapped layout138) 12 :=
  priced _ 2047 510 11 12 1537 0 [] [(0, 64, 65)] h990_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout139 : List Nat := [0, 2, 4, 6, 22, 22, 8, 22, 10, 12, 14, 16]
theorem chart139 : Lower true (varsX 2047) (mapped layout139) 12 :=
  priced _ 2047 510 11 12 1552 0 [16, 33, 50, 67] [(4, 2, 18)] h990_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout142 : List Nat := [0, 2, 4, 6, 8, 22, 10, 22, 12, 22, 14, 16]
theorem chart142 : Lower true (varsX 2047) (mapped layout142) 12 :=
  priced _ 2047 510 11 12 1537 0 [65, 66, 118, 135] [(0, 256, 257)] h990_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout143 : List Nat := [0, 2, 4, 6, 22, 8, 10, 22, 12, 14, 22, 16]
theorem chart143 : Lower true (varsX 2047) (mapped layout143) 12 :=
  priced _ 2047 510 11 12 1537 0 [49, 50, 67, 117, 118, 135] [(0, 256, 257)] h990_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout144 : List Nat := [0, 2, 4, 22, 6, 8, 10, 12, 14, 22, 16, 22]
theorem chart144 : Lower true (varsX 2047) (mapped layout144) 12 :=
  priced _ 2047 510 11 12 1537 0 [33, 67, 117] [(0, 64, 65)] h990_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout146 : List Nat := [0, 2, 4, 22, 22, 6, 8, 22, 23, 10, 12, 14]
theorem chart146 : Lower true (varsX 2047) (mapped layout146) 11 :=
  priced _ 2047 509 11 11 1792 0 [65, 100, 117, 134] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout147 : List Nat := [0, 22, 2, 4, 6, 22, 23, 22, 8, 10, 12, 14]
theorem chart147 : Lower true (varsX 2047) (mapped layout147) 11 :=
  priced _ 2047 509 11 11 1792 0 [33, 66, 100, 133, 118, 135] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout149 : List Nat := [0, 2, 4, 22, 22, 6, 8, 10, 23, 22, 12, 14]
theorem chart149 : Lower true (varsX 2047) (mapped layout149) 11 :=
  priced _ 2047 509 11 11 1792 0 [32, 65, 100, 117, 118, 135] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout150 : List Nat := [0, 22, 2, 4, 6, 22, 23, 8, 10, 22, 12, 14]
theorem chart150 : Lower true (varsX 2047) (mapped layout150) 11 :=
  priced _ 2047 509 11 11 1792 0 [48, 49, 67, 100, 133, 134] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout151 : List Nat := [0, 2, 4, 22, 22, 6, 8, 10, 23, 12, 22, 14]
theorem chart151 : Lower true (varsX 2047) (mapped layout151) 11 :=
  priced _ 2047 509 11 11 1792 0 [32, 49, 67, 100, 133, 134] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout152 : List Nat := [0, 22, 2, 4, 6, 22, 23, 8, 10, 12, 22, 14]
theorem chart152 : Lower true (varsX 2047) (mapped layout152) 11 :=
  priced _ 2047 509 11 11 1792 0 [32, 33, 66, 116, 101, 135] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout153 : List Nat := [0, 22, 23, 2, 4, 6, 8, 10, 12, 22, 22, 14]
theorem chart153 : Lower true (varsX 2047) (mapped layout153) 11 :=
  priced _ 2047 509 11 11 1792 0 [96, 113, 130, 83, 100, 101, 134, 135] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout154 : List Nat := [0, 2, 23, 22, 4, 6, 8, 10, 12, 22, 22, 14]
theorem chart154 : Lower true (varsX 2047) (mapped layout154) 11 :=
  priced _ 2047 509 11 11 1792 0 [96, 113, 82, 131, 84, 135] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout155 : List Nat := [0, 2, 23, 4, 22, 6, 8, 10, 12, 22, 22, 14]
theorem chart155 : Lower true (varsX 2047) (mapped layout155) 11 :=
  priced _ 2047 509 11 11 1792 0 [96, 129, 82, 115, 84, 117] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout157 : List Nat := [0, 2, 4, 22, 22, 6, 8, 10, 23, 12, 14, 22]
theorem chart157 : Lower true (varsX 2047) (mapped layout157) 11 :=
  priced _ 2047 509 11 11 1792 0 [49, 67, 100, 134] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout158 : List Nat := [0, 22, 2, 4, 6, 22, 23, 8, 10, 12, 14, 22]
theorem chart158 : Lower true (varsX 2047) (mapped layout158) 11 :=
  priced _ 2047 509 11 11 1792 0 [33, 50, 67, 84, 101, 118, 135] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout159 : List Nat := [23, 22, 0, 2, 4, 6, 8, 22, 10, 12, 14, 22]
theorem chart159 : Lower true (varsX 2047) (mapped layout159) 11 :=
  priced _ 2047 509 11 11 1792 0 [96, 129, 114, 83, 100, 117] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout160 : List Nat := [23, 0, 2, 22, 4, 6, 8, 22, 10, 12, 14, 22]
theorem chart160 : Lower true (varsX 2047) (mapped layout160) 11 :=
  priced _ 2047 509 11 11 1792 0 [96, 129, 82, 115, 116, 101] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout161 : List Nat := [23, 0, 2, 4, 22, 6, 8, 22, 10, 12, 14, 22]
theorem chart161 : Lower true (varsX 2047) (mapped layout161) 11 :=
  priced _ 2047 509 11 11 1792 0 [112, 97, 82, 131, 84, 117, 118, 135] [] h989_11
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout173 : List Nat := [0, 22, 2, 22, 4, 6, 8, 10, 12, 14, 16, 23]
theorem chart173 : Lower true (varsX 2047) (mapped layout173) 11 :=
  priced _ 2047 831 10 11 1537 0 [96, 81, 130, 147, 148, 134, 135, 152] [(0, 0, 1)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout176 : List Nat := [0, 22, 2, 4, 22, 6, 8, 10, 12, 14, 23, 16]
theorem chart176 : Lower true (varsX 2047) (mapped layout176) 11 :=
  priced _ 2047 831 10 11 1538 0 [80, 97, 130, 147, 148, 134, 135, 152] [(1, 0, 2)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout180 : List Nat := [0, 2, 4, 22, 6, 22, 8, 10, 12, 23, 14, 16]
theorem chart180 : Lower true (varsX 2047) (mapped layout180) 11 :=
  priced _ 2047 831 10 11 1540 0 [80, 129, 98, 147, 100, 150, 135, 152] [(2, 0, 4)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout181 : List Nat := [0, 2, 4, 6, 22, 22, 8, 23, 10, 12, 14, 16]
theorem chart181 : Lower true (varsX 2047) (mapped layout181) 11 :=
  priced _ 2047 831 10 11 1537 0 [96, 129, 82, 147, 84, 149, 151] [(0, 0, 1)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout185 : List Nat := [0, 22, 2, 4, 22, 6, 8, 22, 10, 12, 14, 16]
theorem chart185 : Lower true (varsX 2047) (mapped layout185) 11 :=
  priced _ 2047 503 10 11 1552 0 [33, 66, 67, 101, 134] [(4, 8, 24)] h983_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout191 : List Nat := [0, 22, 2, 22, 4, 6, 8, 10, 12, 22, 14, 16]
theorem chart191 : Lower true (varsX 2047) (mapped layout191) 11 :=
  priced _ 2047 503 10 11 1552 0 [32, 33, 66, 67, 133, 135] [(4, 8, 24)] h983_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout194 : List Nat := [0, 2, 4, 6, 8, 23, 10, 22, 12, 22, 14, 16]
theorem chart194 : Lower true (varsX 2047) (mapped layout194) 11 :=
  priced _ 2047 831 10 11 1568 0 [48, 101, 135, 152] [(5, 0, 32)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout197 : List Nat := [0, 22, 2, 22, 4, 6, 8, 10, 12, 14, 22, 16]
theorem chart197 : Lower true (varsX 2047) (mapped layout197) 11 :=
  priced _ 2047 507 10 11 1552 0 [80, 113, 130, 99, 132, 133, 118] [(4, 8, 24)] h987_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout200 : List Nat := [0, 2, 4, 6, 23, 8, 10, 22, 12, 14, 22, 16]
theorem chart200 : Lower true (varsX 2047) (mapped layout200) 11 :=
  priced _ 2047 831 10 11 1600 0 [48, 49, 135, 152] [(6, 0, 64)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout205 : List Nat := [0, 2, 4, 23, 6, 8, 10, 12, 14, 22, 16, 22]
theorem chart205 : Lower true (varsX 2047) (mapped layout205) 11 :=
  priced _ 2047 831 10 11 1664 0 [32, 33, 50, 134, 135, 152] [(7, 0, 128)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout207 : List Nat := [0, 23, 2, 4, 6, 8, 10, 12, 14, 16, 22, 22]
theorem chart207 : Lower true (varsX 2047) (mapped layout207) 11 :=
  priced _ 2047 831 10 11 1568 0 [32, 49, 67, 101, 134, 135, 152] [(5, 0, 32)] h1631_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout215 : List Nat := [0, 2, 4, 22, 6, 22, 8, 22, 10, 22, 12, 14]
theorem chart215 : Lower true (varsX 2047) (mapped layout215) 10 :=
  priced _ 2047 503 10 10 1792 0 [65, 66, 67, 100, 117, 134] [] h983_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout216 : List Nat := [0, 2, 4, 6, 22, 22, 8, 22, 10, 22, 12, 14]
theorem chart216 : Lower true (varsX 2047) (mapped layout216) 10 :=
  priced _ 2047 503 10 10 1792 0 [16, 65, 66, 67, 100, 117, 118, 135] [] h983_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout218 : List Nat := [0, 22, 2, 4, 22, 6, 8, 22, 10, 12, 22, 14]
theorem chart218 : Lower true (varsX 2047) (mapped layout218) 10 :=
  priced _ 2047 503 10 10 1792 0 [66, 67, 116, 101, 134, 135] [] h983_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout224 : List Nat := [0, 22, 2, 22, 4, 6, 8, 10, 12, 22, 14, 22]
theorem chart224 : Lower true (varsX 2047) (mapped layout224) 10 :=
  priced _ 2047 503 10 10 1792 0 [16, 66, 67, 116, 133, 135] [] h983_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout227 : List Nat := [0, 22, 2, 22, 4, 6, 8, 10, 12, 14, 22, 22]
theorem chart227 : Lower true (varsX 2047) (mapped layout227) 10 :=
  priced _ 2047 503 10 10 1792 0 [16, 67, 100, 133, 118, 135] [] h983_10
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout246 : List Nat := [0, 23, 2, 4, 22, 6, 8, 10, 12, 14, 16, 18]
theorem chart246 : Lower true (varsX 2047) (mapped layout246) 11 :=
  priced _ 2047 439 8 11 1808 0 [67, 118, 135] [(4, 0, 16), (8, 0, 256), (9, 0, 512)] h855_8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout250 : List Nat := [0, 23, 2, 4, 6, 22, 8, 10, 12, 14, 16, 18]
theorem chart250 : Lower true (varsX 2047) (mapped layout250) 11 :=
  priced _ 2047 253 8 11 1808 0 [33, 50, 67] [(4, 0, 16), (8, 0, 256), (9, 0, 512)] h477_8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout271 : List Nat := [0, 22, 2, 4, 23, 6, 8, 22, 10, 12, 14, 16]
theorem chart271 : Lower true (varsX 2047) (mapped layout271) 10 :=
  priced _ 2047 439 8 10 1696 0 [66, 67, 116, 117, 134, 135] [(5, 0, 32), (7, 0, 128)] h855_8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout273 : List Nat := [0, 22, 2, 4, 6, 8, 10, 22, 12, 14, 23, 16]
theorem chart273 : Lower true (varsX 2047) (mapped layout273) 10 :=
  priced _ 2047 439 8 10 1546 0 [112, 49, 130, 99, 84, 117] [(1, 0, 2), (3, 0, 8)] h855_8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout277 : List Nat := [0, 2, 4, 22, 6, 23, 8, 22, 10, 12, 14, 16]
theorem chart277 : Lower true (varsX 2047) (mapped layout277) 10 :=
  priced _ 2047 439 8 10 1616 0 [65, 66, 67, 117, 135] [(4, 0, 16), (6, 0, 64)] h855_8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout280 : List Nat := [0, 22, 2, 22, 4, 6, 8, 22, 10, 12, 14, 16]
theorem chart280 : Lower true (varsX 2047) (mapped layout280) 10 :=
  priced _ 2047 253 8 10 1793 0 [16, 97, 114, 83, 100, 117] [(0, 256, 257), (8, 1, 257)] h477_8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout298 : List Nat := [0, 23, 2, 22, 4, 6, 8, 10, 12, 14, 22, 16]
theorem chart298 : Lower true (varsX 2047) (mapped layout298) 10 :=
  priced _ 2047 439 8 10 1808 0 [16, 67, 133, 118, 135] [(4, 0, 16), (8, 0, 256)] h855_8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout322 : List Nat := [0, 22, 2, 22, 22, 4, 6, 8, 23, 10, 12, 14]
theorem chart322 : Lower true (varsX 2047) (mapped layout322) 9 :=
  priced _ 2047 447 9 9 1792 0 [80, 113, 130, 115, 133, 118, 135] [] h863_9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout323 : List Nat := [0, 22, 2, 22, 4, 22, 23, 6, 8, 10, 12, 14]
theorem chart323 : Lower true (varsX 2047) (mapped layout323) 9 :=
  priced _ 2047 447 9 9 1792 0 [80, 113, 130, 67, 116, 117, 134] [] h863_9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout324 : List Nat := [0, 22, 2, 4, 22, 22, 23, 6, 8, 10, 12, 14]
theorem chart324 : Lower true (varsX 2047) (mapped layout324) 9 :=
  priced _ 2047 447 9 9 1792 0 [80, 113, 130, 83, 116, 133, 134] [] h863_9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout325 : List Nat := [0, 2, 4, 22, 22, 22, 6, 8, 23, 10, 12, 14]
theorem chart325 : Lower true (varsX 2047) (mapped layout325) 9 :=
  priced _ 2047 447 9 9 1792 0 [80, 129, 114, 131, 84, 133, 118, 135] [] h863_9
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout343 : List Nat := [0, 2, 4, 6, 22, 22, 8, 23, 10, 12, 22, 14]
theorem chart343 : Lower true (varsX 2047) (mapped layout343) 9 :=
  priced _ 2047 439 8 9 1793 0 [48, 81, 114, 131, 132, 118, 135] [(0, 0, 1)] h855_8
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout393 : List Nat := [0, 23, 2, 4, 6, 8, 10, 23, 12, 14, 16, 18]
theorem chart393 : Lower true (varsX 2047) (mapped layout393) 10 :=
  priced _ 2047 113 4 10 1849 0 [16, 66, 67, 117] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (5, 0, 32), (8, 0, 256), (9, 0, 512)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout394 : List Nat := [0, 2, 4, 23, 6, 8, 10, 23, 12, 14, 16, 18]
theorem chart394 : Lower true (varsX 2047) (mapped layout394) 10 :=
  priced _ 2047 113 4 10 1753 0 [16, 65, 66, 67, 101, 118, 135] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (6, 0, 64), (7, 0, 128), (9, 0, 512)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout402 : List Nat := [0, 2, 4, 6, 23, 8, 10, 12, 14, 16, 18, 23]
theorem chart402 : Lower true (varsX 2047) (mapped layout402) 10 :=
  priced _ 2047 113 4 10 1739 0 [16, 33, 101, 118, 135] [(0, 0, 1), (1, 0, 2), (3, 0, 8), (6, 0, 64), (7, 0, 128), (9, 0, 512)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout403 : List Nat := [0, 2, 4, 6, 8, 23, 10, 12, 14, 16, 18, 23]
theorem chart403 : Lower true (varsX 2047) (mapped layout403) 10 :=
  priced _ 2047 113 4 10 1387 0 [16, 33, 117, 134, 135, 152] [(0, 0, 1), (1, 0, 2), (3, 0, 8), (5, 0, 32), (6, 0, 64), (8, 0, 256)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout405 : List Nat := [0, 22, 2, 4, 23, 6, 8, 10, 12, 14, 16, 23]
theorem chart405 : Lower true (varsX 2047) (mapped layout405) 9 :=
  priced _ 2047 113 4 9 1893 0 [16, 67, 100, 101, 118] [(0, 0, 1), (2, 0, 4), (5, 0, 32), (6, 0, 64), (8, 0, 256)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout411 : List Nat := [0, 2, 4, 22, 23, 6, 8, 10, 12, 14, 16, 23]
theorem chart411 : Lower true (varsX 2047) (mapped layout411) 9 :=
  priced _ 2047 113 4 9 1891 0 [16, 33, 67, 100, 101, 118] [(0, 0, 1), (1, 0, 2), (5, 0, 32), (6, 0, 64), (8, 0, 256)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout412 : List Nat := [0, 2, 4, 22, 6, 23, 8, 10, 12, 14, 16, 23]
theorem chart412 : Lower true (varsX 2047) (mapped layout412) 9 :=
  priced _ 2047 113 4 9 1715 0 [16, 33, 67, 117, 135] [(0, 0, 1), (1, 0, 2), (4, 0, 16), (5, 0, 32), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout415 : List Nat := [0, 23, 2, 4, 22, 6, 8, 23, 10, 12, 14, 16]
theorem chart415 : Lower true (varsX 2047) (mapped layout415) 9 :=
  priced _ 2047 113 4 9 1945 0 [16, 66, 67, 101] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (7, 0, 128), (8, 0, 256)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout417 : List Nat := [0, 2, 4, 23, 22, 6, 8, 23, 10, 12, 14, 16]
theorem chart417 : Lower true (varsX 2047) (mapped layout417) 9 :=
  priced _ 2047 113 4 9 1897 0 [16, 65, 66, 67, 100, 101, 118] [(0, 0, 1), (3, 0, 8), (5, 0, 32), (6, 0, 64), (8, 0, 256)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout421 : List Nat := [0, 23, 2, 4, 6, 22, 8, 23, 10, 12, 14, 16]
theorem chart421 : Lower true (varsX 2047) (mapped layout421) 9 :=
  priced _ 2047 113 4 9 1945 0 [16, 66, 67, 101] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (7, 0, 128), (8, 0, 256)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout423 : List Nat := [0, 2, 4, 23, 6, 22, 8, 23, 10, 12, 14, 16]
theorem chart423 : Lower true (varsX 2047) (mapped layout423) 9 :=
  priced _ 2047 113 4 9 1897 0 [16, 65, 66, 67, 100, 101, 118] [(0, 0, 1), (3, 0, 8), (5, 0, 32), (6, 0, 64), (8, 0, 256)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout438 : List Nat := [0, 2, 4, 6, 23, 8, 10, 22, 12, 14, 16, 23]
theorem chart438 : Lower true (varsX 2047) (mapped layout438) 9 :=
  priced _ 2047 113 4 9 1867 0 [16, 33, 101, 118] [(0, 0, 1), (1, 0, 2), (3, 0, 8), (6, 0, 64), (8, 0, 256)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout441 : List Nat := [0, 2, 4, 23, 6, 8, 10, 23, 12, 22, 14, 16]
theorem chart441 : Lower true (varsX 2047) (mapped layout441) 9 :=
  priced _ 2047 113 4 9 1881 0 [16, 65, 66, 67, 101, 118] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (6, 0, 64), (8, 0, 256)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout445 : List Nat := [0, 2, 4, 6, 8, 23, 10, 12, 14, 22, 16, 23]
theorem chart445 : Lower true (varsX 2047) (mapped layout445) 9 :=
  priced _ 2047 113 4 9 1643 0 [16, 33, 117, 134, 135] [(0, 0, 1), (1, 0, 2), (3, 0, 8), (5, 0, 32), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout449 : List Nat := [0, 23, 2, 4, 6, 8, 10, 23, 12, 14, 22, 16]
theorem chart449 : Lower true (varsX 2047) (mapped layout449) 9 :=
  priced _ 2047 113 4 9 1849 0 [16, 66, 67, 117] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (5, 0, 32), (8, 0, 256)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout451 : List Nat := [0, 23, 2, 4, 6, 8, 10, 12, 14, 23, 22, 16]
theorem chart451 : Lower true (varsX 2047) (mapped layout451) 9 :=
  priced _ 2047 113 4 9 1846 0 [67, 117, 118] [(1, 0, 2), (2, 0, 4), (4, 0, 16), (5, 0, 32), (8, 0, 256)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout453 : List Nat := [0, 2, 4, 6, 23, 8, 10, 12, 14, 16, 22, 23]
theorem chart453 : Lower true (varsX 2047) (mapped layout453) 9 :=
  priced _ 2047 113 4 9 1739 0 [16, 33, 101, 118, 135] [(0, 0, 1), (1, 0, 2), (3, 0, 8), (6, 0, 64), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout461 : List Nat := [23, 22, 0, 22, 23, 2, 4, 6, 8, 10, 12, 14]
theorem chart461 : Lower true (varsX 2047) (mapped layout461) 8 :=
  priced _ 2047 113 4 8 2008 0 [65, 98, 67, 100] [(3, 0, 8), (4, 0, 16), (6, 0, 64), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout462 : List Nat := [23, 22, 0, 22, 2, 23, 4, 6, 8, 10, 12, 14]
theorem chart462 : Lower true (varsX 2047) (mapped layout462) 8 :=
  priced _ 2047 113 4 8 1964 0 [65, 66, 67, 100, 101] [(2, 0, 4), (3, 0, 8), (5, 0, 32), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout466 : List Nat := [0, 22, 2, 22, 23, 4, 6, 8, 10, 12, 14, 23]
theorem chart466 : Lower true (varsX 2047) (mapped layout466) 8 :=
  priced _ 2047 113 4 8 1969 0 [16, 66, 99, 101] [(0, 0, 1), (4, 0, 16), (5, 0, 32), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout467 : List Nat := [0, 22, 2, 22, 4, 23, 6, 8, 10, 12, 14, 23]
theorem chart467 : Lower true (varsX 2047) (mapped layout467) 8 :=
  priced _ 2047 113 4 8 1881 0 [16, 66, 67, 101, 118] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout476 : List Nat := [23, 23, 0, 2, 22, 22, 4, 6, 8, 10, 12, 14]
theorem chart476 : Lower true (varsX 2047) (mapped layout476) 8 :=
  priced _ 2047 113 4 8 1996 0 [65, 66, 67, 100] [(2, 0, 4), (3, 0, 8), (6, 0, 64), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout477 : List Nat := [23, 0, 2, 23, 22, 22, 4, 6, 8, 10, 12, 14]
theorem chart477 : Lower true (varsX 2047) (mapped layout477) 8 :=
  priced _ 2047 113 4 8 1976 0 [64, 65, 98, 67, 100, 101] [(3, 0, 8), (4, 0, 16), (5, 0, 32), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout478 : List Nat := [0, 23, 2, 4, 22, 22, 6, 23, 8, 10, 12, 14]
theorem chart478 : Lower true (varsX 2047) (mapped layout478) 8 :=
  priced _ 2047 113 4 8 1993 0 [16, 66, 67, 100] [(0, 0, 1), (3, 0, 8), (6, 0, 64), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout480 : List Nat := [0, 2, 4, 23, 22, 22, 6, 23, 8, 10, 12, 14]
theorem chart480 : Lower true (varsX 2047) (mapped layout480) 8 :=
  priced _ 2047 113 4 8 1969 0 [16, 65, 66, 99, 101] [(0, 0, 1), (4, 0, 16), (5, 0, 32), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout484 : List Nat := [0, 22, 2, 4, 6, 23, 8, 22, 10, 12, 23, 14]
theorem chart484 : Lower true (varsX 2047) (mapped layout484) 8 :=
  priced _ 2047 113 4 8 1882 0 [66, 67, 101, 118] [(1, 0, 2), (3, 0, 8), (4, 0, 16), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout485 : List Nat := [0, 22, 2, 4, 23, 6, 8, 22, 10, 12, 14, 23]
theorem chart485 : Lower true (varsX 2047) (mapped layout485) 8 :=
  priced _ 2047 113 4 8 1957 0 [16, 67, 100, 101] [(0, 0, 1), (2, 0, 4), (5, 0, 32), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout486 : List Nat := [0, 22, 2, 4, 6, 23, 8, 22, 10, 12, 14, 23]
theorem chart486 : Lower true (varsX 2047) (mapped layout486) 8 :=
  priced _ 2047 113 4 8 1877 0 [16, 67, 101, 118] [(0, 0, 1), (2, 0, 4), (4, 0, 16), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout488 : List Nat := [0, 2, 4, 22, 23, 6, 8, 22, 10, 23, 12, 14]
theorem chart488 : Lower true (varsX 2047) (mapped layout488) 8 :=
  priced _ 2047 113 4 8 1900 0 [65, 66, 67, 100, 101, 118] [(2, 0, 4), (3, 0, 8), (5, 0, 32), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout489 : List Nat := [0, 2, 4, 22, 23, 6, 8, 22, 10, 12, 14, 23]
theorem chart489 : Lower true (varsX 2047) (mapped layout489) 8 :=
  priced _ 2047 113 4 8 1955 0 [16, 33, 67, 100, 101] [(0, 0, 1), (1, 0, 2), (5, 0, 32), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout490 : List Nat := [0, 2, 4, 22, 6, 23, 8, 22, 10, 12, 14, 23]
theorem chart490 : Lower true (varsX 2047) (mapped layout490) 8 :=
  priced _ 2047 113 4 8 1875 0 [16, 33, 67, 101, 118] [(0, 0, 1), (1, 0, 2), (4, 0, 16), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout493 : List Nat := [0, 2, 4, 6, 22, 23, 8, 22, 10, 12, 23, 14]
theorem chart493 : Lower true (varsX 2047) (mapped layout493) 8 :=
  priced _ 2047 113 4 8 1878 0 [67, 101, 118] [(1, 0, 2), (2, 0, 4), (4, 0, 16), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout495 : List Nat := [0, 2, 4, 6, 23, 22, 8, 22, 10, 23, 12, 14]
theorem chart495 : Lower true (varsX 2047) (mapped layout495) 8 :=
  priced _ 2047 113 4 8 1900 0 [65, 66, 67, 100, 101, 118] [(2, 0, 4), (3, 0, 8), (5, 0, 32), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout499 : List Nat := [0, 22, 2, 4, 6, 23, 8, 10, 12, 22, 23, 14]
theorem chart499 : Lower true (varsX 2047) (mapped layout499) 8 :=
  priced _ 2047 113 4 8 1850 0 [66, 67, 117] [(1, 0, 2), (3, 0, 8), (4, 0, 16), (5, 0, 32)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout500 : List Nat := [0, 22, 2, 4, 6, 23, 8, 10, 12, 22, 14, 23]
theorem chart500 : Lower true (varsX 2047) (mapped layout500) 8 :=
  priced _ 2047 113 4 8 1845 0 [16, 67, 117] [(0, 0, 1), (2, 0, 4), (4, 0, 16), (5, 0, 32)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout501 : List Nat := [0, 2, 4, 22, 6, 23, 8, 10, 12, 22, 14, 23]
theorem chart501 : Lower true (varsX 2047) (mapped layout501) 8 :=
  priced _ 2047 113 4 8 1843 0 [16, 33, 67, 117] [(0, 0, 1), (1, 0, 2), (4, 0, 16), (5, 0, 32)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout503 : List Nat := [0, 2, 4, 23, 22, 6, 8, 23, 10, 22, 12, 14]
theorem chart503 : Lower true (varsX 2047) (mapped layout503) 8 :=
  priced _ 2047 113 4 8 1961 0 [16, 65, 66, 67, 100, 101] [(0, 0, 1), (3, 0, 8), (5, 0, 32), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout504 : List Nat := [0, 2, 4, 23, 22, 6, 8, 10, 12, 22, 23, 14]
theorem chart504 : Lower true (varsX 2047) (mapped layout504) 8 :=
  priced _ 2047 113 4 8 1990 0 [67, 100] [(1, 0, 2), (2, 0, 4), (6, 0, 64), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout505 : List Nat := [0, 2, 4, 6, 22, 23, 8, 10, 12, 22, 23, 14]
theorem chart505 : Lower true (varsX 2047) (mapped layout505) 8 :=
  priced _ 2047 113 4 8 1846 0 [67, 117] [(1, 0, 2), (2, 0, 4), (4, 0, 16), (5, 0, 32)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout507 : List Nat := [0, 2, 4, 23, 6, 22, 8, 23, 10, 22, 12, 14]
theorem chart507 : Lower true (varsX 2047) (mapped layout507) 8 :=
  priced _ 2047 113 4 8 1961 0 [16, 65, 66, 67, 100, 101] [(0, 0, 1), (3, 0, 8), (5, 0, 32), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout511 : List Nat := [0, 2, 4, 6, 8, 23, 10, 22, 12, 22, 23, 14]
theorem chart511 : Lower true (varsX 2047) (mapped layout511) 8 :=
  priced _ 2047 113 4 8 1846 0 [67, 117] [(1, 0, 2), (2, 0, 4), (4, 0, 16), (5, 0, 32)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout512 : List Nat := [0, 2, 4, 6, 8, 23, 10, 22, 12, 22, 14, 23]
theorem chart512 : Lower true (varsX 2047) (mapped layout512) 8 :=
  priced _ 2047 113 4 8 1835 0 [16, 33, 117] [(0, 0, 1), (1, 0, 2), (3, 0, 8), (5, 0, 32)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout516 : List Nat := [0, 22, 2, 4, 23, 6, 8, 10, 12, 14, 22, 23]
theorem chart516 : Lower true (varsX 2047) (mapped layout516) 8 :=
  priced _ 2047 113 4 8 1893 0 [16, 67, 100, 101, 118] [(0, 0, 1), (2, 0, 4), (5, 0, 32), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout517 : List Nat := [0, 23, 2, 22, 4, 6, 8, 10, 12, 23, 22, 14]
theorem chart517 : Lower true (varsX 2047) (mapped layout517) 8 :=
  priced _ 2047 113 4 8 1946 0 [66, 67] [(1, 0, 2), (3, 0, 8), (4, 0, 16), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout519 : List Nat := [0, 2, 4, 22, 23, 6, 8, 10, 12, 14, 22, 23]
theorem chart519 : Lower true (varsX 2047) (mapped layout519) 8 :=
  priced _ 2047 113 4 8 1891 0 [16, 33, 67, 100, 101, 118] [(0, 0, 1), (1, 0, 2), (5, 0, 32), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout522 : List Nat := [0, 23, 2, 4, 22, 6, 8, 23, 10, 12, 22, 14]
theorem chart522 : Lower true (varsX 2047) (mapped layout522) 8 :=
  priced _ 2047 113 4 8 1945 0 [16, 66, 67, 101] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout524 : List Nat := [0, 23, 2, 4, 6, 22, 8, 23, 10, 12, 22, 14]
theorem chart524 : Lower true (varsX 2047) (mapped layout524) 8 :=
  priced _ 2047 113 4 8 1945 0 [16, 66, 67, 101] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout525 : List Nat := [0, 23, 2, 4, 6, 22, 8, 10, 12, 23, 22, 14]
theorem chart525 : Lower true (varsX 2047) (mapped layout525) 8 :=
  priced _ 2047 113 4 8 1942 0 [67] [(1, 0, 2), (2, 0, 4), (4, 0, 16), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout526 : List Nat := [0, 2, 4, 6, 23, 22, 8, 10, 12, 23, 22, 14]
theorem chart526 : Lower true (varsX 2047) (mapped layout526) 8 :=
  priced _ 2047 113 4 8 1900 0 [65, 66, 67, 100, 101, 118] [(2, 0, 4), (3, 0, 8), (5, 0, 32), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout530 : List Nat := [0, 2, 4, 6, 23, 8, 10, 22, 12, 23, 22, 14]
theorem chart530 : Lower true (varsX 2047) (mapped layout530) 8 :=
  priced _ 2047 113 4 8 1884 0 [65, 66, 67, 101, 118] [(2, 0, 4), (3, 0, 8), (4, 0, 16), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout531 : List Nat := [0, 2, 4, 6, 23, 8, 10, 22, 12, 14, 22, 23]
theorem chart531 : Lower true (varsX 2047) (mapped layout531) 8 :=
  priced _ 2047 113 4 8 1867 0 [16, 33, 101, 118] [(0, 0, 1), (1, 0, 2), (3, 0, 8), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout538 : List Nat := [0, 23, 2, 22, 4, 6, 8, 10, 12, 23, 14, 22]
theorem chart538 : Lower true (varsX 2047) (mapped layout538) 8 :=
  priced _ 2047 113 4 8 1946 0 [66, 67] [(1, 0, 2), (3, 0, 8), (4, 0, 16), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout539 : List Nat := [0, 23, 2, 4, 22, 6, 8, 23, 10, 12, 14, 22]
theorem chart539 : Lower true (varsX 2047) (mapped layout539) 8 :=
  priced _ 2047 113 4 8 1945 0 [16, 66, 67, 101] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout540 : List Nat := [0, 2, 4, 23, 22, 6, 8, 23, 10, 12, 14, 22]
theorem chart540 : Lower true (varsX 2047) (mapped layout540) 8 :=
  priced _ 2047 113 4 8 1897 0 [16, 65, 66, 67, 100, 101, 118] [(0, 0, 1), (3, 0, 8), (5, 0, 32), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout543 : List Nat := [0, 23, 2, 4, 6, 22, 8, 23, 10, 12, 14, 22]
theorem chart543 : Lower true (varsX 2047) (mapped layout543) 8 :=
  priced _ 2047 113 4 8 1945 0 [16, 66, 67, 101] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout544 : List Nat := [0, 2, 4, 23, 6, 22, 8, 23, 10, 12, 14, 22]
theorem chart544 : Lower true (varsX 2047) (mapped layout544) 8 :=
  priced _ 2047 113 4 8 1897 0 [16, 65, 66, 67, 100, 101, 118] [(0, 0, 1), (3, 0, 8), (5, 0, 32), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout545 : List Nat := [0, 23, 2, 4, 6, 22, 8, 10, 12, 23, 14, 22]
theorem chart545 : Lower true (varsX 2047) (mapped layout545) 8 :=
  priced _ 2047 113 4 8 1942 0 [67] [(1, 0, 2), (2, 0, 4), (4, 0, 16), (7, 0, 128)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout549 : List Nat := [0, 2, 4, 23, 6, 8, 10, 23, 12, 22, 14, 22]
theorem chart549 : Lower true (varsX 2047) (mapped layout549) 8 :=
  priced _ 2047 113 4 8 1881 0 [16, 65, 66, 67, 101, 118] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout553 : List Nat := [0, 23, 2, 4, 6, 8, 10, 23, 12, 14, 22, 22]
theorem chart553 : Lower true (varsX 2047) (mapped layout553) 8 :=
  priced _ 2047 113 4 8 1849 0 [16, 66, 67, 117] [(0, 0, 1), (3, 0, 8), (4, 0, 16), (5, 0, 32)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout555 : List Nat := [0, 23, 2, 4, 6, 8, 10, 12, 14, 23, 22, 22]
theorem chart555 : Lower true (varsX 2047) (mapped layout555) 8 :=
  priced _ 2047 113 4 8 1846 0 [67, 117, 118] [(1, 0, 2), (2, 0, 4), (4, 0, 16), (5, 0, 32)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout560 : List Nat := [0, 22, 2, 22, 23, 4, 6, 22, 8, 10, 12, 23]
theorem chart560 : Lower true (varsX 2047) (mapped layout560) 7 :=
  priced _ 2047 113 4 7 2001 0 [16, 66, 99] [(0, 0, 1), (4, 0, 16), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout572 : List Nat := [23, 22, 0, 22, 2, 23, 4, 6, 8, 22, 10, 12]
theorem chart572 : Lower true (varsX 2047) (mapped layout572) 7 :=
  priced _ 2047 113 4 7 1996 0 [65, 66, 67, 100] [(2, 0, 4), (3, 0, 8), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout573 : List Nat := [0, 22, 2, 22, 4, 23, 6, 8, 10, 22, 12, 23]
theorem chart573 : Lower true (varsX 2047) (mapped layout573) 7 :=
  priced _ 2047 113 4 7 1945 0 [16, 66, 67, 101] [(0, 0, 1), (3, 0, 8), (4, 0, 16)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout577 : List Nat := [0, 2, 4, 23, 22, 22, 6, 23, 8, 22, 10, 12]
theorem chart577 : Lower true (varsX 2047) (mapped layout577) 7 :=
  priced _ 2047 113 4 7 2001 0 [16, 65, 66, 99] [(0, 0, 1), (4, 0, 16), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout579 : List Nat := [0, 22, 2, 4, 6, 23, 8, 22, 10, 22, 23, 12]
theorem chart579 : Lower true (varsX 2047) (mapped layout579) 7 :=
  priced _ 2047 113 4 7 1946 0 [66, 67, 101] [(1, 0, 2), (3, 0, 8), (4, 0, 16)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout581 : List Nat := [0, 2, 4, 22, 6, 23, 8, 22, 10, 22, 12, 23]
theorem chart581 : Lower true (varsX 2047) (mapped layout581) 7 :=
  priced _ 2047 113 4 7 1939 0 [16, 33, 67, 101] [(0, 0, 1), (1, 0, 2), (4, 0, 16)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout584 : List Nat := [0, 2, 4, 6, 22, 23, 8, 22, 10, 22, 23, 12]
theorem chart584 : Lower true (varsX 2047) (mapped layout584) 7 :=
  priced _ 2047 113 4 7 1942 0 [67, 101] [(1, 0, 2), (2, 0, 4), (4, 0, 16)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout586 : List Nat := [23, 22, 0, 22, 23, 2, 4, 6, 8, 10, 22, 12]
theorem chart586 : Lower true (varsX 2047) (mapped layout586) 7 :=
  priced _ 2047 113 4 7 2008 0 [65, 98, 67, 100] [(3, 0, 8), (4, 0, 16), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout587 : List Nat := [0, 22, 2, 22, 23, 4, 6, 8, 10, 12, 22, 23]
theorem chart587 : Lower true (varsX 2047) (mapped layout587) 7 :=
  priced _ 2047 113 4 7 1969 0 [16, 66, 99, 101] [(0, 0, 1), (4, 0, 16), (5, 0, 32)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout592 : List Nat := [0, 23, 2, 4, 22, 22, 6, 23, 8, 10, 22, 12]
theorem chart592 : Lower true (varsX 2047) (mapped layout592) 7 :=
  priced _ 2047 113 4 7 1993 0 [16, 66, 67, 100] [(0, 0, 1), (3, 0, 8), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout595 : List Nat := [0, 2, 4, 22, 23, 6, 8, 22, 10, 12, 22, 23]
theorem chart595 : Lower true (varsX 2047) (mapped layout595) 7 :=
  priced _ 2047 113 4 7 1955 0 [16, 33, 67, 100, 101] [(0, 0, 1), (1, 0, 2), (5, 0, 32)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout609 : List Nat := [0, 2, 4, 23, 22, 6, 8, 23, 10, 22, 12, 22]
theorem chart609 : Lower true (varsX 2047) (mapped layout609) 7 :=
  priced _ 2047 113 4 7 1961 0 [16, 65, 66, 67, 100, 101] [(0, 0, 1), (3, 0, 8), (5, 0, 32)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout610 : List Nat := [0, 2, 4, 23, 22, 6, 8, 10, 12, 22, 23, 22]
theorem chart610 : Lower true (varsX 2047) (mapped layout610) 7 :=
  priced _ 2047 113 4 7 1990 0 [67, 100] [(1, 0, 2), (2, 0, 4), (6, 0, 64)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout611 : List Nat := [0, 2, 4, 23, 6, 22, 8, 23, 10, 22, 12, 22]
theorem chart611 : Lower true (varsX 2047) (mapped layout611) 7 :=
  priced _ 2047 113 4 7 1961 0 [16, 65, 66, 67, 100, 101] [(0, 0, 1), (3, 0, 8), (5, 0, 32)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout613 : List Nat := [0, 23, 2, 4, 22, 6, 8, 23, 10, 12, 22, 22]
theorem chart613 : Lower true (varsX 2047) (mapped layout613) 7 :=
  priced _ 2047 113 4 7 1945 0 [16, 66, 67, 101] [(0, 0, 1), (3, 0, 8), (4, 0, 16)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout614 : List Nat := [0, 23, 2, 4, 6, 22, 8, 23, 10, 12, 22, 22]
theorem chart614 : Lower true (varsX 2047) (mapped layout614) 7 :=
  priced _ 2047 113 4 7 1945 0 [16, 66, 67, 101] [(0, 0, 1), (3, 0, 8), (4, 0, 16)] h209_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout662 : List Nat := [0, 17, 2, 4, 6, 8, 22, 10, 12, 14, 16, 22]
theorem chart662 : Lower true (varsX 2047) (mapped layout662) 13 :=
  priced _ 2047 895 13 13 1536 0 [32, 33, 50, 67, 133, 151] [] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout668 : List Nat := [0, 2, 4, 15, 6, 8, 10, 12, 22, 14, 16, 22]
theorem chart668 : Lower true (varsX 2047) (mapped layout668) 13 :=
  priced _ 2047 895 13 13 1536 0 [32, 33, 50, 134, 135, 152] [] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout675 : List Nat := [0, 2, 22, 4, 22, 6, 8, 10, 12, 14, 3, 16]
theorem chart675 : Lower true (varsX 2047) (mapped layout675) 13 :=
  priced _ 2047 895 13 13 1536 0 [80, 97, 130, 147, 148, 134, 135, 152] [] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout680 : List Nat := [0, 17, 2, 4, 6, 8, 22, 10, 12, 14, 22, 16]
theorem chart680 : Lower true (varsX 2047) (mapped layout680) 13 :=
  priced _ 2047 895 13 13 1536 0 [33, 66, 149, 135, 152] [] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout686 : List Nat := [0, 2, 4, 6, 13, 8, 10, 12, 22, 14, 22, 16]
theorem chart686 : Lower true (varsX 2047) (mapped layout686) 13 :=
  priced _ 2047 895 13 13 1536 0 [49, 101, 135, 152] [] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout693 : List Nat := [0, 2, 22, 4, 6, 22, 8, 10, 12, 5, 14, 16]
theorem chart693 : Lower true (varsX 2047) (mapped layout693) 13 :=
  priced _ 2047 895 13 13 1536 0 [80, 129, 98, 147, 100, 150, 135, 152] [] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout699 : List Nat := [0, 2, 22, 22, 4, 6, 8, 10, 12, 7, 14, 16]
theorem chart699 : Lower true (varsX 2047) (mapped layout699) 13 :=
  priced _ 2047 895 13 13 1536 0 [80, 145, 130, 99, 100, 101, 134, 151] [] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout704 : List Nat := [0, 2, 4, 6, 8, 11, 22, 10, 12, 22, 14, 16]
theorem chart704 : Lower true (varsX 2047) (mapped layout704) 13 :=
  priced _ 2047 895 13 13 1536 0 [135, 152] [] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout710 : List Nat := [0, 2, 4, 17, 6, 8, 10, 12, 22, 22, 14, 16]
theorem chart710 : Lower true (varsX 2047) (mapped layout710) 13 :=
  priced _ 2047 895 13 13 1536 0 [65, 67, 101, 150, 135, 152] [] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout717 : List Nat := [22, 0, 2, 4, 6, 22, 8, 7, 10, 12, 14, 16]
theorem chart717 : Lower true (varsX 2047) (mapped layout717) 13 :=
  priced _ 2047 895 13 13 1536 0 [128, 81, 146, 99, 148, 101, 134, 151] [] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def layout722 : List Nat := [0, 2, 4, 6, 8, 13, 22, 22, 10, 12, 14, 16]
theorem chart722 : Lower true (varsX 2047) (mapped layout722) 13 :=
  priced _ 2047 895 13 13 1536 0 [32, 67, 101, 151] [] h1759_13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_9750.DeletionPrices
