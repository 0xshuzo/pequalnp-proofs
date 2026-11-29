import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10009.GoldPrice
abbrev W := BitVec 31
def columns : Array W := #[184551458,369102916,738205832,1476411664,805339681,1610679362,1073875077,266507,533014,1066028,2132056,4264112,8528224,17056448,34112896,68225792,136451584,272903168,545806336,1091612672,35741697,71483394,142966788,285933576,571867152,1143734304,139984961,279969922,559939844,1119879688,92275729]
def ones (x : W) : Nat :=
  let bytes : Array Nat := #[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8]
  bytes[x.toNat%256]! + bytes[(x.toNat/256)%256]! +
  bytes[(x.toNat/65536)%256]! + bytes[x.toNat/16777216]!
def shape (a : Nat) : W :=
  (if a.testBit 0 then 58121 else 0) ^^^
  (if a.testBit 1 then 929936 else 0) ^^^
  (if a.testBit 2 then 1451733 else 0) ^^^
  (if a.testBit 3 then 2111244 else 0) ^^^
  (if a.testBit 4 then 4683344 else 0) ^^^
  (if a.testBit 5 then 8605716 else 0) ^^^
  (if a.testBit 6 then 67502729 else 0) ^^^
  (if a.testBit 7 then 268661580 else 0) ^^^
  (if a.testBit 8 then 537265553 else 0) ^^^
  (if a.testBit 9 then 1073770884 else 0)
def tabs : Array (Array W) := #[
  #[1958737885, 1141482589, 1141482573, 1140850753, 67108864],
  #[1769992123, 135481531, 135481499, 134217859, 134217728],
  #[1392500599, 270963062, 270962998, 268435718, 268435456],
  #[637517551, 541926124, 541925996, 536871436, 536870912],
  #[1275035102, 1083852248, 1083851992, 1073742872, 1073741824],
  #[402586557, 20220849, 20220337, 2097, 1],
  #[805173114, 40441698, 40440674, 4194, 2],
  #[1610346228, 80883396, 80881348, 8388, 4],
  #[1073208809, 161766792, 161762696, 16776, 8],
  #[2146417618, 323533584, 323525392, 33552, 16],
  #[2145351589, 647067168, 647050784, 67104, 32],
  #[2143219531, 1294134336, 1294101568, 134208, 64],
  #[2138955415, 440785025, 440719489, 268416, 128],
  #[2130427183, 881570050, 881438978, 536832, 256],
  #[2113370719, 1763140100, 1762877956, 1073664, 512],
  #[2079257791, 1378796553, 1378272265, 2147328, 1024],
  #[2011031935, 610109459, 609060883, 4294656, 2048],
  #[1874580223, 1220218918, 1218121766, 8589312, 4096],
  #[1601676799, 292954189, 288759885, 17178624, 8192],
  #[1055869951, 585908378, 577519770, 34357248, 16384],
  #[2111739902, 1171816756, 1155039540, 68714496, 32768],
  #[2075996157, 196149865, 162595433, 137428992, 65536],
  #[2004508667, 392299730, 325190866, 274857984, 131072],
  #[1861533687, 784599460, 650381732, 549715968, 262144],
  #[1575583727, 1569198920, 1300763464, 1099431936, 524288],
  #[1003683807, 990914193, 454043281, 51380225, 1048576],
  #[2007367614, 1981828386, 908086562, 102760450, 2097152],
  #[1867251581, 1816173125, 1816173124, 205520900, 4194304],
  #[1587019515, 1484862603, 1484862601, 411041800, 8388608],
  #[1026555383, 822241559, 822241555, 822083600, 16777216],
  #[2053110766, 1644483118, 1644483110, 1644167200, 33554432]]
def mass (a : W) (j : Nat) : Nat :=
  (tabs[j]?.getD #[]).foldl (fun v b => v + ones (a &&& b)) 0
def area (a : W) := (List.range 31).foldl (fun v j =>
   if a &&& (columns[j]?.getD 0) == 0 then v + mass a j else v) 0
def fits (a : Nat) : Bool :=
  let w := shape a
  decide (area w ≤ 98 ∧ mass w 0 ≤ 40)
def page (k : Nat) : Bool := (List.range 32).all (fun j => fits (32*k+j))
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
theorem p0 : page 0=true := by decide +kernel
theorem p1 : page 1=true := by decide +kernel
theorem p2 : page 2=true := by decide +kernel
theorem p3 : page 3=true := by decide +kernel
theorem p4 : page 4=true := by decide +kernel
theorem p5 : page 5=true := by decide +kernel
theorem p6 : page 6=true := by decide +kernel
theorem p7 : page 7=true := by decide +kernel
theorem p8 : page 8=true := by decide +kernel
theorem p9 : page 9=true := by decide +kernel
theorem p10 : page 10=true := by decide +kernel
theorem p11 : page 11=true := by decide +kernel
theorem p12 : page 12=true := by decide +kernel
theorem p13 : page 13=true := by decide +kernel
theorem p14 : page 14=true := by decide +kernel
theorem p15 : page 15=true := by decide +kernel
theorem p16 : page 16=true := by decide +kernel
theorem p17 : page 17=true := by decide +kernel
theorem p18 : page 18=true := by decide +kernel
theorem p19 : page 19=true := by decide +kernel
theorem p20 : page 20=true := by decide +kernel
theorem p21 : page 21=true := by decide +kernel
theorem p22 : page 22=true := by decide +kernel
theorem p23 : page 23=true := by decide +kernel
theorem p24 : page 24=true := by decide +kernel
theorem p25 : page 25=true := by decide +kernel
theorem p26 : page 26=true := by decide +kernel
theorem p27 : page 27=true := by decide +kernel
theorem p28 : page 28=true := by decide +kernel
theorem p29 : page 29=true := by decide +kernel
theorem p30 : page 30=true := by decide +kernel
theorem p31 : page 31=true := by decide +kernel
theorem allPages : ∀ j : Fin 32,page j.val=true := by
  intro j
  fin_cases j
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14
  · exact p15
  · exact p16
  · exact p17
  · exact p18
  · exact p19
  · exact p20
  · exact p21
  · exact p22
  · exact p23
  · exact p24
  · exact p25
  · exact p26
  · exact p27
  · exact p28
  · exact p29
  · exact p30
  · exact p31
theorem values (i : Fin 1024) : area (shape i.val) ≤ 98 ∧ mass (shape i.val) 0 ≤ 40 := by
  have q : i.val / 32 < 32 := by omega
  have r := List.all_eq_true.mp (allPages ⟨i.val/32,q⟩) (i.val%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have e : 32*(i.val/32)+i.val%32=i.val := by omega
  change fits (32*(i.val/32)+i.val%32)=true at r
  rw [e] at r
  exact of_decide_eq_true r
end PEqualNP.Outside.L_meta_10009.GoldPrice
