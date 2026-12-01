import PEqualNP.Defs
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
namespace PEqualNP.Outside.Grant1796128897Frontier

/-- A canonically completed set of samples must inject into the full code. -/
theorem canonicalPrice {I X Y E A T : Type*} [Fintype I] [Fintype A] [Fintype T]
    (sample : I → X) (distinct : Function.Injective sample)
    (profile : X → Y) (exterior : X → E) (fill : Y → E)
    (fixed : ∀ i, exterior (sample i) = fill (profile (sample i)))
    (head : X → A) (rest : X → T) (decode : A → T → Y)
    (works : ∀ i, decode (head (sample i)) (rest (sample i)) = profile (sample i))
    (separates : ∀ i j, exterior (sample i) = exterior (sample j) →
      head (sample i) = head (sample j) → sample i = sample j) :
    Fintype.card I ≤ Fintype.card A * Fintype.card T := by
  let code : I → A × T := fun i => (head (sample i), rest (sample i))
  have injective : Function.Injective code := by
    intro i j h
    have hh : head (sample i) = head (sample j) := congrArg Prod.fst h
    have hr : rest (sample i) = rest (sample j) := congrArg Prod.snd h
    have profileEq : profile (sample i) = profile (sample j) := by
      rw [← works i, ← works j, hh, hr]
    exact distinct (separates i j ((fixed i).trans ((congrArg fill profileEq).trans (fixed j).symm)) hh)
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective code injective

abbrev W := BitVec 20
def panel : W := 38397
def exterior (x : W) : W := x &&& 1081
def profile (x : W) : W :=
    (if x.getLsbD 0 then 131233 else 0) |||
    (if x.getLsbD 2 then 524934 else 0) |||
    (if x.getLsbD 3 then 1293 else 0) |||
    (if x.getLsbD 4 then 2584 else 0) |||
    (if x.getLsbD 5 then 5170 else 0) |||
    (if x.getLsbD 6 then 10340 else 0) |||
    (if x.getLsbD 7 then 20680 else 0) |||
    (if x.getLsbD 8 then 41360 else 0) |||
    (if x.getLsbD 10 then 165440 else 0) |||
    (if x.getLsbD 12 then 661760 else 0) |||
    (if x.getLsbD 15 then 51203 else 0)
def fill (u : W) : W :=
    (if u &&& 131233 = 131233 then 1 else 0) |||
    (if u &&& 1293 = 1293 then 8 else 0) |||
    (if u &&& 2584 = 2584 then 16 else 0) |||
    (if u &&& 5170 = 5170 then 32 else 0) |||
    (if u &&& 165440 = 165440 then 1024 else 0)
def data : Array W := #[0,1,4,5,8,9,12,13,16,17,20,21,24,25,28,29,32,33,36,37,40,41,44,45,48,49,52,53,56,57,60,61,64,65,68,69,72,73,76,77,80,81,84,85,88,89,92,93,96,97,100,101,104,105,112,113,116,117,120,121,124,125,128,129,132,133,136,137,140,141,144,145,148,149,152,153,156,160,161,164,165,168,169,172,173,176,177,180,181,184,185,188,189,192,193,196,197,200,201,204,205,208,209,212,213,216,217,224,225,232,233,240,241,244,245,248,249,252,253,256,257,260,261,264,265,268,269,272,273,276,277,280,281,284,285,288,289,292,293,296,297,300,301,304,305,308,312,313,316,317,320,321,324,325,328,329,336,337,340,341,344,348,352,353,356,360,361,368,372,376,380,384,385,388,389,392,393,396,400,401,404,405,408,412,416,417,420,424,425,428,432,436,440,444,448,449,456,457,464,465,468,469,472,480,488,489,496,500,504,508,1024,1025,1028,1029,1032,1033,1036,1037,1040,1041,1044,1045,1048,1049,1052,1053,1056,1057,1060,1061,1064,1065,1069,1072,1073,1076,1077,1080,1081,1085,1088,1089,1092,1093,1096,1097,1101,1104,1105,1108,1109,1112,1113,1117,1120,1121,1124,1125,1136,1137,1140,1141,1144,1145,1149,1152,1153,1156,1157,1160,1161,1164,1165,1168,1169,1172,1176,1177,1180,1184,1185,1188,1189,1193,1197,1200,1201,1204,1205,1209,1213,1216,1217,1220,1221,1225,1229,1232,1233,1241,1264,1265,1268,1269,1273,1277,1280,1281,1284,1285,1288,1289,1292,1293,1296,1297,1300,1304,1305,1308,1309,1312,1313,1316,1317,1321,1325,1328,1329,1332,1337,1341,1344,1345,1348,1349,1360,1364,1369,1373,1376,1377,1380,1381,1392,1396,1401,1405,1408,1409,1412,1416,1417,1420,1424,1425,1428,1432,1433,1436,1440,1441,1444,1449,1453,1456,1457,1460,1465,1469,1488,1497,1520,1524,1529,1533,4096,4097,4100,4101,4104,4105,4108,4109,4112,4113,4116,4117,4120,4121,4124,4128,4129,4132,4133,4136,4137,4144,4145,4148,4152,4153,4157,4160,4161,4164,4165,4168,4169,4173,4176,4177,4180,4181,4184,4185,4192,4193,4196,4197,4200,4201,4208,4212,4216,4217,4221,4224,4225,4228,4229,4232,4233,4236,4237,4240,4241,4244,4245,4248,4249,4252,4256,4257,4265,4272,4273,4276,4281,4285,4288,4289,4292,4293,4297,4301,4304,4305,4308,4309,4313,4320,4329,4336,4340,4345,4349,4352,4353,4356,4357,4360,4361,4368,4369,4372,4373,4376,4377,4380,4384,4385,4388,4389,4393,4400,4401,4404,4409,4413,4416,4417,4420,4421,4425,4432,4433,4436,4437,4448,4449,4457,4480,4481,4488,4489,4496,4497,4500,4501,4512,4513,4521,4544,4545,4553,4560,4561,4564,4565,4576,4585,5120,5121,5124,5125,5128,5129,5132,5133,5136,5137,5140,5144,5145,5148,5152,5153,5156,5157,5168,5169,5172,5176,5177,5181,5184,5185,5188,5189,5192,5193,5197,5200,5208,5209,5216,5217,5220,5221,5232,5236,5240,5241,5245,5248,5249,5252,5256,5257,5260,5261,5264,5265,5268,5272,5273,5276,5296,5297,5300,5305,5309,5312,5316,5321,5325,5328,5337,5360,5364,5369,5373,5376,5377,5380,5392,5393,5396,5400,5401,5404,5408,5409,5412,5413,5424,5425,5428,5433,5437,5440,5441,5456,5465,5472,5473,5476,5477,5488,5492,5497,5501,5520,5521,5524,5528,5529,5532,5552,5553,5556,5561,5565,5584,5593,5616,5620,5625,5629,32768,32769,32772,32773,32776,32777,32780,32781,32784,32785,32788,32789,32792,32793,32796,32797,32800,32801,32804,32805,32808,32809,32816,32817,32820,32821,32824,32825,32828,32829,32832,32833,32836,32837,32840,32841,32844,32848,32849,32852,32853,32856,32860,32864,32865,32868,32872,32873,32880,32884,32888,32892,32896,32897,32900,32901,32904,32905,32908,32912,32913,32916,32917,32920,32924,32928,32929,32936,32937,32944,32948,32952,32956,32960,32961,32964,32965,32968,32969,32972,32976,32977,32980,32981,32992,32993,33000,33001,33008,33012,33016,33020,33024,33025,33028,33029,33032,33033,33040,33041,33044,33045,33048,33049,33052,33053,33056,33057,33060,33061,33064,33065,33072,33073,33080,33081,33084,33085,33088,33089,33092,33093,33096,33097,33104,33105,33108,33109,33112,33116,33120,33121,33124,33128,33129,33144,33148,33152,33153,33160,33168,33169,33172,33173,33176,33180,33184,33185,33192,33193,33200,33208,33212,33216,33217,33232,33233,33236,33237,33256,33257,33272,33276,33792,33793,33796,33797,33800,33801,33804,33805,33808,33809,33812,33813,33816,33817,33820,33821,33824,33825,33829,33840,33841,33845,33848,33849,33853,33856,33857,33861,33864,33865,33869,33872,33873,33877,33880,33881,33885,33888,33889,33893,33904,33905,33909,33912,33913,33917,33920,33921,33924,33925,33928,33929,33932,33933,33936,33940,33944,33948,33969,33973,33977,33981,33985,33989,33993,33997,34033,34037,34041,34045,34048,34049,34052,34053,34064,34065,34072,34073,34076,34077,34081,34085,34097,34105,34109,34113,34117,34137,34141,34145,34149,34169,34173,34192,34200,34204,34225,34233,34237,34297,34301,36864,36865,36868,36869,36872,36873,36876,36877,36880,36881,36884,36885,36888,36892,36896,36897,36901,36904,36905,36912,36913,36920,36921,36925,36928,36929,36933,36936,36937,36944,36945,36949,36960,36961,36968,36969,36992,36993,36996,36997,37000,37001,37008,37009,37012,37013,37025,37033,37057,37061,37065,37073,37077,37097,37120,37121,37124,37125,37128,37136,37137,37140,37141,37144,37148,37153,37157,37161,37169,37177,37181,37185,37189,37201,37205,37217,37225,37248,37249,37256,37264,37265,37268,37269,37281,37289,37313,37329,37333,37353,37888,37889,37892,37893,37896,37897,37900,37901,37904,37912,37916,37920,37921,37925,37936,37937,37944,37945,37949,37952,37953,37957,37960,37961,37965,37984,37985,37989,38008,38009,38013,38016,38017,38024,38025,38028,38029,38032,38040,38044,38065,38073,38077,38089,38093,38137,38141,38144,38148,38160,38168,38172,38177,38181,38193,38201,38205,38241,38245,38265,38269,38288,38296,38300,38321,38329,38333,38393,38397]
def row (n : Nat) : W := data[n]?.getD 0
def good (n : Nat) : Bool := if n < 1063 then decide (
  (row n &&& panel) = row n ∧ exterior (row n) = fill (profile (row n)) ∧
  (n=0 ∨ (row (n-1)).toNat < (row n).toNat)) else true
def block (k : Nat) := (List.range 16).all fun j => good (16*k+j)
private theorem block0 : block 0 = true := by decide +kernel
private theorem block1 : block 1 = true := by decide +kernel
private theorem block2 : block 2 = true := by decide +kernel
private theorem block3 : block 3 = true := by decide +kernel
private theorem block4 : block 4 = true := by decide +kernel
private theorem block5 : block 5 = true := by decide +kernel
private theorem block6 : block 6 = true := by decide +kernel
private theorem block7 : block 7 = true := by decide +kernel
private theorem block8 : block 8 = true := by decide +kernel
private theorem block9 : block 9 = true := by decide +kernel
private theorem block10 : block 10 = true := by decide +kernel
private theorem block11 : block 11 = true := by decide +kernel
private theorem block12 : block 12 = true := by decide +kernel
private theorem block13 : block 13 = true := by decide +kernel
private theorem block14 : block 14 = true := by decide +kernel
private theorem block15 : block 15 = true := by decide +kernel
private theorem block16 : block 16 = true := by decide +kernel
private theorem block17 : block 17 = true := by decide +kernel
private theorem block18 : block 18 = true := by decide +kernel
private theorem block19 : block 19 = true := by decide +kernel
private theorem block20 : block 20 = true := by decide +kernel
private theorem block21 : block 21 = true := by decide +kernel
private theorem block22 : block 22 = true := by decide +kernel
private theorem block23 : block 23 = true := by decide +kernel
private theorem block24 : block 24 = true := by decide +kernel
private theorem block25 : block 25 = true := by decide +kernel
private theorem block26 : block 26 = true := by decide +kernel
private theorem block27 : block 27 = true := by decide +kernel
private theorem block28 : block 28 = true := by decide +kernel
private theorem block29 : block 29 = true := by decide +kernel
private theorem block30 : block 30 = true := by decide +kernel
private theorem block31 : block 31 = true := by decide +kernel
private theorem block32 : block 32 = true := by decide +kernel
private theorem block33 : block 33 = true := by decide +kernel
private theorem block34 : block 34 = true := by decide +kernel
private theorem block35 : block 35 = true := by decide +kernel
private theorem block36 : block 36 = true := by decide +kernel
private theorem block37 : block 37 = true := by decide +kernel
private theorem block38 : block 38 = true := by decide +kernel
private theorem block39 : block 39 = true := by decide +kernel
private theorem block40 : block 40 = true := by decide +kernel
private theorem block41 : block 41 = true := by decide +kernel
private theorem block42 : block 42 = true := by decide +kernel
private theorem block43 : block 43 = true := by decide +kernel
private theorem block44 : block 44 = true := by decide +kernel
private theorem block45 : block 45 = true := by decide +kernel
private theorem block46 : block 46 = true := by decide +kernel
private theorem block47 : block 47 = true := by decide +kernel
private theorem block48 : block 48 = true := by decide +kernel
private theorem block49 : block 49 = true := by decide +kernel
private theorem block50 : block 50 = true := by decide +kernel
private theorem block51 : block 51 = true := by decide +kernel
private theorem block52 : block 52 = true := by decide +kernel
private theorem block53 : block 53 = true := by decide +kernel
private theorem block54 : block 54 = true := by decide +kernel
private theorem block55 : block 55 = true := by decide +kernel
private theorem block56 : block 56 = true := by decide +kernel
private theorem block57 : block 57 = true := by decide +kernel
private theorem block58 : block 58 = true := by decide +kernel
private theorem block59 : block 59 = true := by decide +kernel
private theorem block60 : block 60 = true := by decide +kernel
private theorem block61 : block 61 = true := by decide +kernel
private theorem block62 : block 62 = true := by decide +kernel
private theorem block63 : block 63 = true := by decide +kernel
private theorem block64 : block 64 = true := by decide +kernel
private theorem block65 : block 65 = true := by decide +kernel
private theorem block66 : block 66 = true := by decide +kernel
private theorem allBlocks (b : Fin 67) : block b.val = true := by
  fin_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
private theorem facts (i : Fin 1063) :
    (row i.val &&& panel) = row i.val ∧ exterior (row i.val) = fill (profile (row i.val)) ∧
    (i.val=0 ∨ (row (i.val-1)).toNat < (row i.val).toNat) := by
  let b : Fin 67 := ⟨i.val/16, by omega⟩
  have hb := List.all_eq_true.mp (allBlocks b) (i.val%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have ix : 16*(i.val/16)+i.val%16=i.val := by omega
  change good (16*(i.val/16)+i.val%16) = true at hb
  rw [ix] at hb
  simpa [good,i.isLt] using hb

private theorem mono : StrictMono (fun i : Fin 1063 => (row i.val).toNat) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h := (facts i.succ).2.2
  change i.val+1=0 ∨ (row (i.val+1-1)).toNat < (row (i.val+1)).toNat at h
  simpa using h

/-- Even the least expensive six-pin basis on this panel needs more than ten
    transmitted bits whenever the primary encoder separates each exterior slice. -/
theorem sixPinFloor (head : W → Fin 6 → Bool) (rest : W → Fin 4 → Bool)
    (decode : (Fin 6 → Bool) → (Fin 4 → Bool) → W)
    (works : ∀ x, (x &&& panel) = x → decode (head x) (rest x) = profile x)
    (separates : ∀ x y, (x &&& panel) = x → (y &&& panel) = y →
      exterior x = exterior y → head x = head y → x = y) : False := by
  have distinct : Function.Injective (fun i : Fin 1063 => row i.val) := by
    intro i j e
    exact mono.injective (congrArg BitVec.toNat e)
  have bound := canonicalPrice (fun i : Fin 1063 => row i.val) distinct profile exterior fill
    (fun i => (facts i).2.1) head rest decode (fun i => works _ (facts i).1)
    (fun i j => separates _ _ (facts i).1 (facts j).1)
  norm_num [Fintype.card_fun] at bound
end PEqualNP.Outside.Grant1796128897Frontier
