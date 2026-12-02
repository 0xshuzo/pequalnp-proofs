import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_230_aux.SkewCofactors
noncomputable section

def q00 (a b c : ℂ) : ℂ := -174*a - 174*b
def q01 (a b c : ℂ) : ℂ := 459*a + 121*b - 87*c
def q02 (a b c : ℂ) : ℂ := 121*a + 459*b + 87*c
def q03 (a b c : ℂ) : ℂ := 484*a + 242*c
def q04 (a b c : ℂ) : ℂ := 242*a + 242*b
def q05 (a b c : ℂ) : ℂ := 484*b - 242*c
def q10 (a b c : ℂ) : ℂ := -1034*a + 396*b
def q11 (a b c : ℂ) : ℂ := -868*a - 10*b + 198*c
def q12 (a b c : ℂ) : ℂ := -517*a + 55*b + 517*c
def q13 (a b c : ℂ) : ℂ := -94*a - 20*c
def q14 (a b c : ℂ) : ℂ := -143*a - 47*b + 923*c
def q15 (a b c : ℂ) : ℂ := -286*b + 1034*c
def q20 (a b c : ℂ) : ℂ := 396*a - 1034*b
def q21 (a b c : ℂ) : ℂ := 55*a - 517*b - 517*c
def q22 (a b c : ℂ) : ℂ := -10*a - 868*b - 198*c
def q23 (a b c : ℂ) : ℂ := -286*a - 1034*c
def q24 (a b c : ℂ) : ℂ := -47*a - 143*b - 923*c
def q25 (a b c : ℂ) : ℂ := -94*b + 20*c
def q30 (a b c : ℂ) : ℂ := 1504*a - 576*b
def q31 (a b c : ℂ) : ℂ := 32*a - 176*b - 288*c
def q32 (a b c : ℂ) : ℂ := 208*b - 752*c
def q33 (a b c : ℂ) : ℂ := -704*a - 352*c
def q34 (a b c : ℂ) : ℂ := -352*b + 176*c
def q35 (a b c : ℂ) : ℂ := 0
def q40 (a b c : ℂ) : ℂ := -576*a + 1504*b
def q41 (a b c : ℂ) : ℂ := 208*a + 752*c
def q42 (a b c : ℂ) : ℂ := -176*a + 32*b + 288*c
def q43 (a b c : ℂ) : ℂ := 0
def q44 (a b c : ℂ) : ℂ := -352*a - 176*c
def q45 (a b c : ℂ) : ℂ := -704*b + 352*c
def q50 (a b c : ℂ) : ℂ := 0
def q51 (a b c : ℂ) : ℂ := -288*a + 752*b
def q52 (a b c : ℂ) : ℂ := 752*a - 288*b
def q53 (a b c : ℂ) : ℂ := 416*a + 1504*c
def q54 (a b c : ℂ) : ℂ := 208*a + 208*b
def q55 (a b c : ℂ) : ℂ := 416*b - 1504*c
def minor0 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v01 := q01 a b c
  let v02 := q02 a b c
  let v03 := q03 a b c
  let v10 := q10 a b c
  let v11 := q11 a b c
  let v12 := q12 a b c
  let v13 := q13 a b c
  let v20 := q20 a b c
  let v21 := q21 a b c
  let v22 := q22 a b c
  let v23 := q23 a b c
  let v30 := q30 a b c
  let v31 := q31 a b c
  let v32 := q32 a b c
  let v33 := q33 a b c
  v00*v11*v22*v33 - v00*v11*v23*v32 - v00*v12*v21*v33 + v00*v12*v23*v31 + v00*v13*v21*v32 - v00*v13*v22*v31 - v01*v10*v22*v33 + v01*v10*v23*v32 + v01*v12*v20*v33 - v01*v12*v23*v30 - v01*v13*v20*v32 + v01*v13*v22*v30 + v02*v10*v21*v33 - v02*v10*v23*v31 - v02*v11*v20*v33 + v02*v11*v23*v30 + v02*v13*v20*v31 - v02*v13*v21*v30 - v03*v10*v21*v32 + v03*v10*v22*v31 + v03*v11*v20*v32 - v03*v11*v22*v30 - v03*v12*v20*v31 + v03*v12*v21*v30
def p0 (a b c : ℂ) : ℂ := -591437*a^4 + 377812*a^3*b - 1868546*a^3*c + 3112335*a^2*b^2 + 5177678*a^2*b*c + 2546635*a^2*c^2 + 1585386*a*b^3 + 1483524*a*b^2*c - 6887790*a*b*c^2
set_option maxHeartbeats 4000000 in
theorem minor0_identity (a b c : ℂ) : minor0 a b c = 53248 * p0 a b c := by
  unfold minor0 p0 q00 q01 q02 q03 q10 q11 q12 q13 q20 q21 q22 q23 q30 q31 q32 q33
  ring
def minor1 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v01 := q01 a b c
  let v02 := q02 a b c
  let v04 := q04 a b c
  let v10 := q10 a b c
  let v11 := q11 a b c
  let v12 := q12 a b c
  let v14 := q14 a b c
  let v20 := q20 a b c
  let v21 := q21 a b c
  let v22 := q22 a b c
  let v24 := q24 a b c
  let v30 := q30 a b c
  let v31 := q31 a b c
  let v32 := q32 a b c
  let v34 := q34 a b c
  v00*v11*v22*v34 - v00*v11*v24*v32 - v00*v12*v21*v34 + v00*v12*v24*v31 + v00*v14*v21*v32 - v00*v14*v22*v31 - v01*v10*v22*v34 + v01*v10*v24*v32 + v01*v12*v20*v34 - v01*v12*v24*v30 - v01*v14*v20*v32 + v01*v14*v22*v30 + v02*v10*v21*v34 - v02*v10*v24*v31 - v02*v11*v20*v34 + v02*v11*v24*v30 + v02*v14*v20*v31 - v02*v14*v21*v30 - v04*v10*v21*v32 + v04*v10*v22*v31 + v04*v11*v20*v32 - v04*v11*v22*v30 - v04*v12*v20*v31 + v04*v12*v21*v30
def p1 (a b c : ℂ) : ℂ := -362637*a^4 - 1630486*a^3*b - 2647062*a^3*c - 229608*a^2*b^2 - 299802*a^2*b*c + 3443895*a^2*c^2 + 1830934*a*b^3 + 3089022*a*b^2*c + 792693*b^4 + 741762*b^3*c - 3443895*b^2*c^2
set_option maxHeartbeats 4000000 in
theorem minor1_identity (a b c : ℂ) : minor1 a b c = 53248 * p1 a b c := by
  unfold minor1 p1 q00 q01 q02 q04 q10 q11 q12 q14 q20 q21 q22 q24 q30 q31 q32 q34
  ring
def minor2 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v01 := q01 a b c
  let v02 := q02 a b c
  let v05 := q05 a b c
  let v10 := q10 a b c
  let v11 := q11 a b c
  let v12 := q12 a b c
  let v15 := q15 a b c
  let v20 := q20 a b c
  let v21 := q21 a b c
  let v22 := q22 a b c
  let v25 := q25 a b c
  let v30 := q30 a b c
  let v31 := q31 a b c
  let v32 := q32 a b c
  let v35 := q35 a b c
  v00*v11*v22*v35 - v00*v11*v25*v32 - v00*v12*v21*v35 + v00*v12*v25*v31 + v00*v15*v21*v32 - v00*v15*v22*v31 - v01*v10*v22*v35 + v01*v10*v25*v32 + v01*v12*v20*v35 - v01*v12*v25*v30 - v01*v15*v20*v32 + v01*v15*v22*v30 + v02*v10*v21*v35 - v02*v10*v25*v31 - v02*v11*v20*v35 + v02*v11*v25*v30 + v02*v15*v20*v31 - v02*v15*v21*v30 - v05*v10*v21*v32 + v05*v10*v22*v31 + v05*v11*v20*v32 - v05*v11*v22*v30 - v05*v12*v20*v31 + v05*v12*v21*v30
def p2 (a b c : ℂ) : ℂ := -725274*a^3*b - 2669535*a^2*b^2 - 5294124*a^2*b*c - 837028*a*b^3 + 1268942*a*b^2*c + 6887790*a*b*c^2 + 549533*b^4 + 1000366*b^3*c - 2546635*b^2*c^2
set_option maxHeartbeats 4000000 in
theorem minor2_identity (a b c : ℂ) : minor2 a b c = 53248 * p2 a b c := by
  unfold minor2 p2 q00 q01 q02 q05 q10 q11 q12 q15 q20 q21 q22 q25 q30 q31 q32 q35
  ring
def minor3 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v01 := q01 a b c
  let v03 := q03 a b c
  let v04 := q04 a b c
  let v10 := q10 a b c
  let v11 := q11 a b c
  let v13 := q13 a b c
  let v14 := q14 a b c
  let v20 := q20 a b c
  let v21 := q21 a b c
  let v23 := q23 a b c
  let v24 := q24 a b c
  let v30 := q30 a b c
  let v31 := q31 a b c
  let v33 := q33 a b c
  let v34 := q34 a b c
  v00*v11*v23*v34 - v00*v11*v24*v33 - v00*v13*v21*v34 + v00*v13*v24*v31 + v00*v14*v21*v33 - v00*v14*v23*v31 - v01*v10*v23*v34 + v01*v10*v24*v33 + v01*v13*v20*v34 - v01*v13*v24*v30 - v01*v14*v20*v33 + v01*v14*v23*v30 + v03*v10*v21*v34 - v03*v10*v24*v31 - v03*v11*v20*v34 + v03*v11*v24*v30 + v03*v14*v20*v31 - v03*v14*v21*v30 - v04*v10*v21*v33 + v04*v10*v23*v31 + v04*v11*v20*v33 - v04*v11*v23*v30 - v04*v13*v20*v31 + v04*v13*v21*v30
def p3 (a b c : ℂ) : ℂ := -5266217*a^4 - 8016830*a^3*b - 33592052*a^3*c - 2010393*a^2*b^2 - 52111930*a^2*b*c - 59558837*a^2*c^2 - 20610018*a*b^2*c - 19285812*a*b*c^2 + 89541270*a*c^3
set_option maxHeartbeats 4000000 in
theorem minor3_identity (a b c : ℂ) : minor3 a b c = 4096 * p3 a b c := by
  unfold minor3 p3 q00 q01 q03 q04 q10 q11 q13 q14 q20 q21 q23 q24 q30 q31 q33 q34
  ring
def minor4 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v01 := q01 a b c
  let v03 := q03 a b c
  let v05 := q05 a b c
  let v10 := q10 a b c
  let v11 := q11 a b c
  let v13 := q13 a b c
  let v15 := q15 a b c
  let v20 := q20 a b c
  let v21 := q21 a b c
  let v23 := q23 a b c
  let v25 := q25 a b c
  let v30 := q30 a b c
  let v31 := q31 a b c
  let v33 := q33 a b c
  let v35 := q35 a b c
  v00*v11*v23*v35 - v00*v11*v25*v33 - v00*v13*v21*v35 + v00*v13*v25*v31 + v00*v15*v21*v33 - v00*v15*v23*v31 - v01*v10*v23*v35 + v01*v10*v25*v33 + v01*v13*v20*v35 - v01*v13*v25*v30 - v01*v15*v20*v33 + v01*v15*v23*v30 + v03*v10*v21*v35 - v03*v10*v25*v31 - v03*v11*v20*v35 + v03*v11*v25*v30 + v03*v15*v20*v31 - v03*v15*v21*v30 - v05*v10*v21*v33 + v05*v10*v23*v31 + v05*v11*v20*v33 - v05*v11*v23*v30 - v05*v13*v20*v31 + v05*v13*v21*v30
def p4 (a b c : ℂ) : ℂ := -5266217*a^3*b - 7688681*a^3*c - 8016830*a^2*b^2 - 28680496*a^2*b*c - 24291098*a^2*c^2 - 2010393*a*b^3 - 11651575*a*b^2*c + 7750977*a*b*c^2 + 33106255*a*c^3
set_option maxHeartbeats 4000000 in
theorem minor4_identity (a b c : ℂ) : minor4 a b c = 8192 * p4 a b c := by
  unfold minor4 p4 q00 q01 q03 q05 q10 q11 q13 q15 q20 q21 q23 q25 q30 q31 q33 q35
  ring
def minor5 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v01 := q01 a b c
  let v04 := q04 a b c
  let v05 := q05 a b c
  let v10 := q10 a b c
  let v11 := q11 a b c
  let v14 := q14 a b c
  let v15 := q15 a b c
  let v20 := q20 a b c
  let v21 := q21 a b c
  let v24 := q24 a b c
  let v25 := q25 a b c
  let v30 := q30 a b c
  let v31 := q31 a b c
  let v34 := q34 a b c
  let v35 := q35 a b c
  v00*v11*v24*v35 - v00*v11*v25*v34 - v00*v14*v21*v35 + v00*v14*v25*v31 + v00*v15*v21*v34 - v00*v15*v24*v31 - v01*v10*v24*v35 + v01*v10*v25*v34 + v01*v14*v20*v35 - v01*v14*v25*v30 - v01*v15*v20*v34 + v01*v15*v24*v30 + v04*v10*v21*v35 - v04*v10*v25*v31 - v04*v11*v20*v35 + v04*v11*v25*v30 + v04*v15*v20*v31 - v04*v15*v21*v30 - v05*v10*v21*v34 + v05*v10*v24*v31 + v05*v11*v20*v34 - v05*v11*v24*v30 - v05*v14*v20*v31 + v05*v14*v21*v30
def p5 (a b c : ℂ) : ℂ := -9428562*a^3*c - 5266217*a^2*b^2 - 42392636*a^2*b*c - 68823612*a^2*c^2 - 8016830*a*b^3 - 39561860*a*b^2*c - 7794852*a*b*c^2 + 89541270*a*c^3 - 2010393*b^4 - 4507646*b^3*c + 20755735*b^2*c^2
set_option maxHeartbeats 4000000 in
theorem minor5_identity (a b c : ℂ) : minor5 a b c = 4096 * p5 a b c := by
  unfold minor5 p5 q00 q01 q04 q05 q10 q11 q14 q15 q20 q21 q24 q25 q30 q31 q34 q35
  ring
def minor6 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v02 := q02 a b c
  let v03 := q03 a b c
  let v04 := q04 a b c
  let v10 := q10 a b c
  let v12 := q12 a b c
  let v13 := q13 a b c
  let v14 := q14 a b c
  let v20 := q20 a b c
  let v22 := q22 a b c
  let v23 := q23 a b c
  let v24 := q24 a b c
  let v30 := q30 a b c
  let v32 := q32 a b c
  let v33 := q33 a b c
  let v34 := q34 a b c
  v00*v12*v23*v34 - v00*v12*v24*v33 - v00*v13*v22*v34 + v00*v13*v24*v32 + v00*v14*v22*v33 - v00*v14*v23*v32 - v02*v10*v23*v34 + v02*v10*v24*v33 + v02*v13*v20*v34 - v02*v13*v24*v30 - v02*v14*v20*v33 + v02*v14*v23*v30 + v03*v10*v22*v34 - v03*v10*v24*v32 - v03*v12*v20*v34 + v03*v12*v24*v30 + v03*v14*v20*v32 - v03*v14*v22*v30 - v04*v10*v22*v33 + v04*v10*v23*v32 + v04*v12*v20*v33 - v04*v12*v23*v30 - v04*v13*v20*v32 + v04*v13*v22*v30
def p6 (a b c : ℂ) : ℂ := -1296999*a^4 + 9219518*a^3*b + 9824386*a^3*c + 9776297*a^2*b^2 - 19260020*a^2*b*c - 20755735*a^2*c^2 - 47604284*a*b^2*c - 80314572*a*b*c^2 - 20610018*b^3*c - 19285812*b^2*c^2 + 89541270*b*c^3
set_option maxHeartbeats 4000000 in
theorem minor6_identity (a b c : ℂ) : minor6 a b c = 4096 * p6 a b c := by
  unfold minor6 p6 q00 q02 q03 q04 q10 q12 q13 q14 q20 q22 q23 q24 q30 q32 q33 q34
  ring
def minor7 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v02 := q02 a b c
  let v03 := q03 a b c
  let v05 := q05 a b c
  let v10 := q10 a b c
  let v12 := q12 a b c
  let v13 := q13 a b c
  let v15 := q15 a b c
  let v20 := q20 a b c
  let v22 := q22 a b c
  let v23 := q23 a b c
  let v25 := q25 a b c
  let v30 := q30 a b c
  let v32 := q32 a b c
  let v33 := q33 a b c
  let v35 := q35 a b c
  v00*v12*v23*v35 - v00*v12*v25*v33 - v00*v13*v22*v35 + v00*v13*v25*v32 + v00*v15*v22*v33 - v00*v15*v23*v32 - v02*v10*v23*v35 + v02*v10*v25*v33 + v02*v13*v20*v35 - v02*v13*v25*v30 - v02*v15*v20*v33 + v02*v15*v23*v30 + v03*v10*v22*v35 - v03*v10*v25*v32 - v03*v12*v20*v35 + v03*v12*v25*v30 + v03*v15*v20*v32 - v03*v15*v22*v30 - v05*v10*v22*v33 + v05*v10*v23*v32 + v05*v12*v20*v33 - v05*v12*v23*v30 - v05*v13*v20*v32 + v05*v13*v22*v30
def p7 (a b c : ℂ) : ℂ := -1296999*a^3*b + 9219518*a^2*b^2 + 2135705*a^2*b*c + 9776297*a*b^3 - 14348464*a*b^2*c - 45046833*a*b*c^2 - 7143929*b^3*c - 13004758*b^2*c^2 + 33106255*b*c^3
set_option maxHeartbeats 4000000 in
theorem minor7_identity (a b c : ℂ) : minor7 a b c = 8192 * p7 a b c := by
  unfold minor7 p7 q00 q02 q03 q05 q10 q12 q13 q15 q20 q22 q23 q25 q30 q32 q33 q35
  ring
def minor8 (a b c : ℂ) : ℂ :=
  let v01 := q01 a b c
  let v02 := q02 a b c
  let v03 := q03 a b c
  let v04 := q04 a b c
  let v11 := q11 a b c
  let v12 := q12 a b c
  let v13 := q13 a b c
  let v14 := q14 a b c
  let v21 := q21 a b c
  let v22 := q22 a b c
  let v23 := q23 a b c
  let v24 := q24 a b c
  let v31 := q31 a b c
  let v32 := q32 a b c
  let v33 := q33 a b c
  let v34 := q34 a b c
  v01*v12*v23*v34 - v01*v12*v24*v33 - v01*v13*v22*v34 + v01*v13*v24*v32 + v01*v14*v22*v33 - v01*v14*v23*v32 - v02*v11*v23*v34 + v02*v11*v24*v33 + v02*v13*v21*v34 - v02*v13*v24*v31 - v02*v14*v21*v33 + v02*v14*v23*v31 + v03*v11*v22*v34 - v03*v11*v24*v32 - v03*v12*v21*v34 + v03*v12*v24*v31 + v03*v14*v21*v32 - v03*v14*v22*v31 - v04*v11*v22*v33 + v04*v11*v23*v32 + v04*v12*v21*v33 - v04*v12*v23*v31 - v04*v13*v21*v32 + v04*v13*v22*v31
def p8 (a b c : ℂ) : ℂ := 2179089*a^4 + 10032990*a^3*b + 15935018*a^3*c + 6626961*a^2*b^2 + 3940438*a^2*b*c - 29178968*a^2*c^2 - 23802142*a*b*c^2 - 40157286*a*c^3 - 10305009*b^2*c^2 - 9642906*b*c^3 + 44770635*c^4
set_option maxHeartbeats 4000000 in
theorem minor8_identity (a b c : ℂ) : minor8 a b c = 4096 * p8 a b c := by
  unfold minor8 p8 q01 q02 q03 q04 q11 q12 q13 q14 q21 q22 q23 q24 q31 q32 q33 q34
  ring
def minor9 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v01 := q01 a b c
  let v02 := q02 a b c
  let v03 := q03 a b c
  let v10 := q10 a b c
  let v11 := q11 a b c
  let v12 := q12 a b c
  let v13 := q13 a b c
  let v20 := q20 a b c
  let v21 := q21 a b c
  let v22 := q22 a b c
  let v23 := q23 a b c
  let v40 := q40 a b c
  let v41 := q41 a b c
  let v42 := q42 a b c
  let v43 := q43 a b c
  v00*v11*v22*v43 - v00*v11*v23*v42 - v00*v12*v21*v43 + v00*v12*v23*v41 + v00*v13*v21*v42 - v00*v13*v22*v41 - v01*v10*v22*v43 + v01*v10*v23*v42 + v01*v12*v20*v43 - v01*v12*v23*v40 - v01*v13*v20*v42 + v01*v13*v22*v40 + v02*v10*v21*v43 - v02*v10*v23*v41 - v02*v11*v20*v43 + v02*v11*v23*v40 + v02*v13*v20*v41 - v02*v13*v21*v40 - v03*v10*v21*v42 + v03*v10*v22*v41 + v03*v11*v20*v42 - v03*v11*v22*v40 - v03*v12*v20*v41 + v03*v12*v21*v40
def p9 (a b c : ℂ) : ℂ := 549533*a^4 - 837028*a^3*b - 1000366*a^3*c - 2669535*a^2*b^2 - 1268942*a^2*b*c - 2546635*a^2*c^2 - 725274*a*b^3 + 5294124*a*b^2*c + 6887790*a*b*c^2
set_option maxHeartbeats 4000000 in
theorem minor9_identity (a b c : ℂ) : minor9 a b c = 53248 * p9 a b c := by
  unfold minor9 p9 q00 q01 q02 q03 q10 q11 q12 q13 q20 q21 q22 q23 q40 q41 q42 q43
  ring
def minor10 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v01 := q01 a b c
  let v02 := q02 a b c
  let v04 := q04 a b c
  let v10 := q10 a b c
  let v11 := q11 a b c
  let v12 := q12 a b c
  let v14 := q14 a b c
  let v20 := q20 a b c
  let v21 := q21 a b c
  let v22 := q22 a b c
  let v24 := q24 a b c
  let v40 := q40 a b c
  let v41 := q41 a b c
  let v42 := q42 a b c
  let v44 := q44 a b c
  v00*v11*v22*v44 - v00*v11*v24*v42 - v00*v12*v21*v44 + v00*v12*v24*v41 + v00*v14*v21*v42 - v00*v14*v22*v41 - v01*v10*v22*v44 + v01*v10*v24*v42 + v01*v12*v20*v44 - v01*v12*v24*v40 - v01*v14*v20*v42 + v01*v14*v22*v40 + v02*v10*v21*v44 - v02*v10*v24*v41 - v02*v11*v20*v44 + v02*v11*v24*v40 + v02*v14*v20*v41 - v02*v14*v21*v40 - v04*v10*v21*v42 + v04*v10*v22*v41 + v04*v11*v20*v42 - v04*v11*v22*v40 - v04*v12*v20*v41 + v04*v12*v21*v40
def p10 (a b c : ℂ) : ℂ := 792693*a^4 + 1830934*a^3*b - 741762*a^3*c - 229608*a^2*b^2 - 3089022*a^2*b*c - 3443895*a^2*c^2 - 1630486*a*b^3 + 299802*a*b^2*c - 362637*b^4 + 2647062*b^3*c + 3443895*b^2*c^2
set_option maxHeartbeats 4000000 in
theorem minor10_identity (a b c : ℂ) : minor10 a b c = 53248 * p10 a b c := by
  unfold minor10 p10 q00 q01 q02 q04 q10 q11 q12 q14 q20 q21 q22 q24 q40 q41 q42 q44
  ring
def minor11 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v01 := q01 a b c
  let v02 := q02 a b c
  let v05 := q05 a b c
  let v10 := q10 a b c
  let v11 := q11 a b c
  let v12 := q12 a b c
  let v15 := q15 a b c
  let v20 := q20 a b c
  let v21 := q21 a b c
  let v22 := q22 a b c
  let v25 := q25 a b c
  let v40 := q40 a b c
  let v41 := q41 a b c
  let v42 := q42 a b c
  let v45 := q45 a b c
  v00*v11*v22*v45 - v00*v11*v25*v42 - v00*v12*v21*v45 + v00*v12*v25*v41 + v00*v15*v21*v42 - v00*v15*v22*v41 - v01*v10*v22*v45 + v01*v10*v25*v42 + v01*v12*v20*v45 - v01*v12*v25*v40 - v01*v15*v20*v42 + v01*v15*v22*v40 + v02*v10*v21*v45 - v02*v10*v25*v41 - v02*v11*v20*v45 + v02*v11*v25*v40 + v02*v15*v20*v41 - v02*v15*v21*v40 - v05*v10*v21*v42 + v05*v10*v22*v41 + v05*v11*v20*v42 - v05*v11*v22*v40 - v05*v12*v20*v41 + v05*v12*v21*v40
def p11 (a b c : ℂ) : ℂ := 1585386*a^3*b + 3112335*a^2*b^2 - 1483524*a^2*b*c + 377812*a*b^3 - 5177678*a*b^2*c - 6887790*a*b*c^2 - 591437*b^4 + 1868546*b^3*c + 2546635*b^2*c^2
set_option maxHeartbeats 4000000 in
theorem minor11_identity (a b c : ℂ) : minor11 a b c = 53248 * p11 a b c := by
  unfold minor11 p11 q00 q01 q02 q05 q10 q11 q12 q15 q20 q21 q22 q25 q40 q41 q42 q45
  ring
def minor12 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v01 := q01 a b c
  let v03 := q03 a b c
  let v04 := q04 a b c
  let v10 := q10 a b c
  let v11 := q11 a b c
  let v13 := q13 a b c
  let v14 := q14 a b c
  let v20 := q20 a b c
  let v21 := q21 a b c
  let v23 := q23 a b c
  let v24 := q24 a b c
  let v40 := q40 a b c
  let v41 := q41 a b c
  let v43 := q43 a b c
  let v44 := q44 a b c
  v00*v11*v23*v44 - v00*v11*v24*v43 - v00*v13*v21*v44 + v00*v13*v24*v41 + v00*v14*v21*v43 - v00*v14*v23*v41 - v01*v10*v23*v44 + v01*v10*v24*v43 + v01*v13*v20*v44 - v01*v13*v24*v40 - v01*v14*v20*v43 + v01*v14*v23*v40 + v03*v10*v21*v44 - v03*v10*v24*v41 - v03*v11*v20*v44 + v03*v11*v24*v40 + v03*v14*v20*v41 - v03*v14*v21*v40 - v04*v10*v21*v43 + v04*v10*v23*v41 + v04*v11*v20*v43 - v04*v11*v23*v40 - v04*v13*v20*v41 + v04*v13*v21*v40
def p12 (a b c : ℂ) : ℂ := 9776297*a^4 + 9219518*a^3*b + 25229828*a^3*c - 1296999*a^2*b^2 + 32568250*a^2*b*c - 28550587*a^2*c^2 + 9428562*a*b^2*c - 68823612*a*b*c^2 - 89541270*a*c^3
set_option maxHeartbeats 4000000 in
theorem minor12_identity (a b c : ℂ) : minor12 a b c = 4096 * p12 a b c := by
  unfold minor12 p12 q00 q01 q03 q04 q10 q11 q13 q14 q20 q21 q23 q24 q40 q41 q43 q44
  ring
def minor13 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v01 := q01 a b c
  let v02 := q02 a b c
  let v03 := q03 a b c
  let v10 := q10 a b c
  let v11 := q11 a b c
  let v12 := q12 a b c
  let v13 := q13 a b c
  let v30 := q30 a b c
  let v31 := q31 a b c
  let v32 := q32 a b c
  let v33 := q33 a b c
  let v40 := q40 a b c
  let v41 := q41 a b c
  let v42 := q42 a b c
  let v43 := q43 a b c
  v00*v11*v32*v43 - v00*v11*v33*v42 - v00*v12*v31*v43 + v00*v12*v33*v41 + v00*v13*v31*v42 - v00*v13*v32*v41 - v01*v10*v32*v43 + v01*v10*v33*v42 + v01*v12*v30*v43 - v01*v12*v33*v40 - v01*v13*v30*v42 + v01*v13*v32*v40 + v02*v10*v31*v43 - v02*v10*v33*v41 - v02*v11*v30*v43 + v02*v11*v33*v40 + v02*v13*v30*v41 - v02*v13*v31*v40 - v03*v10*v31*v42 + v03*v10*v32*v41 + v03*v11*v30*v42 - v03*v11*v32*v40 - v03*v12*v30*v41 + v03*v12*v31*v40
def p13 (a b c : ℂ) : ℂ := 669295*a^4 - 3077078*a^3*b + 1061164*a^3*c + 3455019*a^2*b^2 - 3501862*a^2*b*c + 363805*a^2*c^2 - 48708*a*b^3 + 1757574*a*b^2*c - 983970*a*b*c^2
set_option maxHeartbeats 4000000 in
theorem minor13_identity (a b c : ℂ) : minor13 a b c = 180224 * p13 a b c := by
  unfold minor13 p13 q00 q01 q02 q03 q10 q11 q12 q13 q30 q31 q32 q33 q40 q41 q42 q43
  ring
def minor14 (a b c : ℂ) : ℂ :=
  let v00 := q00 a b c
  let v01 := q01 a b c
  let v03 := q03 a b c
  let v04 := q04 a b c
  let v10 := q10 a b c
  let v11 := q11 a b c
  let v13 := q13 a b c
  let v14 := q14 a b c
  let v30 := q30 a b c
  let v31 := q31 a b c
  let v33 := q33 a b c
  let v34 := q34 a b c
  let v40 := q40 a b c
  let v41 := q41 a b c
  let v43 := q43 a b c
  let v44 := q44 a b c
  v00*v11*v33*v44 - v00*v11*v34*v43 - v00*v13*v31*v44 + v00*v13*v34*v41 + v00*v14*v31*v43 - v00*v14*v33*v41 - v01*v10*v33*v44 + v01*v10*v34*v43 + v01*v13*v30*v44 - v01*v13*v34*v40 - v01*v14*v30*v43 + v01*v14*v33*v40 + v03*v10*v31*v44 - v03*v10*v34*v41 - v03*v11*v30*v44 + v03*v11*v34*v40 + v03*v14*v30*v41 - v03*v14*v31*v40 - v04*v10*v31*v43 + v04*v10*v33*v41 + v04*v11*v30*v43 - v04*v11*v33*v40 - v04*v13*v30*v41 + v04*v13*v31*v40
def p14 (a b c : ℂ) : ℂ := 248281*a^4 - 483326*a^3*b + 2204134*a^3*c + 8613*a^2*b^2 - 3685558*a^2*b*c + 2994511*a^2*c^2 + 48708*a*b^2*c - 1757574*a*b*c^2 + 983970*a*c^3
set_option maxHeartbeats 4000000 in
theorem minor14_identity (a b c : ℂ) : minor14 a b c = 180224 * p14 a b c := by
  unfold minor14 p14 q00 q01 q03 q04 q10 q11 q13 q14 q30 q31 q33 q34 q40 q41 q43 q44
  ring

set_option maxHeartbeats 4000000 in
theorem parameters_zero (a b c : ℂ)
    (h0 : minor0 a b c = 0)
    (h1 : minor1 a b c = 0)
    (h2 : minor2 a b c = 0)
    (h3 : minor3 a b c = 0)
    (h4 : minor4 a b c = 0)
    (h5 : minor5 a b c = 0)
    (h6 : minor6 a b c = 0)
    (h7 : minor7 a b c = 0)
    (h8 : minor8 a b c = 0)
    (h9 : minor9 a b c = 0)
    (h10 : minor10 a b c = 0)
    (h11 : minor11 a b c = 0)
    (h12 : minor12 a b c = 0)
    (h13 : minor13 a b c = 0)
    (h14 : minor14 a b c = 0)
    : a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [minor0_identity] at h0
  have e0 : p0 a b c = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
  unfold p0 at e0
  rw [minor1_identity] at h1
  have e1 : p1 a b c = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
  unfold p1 at e1
  rw [minor2_identity] at h2
  have e2 : p2 a b c = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
  unfold p2 at e2
  rw [minor3_identity] at h3
  have e3 : p3 a b c = 0 := (mul_eq_zero.mp h3).resolve_left (by norm_num)
  unfold p3 at e3
  rw [minor4_identity] at h4
  have e4 : p4 a b c = 0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
  unfold p4 at e4
  rw [minor5_identity] at h5
  have e5 : p5 a b c = 0 := (mul_eq_zero.mp h5).resolve_left (by norm_num)
  unfold p5 at e5
  rw [minor6_identity] at h6
  have e6 : p6 a b c = 0 := (mul_eq_zero.mp h6).resolve_left (by norm_num)
  unfold p6 at e6
  rw [minor7_identity] at h7
  have e7 : p7 a b c = 0 := (mul_eq_zero.mp h7).resolve_left (by norm_num)
  unfold p7 at e7
  rw [minor8_identity] at h8
  have e8 : p8 a b c = 0 := (mul_eq_zero.mp h8).resolve_left (by norm_num)
  unfold p8 at e8
  rw [minor9_identity] at h9
  have e9 : p9 a b c = 0 := (mul_eq_zero.mp h9).resolve_left (by norm_num)
  unfold p9 at e9
  rw [minor10_identity] at h10
  have e10 : p10 a b c = 0 := (mul_eq_zero.mp h10).resolve_left (by norm_num)
  unfold p10 at e10
  rw [minor11_identity] at h11
  have e11 : p11 a b c = 0 := (mul_eq_zero.mp h11).resolve_left (by norm_num)
  unfold p11 at e11
  rw [minor12_identity] at h12
  have e12 : p12 a b c = 0 := (mul_eq_zero.mp h12).resolve_left (by norm_num)
  unfold p12 at e12
  rw [minor13_identity] at h13
  have e13 : p13 a b c = 0 := (mul_eq_zero.mp h13).resolve_left (by norm_num)
  unfold p13 at e13
  rw [minor14_identity] at h14
  have e14 : p14 a b c = 0 := (mul_eq_zero.mp h14).resolve_left (by norm_num)
  unfold p14 at e14
  refine ⟨?_, ?_, ?_⟩
  · apply (pow_eq_zero_iff (n:=4) (by decide)).mp
    linear_combination (-25785079529318720016397 / 2448518417226631686942720000 : ℂ) * e0 + (90001860445991957857 / 94464445109052148416000000 : ℂ) * e1 + (-572712305463847773019 / 126473058741045025152000000 : ℂ) * e2 + (56960196972292058130203 / 61212960430665792173568000000 : ℂ) * e3 + (-414925969743469549 / 185157170086708385280000 : ℂ) * e4 + (-2209211534472794177 / 9772183976798498112000000 : ℂ) * e5 + (-3703812645240369977 / 9772183976798498112000000 : ℂ) * e6 + (19190739094509689 / 18720658959384096000000 : ℂ) * e7 + (-25200947036491780711 / 5179783975742458368000000 : ℂ) * e9 + (1025451353464627 / 242227084537152000000 : ℂ) * e10 + (-2053691182636364153 / 431648664645204864000000 : ℂ) * e11 + (-1038943753124951 / 8287654361187933388800 : ℂ) * e12 + (322583 / 2204958412800 : ℂ) * e13 + (-301 / 2609418240 : ℂ) * e14
  · apply (pow_eq_zero_iff (n:=4) (by decide)).mp
    linear_combination (-1902120967463749120937 / 2448518417226631686942720000 : ℂ) * e0 + (252645382819565370457 / 94464445109052148416000000 : ℂ) * e1 + (-51623185221489197969 / 126473058741045025152000000 : ℂ) * e2 + (-5413848592235858045897 / 61212960430665792173568000000 : ℂ) * e3 + (-82698086786642549 / 185157170086708385280000 : ℂ) * e4 + (707457004981645337 / 2443045994199624528000000 : ℂ) * e5 + (333806727289751387 / 2443045994199624528000000 : ℂ) * e6 + (-1729568535180059 / 4680164739846024000000 : ℂ) * e7 + (3636888290206745989 / 5179783975742458368000000 : ℂ) * e9 + (-175036794437273 / 242227084537152000000 : ℂ) * e10 + (420112842771879947 / 431648664645204864000000 : ℂ) * e11 + (287858911493909 / 8287654361187933388800 : ℂ) * e12 + (322583 / 2204958412800 : ℂ) * e13 + (-301 / 2609418240 : ℂ) * e14
  · apply (pow_eq_zero_iff (n:=4) (by decide)).mp
    linear_combination (14464963024730539933327 / 13806923297139062012482560000 : ℂ) * e0 + (-3234008465934728831 / 171216806760157019004000000 : ℂ) * e1 + (183320325034350875093 / 1426335051357341116992000000 : ℂ) * e2 + (-40734769766004520466783 / 345173082428476550312064000000 : ℂ) * e3 + (355912889333223709 / 1044080709100050061440000 : ℂ) * e4 + (-1373009473086421439 / 913156302720837434688000000 : ℂ) * e5 + (249028974965140750477 / 6392094119045862042816000000 : ℂ) * e6 + (-93126060509487553 / 941953156358069856000000 : ℂ) * e7 + (1 / 44770635 : ℂ) * e8 + (7135541721344004421 / 29208226307658862464000000 : ℂ) * e9 + (-859995670823749 / 6146512270130232000000 : ℂ) * e10 + (225150788154899179 / 1217009429485785936000000 : ℂ) * e11 + (-22047766556041 / 6676166013179168563200 : ℂ) * e12 + (-34558567 / 10083137011833600 : ℂ) * e13 + (19211471 / 1085876293582080 : ℂ) * e14
end
end PEqualNP.Outside.L_gct_230_aux.SkewCofactors
