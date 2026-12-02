import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_230_aux.Involution
noncomputable section


set_option maxHeartbeats 4000000 in
theorem branch0 (r X Y Z : ℂ)
    (hr : -33*r^2 - 130*r - 130 = 0)
    (ha : -19220*X*r - 39680*X - 23793*Y*r - 46662*Y - 17003*Z*r - 37562*Z = 0)
    (hb : 742*X*r + 720*X + 1320*Y*r + 1199*Y - 674*Z*r - 1895*Z = 0)
    (hq : -140*X^2/13 - 116*X*Y/13 - 116*X*Z/13 - 66*Y^2/13 - 80*Y*Z/13 - 66*Z^2/13 = 0) : X = 0 ∧ Y = 0 ∧ Z = 0 := by
  have h0 : X = (924*r/305 + 231/61)*Z := by
    linear_combination (720649*r/673590060 + 615671/341976492) * ha + (451213*r/74843340 + 119462/9499347) * hb + (-416833591*X/854941230 - 2113321*Y/3985740 - 230619277*Z/341976492) * hr
  have h1 : Y = (-152*r/61 - 251/61)*Z := by
    linear_combination (-38869*r/67359006 - 83399/85494123) * ha + (-14291*r/3742167 - 81530/9499347) * hb + (21391984*X/85494123 + 104941*Y/398574 + 64174463*Z/170988246) * hr
  rw [h0,h1] at hq
  have hz : Z^2=0 := by
    linear_combination (-r/13 - 11477/65208) * hq + (7104*r/48373 + 4484888/30329871) * Z^2 * hr
  have zz := (pow_eq_zero_iff (n:=2) (by decide)).mp hz
  exact ⟨by simpa [zz] using h0, by simpa [zz] using h1, zz⟩

set_option maxHeartbeats 4000000 in
theorem branch1 (r X Y Z : ℂ)
    (hr : -33*r^2 + 20*r - 5 = 0)
    (ha : 11780*X*r + 2170*X + 8019*Y*r - 5544*Y - 15011*Z*r + 4256*Z = 0)
    (hb : 12063*X*r - 3035*X + 8217*Y*r - 4807*Y - 11481*Z*r + 6855*Z = 0)
    (hq : -65*X^2/7 - 52*X*Y/7 - 52*X*Z/7 - 33*Y^2/7 - 38*Y*Z/7 - 33*Z^2/7 = 0) : X = 0 ∧ Y = 0 ∧ Z = 0 := by
  have h0 : X = (352*r/305 + 88/183)*Z := by
    linear_combination (182366*r/1904187285 + 266395/1795376583) * ha + (-14863*r/60450390 - 367685/2792808018) * hb + (-538375099*X/9667412370 - 82351*Y/2170014 + 405804649*Z/9667412370) * hr
  have h1 : Y = (152*r/61 + 7/183)*Z := by
    linear_combination (220183*r/380837457 - 502412/1795376583) * ha + (492125/1396404009 - 8959*r/6045039) * hb + (-324215887*X/966741237 - 247964*Y/1085007 + 244223428*Z/966741237) * hr
  rw [h0,h1] at hq
  have hz : Z^2=0 := by
    linear_combination (r/13 - 1039/21736) * hq + (-7104*r/48373 - 2938792/30329871) * Z^2 * hr
  have zz := (pow_eq_zero_iff (n:=2) (by decide)).mp hz
  exact ⟨by simpa [zz] using h0, by simpa [zz] using h1, zz⟩
end
end PEqualNP.Outside.L_gct_230_aux.Involution
