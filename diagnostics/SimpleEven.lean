import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_237.SimpleEven

noncomputable def f10 (a b d : ℝ) : ℝ := 29*a^4 + 54*a^2*b + 6750*a*d - 2349*b^2

noncomputable def f12 (a b d : ℝ) : ℝ := 326*a^6 - 6336*a^4*b + 199800*a^3*d - 54918*a^2*b^2 - 1044900*a*b*d + 389772*b^3 + 200475*d^2

noncomputable def f14 (a b d : ℝ) : ℝ := 1087*a^8 - 45426*a^6*b + 1950750*a^5*d + 112293*a^4*b^2 - 16969500*a^3*b*d + 4663656*a^2*b^3 + 11937375*a^2*d^2 + 41917500*a*b^2*d - 17727093*b^4 - 15309000*b*d^2

noncomputable def p12 (b : ℝ) : ℝ := 60695811*b^4 + 62576388*b^3 + 55962414*b^2 - 8578548*b - 1321749

theorem reduce12 (b d : ℝ) (x : f10 1 b d = 0) (y : f12 1 b d = 0) : p12 b = 0 := by
  unfold p12
  unfold f10 at x
  unfold f12 at y
  linear_combination (2500 : ℝ) * y - ((25839*b^2 - 387594*b + 74250*d + 73681) * x)/(1 : ℝ)

noncomputable def p14 (b : ℝ) : ℝ := -926990568*b^5 - 804449313*b^4 - 799369884*b^3 + 355418118*b^2 + 6206004*b - 3536829

theorem reduce14 (b d : ℝ) (x : f10 1 b d = 0) (y : f14 1 b d = 0) : p14 b = 0 := by
  unfold p14
  unfold f10 at x
  unfold f14 at y
  linear_combination (500 : ℝ) * y - ((-394632*b^3 + 3421791*b^2 - 1134000*b*d - 1259202*b + 884250*d + 140701) * x)/(1 : ℝ)

theorem regular (b d : ℝ) (x : f10 1 b d = 0) (y : f12 1 b d = 0)
    (z : f14 1 b d = 0) : False := by
  have u := reduce12 b d x y
  have v := reduce14 b d x z
  unfold p12 at u
  unfold p14 at v
  have bad : (2906655165492579272460937500 : ℝ) = 0 := by
    linear_combination (2545040503317020197309632*b^4 + 1967766888911248807568568*b^3 + 2011071654572982358910760*b^2 - 1163822387628175023886752*b + 95559124984900224987763) * u + (166639556764804893871464*b^3 + 156033488611099327620024*b^2 + 139050286218006051883128*b - 36533242928951178230503) * v
  norm_num at bad

theorem singular (b d : ℝ) (x : f10 0 b d = 0) (y : f12 0 b d = 0) : d = 0 := by
  have xb : b = 0 := by
    unfold f10 at x
    have b2 : b*b=0 := by nlinarith
    exact (mul_eq_zero.mp b2).elim id id
  subst b
  unfold f12 at y
  have d2 : d*d=0 := by nlinarith
  exact (mul_eq_zero.mp d2).elim id id

end PEqualNP.Outside.L_gct_237.SimpleEven
