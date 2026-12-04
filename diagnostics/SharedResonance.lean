import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_237.SharedResonance
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
private def first (z : ℝ) : ℝ := ((((((((((131220*z+3105540)*z+30631365)*z+161243460)*z+476084736)*z+726650766)*z+319787895)*z+(-475648550))*z+(-438306016))*z+140389984)*z+175929600)
private def second (z : ℝ) : ℝ := (((((((((13122*z+269001)*z+2217132)*z+9197712)*z+18887040)*z+11806983)*z+(-19061358))*z+(-27582976))*z+2909344)*z+12544000)
private def bezF (z : ℝ) : ℝ := (((((((((-(((13*1000000000000+774723885854)*1000000000000+790431145409)*1000000000000+299145347908))*z+(-(((237*1000000000000+980605809859)*1000000000000+610255355483)*1000000000000+619622041572)))*z+(-(((1559*1000000000000+724922898578)*1000000000000+487267360576)*1000000000000+314894331595)))*z+(-(((4619*1000000000000+360638734759)*1000000000000+709342972894)*1000000000000+848663230463)))*z+(-(((4896*1000000000000+655941354487)*1000000000000+594313449652)*1000000000000+747411029623)))*z+(((3457*1000000000000+967028968358)*1000000000000+504750029743)*1000000000000+71703611915))*z+(((8852*1000000000000+768582846356)*1000000000000+8471084907)*1000000000000+632426327302))*z+(((307*1000000000000+130718820231)*1000000000000+833305934099)*1000000000000+245933317816))*z+(-(((4067*1000000000000+574060359916)*1000000000000+709751705345)*1000000000000+799239600000)))
private def bezS (z : ℝ) : ℝ := ((((((((((((137*1000000000000+747238858547)*1000000000000+904311454092)*1000000000000+991453479080)*z+(((2816*1000000000000+5647817331)*1000000000000+132873159464)*1000000000000+2489766140))*z+(((23072*1000000000000+80751249762)*1000000000000+351065883147)*1000000000000+551884197250))*z+(((94792*1000000000000+495009634483)*1000000000000+923324034413)*1000000000000+317580061565))*z+(((193555*1000000000000+317971137934)*1000000000000+220103640545)*1000000000000+118108040969))*z+(((136970*1000000000000+452358384457)*1000000000000+639214081933)*1000000000000+680478059693))*z+(-(((107887*1000000000000+515780503739)*1000000000000+964859013100)*1000000000000+34667583027)))*z+(-(((150767*1000000000000+905031376435)*1000000000000+890698073129)*1000000000000+774471789102)))*z+(((27984*1000000000000+320061794869)*1000000000000+200717941545)*1000000000000+151371314824))*z+(((57049*1000000000000+961052331055)*1000000000000+911156960132)*1000000000000+728739761600))
def weight0 (z : ℝ) : ℝ := ((3*z+0)) * ((3*z+(-1))) * ((3*z+(-2))) * ((3*z+(-3))) * ((-7)) * ((-8)) * ((-9)) * (((-3)*z+(-14))) * (((-3)*z+(-15))) * (((-6)*z+(-21))) * ((-2)) * ((-3)) * ((-4)) * ((-5)) * ((-6))
def weight2 (z : ℝ) : ℝ := ((3*z+2)) * ((3*z+1)) * ((3*z+0)) * ((3*z+(-1))) * ((-5)) * ((-6)) * ((-7)) * (((-3)*z+(-12))) * (((-3)*z+(-13))) * (((-6)*z+(-19))) * (2) * ((-1)) * ((-2)) * ((-3)) * ((-4))
def weight3 (z : ℝ) : ℝ := ((3*z+3)) * ((3*z+2)) * ((3*z+1)) * ((3*z+0)) * ((-4)) * ((-5)) * ((-6)) * (((-3)*z+(-11))) * (((-3)*z+(-12))) * (((-6)*z+(-18))) * (3) * (1) * ((-1)) * ((-2)) * ((-3))
def weight4 (z : ℝ) : ℝ := ((3*z+4)) * ((3*z+3)) * ((3*z+2)) * ((3*z+1)) * ((-3)) * ((-4)) * ((-5)) * (((-3)*z+(-10))) * (((-3)*z+(-11))) * (((-6)*z+(-17))) * (4) * (2) * (1) * ((-1)) * ((-2))
def weight5 (z : ℝ) : ℝ := ((3*z+5)) * ((3*z+4)) * ((3*z+3)) * ((3*z+2)) * ((-2)) * ((-3)) * ((-4)) * (((-3)*z+(-9))) * (((-3)*z+(-10))) * (((-6)*z+(-16))) * (5) * (3) * (2) * (1) * ((-1))
theorem obstruction (z c a₀ a₁ a₂ : ℝ) (hc : c ≠ 0)
    (h0 : weight0 z * a₀^3 = c)
    (h2 : weight2 z * (3*a₀^2*a₁) = c)
    (h3 : weight3 z * (3*a₀^2*a₂) = c)
    (h4 : weight4 z * (3*a₀*a₁^2) = c)
    (h5 : weight5 z * (6*a₀*a₁*a₂) = c) : False := by
  have hh0 : weight0 z ≠ 0 := by intro h; rw [h,zero_mul] at h0; exact hc h0.symm
  have hh2 : weight2 z ≠ 0 := by intro h; rw [h,zero_mul] at h2; exact hc h2.symm
  have hh3 : weight3 z ≠ 0 := by intro h; rw [h,zero_mul] at h3; exact hc h3.symm
  have hh4 : weight4 z ≠ 0 := by intro h; rw [h,zero_mul] at h4; exact hc h4.symm
  have hh5 : weight5 z ≠ 0 := by intro h; rw [h,zero_mul] at h5; exact hc h5.symm
  have rr : 3 * weight2 z ^ 2 = weight4 z * weight0 z := by
    have e : (3 * weight2 z ^ 2 - weight4 z * weight0 z) * (a₀^4*a₁^2) = 0 := by
      linear_combination (3*a₀^2*a₁*weight2 z+c)/3*h2 -
        (a₀^3*weight0 z)/3*h4 - c/3*h0
    have ha : a₀ ≠ 0 := by intro h; simp [h] at h0; exact hc h0.symm
    have hb : a₁ ≠ 0 := by intro h; simp [h] at h2; exact hc h2.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by first | exact mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb) | exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) hb) hd))
  have ss : 3*weight2 z * weight3 z = 2*weight5 z * weight0 z := by
    have e : (3 * weight2 z * weight3 z - 2*weight5 z*weight0 z)*(a₀^4*a₁*a₂) = 0 := by
      linear_combination (3*a₀^2*a₂*weight3 z)/3*h2 + c/3*h3 -
        (a₀^3*weight0 z)/3*h5 - c/3*h0
    have ha : a₀ ≠ 0 := by intro h; simp [h] at h0; exact hc h0.symm
    have hb : a₁ ≠ 0 := by intro h; simp [h] at h2; exact hc h2.symm
    have hd : a₂ ≠ 0 := by intro h; simp [h] at h3; exact hc h3.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by first | exact mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb) | exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) hb) hd))
  have hfirst0 : ((1*z+0)) ≠ 0 := by
    intro h
    apply hh0
    calc
      weight0 z = ((1*z+0)) * ((((((((-1587237120)*z+(-17724147840))*z+(-50879767680))*z+26659704960)*z+152992022400)*z+(-138265989120))*z+28805414400)) := by unfold weight0; ring
      _ = 0 := by rw [h,zero_mul]
  have hfirst1 : ((3*z+(-1))) ≠ 0 := by
    intro h
    apply hh0
    calc
      weight0 z = ((3*z+(-1))) * ((((((((-529079040)*z+(-6084408960))*z+(-18988058880))*z+2557215360)*z+51849745920)*z+(-28805414400))*z+0)) := by unfold weight0; ring
      _ = 0 := by rw [h,zero_mul]
  have hfirst2 : ((3*z+1)) ≠ 0 := by
    intro h
    apply hh2
    calc
      weight2 z = ((3*z+1)) * (((((((14696640*z+173910240)*z+695640960)*z+983314080)*z+126100800)*z+(-179262720))*z+0)) := by unfold weight2; ring
      _ = 0 := by rw [h,zero_mul]
  have hfirst3 : ((3*z+2)) ≠ 0 := by
    intro h
    apply hh2
    calc
      weight2 z = ((3*z+2)) * (((((((14696640*z+169011360)*z+640936800)*z+787903200)*z+(-71396640))*z+(-89631360))*z+0)) := by unfold weight2; ring
      _ = 0 := by rw [h,zero_mul]
  have hfirst : first z = 0 := by
    have e : (3527193600 * ((1*z+0)) * ((3*z+(-1))) * ((3*z+1)) * ((3*z+2))) * first z = 0 := by
      calc
        _ = 3*weight2 z^2-weight4 z*weight0 z := by unfold first weight0 weight2 weight4; ring
        _ = 0 := sub_eq_zero.mpr rr
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hfirst0) hfirst1) hfirst2) hfirst3)
  have hsecond0 : ((1*z+0)) ≠ 0 := by
    intro h
    apply hh0
    calc
      weight0 z = ((1*z+0)) * ((((((((-1587237120)*z+(-17724147840))*z+(-50879767680))*z+26659704960)*z+152992022400)*z+(-138265989120))*z+28805414400)) := by unfold weight0; ring
      _ = 0 := by rw [h,zero_mul]
  have hsecond1 : ((1*z+1)) ≠ 0 := by
    intro h
    apply hh3
    calc
      weight3 z = ((1*z+1)) * ((((((((-9447840)*z+(-110224800))*z+(-458745120))*z+(-793968480))*z+(-494786880))*z+(-92378880))*z+0)) := by unfold weight3; ring
      _ = 0 := by rw [h,zero_mul]
  have hsecond2 : ((1*z+3)) ≠ 0 := by
    intro h
    apply hh3
    calc
      weight3 z = ((1*z+3)) * ((((((((-9447840)*z+(-91329120))*z+(-294982560))*z+(-367765920))*z+(-185457600))*z+(-30792960))*z+0)) := by unfold weight3; ring
      _ = 0 := by rw [h,zero_mul]
  have hsecond3 : ((3*z+(-1))) ≠ 0 := by
    intro h
    apply hh0
    calc
      weight0 z = ((3*z+(-1))) * ((((((((-529079040)*z+(-6084408960))*z+(-18988058880))*z+2557215360)*z+51849745920)*z+(-28805414400))*z+0)) := by unfold weight0; ring
      _ = 0 := by rw [h,zero_mul]
  have hsecond4 : ((3*z+2)) ≠ 0 := by
    intro h
    apply hh2
    calc
      weight2 z = ((3*z+2)) * (((((((14696640*z+169011360)*z+640936800)*z+787903200)*z+(-71396640))*z+(-89631360))*z+0)) := by unfold weight2; ring
      _ = 0 := by rw [h,zero_mul]
  have hsecond : second z = 0 := by
    have e : ((-95234227200) * ((1*z+0)) * ((1*z+1)) * ((1*z+3)) * ((3*z+(-1))) * ((3*z+2))) * second z = 0 := by
      calc
        _ = 3*weight2 z*weight3 z-2*weight5 z*weight0 z := by unfold second weight0 weight2 weight3 weight5; ring
        _ = 0 := sub_eq_zero.mpr ss
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsecond0) hsecond1) hsecond2) hsecond3) hsecond4)
  have bez : bezF z * first z + bezS z * second z = ((((28034030*1000000000000+944762569619)*1000000000000+287100627408)*1000000000000+437350400000):ℝ) := by
    unfold bezF first bezS second
    ring
  rw [hfirst,hsecond,mul_zero,mul_zero,add_zero] at bez
  norm_num at bez
end
end PEqualNP.Outside.L_gct_237.SharedResonance
