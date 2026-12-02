import Mathlib
namespace PEqualNP.Outside.L_gct_236.MixedEqual
set_option maxHeartbeats 0
def G4 (y z t : ℝ) : ℝ := (-58725*y^2 + 810*y + 162000*z + 251)
def G5 (y z t : ℝ) : ℝ := (-89100*y^2 - 810000*y*z + 8760*y + 891000*z + 212)
def G6 (y z t : ℝ) : ℝ := (49116375*t - 3742200*y^3 - 1597725*y^2 - 19780200*y*z + 246978*y - 22052250*z^2 + 30143880*z - 3821)
def G7 (y z t : ℝ) : ℝ := (18557059500*t - 39706200*y^3 + 1687361625*y^2*z - 81906120*y^2 - 4779846450*y*z + 15753240*y - 7450380000*z^2 + 4358361465*z - 578552)
def G8 (y z t : ℝ) : ℝ := (-55265490000*t*y + 104503061250*t - 5726750625*y^4 + 9841500*y^3 + 29510740125*y^2*z - 10498275*y^2 + 34357770000*y*z^2 - 20119351050*y*z + 8354070*y - 51633976500*z^2 + 12172506525*z - 598318)
theorem noNormalized (y z t : ℝ) (h4 : G4 y z t=0) (h5 : G5 y z t=0) (h6 : G6 y z t=0) (h7 : G7 y z t=0) : False := by
  unfold G4 at h4
  unfold G5 at h5
  unfold G6 at h6
  unfold G7 at h7
  have hz : z=((58725*y^2 - 810*y - 251) / 162000) := by linarith only [h4]
  rw [hz] at h5 h6 h7
  have ht : t=((417283700625*y^4 + 1559891965500*y^3 - 1361167565850*y^2 - 18225219780*y + 7283281681) / 7072758000000) := by linear_combination (1/49116375:ℝ)*h6
  rw [ht] at h7
  have no : (1:ℝ)=0 := by
    linear_combination ((-59396008831474815629814007125*y^3 - 243543078120693552200846603625*y^2 - 1239600721665777790105166895*y + 154539938498846487266928746221) / 31451493040149315984400089874432) * h5 + ((-4494977911940554510931250*y^2 - 336716765838580838789375*y + 3380542161701900661541625) / 5897154945027996747075016851456) * h7
  norm_num at no
def F4 (A B D : ℝ) : ℝ := 251*A^4 + 810*A^2*B + 162000*A*D - 58725*B^2
def F5 (A B D : ℝ) : ℝ := 212*A^5 + 8760*A^3*B + 891000*A^2*D - 89100*A*B^2 - 810000*B*D
def F6 (A B D : ℝ) : ℝ := -3821*A^6 + 246978*A^4*B + 30143880*A^3*D - 1597725*A^2*B^2 - 19780200*A*B*D - 3742200*B^3 - 22052250*D^2 + 49116375
def F7 (A B D : ℝ) : ℝ := -578552*A^7 + 15753240*A^5*B + 4358361465*A^4*D - 81906120*A^3*B^2 - 4779846450*A^2*B*D - 39706200*A*B^3 - 7450380000*A*D^2 + 18557059500*A + 1687361625*B^2*D
def F8 (A B D : ℝ) : ℝ := -598318*A^8 + 8354070*A^6*B + 12172506525*A^5*D - 10498275*A^4*B^2 - 20119351050*A^3*B*D + 9841500*A^2*B^3 - 51633976500*A^2*D^2 + 104503061250*A^2 + 29510740125*A*B^2*D - 5726750625*B^4 + 34357770000*B*D^2 - 55265490000*B
theorem noEqual (A B D : ℝ) (realNodes : 0 < A^2+2*B) (h4 : F4 A B D=0) (h5 : F5 A B D=0) (h6 : F6 A B D=0) (h7 : F7 A B D=0) : False := by
  by_cases az : A=0
  · subst A
    norm_num [F4] at h4
    nlinarith
  · apply noNormalized (B/A^2) (D/A^3) (1/A^6)
    · have eq : G4 (B/A^2) (D/A^3) (1/A^6) = F4 A B D / A^4 := by
        unfold G4 F4
        field_simp [az] <;> ring
      rw [eq,h4,zero_div]
    · have eq : G5 (B/A^2) (D/A^3) (1/A^6) = F5 A B D / A^5 := by
        unfold G5 F5
        field_simp [az] <;> ring
      rw [eq,h5,zero_div]
    · have eq : G6 (B/A^2) (D/A^3) (1/A^6) = F6 A B D / A^6 := by
        unfold G6 F6
        field_simp [az] <;> ring
      rw [eq,h6,zero_div]
    · have eq : G7 (B/A^2) (D/A^3) (1/A^6) = F7 A B D / A^7 := by
        unfold G7 F7
        field_simp [az] <;> ring
      rw [eq,h7,zero_div]
end PEqualNP.Outside.L_gct_236.MixedEqual
