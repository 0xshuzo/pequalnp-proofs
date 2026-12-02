import PEqualNP.Defs
namespace G239.SmoothProducts
def det (a b c d e f : ℝ) := (b-c)*d+(c-a)*e+(a-b)*f
def j2 (x p : ℝ) := 4 * p + 7 * x^2
def r2 (u v w y z : ℝ) : ℝ := 4 * u + 7
theorem reduce2 (u v w y z : ℝ) : ∃ (b c : ℝ), ∀ x : ℝ, x^3-x^2+y*x-z=0 →
    j2 x (u*x^2+v*x+w) = r2 u v w y z*x^2+b*x+c := by
  refine ⟨(4 * v),(4 * w),?_⟩
  intro x hx
  unfold j2 r2
  linear_combination (0)*hx
def j3 (x p : ℝ) := 132 * p * x + 61 * x^3
def r3 (u v w y z : ℝ) : ℝ := 132 * u + 132 * v + 61
theorem reduce3 (u v w y z : ℝ) : ∃ (b c : ℝ), ∀ x : ℝ, x^3-x^2+y*x-z=0 →
    j3 x (u*x^2+v*x+w) = r3 u v w y z*x^2+b*x+c := by
  refine ⟨(-132 * u * y + 132 * w - 61 * y),(132 * u * z + 61 * z),?_⟩
  intro x hx
  unfold j3 r3
  linear_combination (132 * u + 61)*hx
def j4 (x p : ℝ) := 1136 * p^2 + 2936 * p * x^2 + 547 * x^4
def r4 (u v w y z : ℝ) : ℝ := -1136 * u^2 * y + 1136 * u^2 + 2272 * u * v + 2272 * u * w - 2936 * u * y + 2936 * u + 1136 * v^2 + 2936 * v + 2936 * w - 547 * y + 547
theorem reduce4 (u v w y z : ℝ) : ∃ (b c : ℝ), ∀ x : ℝ, x^3-x^2+y*x-z=0 →
    j4 x (u*x^2+v*x+w) = r4 u v w y z*x^2+b*x+c := by
  refine ⟨(-1136 * u^2 * y + 1136 * u^2 * z - 2272 * u * v * y - 2936 * u * y + 2936 * u * z + 2272 * v * w - 2936 * v * y - 547 * y + 547 * z),(1136 * u^2 * z + 2272 * u * v * z + 2936 * u * z + 2936 * v * z + 1136 * w^2 + 547 * z),?_⟩
  intro x hx
  unfold j4 r4
  linear_combination (1136 * u^2 * x + 1136 * u^2 + 2272 * u * v + 2936 * u * x + 2936 * u + 2936 * v + 547 * x + 547)*hx
def j5 (x p : ℝ) := 72080 * p^2 * x + 49240 * p * x^3 + 4921 * x^5
def r5 (u v w y z : ℝ) : ℝ := -144160 * u^2 * y + 72080 * u^2 * z + 72080 * u^2 - 144160 * u * v * y + 144160 * u * v + 144160 * u * w - 98480 * u * y + 49240 * u * z + 49240 * u + 72080 * v^2 + 144160 * v * w - 49240 * v * y + 49240 * v + 49240 * w - 9842 * y + 4921 * z + 4921
theorem reduce5 (u v w y z : ℝ) : ∃ (b c : ℝ), ∀ x : ℝ, x^3-x^2+y*x-z=0 →
    j5 x (u*x^2+v*x+w) = r5 u v w y z*x^2+b*x+c := by
  refine ⟨(72080 * u^2 * y^2 - 72080 * u^2 * y + 72080 * u^2 * z - 144160 * u * v * y + 144160 * u * v * z - 144160 * u * w * y + 49240 * u * y^2 - 49240 * u * y + 49240 * u * z - 72080 * v^2 * y - 49240 * v * y + 49240 * v * z + 72080 * w^2 - 49240 * w * y + 4921 * y^2 - 4921 * y + 4921 * z),(-72080 * u^2 * y * z + 72080 * u^2 * z + 144160 * u * v * z + 144160 * u * w * z - 49240 * u * y * z + 49240 * u * z + 72080 * v^2 * z + 49240 * v * z + 49240 * w * z - 4921 * y * z + 4921 * z),?_⟩
  intro x hx
  unfold j5 r5
  linear_combination (72080 * u^2 * x^2 + 72080 * u^2 * x - 72080 * u^2 * y + 72080 * u^2 + 144160 * u * v * x + 144160 * u * v + 144160 * u * w + 49240 * u * x^2 + 49240 * u * x - 49240 * u * y + 49240 * u + 72080 * v^2 + 49240 * v * x + 49240 * v + 49240 * w + 4921 * x^2 + 4921 * x - 4921 * y + 4921)*hx
def j6 (x p : ℝ) := 802624 * p^3 + 2187216 * p^2 * x^2 + 708636 * p * x^4 + 44287 * x^6
def r6 (u v w y z : ℝ) : ℝ := 802624 * u^3 * y^2 - 2407872 * u^3 * y + 1605248 * u^3 * z + 802624 * u^3 - 4815744 * u^2 * v * y + 2407872 * u^2 * v * z + 2407872 * u^2 * v - 2407872 * u^2 * w * y + 2407872 * u^2 * w + 2187216 * u^2 * y^2 - 6561648 * u^2 * y + 4374432 * u^2 * z + 2187216 * u^2 - 2407872 * u * v^2 * y + 2407872 * u * v^2 + 4815744 * u * v * w - 8748864 * u * v * y + 4374432 * u * v * z + 4374432 * u * v + 2407872 * u * w^2 - 4374432 * u * w * y + 4374432 * u * w + 708636 * u * y^2 - 2125908 * u * y + 1417272 * u * z + 708636 * u + 802624 * v^3 + 2407872 * v^2 * w - 2187216 * v^2 * y + 2187216 * v^2 + 4374432 * v * w - 1417272 * v * y + 708636 * v * z + 708636 * v + 2187216 * w^2 - 708636 * w * y + 708636 * w + 44287 * y^2 - 132861 * y + 88574 * z + 44287
theorem reduce6 (u v w y z : ℝ) : ∃ (b c : ℝ), ∀ x : ℝ, x^3-x^2+y*x-z=0 →
    j6 x (u*x^2+v*x+w) = r6 u v w y z*x^2+b*x+c := by
  refine ⟨(1605248 * u^3 * y^2 - 1605248 * u^3 * y * z - 802624 * u^3 * y + 802624 * u^3 * z + 2407872 * u^2 * v * y^2 - 2407872 * u^2 * v * y + 2407872 * u^2 * v * z - 2407872 * u^2 * w * y + 2407872 * u^2 * w * z + 4374432 * u^2 * y^2 - 4374432 * u^2 * y * z - 2187216 * u^2 * y + 2187216 * u^2 * z - 2407872 * u * v^2 * y + 2407872 * u * v^2 * z - 4815744 * u * v * w * y + 4374432 * u * v * y^2 - 4374432 * u * v * y + 4374432 * u * v * z - 4374432 * u * w * y + 4374432 * u * w * z + 1417272 * u * y^2 - 1417272 * u * y * z - 708636 * u * y + 708636 * u * z - 802624 * v^3 * y - 2187216 * v^2 * y + 2187216 * v^2 * z + 2407872 * v * w^2 - 4374432 * v * w * y + 708636 * v * y^2 - 708636 * v * y + 708636 * v * z - 708636 * w * y + 708636 * w * z + 88574 * y^2 - 88574 * y * z - 44287 * y + 44287 * z),(-1605248 * u^3 * y * z + 802624 * u^3 * z^2 + 802624 * u^3 * z - 2407872 * u^2 * v * y * z + 2407872 * u^2 * v * z + 2407872 * u^2 * w * z - 4374432 * u^2 * y * z + 2187216 * u^2 * z^2 + 2187216 * u^2 * z + 2407872 * u * v^2 * z + 4815744 * u * v * w * z - 4374432 * u * v * y * z + 4374432 * u * v * z + 4374432 * u * w * z - 1417272 * u * y * z + 708636 * u * z^2 + 708636 * u * z + 802624 * v^3 * z + 2187216 * v^2 * z + 4374432 * v * w * z - 708636 * v * y * z + 708636 * v * z + 802624 * w^3 + 708636 * w * z - 88574 * y * z + 44287 * z^2 + 44287 * z),?_⟩
  intro x hx
  unfold j6 r6
  linear_combination (802624 * u^3 * x^3 + 802624 * u^3 * x^2 - 802624 * u^3 * x * y + 802624 * u^3 * x - 1605248 * u^3 * y + 802624 * u^3 * z + 802624 * u^3 + 2407872 * u^2 * v * x^2 + 2407872 * u^2 * v * x - 2407872 * u^2 * v * y + 2407872 * u^2 * v + 2407872 * u^2 * w * x + 2407872 * u^2 * w + 2187216 * u^2 * x^3 + 2187216 * u^2 * x^2 - 2187216 * u^2 * x * y + 2187216 * u^2 * x - 4374432 * u^2 * y + 2187216 * u^2 * z + 2187216 * u^2 + 2407872 * u * v^2 * x + 2407872 * u * v^2 + 4815744 * u * v * w + 4374432 * u * v * x^2 + 4374432 * u * v * x - 4374432 * u * v * y + 4374432 * u * v + 4374432 * u * w * x + 4374432 * u * w + 708636 * u * x^3 + 708636 * u * x^2 - 708636 * u * x * y + 708636 * u * x - 1417272 * u * y + 708636 * u * z + 708636 * u + 802624 * v^3 + 2187216 * v^2 * x + 2187216 * v^2 + 4374432 * v * w + 708636 * v * x^2 + 708636 * v * x - 708636 * v * y + 708636 * v + 708636 * w * x + 708636 * w + 44287 * x^3 + 44287 * x^2 - 44287 * x * y + 44287 * x - 88574 * y + 44287 * z + 44287)*hx
def j7 (x p : ℝ) := 47931968 * p^3 * x + 48572720 * p^2 * x^3 + 9300284 * p * x^5 + 398581 * x^7
def r7 (u v w y z : ℝ) : ℝ := 143795904 * u^3 * y^2 - 95863936 * u^3 * y * z - 191727872 * u^3 * y + 143795904 * u^3 * z + 47931968 * u^3 + 143795904 * u^2 * v * y^2 - 431387712 * u^2 * v * y + 287591808 * u^2 * v * z + 143795904 * u^2 * v - 287591808 * u^2 * w * y + 143795904 * u^2 * w * z + 143795904 * u^2 * w + 145718160 * u^2 * y^2 - 97145440 * u^2 * y * z - 194290880 * u^2 * y + 145718160 * u^2 * z + 48572720 * u^2 - 287591808 * u * v^2 * y + 143795904 * u * v^2 * z + 143795904 * u * v^2 - 287591808 * u * v * w * y + 287591808 * u * v * w + 97145440 * u * v * y^2 - 291436320 * u * v * y + 194290880 * u * v * z + 97145440 * u * v + 143795904 * u * w^2 - 194290880 * u * w * y + 97145440 * u * w * z + 97145440 * u * w + 27900852 * u * y^2 - 18600568 * u * y * z - 37201136 * u * y + 27900852 * u * z + 9300284 * u - 47931968 * v^3 * y + 47931968 * v^3 + 143795904 * v^2 * w - 97145440 * v^2 * y + 48572720 * v^2 * z + 48572720 * v^2 + 143795904 * v * w^2 - 97145440 * v * w * y + 97145440 * v * w + 9300284 * v * y^2 - 27900852 * v * y + 18600568 * v * z + 9300284 * v + 48572720 * w^2 - 18600568 * w * y + 9300284 * w * z + 9300284 * w + 1195743 * y^2 - 797162 * y * z - 1594324 * y + 1195743 * z + 398581
theorem reduce7 (u v w y z : ℝ) : ∃ (b c : ℝ), ∀ x : ℝ, x^3-x^2+y*x-z=0 →
    j7 x (u*x^2+v*x+w) = r7 u v w y z*x^2+b*x+c := by
  refine ⟨(-47931968 * u^3 * y^3 + 143795904 * u^3 * y^2 - 191727872 * u^3 * y * z - 47931968 * u^3 * y + 47931968 * u^3 * z^2 + 47931968 * u^3 * z + 287591808 * u^2 * v * y^2 - 287591808 * u^2 * v * y * z - 143795904 * u^2 * v * y + 143795904 * u^2 * v * z + 143795904 * u^2 * w * y^2 - 143795904 * u^2 * w * y + 143795904 * u^2 * w * z - 48572720 * u^2 * y^3 + 145718160 * u^2 * y^2 - 194290880 * u^2 * y * z - 48572720 * u^2 * y + 48572720 * u^2 * z^2 + 48572720 * u^2 * z + 143795904 * u * v^2 * y^2 - 143795904 * u * v^2 * y + 143795904 * u * v^2 * z - 287591808 * u * v * w * y + 287591808 * u * v * w * z + 194290880 * u * v * y^2 - 194290880 * u * v * y * z - 97145440 * u * v * y + 97145440 * u * v * z - 143795904 * u * w^2 * y + 97145440 * u * w * y^2 - 97145440 * u * w * y + 97145440 * u * w * z - 9300284 * u * y^3 + 27900852 * u * y^2 - 37201136 * u * y * z - 9300284 * u * y + 9300284 * u * z^2 + 9300284 * u * z - 47931968 * v^3 * y + 47931968 * v^3 * z - 143795904 * v^2 * w * y + 48572720 * v^2 * y^2 - 48572720 * v^2 * y + 48572720 * v^2 * z - 97145440 * v * w * y + 97145440 * v * w * z + 18600568 * v * y^2 - 18600568 * v * y * z - 9300284 * v * y + 9300284 * v * z + 47931968 * w^3 - 48572720 * w^2 * y + 9300284 * w * y^2 - 9300284 * w * y + 9300284 * w * z - 398581 * y^3 + 1195743 * y^2 - 1594324 * y * z - 398581 * y + 398581 * z^2 + 398581 * z),(47931968 * u^3 * y^2 * z - 143795904 * u^3 * y * z + 95863936 * u^3 * z^2 + 47931968 * u^3 * z - 287591808 * u^2 * v * y * z + 143795904 * u^2 * v * z^2 + 143795904 * u^2 * v * z - 143795904 * u^2 * w * y * z + 143795904 * u^2 * w * z + 48572720 * u^2 * y^2 * z - 145718160 * u^2 * y * z + 97145440 * u^2 * z^2 + 48572720 * u^2 * z - 143795904 * u * v^2 * y * z + 143795904 * u * v^2 * z + 287591808 * u * v * w * z - 194290880 * u * v * y * z + 97145440 * u * v * z^2 + 97145440 * u * v * z + 143795904 * u * w^2 * z - 97145440 * u * w * y * z + 97145440 * u * w * z + 9300284 * u * y^2 * z - 27900852 * u * y * z + 18600568 * u * z^2 + 9300284 * u * z + 47931968 * v^3 * z + 143795904 * v^2 * w * z - 48572720 * v^2 * y * z + 48572720 * v^2 * z + 97145440 * v * w * z - 18600568 * v * y * z + 9300284 * v * z^2 + 9300284 * v * z + 48572720 * w^2 * z - 9300284 * w * y * z + 9300284 * w * z + 398581 * y^2 * z - 1195743 * y * z + 797162 * z^2 + 398581 * z),?_⟩
  intro x hx
  unfold j7 r7
  linear_combination (47931968 * u^3 * x^4 + 47931968 * u^3 * x^3 - 47931968 * u^3 * x^2 * y + 47931968 * u^3 * x^2 - 95863936 * u^3 * x * y + 47931968 * u^3 * x * z + 47931968 * u^3 * x + 47931968 * u^3 * y^2 - 143795904 * u^3 * y + 95863936 * u^3 * z + 47931968 * u^3 + 143795904 * u^2 * v * x^3 + 143795904 * u^2 * v * x^2 - 143795904 * u^2 * v * x * y + 143795904 * u^2 * v * x - 287591808 * u^2 * v * y + 143795904 * u^2 * v * z + 143795904 * u^2 * v + 143795904 * u^2 * w * x^2 + 143795904 * u^2 * w * x - 143795904 * u^2 * w * y + 143795904 * u^2 * w + 48572720 * u^2 * x^4 + 48572720 * u^2 * x^3 - 48572720 * u^2 * x^2 * y + 48572720 * u^2 * x^2 - 97145440 * u^2 * x * y + 48572720 * u^2 * x * z + 48572720 * u^2 * x + 48572720 * u^2 * y^2 - 145718160 * u^2 * y + 97145440 * u^2 * z + 48572720 * u^2 + 143795904 * u * v^2 * x^2 + 143795904 * u * v^2 * x - 143795904 * u * v^2 * y + 143795904 * u * v^2 + 287591808 * u * v * w * x + 287591808 * u * v * w + 97145440 * u * v * x^3 + 97145440 * u * v * x^2 - 97145440 * u * v * x * y + 97145440 * u * v * x - 194290880 * u * v * y + 97145440 * u * v * z + 97145440 * u * v + 143795904 * u * w^2 + 97145440 * u * w * x^2 + 97145440 * u * w * x - 97145440 * u * w * y + 97145440 * u * w + 9300284 * u * x^4 + 9300284 * u * x^3 - 9300284 * u * x^2 * y + 9300284 * u * x^2 - 18600568 * u * x * y + 9300284 * u * x * z + 9300284 * u * x + 9300284 * u * y^2 - 27900852 * u * y + 18600568 * u * z + 9300284 * u + 47931968 * v^3 * x + 47931968 * v^3 + 143795904 * v^2 * w + 48572720 * v^2 * x^2 + 48572720 * v^2 * x - 48572720 * v^2 * y + 48572720 * v^2 + 97145440 * v * w * x + 97145440 * v * w + 9300284 * v * x^3 + 9300284 * v * x^2 - 9300284 * v * x * y + 9300284 * v * x - 18600568 * v * y + 9300284 * v * z + 9300284 * v + 48572720 * w^2 + 9300284 * w * x^2 + 9300284 * w * x - 9300284 * w * y + 9300284 * w + 398581 * x^4 + 398581 * x^3 - 398581 * x^2 * y + 398581 * x^2 - 797162 * x * y + 398581 * x * z + 398581 * x + 398581 * y^2 - 1195743 * y + 797162 * z + 398581)*hx
theorem eliminate (u v w y z : ℝ) (h2 : r2 u v w y z=0) (h3 : r3 u v w y z=0) (h4 : r4 u v w y z=0) (h5 : r5 u v w y z=0) (h6 : r6 u v w y z=0) (h7 : r7 u v w y z=0) : False := by
  unfold r2 r3 r4 r5 r6 r7 at *
  have hu : u = -7/4 := by
    linear_combination (1/4)*h2
  have hv : v = 85/66 := by
    rw [hu] at h3
    linear_combination (1/132)*h3
  have hw : w = 139 * y/130 - 154417/283140 := by
    rw [hu,hv] at h4
    linear_combination (-1/1040)*h4
  have hz : z = 1934987 * y/7480473 - 410974846/8146235097 := by
    rw [hu,hv,hw] at h5
    linear_combination (1/139496)*h5
  have p6 : -13633947354803787 * y^2 + 10086628117215474 * y - 1832737582252787 = 0 := by
    rw [hu,hv,hw,hz] at h6
    linear_combination (277359909255/32)*h6
  have p7 : 2115204708724468427187 * y^2 - 1258987093202311538274 * y + 186297124696201247387 = 0 := by
    rw [hu,hv,hw,hz] at h7
    linear_combination (961052085568575/32)*h7
  have hy : y = 334490343921315480937791/1043602771736532909119405 := by
    linear_combination (11496505547/3516523899643421290568747088000) * p7 - (-1783596638160947/3516523899643421290568747088000) * p6
  rw [hy] at p6
  norm_num at p6
theorem coefficient {a b c r y z : ℝ} (f : ℝ → ℝ) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (ra : a^3-a^2+y*a-z=0) (rb : b^3-b^2+y*b-z=0) (rc : c^3-c^2+y*c-z=0)
    (rep : ∃ B C : ℝ,∀ t:ℝ,t^3-t^2+y*t-z=0 → f t=r*t^2+B*t+C)
    (tested : det a b c (f a) (f b) (f c)=0) : r=0 := by
  obtain ⟨B,C,ident⟩:=rep
  rw [ident a ra,ident b rb,ident c rc] at tested
  have prod : r*((a-b)*(a-c)*(b-c))=0 := by
    unfold det at tested
    linear_combination tested
  exact (mul_eq_zero.mp prod).resolve_right (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ac)) (sub_ne_zero.mpr bc))
theorem normalized (a b c p q s : ℝ) (ab : a≠b) (ac : a≠c) (bc : b≠c) (hsum : a+b+c=1)
    (h2 : det a b c (j2 a p) (j2 b q) (j2 c s)=0)
    (h3 : det a b c (j3 a p) (j3 b q) (j3 c s)=0)
    (h4 : det a b c (j4 a p) (j4 b q) (j4 c s)=0)
    (h5 : det a b c (j5 a p) (j5 b q) (j5 c s)=0)
    (h6 : det a b c (j6 a p) (j6 b q) (j6 c s)=0)
    (h7 : det a b c (j7 a p) (j7 b q) (j7 c s)=0)
    : False := by
  let u := p/((a-b)*(a-c))+q/((b-a)*(b-c))+s/((c-a)*(c-b))
  let v := -(b+c)*p/((a-b)*(a-c))-(a+c)*q/((b-a)*(b-c))-(a+b)*s/((c-a)*(c-b))
  let w := b*c*p/((a-b)*(a-c))+a*c*q/((b-a)*(b-c))+a*b*s/((c-a)*(c-b))
  have ab' := sub_ne_zero.mpr ab
  have ba' := sub_ne_zero.mpr ab.symm
  have ac' := sub_ne_zero.mpr ac
  have ca' := sub_ne_zero.mpr ac.symm
  have bc' := sub_ne_zero.mpr bc
  have cb' := sub_ne_zero.mpr bc.symm
  have av : u*a^2+v*a+w=p := by dsimp [u,v,w]; field_simp [ab',ba',ac',ca',bc',cb'] <;> ring
  have bv : u*b^2+v*b+w=q := by dsimp [u,v,w]; field_simp [ab',ba',ac',ca',bc',cb'] <;> ring
  have cv : u*c^2+v*c+w=s := by dsimp [u,v,w]; field_simp [ab',ba',ac',ca',bc',cb'] <;> ring
  let y := a*b+a*c+b*c
  let z := a*b*c
  have ra : a^3-a^2+y*a-z=0 := by dsimp [y,z]; linear_combination a^2*hsum
  have rb : b^3-b^2+y*b-z=0 := by dsimp [y,z]; linear_combination b^2*hsum
  have rc : c^3-c^2+y*c-z=0 := by dsimp [y,z]; linear_combination c^2*hsum
  apply eliminate u v w y z
  · apply coefficient (fun x=>j2 x (u*x^2+v*x+w)) ab ac bc ra rb rc (reduce2 u v w y z)
    simpa only [av,bv,cv] using h2
  · apply coefficient (fun x=>j3 x (u*x^2+v*x+w)) ab ac bc ra rb rc (reduce3 u v w y z)
    simpa only [av,bv,cv] using h3
  · apply coefficient (fun x=>j4 x (u*x^2+v*x+w)) ab ac bc ra rb rc (reduce4 u v w y z)
    simpa only [av,bv,cv] using h4
  · apply coefficient (fun x=>j5 x (u*x^2+v*x+w)) ab ac bc ra rb rc (reduce5 u v w y z)
    simpa only [av,bv,cv] using h5
  · apply coefficient (fun x=>j6 x (u*x^2+v*x+w)) ab ac bc ra rb rc (reduce6 u v w y z)
    simpa only [av,bv,cv] using h6
  · apply coefficient (fun x=>j7 x (u*x^2+v*x+w)) ab ac bc ra rb rc (reduce7 u v w y z)
    simpa only [av,bv,cv] using h7
end G239.SmoothProducts
