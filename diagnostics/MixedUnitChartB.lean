import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_237_Chart
open scoped BigOperators
set_option maxHeartbeats 0

def moment (w e : Fin 3 → ℝ) (n : ℕ) : ℝ := ∑ i,w i*(e i)^n
def cubeJet (m : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-i+1),
  (n.choose i : ℝ)*((n-i).choose j : ℝ)*m i*m j*m (n-i-j)

def unitJet (u : ℝ) : ℕ → ℝ
  | 4 => (48 * u + 36)
  | 5 => (120 * u^2 + 480 * u + 150)
  | 6 => (1800 * u^2 + 2880 * u + 540)
  | 7 => (15120 * u^2 + 11760 * u + 1806)
  | 8 => (78960 * u^2 + 17808 * u + 5796)
  | 9 => (71400 * u^2 - 262080 * u + 18150)
  | _ => 0

/-- A trinomial cannot supply the normalized correcting cube through degree nine for
the unit pair 1-u+uX and 1-2u/3+uX²-uX³/3. The correcting nodes can be arbitrary reals. -/
theorem incompatible (u : ℝ) (hu : u≠0) (w e : Fin 3 → ℝ)
    (h0 : moment w e 0=0) (h1 : moment w e 1=1)
    (rows : ∀ n : ℕ, 4≤n → n≤9 → cubeJet (moment w e) n=unitJet u n) : False := by
  have h2 : moment w e 2 = (4 / 3 * u + 1) := by
    have h := rows 4 (by decide) (by decide)
    norm_num [cubeJet,Finset.sum_range_succ,Nat.choose,unitJet,h0,h1] at h
    linear_combination (1 / 36 : ℝ)*h
  have h3 : moment w e 3 = (-2 / 3 * u^2 + 4 * u + 1) := by
    have h := rows 5 (by decide) (by decide)
    norm_num [cubeJet,Finset.sum_range_succ,Nat.choose,unitJet,h0,h1,h2] at h
    linear_combination (1 / 60 : ℝ)*h
  have h4 : moment w e 4 = (32 / 27 * u^3 - 4 * u^2 + 20 / 3 * u + 1) := by
    have h := rows 6 (by decide) (by decide)
    norm_num [cubeJet,Finset.sum_range_succ,Nat.choose,unitJet,h0,h1,h2,h3] at h
    linear_combination (1 / 90 : ℝ)*h
  have h5 : moment w e 5 = (-280 / 81 * u^4 + 320 / 27 * u^3 - 110 / 9 * u^2 - 20 / 3 * u + 1) := by
    have h := rows 7 (by decide) (by decide)
    norm_num [cubeJet,Finset.sum_range_succ,Nat.choose,unitJet,h0,h1,h2,h3,h4] at h
    linear_combination (1 / 126 : ℝ)*h
  have h6 : moment w e 6 = (1120 / 81 * u^5 - 1400 / 27 * u^4 + 1600 / 27 * u^3 + 20 / 3 * u^2 - 132 * u + 1) := by
    have h := rows 8 (by decide) (by decide)
    norm_num [cubeJet,Finset.sum_range_succ,Nat.choose,unitJet,h0,h1,h2,h3,h4,h5] at h
    linear_combination (1 / 168 : ℝ)*h
  have h7 : moment w e 7 = (-50960 / 729 * u^6 + 7840 / 27 * u^5 - 31360 / 81 * u^4 + 1120 / 27 * u^3 + 3794 / 9 * u^2 - 2548 / 3 * u + 1) := by
    have h := rows 9 (by decide) (by decide)
    norm_num [cubeJet,Finset.sum_range_succ,Nat.choose,unitJet,h0,h1,h2,h3,h4,h5,h6] at h
    linear_combination (1 / 216 : ℝ)*h
  let a := e 0+e 1+e 2
  let b := e 0*e 1+e 0*e 2+e 1*e 2
  let c := e 0*e 1*e 2
  have nodeRecurrence (n : ℕ) : moment w e (n+3)-a*moment w e (n+2)+b*moment w e (n+1)-c*moment w e n=0 := by
    simp only [moment,Fin.sum_univ_three,pow_add,a,b,c]
    ring
  have r0 := nodeRecurrence 0
  norm_num [h0,h1,h2,h3,h4,h5,h6,h7] at r0
  have r1 := nodeRecurrence 1
  norm_num [h0,h1,h2,h3,h4,h5,h6,h7] at r1
  have r2 := nodeRecurrence 2
  norm_num [h0,h1,h2,h3,h4,h5,h6,h7] at r2
  have r3 := nodeRecurrence 3
  norm_num [h0,h1,h2,h3,h4,h5,h6,h7] at r3
  have r4 := nodeRecurrence 4
  norm_num [h0,h1,h2,h3,h4,h5,h6,h7] at r4
  have zero : u^2=0 := by
    linear_combination (3734453470875369307 / 4341413914199536320 * u^12 - 120979918823095736219 / 26048483485197217920 * u^11 + 67679842274359624487 / 6512120871299304480 * u^10 + 18916287604345522729 / 3256060435649652240 * u^9 - 151501920423814273573 / 3256060435649652240 * u^8 + 61686149180101161757 / 2170706957099768160 * u^7 + 319501195989675983809 / 8682827828399072640 * u^6 - 35548417882508206201 / 964758647599896960 * u^5 + 6485761303113483151 / 964758647599896960 * u^4 + 11 / 144 * u^3 + 1 / 12 * u^2)*r0 +
      (-1404702681705414143 / 1085353478549884080 * u^11 + 17613843374328640043 / 4341413914199536320 * u^10 + 110172622931421004241 / 8682827828399072640 * u^9 - 454013398277370961613 / 5788551885599381760 * u^8 + 238563657061996808891 / 2315420754239752704 * u^7 + 3696597375658371169 / 5788551885599381760 * u^6 - 118017215892794821231 / 1929517295199793920 * u^5 + 15202592056413767807 / 192951729519979392 * u^4 - 186360810047462776213 / 1286344863466529280 * u^3 + 6705290424292917857 / 80396553966658080 * u^2 + 1 / 16 * u)*r1 +
      (376871451189257453 / 160793107933316160 * u^10 - 7344471575192108711 / 321586215866632320 * u^9 + 296197873286004724741 / 3859034590399587840 * u^8 - 790518498233646991183 / 7718069180799175680 * u^7 + 4737456955349071763 / 120594830949987120 * u^6 + 25222952480503912411 / 964758647599896960 * u^5 - 150562502713900698181 / 1286344863466529280 * u^4 + 34474762047935738597 / 151334689819591680 * u^3 - 28268143360340279689 / 214390810577754880 * u^2 - 1 / 16 * u)*r2 +
      (102783123051615669 / 26798851322219360 * u^9 - 42074882871985252309 / 1929517295199793920 * u^8 + 170515146566552990663 / 3859034590399587840 * u^7 - 64256404194051182033 / 1929517295199793920 * u^6 - 1115725527091043669 / 241189661899974240 * u^5 + 1372757989550774519 / 26798851322219360 * u^4 - 119372806539591554993 / 1286344863466529280 * u^3 + 743171238024058973 / 13399425661109680 * u^2)*r3 +
      (788003943395720129 / 1286344863466529280 * u^8 - 1466661901256324471 / 514537945386611712 * u^7 + 350730575234242187 / 80396553966658080 * u^6 - 552497564782760651 / 214390810577754880 * u^5 - 1299091174788132609 / 428781621155509760 * u^4 + 8590487425904059101 / 857563242311019520 * u^3 - 1485505011944298591 / 214390810577754880 * u^2)*r4
  exact (pow_ne_zero 2 hu) zero

end PEqualNP.Outside.L_gct_237_Chart
