import Mathlib.Data.List.GetD
import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Cases

namespace PEqualNP.Outside.L_lib_25853
 def lit (A : Nat → Bool) (l : Nat) : Bool := A (l/2) != (l%2 == 1)
 def nae (F : List (List Nat)) (A : Nat → Bool) (c : Nat) : Prop :=
   ∃ p : Nat, p < (F.getD c []).length ∧ ∃ q : Nat, q < (F.getD c []).length ∧
    lit A ((F.getD c []).getD p 0) ≠ lit A ((F.getD c []).getD q 0)
 def good (ls : List Nat) (A : Nat → Bool) : Bool :=
   ls.any (lit A) && ls.any (fun l => !lit A l)
 theorem exists_three (P : Nat → Prop) : (∃ p, p < 3 ∧ P p) ↔ P 0 ∨ P 1 ∨ P 2 := by
   constructor
   · rintro ⟨p, hp, h⟩
     interval_cases p <;> simp_all
   · rintro (h | h | h)
     · exact ⟨0, by decide, h⟩
     · exact ⟨1, by decide, h⟩
     · exact ⟨2, by decide, h⟩
 theorem triple (F : List (List Nat)) (A : Nat → Bool) (c a b d : Nat)
   (h : F.getD c [] = [a,b,d]) : nae F A c ↔ good [a,b,d] A = true := by
   simp only [nae, h, List.length_cons, List.length_nil]
   simp only [exists_three]
   cases ha : lit A a <;> cases hb : lit A b <;> cases hd : lit A d <;>
     simp [good, ha, hb, hd]
end PEqualNP.Outside.L_lib_25853

namespace PEqualNP.Outside.L_lib_25853
theorem cnf_false (P : Nat → Prop)
 (h0 : (¬ P 0) ∨ (¬ P 1) ∨ (¬ P 2))
 (h1 : P 0 ∨ P 1 ∨ P 2)
 (h2 : (¬ P 3) ∨ (¬ P 4) ∨ (¬ P 5))
 (h3 : P 3 ∨ P 4 ∨ P 5)
 (h4 : P 6 ∨ (¬ P 7) ∨ (¬ P 3))
 (h5 : (¬ P 6) ∨ P 7 ∨ P 3)
 (h6 : (¬ P 8) ∨ (¬ P 9) ∨ (¬ P 0))
 (h7 : P 8 ∨ P 9 ∨ P 0)
 (h8 : P 10 ∨ P 4 ∨ (¬ P 11))
 (h9 : (¬ P 10) ∨ (¬ P 4) ∨ P 11)
 (h10 : P 12 ∨ P 8 ∨ P 1)
 (h11 : (¬ P 12) ∨ (¬ P 8) ∨ (¬ P 1))
 (h12 : P 8 ∨ (¬ P 13) ∨ P 20)
 (h13 : (¬ P 8) ∨ P 13 ∨ (¬ P 20))
 (h14 : P 15 ∨ P 16 ∨ P 3)
 (h15 : (¬ P 15) ∨ (¬ P 16) ∨ (¬ P 3))
 (h16 : P 10 ∨ P 12 ∨ (¬ P 8))
 (h17 : (¬ P 10) ∨ (¬ P 12) ∨ P 8)
 (h18 : P 19 ∨ P 16 ∨ (¬ P 15))
 (h19 : (¬ P 19) ∨ (¬ P 16) ∨ P 15)
 (h20 : P 21 ∨ (¬ P 17) ∨ (¬ P 6))
 (h21 : (¬ P 21) ∨ P 17 ∨ P 6)
 (h22 : (¬ P 21) ∨ P 16 ∨ (¬ P 17))
 (h23 : P 21 ∨ (¬ P 16) ∨ P 17)
 (h24 : P 1 ∨ (¬ P 3) ∨ (¬ P 13))
 (h25 : (¬ P 1) ∨ P 3 ∨ P 13)
 (h26 : (¬ P 0) ∨ (¬ P 20) ∨ P 2)
 (h27 : P 0 ∨ P 20 ∨ (¬ P 2))
 (h28 : P 10 ∨ P 5 ∨ P 13)
 (h29 : (¬ P 10) ∨ (¬ P 5) ∨ (¬ P 13))
 (h30 : (¬ P 17) ∨ P 3 ∨ (¬ P 9))
 (h31 : P 17 ∨ (¬ P 3) ∨ P 9)
 (h32 : (¬ P 16) ∨ (¬ P 11) ∨ P 18)
 (h33 : P 16 ∨ P 11 ∨ (¬ P 18))
 (h34 : P 11 ∨ (¬ P 14) ∨ P 15)
 (h35 : (¬ P 11) ∨ P 14 ∨ (¬ P 15))
 (h36 : P 18 ∨ P 11 ∨ (¬ P 9))
 (h37 : (¬ P 18) ∨ (¬ P 11) ∨ P 9)
 (h38 : (¬ P 19) ∨ (¬ P 14) ∨ (¬ P 15))
 (h39 : P 19 ∨ P 14 ∨ P 15)
 (h40 : P 6 ∨ P 18 ∨ P 7)
 (h41 : (¬ P 6) ∨ (¬ P 18) ∨ (¬ P 7))
 (h42 : P 1 ∨ P 9 ∨ (¬ P 15))
 (h43 : (¬ P 1) ∨ (¬ P 9) ∨ P 15)
 : False := by
 classical
 by_cases b0 : P 3
 ·
   by_cases b1 : P 15
   ·
     have u3 : (¬ P 16) := by
       rcases h15 with t2_0 | t2_1 | t2_2
       · exact False.elim (t2_0 b1)
       · exact t2_1
       · exact False.elim (t2_2 b0)
     have u4 : P 19 := by
       rcases h18 with t3_0 | t3_1 | t3_2
       · exact t3_0
       · exact False.elim (u3 t3_1)
       · exact False.elim (t3_2 b1)
     have u5 : (¬ P 14) := by
       rcases h38 with t4_0 | t4_1 | t4_2
       · exact False.elim (t4_0 u4)
       · exact t4_1
       · exact False.elim (t4_2 b1)
     have u6 : (¬ P 11) := by
       rcases h35 with t5_0 | t5_1 | t5_2
       · exact t5_0
       · exact False.elim (u5 t5_1)
       · exact False.elim (t5_2 b1)
     have u7 : (¬ P 18) := by
       rcases h33 with t6_0 | t6_1 | t6_2
       · exact False.elim (u3 t6_0)
       · exact False.elim (u6 t6_1)
       · exact t6_2
     have u8 : (¬ P 9) := by
       rcases h36 with t7_0 | t7_1 | t7_2
       · exact False.elim (u7 t7_0)
       · exact False.elim (u6 t7_1)
       · exact t7_2
     have u9 : P 17 := by
       rcases h31 with t8_0 | t8_1 | t8_2
       · exact t8_0
       · exact False.elim (t8_1 b0)
       · exact False.elim (u8 t8_2)
     have u10 : (¬ P 21) := by
       rcases h22 with t9_0 | t9_1 | t9_2
       · exact t9_0
       · exact False.elim (u3 t9_1)
       · exact False.elim (t9_2 u9)
     have u11 : (¬ P 6) := by
       rcases h20 with t10_0 | t10_1 | t10_2
       · exact False.elim (u10 t10_0)
       · exact False.elim (t10_1 u9)
       · exact t10_2
     have u12 : (¬ P 7) := by
       rcases h4 with t11_0 | t11_1 | t11_2
       · exact False.elim (u11 t11_0)
       · exact t11_1
       · exact False.elim (t11_2 b0)
     rcases h40 with t12_0 | t12_1 | t12_2
     · exact u11 t12_0
     · exact u7 t12_1
     · exact u12 t12_2
   ·
     by_cases b13 : P 8
     ·
       by_cases b14 : P 11
       ·
         by_cases b15 : P 0
         ·
           have u17 : (¬ P 9) := by
             rcases h6 with t16_0 | t16_1 | t16_2
             · exact False.elim (t16_0 b13)
             · exact t16_1
             · exact False.elim (t16_2 b15)
           have u18 : P 17 := by
             rcases h31 with t17_0 | t17_1 | t17_2
             · exact t17_0
             · exact False.elim (t17_1 b0)
             · exact False.elim (u17 t17_2)
           have u19 : (¬ P 18) := by
             rcases h37 with t18_0 | t18_1 | t18_2
             · exact t18_0
             · exact False.elim (t18_1 b14)
             · exact False.elim (u17 t18_2)
           have u20 : (¬ P 16) := by
             rcases h32 with t19_0 | t19_1 | t19_2
             · exact t19_0
             · exact False.elim (t19_1 b14)
             · exact False.elim (u19 t19_2)
           have u21 : (¬ P 21) := by
             rcases h22 with t20_0 | t20_1 | t20_2
             · exact t20_0
             · exact False.elim (u20 t20_1)
             · exact False.elim (t20_2 u18)
           have u22 : (¬ P 6) := by
             rcases h20 with t21_0 | t21_1 | t21_2
             · exact False.elim (u21 t21_0)
             · exact False.elim (t21_1 u18)
             · exact t21_2
           have u23 : (¬ P 7) := by
             rcases h4 with t22_0 | t22_1 | t22_2
             · exact False.elim (u22 t22_0)
             · exact t22_1
             · exact False.elim (t22_2 b0)
           rcases h40 with t23_0 | t23_1 | t23_2
           · exact u22 t23_0
           · exact u19 t23_1
           · exact u23 t23_2
         ·
           by_cases b24 : P 6
           ·
             by_cases b25 : P 1
             ·
               have u27 : (¬ P 12) := by
                 rcases h11 with t26_0 | t26_1 | t26_2
                 · exact t26_0
                 · exact False.elim (t26_1 b13)
                 · exact False.elim (t26_2 b25)
               have u28 : P 10 := by
                 rcases h16 with t27_0 | t27_1 | t27_2
                 · exact t27_0
                 · exact False.elim (u27 t27_1)
                 · exact False.elim (t27_2 b13)
               have u29 : (¬ P 9) := by
                 rcases h43 with t28_0 | t28_1 | t28_2
                 · exact False.elim (t28_0 b25)
                 · exact t28_1
                 · exact False.elim (b1 t28_2)
               have u30 : P 17 := by
                 rcases h31 with t29_0 | t29_1 | t29_2
                 · exact t29_0
                 · exact False.elim (t29_1 b0)
                 · exact False.elim (u29 t29_2)
               have u31 : P 21 := by
                 rcases h20 with t30_0 | t30_1 | t30_2
                 · exact t30_0
                 · exact False.elim (t30_1 u30)
                 · exact False.elim (t30_2 b24)
               have u32 : P 16 := by
                 rcases h22 with t31_0 | t31_1 | t31_2
                 · exact False.elim (t31_0 u31)
                 · exact t31_1
                 · exact False.elim (t31_2 u30)
               have u33 : (¬ P 19) := by
                 rcases h19 with t32_0 | t32_1 | t32_2
                 · exact t32_0
                 · exact False.elim (t32_1 u32)
                 · exact False.elim (b1 t32_2)
               have u34 : P 18 := by
                 rcases h32 with t33_0 | t33_1 | t33_2
                 · exact False.elim (t33_0 u32)
                 · exact False.elim (t33_1 b14)
                 · exact t33_2
               rcases h37 with t34_0 | t34_1 | t34_2
               · exact t34_0 u34
               · exact t34_1 b14
               · exact u29 t34_2
             ·
               have u36 : P 2 := by
                 rcases h1 with t35_0 | t35_1 | t35_2
                 · exact False.elim (b15 t35_0)
                 · exact False.elim (b25 t35_1)
                 · exact t35_2
               have u37 : (¬ P 13) := by
                 rcases h24 with t36_0 | t36_1 | t36_2
                 · exact False.elim (b25 t36_0)
                 · exact False.elim (t36_1 b0)
                 · exact t36_2
               have u38 : (¬ P 20) := by
                 rcases h13 with t37_0 | t37_1 | t37_2
                 · exact False.elim (t37_0 b13)
                 · exact False.elim (u37 t37_1)
                 · exact t37_2
               rcases h27 with t38_0 | t38_1 | t38_2
               · exact b15 t38_0
               · exact u38 t38_1
               · exact t38_2 u36
           ·
             have u40 : (¬ P 7) := by
               rcases h4 with t39_0 | t39_1 | t39_2
               · exact False.elim (b24 t39_0)
               · exact t39_1
               · exact False.elim (t39_2 b0)
             have u41 : P 18 := by
               rcases h40 with t40_0 | t40_1 | t40_2
               · exact False.elim (b24 t40_0)
               · exact t40_1
               · exact False.elim (u40 t40_2)
             have u42 : P 9 := by
               rcases h37 with t41_0 | t41_1 | t41_2
               · exact False.elim (t41_0 u41)
               · exact False.elim (t41_1 b14)
               · exact t41_2
             have u43 : (¬ P 1) := by
               rcases h43 with t42_0 | t42_1 | t42_2
               · exact t42_0
               · exact False.elim (t42_1 u42)
               · exact False.elim (b1 t42_2)
             have u44 : P 2 := by
               rcases h1 with t43_0 | t43_1 | t43_2
               · exact False.elim (b15 t43_0)
               · exact False.elim (u43 t43_1)
               · exact t43_2
             have u45 : (¬ P 13) := by
               rcases h24 with t44_0 | t44_1 | t44_2
               · exact False.elim (u43 t44_0)
               · exact False.elim (t44_1 b0)
               · exact t44_2
             have u46 : (¬ P 20) := by
               rcases h13 with t45_0 | t45_1 | t45_2
               · exact False.elim (t45_0 b13)
               · exact False.elim (u45 t45_1)
               · exact t45_2
             rcases h27 with t46_0 | t46_1 | t46_2
             · exact b15 t46_0
             · exact u46 t46_1
             · exact t46_2 u44
       ·
         have u48 : (¬ P 14) := by
           rcases h34 with t47_0 | t47_1 | t47_2
           · exact False.elim (b14 t47_0)
           · exact t47_1
           · exact False.elim (b1 t47_2)
         have u49 : P 19 := by
           rcases h39 with t48_0 | t48_1 | t48_2
           · exact t48_0
           · exact False.elim (u48 t48_1)
           · exact False.elim (b1 t48_2)
         have u50 : (¬ P 16) := by
           rcases h19 with t49_0 | t49_1 | t49_2
           · exact False.elim (t49_0 u49)
           · exact t49_1
           · exact False.elim (b1 t49_2)
         have u51 : (¬ P 18) := by
           rcases h33 with t50_0 | t50_1 | t50_2
           · exact False.elim (u50 t50_0)
           · exact False.elim (b14 t50_1)
           · exact t50_2
         have u52 : (¬ P 9) := by
           rcases h36 with t51_0 | t51_1 | t51_2
           · exact False.elim (u51 t51_0)
           · exact False.elim (b14 t51_1)
           · exact t51_2
         have u53 : P 17 := by
           rcases h31 with t52_0 | t52_1 | t52_2
           · exact t52_0
           · exact False.elim (t52_1 b0)
           · exact False.elim (u52 t52_2)
         have u54 : (¬ P 21) := by
           rcases h22 with t53_0 | t53_1 | t53_2
           · exact t53_0
           · exact False.elim (u50 t53_1)
           · exact False.elim (t53_2 u53)
         have u55 : (¬ P 6) := by
           rcases h20 with t54_0 | t54_1 | t54_2
           · exact False.elim (u54 t54_0)
           · exact False.elim (t54_1 u53)
           · exact t54_2
         have u56 : (¬ P 7) := by
           rcases h4 with t55_0 | t55_1 | t55_2
           · exact False.elim (u55 t55_0)
           · exact t55_1
           · exact False.elim (t55_2 b0)
         rcases h40 with t56_0 | t56_1 | t56_2
         · exact u55 t56_0
         · exact u51 t56_1
         · exact u56 t56_2
     ·
       by_cases b57 : P 11
       ·
         by_cases b58 : P 0
         ·
           by_cases b59 : P 6
           ·
             by_cases b60 : P 1
             ·
               have u62 : (¬ P 2) := by
                 rcases h0 with t61_0 | t61_1 | t61_2
                 · exact False.elim (t61_0 b58)
                 · exact False.elim (t61_1 b60)
                 · exact t61_2
               have u63 : (¬ P 20) := by
                 rcases h26 with t62_0 | t62_1 | t62_2
                 · exact False.elim (t62_0 b58)
                 · exact t62_1
                 · exact False.elim (u62 t62_2)
               have u64 : (¬ P 13) := by
                 rcases h12 with t63_0 | t63_1 | t63_2
                 · exact False.elim (b13 t63_0)
                 · exact t63_1
                 · exact False.elim (u63 t63_2)
               have u65 : (¬ P 9) := by
                 rcases h43 with t64_0 | t64_1 | t64_2
                 · exact False.elim (t64_0 b60)
                 · exact t64_1
                 · exact False.elim (b1 t64_2)
               have u66 : P 17 := by
                 rcases h31 with t65_0 | t65_1 | t65_2
                 · exact t65_0
                 · exact False.elim (t65_1 b0)
                 · exact False.elim (u65 t65_2)
               have u67 : P 21 := by
                 rcases h20 with t66_0 | t66_1 | t66_2
                 · exact t66_0
                 · exact False.elim (t66_1 u66)
                 · exact False.elim (t66_2 b59)
               have u68 : P 16 := by
                 rcases h22 with t67_0 | t67_1 | t67_2
                 · exact False.elim (t67_0 u67)
                 · exact t67_1
                 · exact False.elim (t67_2 u66)
               have u69 : (¬ P 19) := by
                 rcases h19 with t68_0 | t68_1 | t68_2
                 · exact t68_0
                 · exact False.elim (t68_1 u68)
                 · exact False.elim (b1 t68_2)
               have u70 : P 18 := by
                 rcases h32 with t69_0 | t69_1 | t69_2
                 · exact False.elim (t69_0 u68)
                 · exact False.elim (t69_1 b57)
                 · exact t69_2
               rcases h37 with t70_0 | t70_1 | t70_2
               · exact t70_0 u70
               · exact t70_1 b57
               · exact u65 t70_2
             ·
               have u72 : P 12 := by
                 rcases h10 with t71_0 | t71_1 | t71_2
                 · exact t71_0
                 · exact False.elim (b13 t71_1)
                 · exact False.elim (b60 t71_2)
               have u73 : (¬ P 10) := by
                 rcases h17 with t72_0 | t72_1 | t72_2
                 · exact t72_0
                 · exact False.elim (t72_1 u72)
                 · exact False.elim (b13 t72_2)
               have u74 : P 4 := by
                 rcases h8 with t73_0 | t73_1 | t73_2
                 · exact False.elim (u73 t73_0)
                 · exact t73_1
                 · exact False.elim (t73_2 b57)
               have u75 : (¬ P 5) := by
                 rcases h2 with t74_0 | t74_1 | t74_2
                 · exact False.elim (t74_0 b0)
                 · exact False.elim (t74_1 u74)
                 · exact t74_2
               have u76 : (¬ P 13) := by
                 rcases h24 with t75_0 | t75_1 | t75_2
                 · exact False.elim (b60 t75_0)
                 · exact False.elim (t75_1 b0)
                 · exact t75_2
               rcases h28 with t76_0 | t76_1 | t76_2
               · exact u73 t76_0
               · exact u75 t76_1
               · exact u76 t76_2
           ·
             have u78 : (¬ P 7) := by
               rcases h4 with t77_0 | t77_1 | t77_2
               · exact False.elim (b59 t77_0)
               · exact t77_1
               · exact False.elim (t77_2 b0)
             have u79 : P 18 := by
               rcases h40 with t78_0 | t78_1 | t78_2
               · exact False.elim (b59 t78_0)
               · exact t78_1
               · exact False.elim (u78 t78_2)
             have u80 : P 9 := by
               rcases h37 with t79_0 | t79_1 | t79_2
               · exact False.elim (t79_0 u79)
               · exact False.elim (t79_1 b57)
               · exact t79_2
             have u81 : (¬ P 1) := by
               rcases h43 with t80_0 | t80_1 | t80_2
               · exact t80_0
               · exact False.elim (t80_1 u80)
               · exact False.elim (b1 t80_2)
             have u82 : P 12 := by
               rcases h10 with t81_0 | t81_1 | t81_2
               · exact t81_0
               · exact False.elim (b13 t81_1)
               · exact False.elim (u81 t81_2)
             have u83 : (¬ P 10) := by
               rcases h17 with t82_0 | t82_1 | t82_2
               · exact t82_0
               · exact False.elim (t82_1 u82)
               · exact False.elim (b13 t82_2)
             have u84 : P 4 := by
               rcases h8 with t83_0 | t83_1 | t83_2
               · exact False.elim (u83 t83_0)
               · exact t83_1
               · exact False.elim (t83_2 b57)
             have u85 : (¬ P 5) := by
               rcases h2 with t84_0 | t84_1 | t84_2
               · exact False.elim (t84_0 b0)
               · exact False.elim (t84_1 u84)
               · exact t84_2
             have u86 : (¬ P 13) := by
               rcases h24 with t85_0 | t85_1 | t85_2
               · exact False.elim (u81 t85_0)
               · exact False.elim (t85_1 b0)
               · exact t85_2
             rcases h28 with t86_0 | t86_1 | t86_2
             · exact u83 t86_0
             · exact u85 t86_1
             · exact u86 t86_2
         ·
           have u88 : P 9 := by
             rcases h7 with t87_0 | t87_1 | t87_2
             · exact False.elim (b13 t87_0)
             · exact t87_1
             · exact False.elim (b58 t87_2)
           have u89 : (¬ P 1) := by
             rcases h43 with t88_0 | t88_1 | t88_2
             · exact t88_0
             · exact False.elim (t88_1 u88)
             · exact False.elim (b1 t88_2)
           have u90 : P 2 := by
             rcases h1 with t89_0 | t89_1 | t89_2
             · exact False.elim (b58 t89_0)
             · exact False.elim (u89 t89_1)
             · exact t89_2
           have u91 : P 12 := by
             rcases h10 with t90_0 | t90_1 | t90_2
             · exact t90_0
             · exact False.elim (b13 t90_1)
             · exact False.elim (u89 t90_2)
           have u92 : (¬ P 10) := by
             rcases h17 with t91_0 | t91_1 | t91_2
             · exact t91_0
             · exact False.elim (t91_1 u91)
             · exact False.elim (b13 t91_2)
           have u93 : P 4 := by
             rcases h8 with t92_0 | t92_1 | t92_2
             · exact False.elim (u92 t92_0)
             · exact t92_1
             · exact False.elim (t92_2 b57)
           have u94 : (¬ P 5) := by
             rcases h2 with t93_0 | t93_1 | t93_2
             · exact False.elim (t93_0 b0)
             · exact False.elim (t93_1 u93)
             · exact t93_2
           have u95 : (¬ P 13) := by
             rcases h24 with t94_0 | t94_1 | t94_2
             · exact False.elim (u89 t94_0)
             · exact False.elim (t94_1 b0)
             · exact t94_2
           have u96 : P 20 := by
             rcases h27 with t95_0 | t95_1 | t95_2
             · exact False.elim (b58 t95_0)
             · exact t95_1
             · exact False.elim (t95_2 u90)
           rcases h28 with t96_0 | t96_1 | t96_2
           · exact u92 t96_0
           · exact u94 t96_1
           · exact u95 t96_2
       ·
         have u98 : (¬ P 14) := by
           rcases h34 with t97_0 | t97_1 | t97_2
           · exact False.elim (b57 t97_0)
           · exact t97_1
           · exact False.elim (b1 t97_2)
         have u99 : P 19 := by
           rcases h39 with t98_0 | t98_1 | t98_2
           · exact t98_0
           · exact False.elim (u98 t98_1)
           · exact False.elim (b1 t98_2)
         have u100 : (¬ P 16) := by
           rcases h19 with t99_0 | t99_1 | t99_2
           · exact False.elim (t99_0 u99)
           · exact t99_1
           · exact False.elim (b1 t99_2)
         have u101 : (¬ P 18) := by
           rcases h33 with t100_0 | t100_1 | t100_2
           · exact False.elim (u100 t100_0)
           · exact False.elim (b57 t100_1)
           · exact t100_2
         have u102 : (¬ P 9) := by
           rcases h36 with t101_0 | t101_1 | t101_2
           · exact False.elim (u101 t101_0)
           · exact False.elim (b57 t101_1)
           · exact t101_2
         have u103 : P 0 := by
           rcases h7 with t102_0 | t102_1 | t102_2
           · exact False.elim (b13 t102_0)
           · exact False.elim (u102 t102_1)
           · exact t102_2
         have u104 : P 17 := by
           rcases h31 with t103_0 | t103_1 | t103_2
           · exact t103_0
           · exact False.elim (t103_1 b0)
           · exact False.elim (u102 t103_2)
         have u105 : (¬ P 21) := by
           rcases h22 with t104_0 | t104_1 | t104_2
           · exact t104_0
           · exact False.elim (u100 t104_1)
           · exact False.elim (t104_2 u104)
         have u106 : (¬ P 6) := by
           rcases h20 with t105_0 | t105_1 | t105_2
           · exact False.elim (u105 t105_0)
           · exact False.elim (t105_1 u104)
           · exact t105_2
         have u107 : (¬ P 7) := by
           rcases h4 with t106_0 | t106_1 | t106_2
           · exact False.elim (u106 t106_0)
           · exact t106_1
           · exact False.elim (t106_2 b0)
         rcases h40 with t107_0 | t107_1 | t107_2
         · exact u106 t107_0
         · exact u101 t107_1
         · exact u107 t107_2
 ·
   by_cases b108 : P 15
   ·
     by_cases b109 : P 8
     ·
       by_cases b110 : P 11
       ·
         have u112 : P 14 := by
           rcases h35 with t111_0 | t111_1 | t111_2
           · exact False.elim (t111_0 b110)
           · exact t111_1
           · exact False.elim (t111_2 b108)
         have u113 : (¬ P 19) := by
           rcases h38 with t112_0 | t112_1 | t112_2
           · exact t112_0
           · exact False.elim (t112_1 u112)
           · exact False.elim (t112_2 b108)
         have u114 : P 16 := by
           rcases h18 with t113_0 | t113_1 | t113_2
           · exact False.elim (u113 t113_0)
           · exact t113_1
           · exact False.elim (t113_2 b108)
         have u115 : P 18 := by
           rcases h32 with t114_0 | t114_1 | t114_2
           · exact False.elim (t114_0 u114)
           · exact False.elim (t114_1 b110)
           · exact t114_2
         have u116 : P 9 := by
           rcases h37 with t115_0 | t115_1 | t115_2
           · exact False.elim (t115_0 u115)
           · exact False.elim (t115_1 b110)
           · exact t115_2
         have u117 : (¬ P 0) := by
           rcases h6 with t116_0 | t116_1 | t116_2
           · exact False.elim (t116_0 b109)
           · exact False.elim (t116_1 u116)
           · exact t116_2
         have u118 : (¬ P 17) := by
           rcases h30 with t117_0 | t117_1 | t117_2
           · exact t117_0
           · exact False.elim (b0 t117_1)
           · exact False.elim (t117_2 u116)
         have u119 : P 21 := by
           rcases h23 with t118_0 | t118_1 | t118_2
           · exact t118_0
           · exact False.elim (t118_1 u114)
           · exact False.elim (u118 t118_2)
         have u120 : P 6 := by
           rcases h21 with t119_0 | t119_1 | t119_2
           · exact False.elim (t119_0 u119)
           · exact False.elim (u118 t119_1)
           · exact t119_2
         have u121 : P 7 := by
           rcases h5 with t120_0 | t120_1 | t120_2
           · exact False.elim (t120_0 u120)
           · exact t120_1
           · exact False.elim (b0 t120_2)
         rcases h41 with t121_0 | t121_1 | t121_2
         · exact t121_0 u120
         · exact t121_1 u115
         · exact t121_2 u121
       ·
         by_cases b122 : P 0
         ·
           have u124 : (¬ P 9) := by
             rcases h6 with t123_0 | t123_1 | t123_2
             · exact False.elim (t123_0 b109)
             · exact t123_1
             · exact False.elim (t123_2 b122)
           have u125 : P 1 := by
             rcases h42 with t124_0 | t124_1 | t124_2
             · exact t124_0
             · exact False.elim (u124 t124_1)
             · exact False.elim (t124_2 b108)
           have u126 : (¬ P 2) := by
             rcases h0 with t125_0 | t125_1 | t125_2
             · exact False.elim (t125_0 b122)
             · exact False.elim (t125_1 u125)
             · exact t125_2
           have u127 : (¬ P 12) := by
             rcases h11 with t126_0 | t126_1 | t126_2
             · exact t126_0
             · exact False.elim (t126_1 b109)
             · exact False.elim (t126_2 u125)
           have u128 : P 10 := by
             rcases h16 with t127_0 | t127_1 | t127_2
             · exact t127_0
             · exact False.elim (u127 t127_1)
             · exact False.elim (t127_2 b109)
           have u129 : (¬ P 4) := by
             rcases h9 with t128_0 | t128_1 | t128_2
             · exact False.elim (t128_0 u128)
             · exact t128_1
             · exact False.elim (b110 t128_2)
           have u130 : P 5 := by
             rcases h3 with t129_0 | t129_1 | t129_2
             · exact False.elim (b0 t129_0)
             · exact False.elim (u129 t129_1)
             · exact t129_2
           have u131 : P 13 := by
             rcases h25 with t130_0 | t130_1 | t130_2
             · exact False.elim (t130_0 u125)
             · exact False.elim (b0 t130_1)
             · exact t130_2
           have u132 : (¬ P 20) := by
             rcases h26 with t131_0 | t131_1 | t131_2
             · exact False.elim (t131_0 b122)
             · exact t131_1
             · exact False.elim (u126 t131_2)
           rcases h29 with t132_0 | t132_1 | t132_2
           · exact t132_0 u128
           · exact t132_1 u130
           · exact t132_2 u131
         ·
           by_cases b133 : P 6
           ·
             have u135 : P 7 := by
               rcases h5 with t134_0 | t134_1 | t134_2
               · exact False.elim (t134_0 b133)
               · exact t134_1
               · exact False.elim (b0 t134_2)
             have u136 : (¬ P 18) := by
               rcases h41 with t135_0 | t135_1 | t135_2
               · exact False.elim (t135_0 b133)
               · exact t135_1
               · exact False.elim (t135_2 u135)
             have u137 : (¬ P 9) := by
               rcases h36 with t136_0 | t136_1 | t136_2
               · exact False.elim (u136 t136_0)
               · exact False.elim (b110 t136_1)
               · exact t136_2
             have u138 : P 1 := by
               rcases h42 with t137_0 | t137_1 | t137_2
               · exact t137_0
               · exact False.elim (u137 t137_1)
               · exact False.elim (t137_2 b108)
             have u139 : (¬ P 12) := by
               rcases h11 with t138_0 | t138_1 | t138_2
               · exact t138_0
               · exact False.elim (t138_1 b109)
               · exact False.elim (t138_2 u138)
             have u140 : P 10 := by
               rcases h16 with t139_0 | t139_1 | t139_2
               · exact t139_0
               · exact False.elim (u139 t139_1)
               · exact False.elim (t139_2 b109)
             have u141 : (¬ P 4) := by
               rcases h9 with t140_0 | t140_1 | t140_2
               · exact False.elim (t140_0 u140)
               · exact t140_1
               · exact False.elim (b110 t140_2)
             have u142 : P 5 := by
               rcases h3 with t141_0 | t141_1 | t141_2
               · exact False.elim (b0 t141_0)
               · exact False.elim (u141 t141_1)
               · exact t141_2
             have u143 : P 13 := by
               rcases h25 with t142_0 | t142_1 | t142_2
               · exact False.elim (t142_0 u138)
               · exact False.elim (b0 t142_1)
               · exact t142_2
             rcases h29 with t143_0 | t143_1 | t143_2
             · exact t143_0 u140
             · exact t143_1 u142
             · exact t143_2 u143
           ·
             by_cases b144 : P 1
             ·
               have u146 : (¬ P 12) := by
                 rcases h11 with t145_0 | t145_1 | t145_2
                 · exact t145_0
                 · exact False.elim (t145_1 b109)
                 · exact False.elim (t145_2 b144)
               have u147 : P 10 := by
                 rcases h16 with t146_0 | t146_1 | t146_2
                 · exact t146_0
                 · exact False.elim (u146 t146_1)
                 · exact False.elim (t146_2 b109)
               have u148 : (¬ P 4) := by
                 rcases h9 with t147_0 | t147_1 | t147_2
                 · exact False.elim (t147_0 u147)
                 · exact t147_1
                 · exact False.elim (b110 t147_2)
               have u149 : P 5 := by
                 rcases h3 with t148_0 | t148_1 | t148_2
                 · exact False.elim (b0 t148_0)
                 · exact False.elim (u148 t148_1)
                 · exact t148_2
               have u150 : P 13 := by
                 rcases h25 with t149_0 | t149_1 | t149_2
                 · exact False.elim (t149_0 b144)
                 · exact False.elim (b0 t149_1)
                 · exact t149_2
               rcases h29 with t150_0 | t150_1 | t150_2
               · exact t150_0 u147
               · exact t150_1 u149
               · exact t150_2 u150
             ·
               have u152 : P 2 := by
                 rcases h1 with t151_0 | t151_1 | t151_2
                 · exact False.elim (b122 t151_0)
                 · exact False.elim (b144 t151_1)
                 · exact t151_2
               have u153 : P 20 := by
                 rcases h27 with t152_0 | t152_1 | t152_2
                 · exact False.elim (b122 t152_0)
                 · exact t152_1
                 · exact False.elim (t152_2 u152)
               have u154 : P 13 := by
                 rcases h13 with t153_0 | t153_1 | t153_2
                 · exact False.elim (t153_0 b109)
                 · exact t153_1
                 · exact False.elim (t153_2 u153)
               have u155 : P 9 := by
                 rcases h42 with t154_0 | t154_1 | t154_2
                 · exact False.elim (b144 t154_0)
                 · exact t154_1
                 · exact False.elim (t154_2 b108)
               have u156 : (¬ P 17) := by
                 rcases h30 with t155_0 | t155_1 | t155_2
                 · exact t155_0
                 · exact False.elim (b0 t155_1)
                 · exact False.elim (t155_2 u155)
               have u157 : (¬ P 21) := by
                 rcases h21 with t156_0 | t156_1 | t156_2
                 · exact t156_0
                 · exact False.elim (u156 t156_1)
                 · exact False.elim (b133 t156_2)
               have u158 : (¬ P 16) := by
                 rcases h23 with t157_0 | t157_1 | t157_2
                 · exact False.elim (u157 t157_0)
                 · exact t157_1
                 · exact False.elim (u156 t157_2)
               have u159 : P 19 := by
                 rcases h18 with t158_0 | t158_1 | t158_2
                 · exact t158_0
                 · exact False.elim (u158 t158_1)
                 · exact False.elim (t158_2 b108)
               have u160 : (¬ P 18) := by
                 rcases h33 with t159_0 | t159_1 | t159_2
                 · exact False.elim (u158 t159_0)
                 · exact False.elim (b110 t159_1)
                 · exact t159_2
               rcases h36 with t160_0 | t160_1 | t160_2
               · exact u160 t160_0
               · exact b110 t160_1
               · exact t160_2 u155
     ·
       by_cases b161 : P 11
       ·
         have u163 : P 14 := by
           rcases h35 with t162_0 | t162_1 | t162_2
           · exact False.elim (t162_0 b161)
           · exact t162_1
           · exact False.elim (t162_2 b108)
         have u164 : (¬ P 19) := by
           rcases h38 with t163_0 | t163_1 | t163_2
           · exact t163_0
           · exact False.elim (t163_1 u163)
           · exact False.elim (t163_2 b108)
         have u165 : P 16 := by
           rcases h18 with t164_0 | t164_1 | t164_2
           · exact False.elim (u164 t164_0)
           · exact t164_1
           · exact False.elim (t164_2 b108)
         have u166 : P 18 := by
           rcases h32 with t165_0 | t165_1 | t165_2
           · exact False.elim (t165_0 u165)
           · exact False.elim (t165_1 b161)
           · exact t165_2
         have u167 : P 9 := by
           rcases h37 with t166_0 | t166_1 | t166_2
           · exact False.elim (t166_0 u166)
           · exact False.elim (t166_1 b161)
           · exact t166_2
         have u168 : (¬ P 17) := by
           rcases h30 with t167_0 | t167_1 | t167_2
           · exact t167_0
           · exact False.elim (b0 t167_1)
           · exact False.elim (t167_2 u167)
         have u169 : P 21 := by
           rcases h23 with t168_0 | t168_1 | t168_2
           · exact t168_0
           · exact False.elim (t168_1 u165)
           · exact False.elim (u168 t168_2)
         have u170 : P 6 := by
           rcases h21 with t169_0 | t169_1 | t169_2
           · exact False.elim (t169_0 u169)
           · exact False.elim (u168 t169_1)
           · exact t169_2
         have u171 : P 7 := by
           rcases h5 with t170_0 | t170_1 | t170_2
           · exact False.elim (t170_0 u170)
           · exact t170_1
           · exact False.elim (b0 t170_2)
         rcases h41 with t171_0 | t171_1 | t171_2
         · exact t171_0 u170
         · exact t171_1 u166
         · exact t171_2 u171
       ·
         by_cases b172 : P 0
         ·
           by_cases b173 : P 6
           ·
             have u175 : P 7 := by
               rcases h5 with t174_0 | t174_1 | t174_2
               · exact False.elim (t174_0 b173)
               · exact t174_1
               · exact False.elim (b0 t174_2)
             have u176 : (¬ P 18) := by
               rcases h41 with t175_0 | t175_1 | t175_2
               · exact False.elim (t175_0 b173)
               · exact t175_1
               · exact False.elim (t175_2 u175)
             have u177 : (¬ P 9) := by
               rcases h36 with t176_0 | t176_1 | t176_2
               · exact False.elim (u176 t176_0)
               · exact False.elim (b161 t176_1)
               · exact t176_2
             have u178 : P 1 := by
               rcases h42 with t177_0 | t177_1 | t177_2
               · exact t177_0
               · exact False.elim (u177 t177_1)
               · exact False.elim (t177_2 b108)
             have u179 : (¬ P 2) := by
               rcases h0 with t178_0 | t178_1 | t178_2
               · exact False.elim (t178_0 b172)
               · exact False.elim (t178_1 u178)
               · exact t178_2
             have u180 : P 13 := by
               rcases h25 with t179_0 | t179_1 | t179_2
               · exact False.elim (t179_0 u178)
               · exact False.elim (b0 t179_1)
               · exact t179_2
             have u181 : P 20 := by
               rcases h12 with t180_0 | t180_1 | t180_2
               · exact False.elim (b109 t180_0)
               · exact False.elim (t180_1 u180)
               · exact t180_2
             rcases h26 with t181_0 | t181_1 | t181_2
             · exact t181_0 b172
             · exact t181_1 u181
             · exact u179 t181_2
           ·
             by_cases b182 : P 1
             ·
               have u184 : (¬ P 2) := by
                 rcases h0 with t183_0 | t183_1 | t183_2
                 · exact False.elim (t183_0 b172)
                 · exact False.elim (t183_1 b182)
                 · exact t183_2
               have u185 : P 13 := by
                 rcases h25 with t184_0 | t184_1 | t184_2
                 · exact False.elim (t184_0 b182)
                 · exact False.elim (b0 t184_1)
                 · exact t184_2
               have u186 : P 20 := by
                 rcases h12 with t185_0 | t185_1 | t185_2
                 · exact False.elim (b109 t185_0)
                 · exact False.elim (t185_1 u185)
                 · exact t185_2
               rcases h26 with t186_0 | t186_1 | t186_2
               · exact t186_0 b172
               · exact t186_1 u186
               · exact u184 t186_2
             ·
               have u188 : P 12 := by
                 rcases h10 with t187_0 | t187_1 | t187_2
                 · exact t187_0
                 · exact False.elim (b109 t187_1)
                 · exact False.elim (b182 t187_2)
               have u189 : (¬ P 10) := by
                 rcases h17 with t188_0 | t188_1 | t188_2
                 · exact t188_0
                 · exact False.elim (t188_1 u188)
                 · exact False.elim (b109 t188_2)
               have u190 : P 9 := by
                 rcases h42 with t189_0 | t189_1 | t189_2
                 · exact False.elim (b182 t189_0)
                 · exact t189_1
                 · exact False.elim (t189_2 b108)
               have u191 : (¬ P 17) := by
                 rcases h30 with t190_0 | t190_1 | t190_2
                 · exact t190_0
                 · exact False.elim (b0 t190_1)
                 · exact False.elim (t190_2 u190)
               have u192 : (¬ P 21) := by
                 rcases h21 with t191_0 | t191_1 | t191_2
                 · exact t191_0
                 · exact False.elim (u191 t191_1)
                 · exact False.elim (b173 t191_2)
               have u193 : (¬ P 16) := by
                 rcases h23 with t192_0 | t192_1 | t192_2
                 · exact False.elim (u192 t192_0)
                 · exact t192_1
                 · exact False.elim (u191 t192_2)
               have u194 : P 19 := by
                 rcases h18 with t193_0 | t193_1 | t193_2
                 · exact t193_0
                 · exact False.elim (u193 t193_1)
                 · exact False.elim (t193_2 b108)
               have u195 : (¬ P 18) := by
                 rcases h33 with t194_0 | t194_1 | t194_2
                 · exact False.elim (u193 t194_0)
                 · exact False.elim (b161 t194_1)
                 · exact t194_2
               rcases h36 with t195_0 | t195_1 | t195_2
               · exact u195 t195_0
               · exact b161 t195_1
               · exact t195_2 u190
         ·
           have u197 : P 9 := by
             rcases h7 with t196_0 | t196_1 | t196_2
             · exact False.elim (b109 t196_0)
             · exact t196_1
             · exact False.elim (b172 t196_2)
           have u198 : (¬ P 17) := by
             rcases h30 with t197_0 | t197_1 | t197_2
             · exact t197_0
             · exact False.elim (b0 t197_1)
             · exact False.elim (t197_2 u197)
           have u199 : P 18 := by
             rcases h36 with t198_0 | t198_1 | t198_2
             · exact t198_0
             · exact False.elim (b161 t198_1)
             · exact False.elim (t198_2 u197)
           have u200 : P 16 := by
             rcases h33 with t199_0 | t199_1 | t199_2
             · exact t199_0
             · exact False.elim (b161 t199_1)
             · exact False.elim (t199_2 u199)
           have u201 : P 21 := by
             rcases h23 with t200_0 | t200_1 | t200_2
             · exact t200_0
             · exact False.elim (t200_1 u200)
             · exact False.elim (u198 t200_2)
           have u202 : P 6 := by
             rcases h21 with t201_0 | t201_1 | t201_2
             · exact False.elim (t201_0 u201)
             · exact False.elim (u198 t201_1)
             · exact t201_2
           have u203 : P 7 := by
             rcases h5 with t202_0 | t202_1 | t202_2
             · exact False.elim (t202_0 u202)
             · exact t202_1
             · exact False.elim (b0 t202_2)
           rcases h41 with t203_0 | t203_1 | t203_2
           · exact t203_0 u202
           · exact t203_1 u199
           · exact t203_2 u203
   ·
     have u205 : P 16 := by
       rcases h14 with t204_0 | t204_1 | t204_2
       · exact False.elim (b108 t204_0)
       · exact t204_1
       · exact False.elim (b0 t204_2)
     have u206 : (¬ P 19) := by
       rcases h19 with t205_0 | t205_1 | t205_2
       · exact t205_0
       · exact False.elim (t205_1 u205)
       · exact False.elim (b108 t205_2)
     have u207 : P 14 := by
       rcases h39 with t206_0 | t206_1 | t206_2
       · exact False.elim (u206 t206_0)
       · exact t206_1
       · exact False.elim (b108 t206_2)
     have u208 : P 11 := by
       rcases h34 with t207_0 | t207_1 | t207_2
       · exact t207_0
       · exact False.elim (t207_1 u207)
       · exact False.elim (b108 t207_2)
     have u209 : P 18 := by
       rcases h32 with t208_0 | t208_1 | t208_2
       · exact False.elim (t208_0 u205)
       · exact False.elim (t208_1 u208)
       · exact t208_2
     have u210 : P 9 := by
       rcases h37 with t209_0 | t209_1 | t209_2
       · exact False.elim (t209_0 u209)
       · exact False.elim (t209_1 u208)
       · exact t209_2
     have u211 : (¬ P 17) := by
       rcases h30 with t210_0 | t210_1 | t210_2
       · exact t210_0
       · exact False.elim (b0 t210_1)
       · exact False.elim (t210_2 u210)
     have u212 : P 21 := by
       rcases h23 with t211_0 | t211_1 | t211_2
       · exact t211_0
       · exact False.elim (t211_1 u205)
       · exact False.elim (u211 t211_2)
     have u213 : P 6 := by
       rcases h21 with t212_0 | t212_1 | t212_2
       · exact False.elim (t212_0 u212)
       · exact False.elim (u211 t212_1)
       · exact t212_2
     have u214 : P 7 := by
       rcases h5 with t213_0 | t213_1 | t213_2
       · exact False.elim (t213_0 u213)
       · exact t213_1
       · exact False.elim (b0 t213_2)
     rcases h41 with t214_0 | t214_1 | t214_2
     · exact t214_0 u213
     · exact t214_1 u209
     · exact t214_2 u214
end PEqualNP.Outside.L_lib_25853


namespace PEqualNP.Outside.L_lib_25853
def candidate : List (List Nat) := [[1, 3, 5], [7, 9, 11], [12, 15, 7], [17, 19, 1], [20, 8, 23], [24, 16, 2], [16, 27, 40], [30, 32, 6], [20, 24, 17], [38, 32, 31], [42, 35, 13], [43, 32, 35], [2, 7, 27], [1, 41, 4], [20, 10, 26], [35, 6, 19], [33, 23, 36], [22, 29, 30], [36, 22, 19], [39, 29, 31], [12, 36, 14], [2, 18, 31]]
def original : List (List Nat) := [[1, 3, 5], [7, 9, 11], [12, 15, 7], [17, 19, 1], [20, 8, 23], [24, 16, 2], [16, 27, 28], [30, 32, 6], [20, 24, 17], [20, 32, 31], [28, 35, 13], [29, 32, 35], [2, 7, 27], [1, 29, 4], [20, 10, 26], [35, 6, 19], [33, 23, 36], [22, 29, 30], [36, 22, 19], [21, 29, 31], [12, 36, 14], [2, 18, 31]]
def foldMap (v : Nat) : Nat := 2 * ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 10, 14, 14] : List Nat).getD v 0
def witness (c v : Nat) : Bool := (([20296, 23165, 155053, 20297, 23149, 20073, 258227, 24037, 24141, 56053, 154989, 350901, 250035, 20300, 23133, 19817, 219317, 217269, 417069, 200885, 154925, 20075] : List Nat).getD c 0).testBit v
def img (f : Nat → Nat) (l : Nat) : Nat := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
 theorem shape : ∀ c : Fin 22, (candidate.getD c []).length = 3 := by decide +kernel
 theorem good_iff (A : Nat → Bool) (c : Fin 22) :
   nae candidate A c ↔ good (candidate.getD c []) A = true := by
   obtain ⟨a,b,d,h⟩ := List.length_eq_three.mp (shape c)
   rw [h]
   exact triple candidate A c a b d h
 theorem false_eq (b : Bool) : b = false ↔ ¬ b = true := by cases b <;> decide
 theorem candidate_bad : ¬ ∃ A : Nat → Bool, ∀ c : Nat, c < candidate.length → nae candidate A c := by
   rintro ⟨A, h⟩
   have hg (i : Fin 22) := (good_iff A i).mp (h i i.isLt)
   have h0 := hg 0
   change good [1, 3, 5] A = true at h0
   simp [good, lit, false_eq, -Bool.not_eq_true] at h0
   have h1 := hg 1
   change good [7, 9, 11] A = true at h1
   simp [good, lit, false_eq, -Bool.not_eq_true] at h1
   have h2 := hg 2
   change good [12, 15, 7] A = true at h2
   simp [good, lit, false_eq, -Bool.not_eq_true] at h2
   have h3 := hg 3
   change good [17, 19, 1] A = true at h3
   simp [good, lit, false_eq, -Bool.not_eq_true] at h3
   have h4 := hg 4
   change good [20, 8, 23] A = true at h4
   simp [good, lit, false_eq, -Bool.not_eq_true] at h4
   have h5 := hg 5
   change good [24, 16, 2] A = true at h5
   simp [good, lit, false_eq, -Bool.not_eq_true] at h5
   have h6 := hg 6
   change good [16, 27, 40] A = true at h6
   simp [good, lit, false_eq, -Bool.not_eq_true] at h6
   have h7 := hg 7
   change good [30, 32, 6] A = true at h7
   simp [good, lit, false_eq, -Bool.not_eq_true] at h7
   have h8 := hg 8
   change good [20, 24, 17] A = true at h8
   simp [good, lit, false_eq, -Bool.not_eq_true] at h8
   have h9 := hg 9
   change good [38, 32, 31] A = true at h9
   simp [good, lit, false_eq, -Bool.not_eq_true] at h9
   have h10 := hg 10
   change good [42, 35, 13] A = true at h10
   simp [good, lit, false_eq, -Bool.not_eq_true] at h10
   have h11 := hg 11
   change good [43, 32, 35] A = true at h11
   simp [good, lit, false_eq, -Bool.not_eq_true] at h11
   have h12 := hg 12
   change good [2, 7, 27] A = true at h12
   simp [good, lit, false_eq, -Bool.not_eq_true] at h12
   have h13 := hg 13
   change good [1, 41, 4] A = true at h13
   simp [good, lit, false_eq, -Bool.not_eq_true] at h13
   have h14 := hg 14
   change good [20, 10, 26] A = true at h14
   simp [good, lit, false_eq, -Bool.not_eq_true] at h14
   have h15 := hg 15
   change good [35, 6, 19] A = true at h15
   simp [good, lit, false_eq, -Bool.not_eq_true] at h15
   have h16 := hg 16
   change good [33, 23, 36] A = true at h16
   simp [good, lit, false_eq, -Bool.not_eq_true] at h16
   have h17 := hg 17
   change good [22, 29, 30] A = true at h17
   simp [good, lit, false_eq, -Bool.not_eq_true] at h17
   have h18 := hg 18
   change good [36, 22, 19] A = true at h18
   simp [good, lit, false_eq, -Bool.not_eq_true] at h18
   have h19 := hg 19
   change good [39, 29, 31] A = true at h19
   simp [good, lit, false_eq, -Bool.not_eq_true] at h19
   have h20 := hg 20
   change good [12, 36, 14] A = true at h20
   simp [good, lit, false_eq, -Bool.not_eq_true] at h20
   have h21 := hg 21
   change good [2, 18, 31] A = true at h21
   simp [good, lit, false_eq, -Bool.not_eq_true] at h21
   exact cnf_false (fun v => A v = true) h0.1 h0.2 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2 h6.1 h6.2 h7.1 h7.2 h8.1 h8.2 h9.1 h9.2 h10.1 h10.2 h11.1 h11.2 h12.1 h12.2 h13.1 h13.2 h14.1 h14.2 h15.1 h15.2 h16.1 h16.2 h17.1 h17.2 h18.1 h18.2 h19.1 h19.2 h20.1 h20.2 h21.1 h21.2
 theorem finite_witnesses : ∀ c d : Fin 22, d ≠ c → good (candidate.getD d []) (witness c) = true := by decide +kernel
 theorem candidate_minimal : ∀ c : Nat, c < candidate.length → ∃ A : Nat → Bool,
   ∀ d : Nat, d < candidate.length → d ≠ c → nae candidate A d := by
   intro c hc
   refine ⟨witness c, ?_⟩
   intro d hd hdc
   apply (good_iff (witness c) ⟨d,hd⟩).mpr
   exact finite_witnesses ⟨c,hc⟩ ⟨d,hd⟩ (fun h => hdc (congrArg Fin.val h))
 theorem finite_bounded : ∀ c : Fin 22, ∀ p : Fin 3, (candidate.getD c []).getD p 0 / 2 < 22 := by decide +kernel
 theorem finite_cover : ∀ v : Fin 22, ∃ c : Fin 22, ∃ p : Fin 3, (candidate.getD c []).getD p 0 / 2 = v := by decide +kernel
 theorem candidate_square :
   (∀ c : Nat, c < candidate.length → ∀ p : Nat, p < (candidate.getD c []).length → (candidate.getD c []).getD p 0 / 2 < candidate.length) ∧
   (∀ v : Nat, v < candidate.length → ∃ c : Nat, c < candidate.length ∧ ∃ p : Nat, p < (candidate.getD c []).length ∧ (candidate.getD c []).getD p 0 / 2 = v) := by
   constructor
   · intro c hc p hp
     rw [shape ⟨c,hc⟩] at hp
     exact finite_bounded ⟨c,hc⟩ ⟨p,hp⟩
   · intro v hv
     obtain ⟨c,p,h⟩ := finite_cover ⟨v,hv⟩
     exact ⟨c,c.isLt,p,by rw [shape c]; exact p.isLt,h⟩
 theorem finite_image : ∀ c : Fin 22, (candidate.getD c []).map (img foldMap) = original.getD c [] := by decide +kernel
 theorem candidate_onto : ∀ c : Nat, c < candidate.length → ∃ d : Nat, d < original.length ∧ (candidate.getD c []).map (img foldMap) = original.getD d [] := by
   intro c hc
   exact ⟨c,hc,finite_image ⟨c,hc⟩⟩
end PEqualNP.Outside.L_lib_25853

theorem PEqualNP.Outside.L_lib_25853 : (∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [7, 9, 11], [12, 15, 7], [17, 19, 1], [20, 8, 23], [24, 16, 2], [16, 27, 28], [30, 32, 6], [20, 24, 17], [20, 32, 31], [28, 35, 13], [29, 32, 35], [2, 7, 27], [1, 29, 4], [20, 10, 26], [35, 6, 19], [33, 23, 36], [22, 29, 30], [36, 22, 19], [21, 29, 31], [12, 36, 14], [2, 18, 31]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 24) := by
  intro Cl hCl
  subst Cl
  refine ⟨PEqualNP.Outside.L_lib_25853.candidate, PEqualNP.Outside.L_lib_25853.foldMap, ?_, by decide⟩
  exact ⟨PEqualNP.Outside.L_lib_25853.candidate_square,
    PEqualNP.Outside.L_lib_25853.candidate_bad,
    PEqualNP.Outside.L_lib_25853.candidate_minimal,
    PEqualNP.Outside.L_lib_25853.candidate_onto⟩

