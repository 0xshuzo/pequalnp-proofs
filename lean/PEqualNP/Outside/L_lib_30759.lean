import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_30759_aux

inductive Tree
  | leaf (colour : Nat)
  | fork (row mask : Nat) (yes no : Tree)

abbrev Domain := Nat → Nat → Bool
def initial (N : List (List Nat)) : Domain := fun v w =>
  if 3 ≤ (N.getD v []).toFinset.card then (N.getD v []).contains w else w != v && !(N.getD v []).contains w
def cut (D : Domain) (r mask : Nat) (b : Bool) : Domain := fun v w =>
  D v w && (v != r || mask.testBit w == b)
def leafOK (N : List (List Nat)) (n s t : Nat) (D : Domain) (c : Nat) : Bool :=
  c.testBit s != c.testBit t && decide (∀ v : Fin n,
    (N.getD v []).any (fun w => c.testBit w == c.testBit v.val) = true ∨
    ∀ w : Fin n, D v w = true → c.testBit w.val = c.testBit v.val)
def check (N : List (List Nat)) (n s t : Nat) : Tree → Domain → Bool
  | .leaf c,D => leafOK N n s t D c
  | .fork r m a b,D => check N n s t a (cut D r m true) && check N n s t b (cut D r m false)

theorem completeColour {N : List (List Nat)} {n s t : Nat} (f : Fin n → Fin n)
    (tree : Tree) (D : Domain) (ok : check N n s t tree D = true)
    (valid : ∀ v : Fin n, D v (f v) = true) :
    ∃ c : Nat, c.testBit s ≠ c.testBit t ∧ ∀ v : Fin n,
      (∃ w ∈ N.getD v [], c.testBit w = c.testBit v.val) ∨ c.testBit (f v).val = c.testBit v.val := by
  induction tree generalizing D with
  | leaf c =>
    change leafOK N n s t D c = true at ok
    simp only [leafOK,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
    refine ⟨c,ok.1,fun v => ?_⟩
    rcases ok.2 v with h | h
    · left
      simpa only [List.any_eq_true,beq_iff_eq] using h
    · exact Or.inr (h (f v) (valid v))
  | fork r m a b ia ib =>
    change (_ && _) = true at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨ha,hb⟩ := ok
    by_cases hr : r < n
    · let bit := m.testBit (f ⟨r,hr⟩).val
      have pass : ∀ v : Fin n, cut D r m bit v (f v) = true := by
        intro v
        by_cases eq : v.val = r
        · have ev : v = ⟨r,hr⟩ := Fin.ext eq
          simpa [cut,bit,ev] using valid v
        · simp [cut,valid,eq]
      cases he : bit
      · exact ib _ hb (he ▸ pass)
      · exact ia _ ha (he ▸ pass)
    · apply ia _ ha
      intro v
      have diff := show v.val ≠ r by omega
      simp [cut,valid,diff]

theorem walk {N M : List (List Nat)} {n s t : Nat} (hs : s < n) (ht : t < n)
    (ext : ∀ v : Nat, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (tree : Tree) (ok : check N n s t tree (initial N) = true) :
    ∃ p q : Nat → Nat, p 0 = s ∧ q 0 = t ∧
      (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧ ∀ i j, p i ≠ q j := by
  classical
  have extra (v : Fin n) : ∃ w : Fin n, w.val ∈ M.getD v [] ∧ initial N v w = true := by
    obtain ⟨inc,good,large⟩ := ext v v.isLt
    by_cases rich : 3 ≤ (N.getD v []).toFinset.card
    · obtain ⟨w,mem⟩ := Finset.card_pos.mp (show 0 < (N.getD v []).toFinset.card by omega)
      have old := List.mem_toFinset.mp mem
      have wm := inc w old
      refine ⟨⟨w,(good w wm).1⟩,wm,?_⟩
      unfold initial
      rw [if_pos rich]
      exact List.contains_iff_mem.mpr old
    · have nsub : ¬ (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := fun sub =>
        (by have := Finset.card_le_card sub; omega)
      obtain ⟨w,hw,hn⟩ := Finset.not_subset.mp nsub
      have wm := List.mem_toFinset.mp hw
      obtain ⟨bound,diff⟩ := good w wm
      refine ⟨⟨w,bound⟩,wm,?_⟩
      unfold initial
      rw [if_neg rich]
      simpa [diff] using (show w ∉ N.getD v [] from fun h => hn (List.mem_toFinset.mpr h))
  choose f mem valid using extra
  obtain ⟨colour,sep,keep⟩ := completeColour f tree _ ok valid
  have successor (v : Fin n) : ∃ w : Fin n, w.val ∈ M.getD v [] ∧ colour.testBit w.val = colour.testBit v.val := by
    rcases keep v with ⟨w,hw,hc⟩ | h
    · have edge := (ext v v.isLt).1 w hw
      exact ⟨⟨w,((ext v v.isLt).2.1 w edge).1⟩,edge,hc⟩
    · exact ⟨f v,mem v,h⟩
  choose step edge colourStep using successor
  let path (v : Fin n) (i : Nat) := Nat.iterate step i v
  have next (v : Fin n) (i : Nat) : path v (i+1) = step (path v i) := Function.iterate_succ_apply' step i v
  have constant (v : Fin n) (i : Nat) : colour.testBit (path v i).val = colour.testBit v.val := by
    induction i with
    | zero => rfl
    | succ i ih => rw [next,colourStep,ih]
  let u : Fin n := ⟨s,hs⟩
  let v : Fin n := ⟨t,ht⟩
  refine ⟨fun i => (path u i).val,fun i => (path v i).val,rfl,rfl,?_,?_⟩
  · intro i
    change (path u (i+1)).val ∈ M.getD (path u i).val [] ∧ (path v (i+1)).val ∈ M.getD (path v i).val []
    rw [next,next]
    exact ⟨edge _,edge _⟩
  · intro i j eq
    exact sep ((constant u i).symm.trans ((congrArg (Nat.testBit colour) eq).trans (constant v j)))

end PEqualNP.Outside.L_lib_30759_aux

namespace PEqualNP.Outside.L_lib_30759_aux
theorem template_credit_kokoro_aya_L_lib_28962 : True := trivial
def cert : Tree :=
  (.fork 8 1550677 (.leaf 2643626) (.fork 8 1204565 (.leaf 2989738) (.fork 19 1811797 (.leaf 2382506)
  (.fork 8 1194325 (.leaf 2999978) (.fork 19 1729877 (.leaf 2464426) (.fork 18 3003050 (.leaf 3003050)
  (.fork 18 3068586 (.leaf 3068586) (.fork 17 1292373 (.leaf 2901930) (.fork 17 1468501 (.leaf 2725802)
  (.fork 10 1287509 (.leaf 2906794) (.fork 8 1714517 (.leaf 2479786) (.fork 19 787968 (.leaf 787968)
  (.fork 17 1714261 (.leaf 2480042) (.fork 10 263680 (.leaf 263680) (.fork 10 1205589 (.leaf 2988714)
  (.fork 11 2476714 (.leaf 2476714) (.fork 11 790016 (.leaf 790016) (.fork 11 2542250 (.leaf 2542250)
  (.fork 7 3855530 (.leaf 338773) (.fork 7 3248298 (.leaf 946005) (.fork 15 2742058 (.leaf 2742058)
  (.fork 15 3182634 (.leaf 1011669) (.fork 15 2807594 (.leaf 2807594) (.fork 19 739264 (.leaf 739264)
  (.fork 10 214976 (.leaf 214976) (.fork 3 2840522 (.leaf 2840522) (.fork 3 3149834 (.leaf 1044469)
  (.fork 1 2840514 (.leaf 2840514) (.fork 1 3149826 (.leaf 1044477) (.fork 21 2840512 (.leaf 2840512)
  (.fork 21 3149824 (.leaf 1044479) (.fork 1 1048579 (.leaf 3145724) (.fork 3 1048589 (.leaf 3145714)
  (.fork 7 1065141 (.leaf 3129162) (.fork 9 2740906 (.leaf 2740906) (.fork 9 148149 (.leaf 148149)
  (.fork 9 213952 (.leaf 213952) (.fork 5 2692906 (.leaf 2692906) (.fork 5 1048629 (.leaf 3145674)
  (.fork 5 2758442 (.leaf 2758442) (.fork 12 743360 (.leaf 743360) (.fork 12 1316864 (.leaf 2877439)
  (.fork 12 367232 (.leaf 367232) (.fork 6 1878101 (.leaf 2316202) (.fork 6 1079381 (.leaf 3114922)
  (.fork 13 1878037 (.leaf 2316266) (.fork 13 1062933 (.leaf 3131370) (.fork 4 1837077 (.leaf 2357226)
  (.fork 4 1054741 (.leaf 3139562) (.fork 2 1837061 (.leaf 2357242) (.fork 2 1054725 (.leaf 3139578)
  (.fork 0 3409921 (.leaf 784382) (.fork 0 1574913 (.leaf 2619390) (.fork 0 1054721 (.leaf 3139582)
  (.fork 20 1837056 (.leaf 2357247) (.fork 3 4103498 (.fork 9 90805 (.leaf 90805) (.fork 7 1073333
  (.leaf 3120970) (.fork 19 1729909 (.leaf 2464394) (.fork 5 1056821 (.leaf 3137482) (.fork 8 1204597
  (.leaf 2989706) (.fork 10 1205621 (.leaf 2988682) (.fork 17 1204341 (.leaf 2989962) (.fork 8 1065397
  (.leaf 3128906) (.fork 12 620212 (.leaf 620212) (.fork 8 3285333 (.leaf 908970) (.fork 19 2713269
  (.leaf 2713269) (.fork 10 2188981 (.leaf 2188981) (.fork 17 3285077 (.leaf 909226) (.fork 21 3006112
  (.leaf 3006112) (.fork 21 2717364 (.leaf 2717364) (.fork 8 1188183 (.leaf 3006120) (.fork 19 616119
  (.leaf 616119) (.fork 1 3006114 (.leaf 3006114) (.leaf 2717362))))))))))))))))))) (.fork 15 1345589
  (.leaf 2848714) (.fork 7 1345717 (.leaf 2848586) (.fork 5 2957098 (.leaf 2957098) (.fork 11 379573
  (.leaf 379573) (.fork 11 1003456 (.leaf 1003456) (.fork 17 2583114 (.leaf 2583114) (.fork 17 1011285
  (.leaf 1011285) (.fork 13 2981770 (.leaf 2981770) (.leaf 944789)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.L_lib_30759_aux

theorem PEqualNP.Outside.L_lib_30759 : (
let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 13], [14, 15], [16, 17], [8, 9], [9, 10], [10, 18], [11, 19], [12, 20], [0, 21], [5, 6], [6, 7, 15], [6, 7], [7, 8, 17], [7, 8], [10, 11], [11, 12], [0, 12], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N M _ ext
  exact PEqualNP.Outside.L_lib_30759_aux.walk (N:=N) (M:=M) (n:=22) (s:=9) (t:=20) (by decide) (by decide) ext PEqualNP.Outside.L_lib_30759_aux.cert (by decide +kernel)
