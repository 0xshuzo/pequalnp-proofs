import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_29296_aux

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

end PEqualNP.Outside.L_lib_29296_aux

namespace PEqualNP.Outside.L_lib_29296_aux
def cert : Tree := (.fork 17 1010858 (.leaf 1010858) (.fork 12 1784489 (.leaf 1784489) (.fork 20 1796778 (.leaf 1796778) (.fork 14 1373522 (.leaf 723629) (.fork 18 1366357 (.leaf 730794) (.fork 7 879786 (.leaf 879786) (.fork 9 223914 (.leaf 223914) (.fork 10 1365332 (.leaf 731819) (.fork 5 879658 (.leaf 879658) (.fork 8 1104213 (.leaf 992938) (.fork 0 1778345 (.leaf 1778345) (.fork 1 1348946 (.leaf 748205) (.fork 16 879626 (.leaf 879626) (.fork 7 1151229 (.fork 14 945922 (.leaf 1151229) (.fork 14 345506 (.fork 6 1751645 (.leaf 1751645) (.fork 4 1751957 (.leaf 345194) (.fork 15 1752037 (.leaf 345114) (.fork 2 1719269 (.leaf 377882) (.fork 3 1751565 (.leaf 1751565) (.fork 3 279562 (.leaf 279562) (.fork 16 1282573 (.fork 14 814578 (.leaf 1282573) (.fork 4 1438994 (.fork 3 658157 (.leaf 658157) (.fork 5 1439010 (.leaf 658141) (.fork 16 1175565 (.fork 1 921586 (.leaf 1175565) (.fork 16 1439042 (.leaf 658109) (.fork 20 1999856 (.leaf 97295) (.fork 0 820561 (.leaf 1276590) (.fork 10 2000880 (.leaf 96271) (.fork 9 426992 (.leaf 1670159) (.fork 10 1355092 (.leaf 742059) (.fork 20 1258154 (.leaf 1258154) (.fork 12 826705 (.leaf 1270446) (.leaf 742057)))))))))) (.leaf 1085693)))) (.leaf 24))) (.fork 5 1217085 (.fork 14 880066 (.leaf 1217085) (.fork 5 1110077 (.fork 1 987074 (.leaf 1110077) (.fork 10 985024 (.leaf 1112127) (.fork 10 1355092 (.leaf 742059) (.fork 5 1439010 (.leaf 658141) (.fork 20 1999824 (.fork 5 97327 (.leaf 97327) (.leaf 56)) (.fork 0 820561 (.leaf 1276590) (.fork 20 1258154 (.leaf 1258154) (.fork 12 826705 (.leaf 1270446) (.leaf 742057))))))))) (.leaf 1085661))) (.fork 14 1406242 (.leaf 690909) (.fork 1 986914 (.leaf 1110237) (.fork 10 984864 (.leaf 1112287) (.fork 10 1355092 (.leaf 742059) (.fork 8 685538 (.fork 4 1411613 (.leaf 1411613) (.fork 18 459232 (.leaf 1637919) (.fork 18 850263 (.leaf 1246888) (.fork 6 327784 (.leaf 327784) (.fork 12 2038753 (.leaf 58398) (.fork 12 709337 (.fork 2 1387814 (.leaf 709337) (.fork 15 1420582 (.fork 12 676569 (.leaf 676569) (.leaf 758441)) (.fork 4 9242 (.leaf 9242) (.fork 6 9306 (.leaf 9306) (.fork 7 1127674 (.leaf 1127674) (.fork 20 1966928 (.leaf 130223) (.fork 20 1290922 (.leaf 1290922) (.fork 12 826705 (.leaf 1270446) (.leaf 742057))))))))) (.fork 4 57374 (.leaf 57374) (.fork 8 225762 (.leaf 1871389) (.fork 20 1565438 (.leaf 1565438) (.leaf 35869)))))))))) (.fork 8 65824 (.leaf 2031327) (.fork 4 122910 (.fork 12 1974241 (.leaf 122910) (.fork 2 1387814 (.leaf 709337) (.fork 15 1420582 (.fork 12 676569 (.leaf 676569) (.leaf 758441)) (.fork 6 337018 (.leaf 337018) (.fork 4 73754 (.leaf 73754) (.fork 7 1127674 (.leaf 1127674) (.fork 20 1966928 (.leaf 130223) (.fork 20 1290922 (.leaf 1290922) (.fork 12 826705 (.leaf 1270446) (.leaf 742057)))))))))) (.fork 6 82026 (.leaf 82026) (.fork 10 295964 (.leaf 295964) (.fork 20 1799138 (.leaf 298013) (.fork 20 1303230 (.fork 12 793921 (.leaf 1303230) (.fork 2 1387814 (.leaf 709337) (.fork 15 1420582 (.fork 12 676569 (.leaf 676569) (.leaf 758441)) (.leaf 271386)))) (.fork 7 130303 (.leaf 130303) (.leaf 1123498))))))))))))))))))))) (.fork 7 102652 (.leaf 102652) (.fork 9 447316 (.leaf 1649835) (.fork 17 233724 (.leaf 233724) (.fork 20 1282812 (.leaf 1282812) (.fork 6 654463 (.leaf 654463) (.fork 4 654367 (.leaf 654367) (.fork 5 130111 (.leaf 130111) (.fork 3 588815 (.leaf 588815) (.fork 10 962388 (.leaf 1134763) (.fork 6 1243743 (.fork 10 853408 (.leaf 1243743) (.fork 7 1123498 (.leaf 1123498) (.leaf 76971))) (.fork 4 1760149 (.leaf 337002) (.fork 15 1825765 (.leaf 271386) (.fork 10 361596 (.leaf 361596) (.fork 5 1255979 (.leaf 1255979) (.fork 18 915583 (.leaf 915583) (.fork 2 1792997 (.leaf 304154) (.fork 16 1309199 (.leaf 1309199) (.fork 8 722400 (.leaf 1374751) (.fork 8 1112407 (.leaf 984744) (.fork 1 986914 (.leaf 1110237) (.fork 7 1123498 (.leaf 1123498) (.leaf 76971)))))))))))))))))))))))) (.fork 10 961876 (.leaf 1135275) (.fork 10 853920 (.fork 6 1243231 (.leaf 1243231) (.fork 4 587807 (.leaf 587807) (.fork 6 861290 (.fork 4 1235861 (.leaf 861290) (.fork 15 1760229 (.leaf 336922) (.fork 2 1727461 (.leaf 369690) (.fork 3 587791 (.leaf 587791) (.fork 18 981335 (.leaf 1115816) (.fork 8 719191 (.leaf 1377960) (.fork 5 1151037 (.fork 14 946114 (.leaf 1151037) (.fork 1 921538 (.leaf 1175613) (.fork 10 919488 (.leaf 1177663) (.fork 15 1422628 (.fork 5 1422628 (.leaf 674523) (.fork 5 76843 (.leaf 76843) (.leaf 56))) (.leaf 853112))))) (.fork 10 853792 (.fork 5 853792 (.leaf 1243359) (.fork 10 1508640 (.leaf 588511) (.leaf 1308927))) (.fork 16 1309199 (.leaf 1309199) (.fork 5 731691 (.leaf 731691) (.fork 14 1010978 (.leaf 1086173) (.fork 6 915583 (.fork 6 653439 (.leaf 653439) (.fork 8 1246624 (.leaf 850527) (.fork 18 360572 (.leaf 360572) (.fork 4 1703455 (.leaf 1703455) (.fork 17 1283324 (.fork 14 813827 (.leaf 1283324) (.fork 17 1258730 (.leaf 1258730) (.fork 1 1908515 (.leaf 188636) (.fork 12 1843009 (.leaf 254142) (.fork 2 1387814 (.leaf 709337) (.fork 12 774825 (.leaf 774825) (.leaf 660185))))))) (.leaf 208043)))))) (.fork 18 459168 (.leaf 1637983) (.fork 4 360476 (.leaf 360476) (.fork 15 2079717 (.leaf 17434) (.fork 8 197088 (.leaf 1900063) (.fork 12 2055137 (.leaf 42014) (.fork 17 1283324 (.fork 14 813827 (.leaf 1283324) (.fork 20 2061282 (.leaf 35869) (.fork 2 1404198 (.fork 12 692953 (.leaf 692953) (.leaf 1303230)) (.fork 17 1291434 (.leaf 1291434) (.fork 17 196856 (.leaf 196856) (.leaf 221358)))))) (.leaf 208043))))))))))))))))))) (.fork 10 1508768 (.leaf 588383) (.leaf 1308927))))) (.fork 18 981335 (.leaf 1115816) (.fork 6 1769055 (.fork 18 328096 (.leaf 1769055) (.fork 6 1094748 (.leaf 1094748) (.fork 4 1356828 (.leaf 1356828) (.fork 8 719191 (.leaf 1377960) (.fork 8 65952 (.leaf 2031199) (.fork 17 1283324 (.fork 14 813827 (.leaf 1283324) (.fork 6 559709 (.leaf 559709) (.fork 15 2080677 (.fork 6 16474 (.leaf 16474) (.fork 14 1406370 (.leaf 690781) (.leaf 592557))) (.fork 2 2047909 (.fork 6 49242 (.leaf 49242) (.fork 14 1406370 (.leaf 690781) (.leaf 592557))) (.fork 3 1620493 (.leaf 1620493) (.fork 4 2015125 (.fork 6 82026 (.leaf 82026) (.fork 14 1406370 (.leaf 690781) (.leaf 592557))) (.fork 12 1974241 (.leaf 122910) (.fork 2 1338694 (.fork 12 758457 (.leaf 758457) (.leaf 742057)) (.fork 12 774825 (.leaf 774825) (.leaf 725689)))))))))) (.leaf 208043))))))) (.fork 4 1768343 (.leaf 328808) (.fork 14 1735651 (.leaf 361500) (.fork 15 1768423 (.leaf 328728) (.fork 2 1735655 (.leaf 361496) (.fork 4 295964 (.leaf 295964) (.fork 3 1751789 (.leaf 1751789) (.fork 3 279562 (.leaf 279562) (.fork 1 1974243 (.leaf 122908) (.fork 15 2031591 (.leaf 65560) (.fork 16 1825669 (.fork 6 271482 (.leaf 271482) (.fork 12 1974241 (.leaf 122910) (.fork 2 1998823 (.leaf 98328) (.fork 18 393696 (.leaf 1703455) (.fork 0 1968097 (.leaf 129054) (.fork 16 1537346 (.leaf 559805) (.fork 16 903941 (.fork 17 1193210 (.leaf 1193210) (.fork 20 1835856 (.leaf 261295) (.fork 9 262992 (.leaf 1834159) (.fork 5 1931042 (.leaf 166109) (.fork 8 719191 (.leaf 1377960) (.fork 8 131568 (.leaf 1965583) (.fork 16 1431877 (.fork 18 1431877 (.leaf 665274) (.fork 12 676537 (.fork 16 1420614 (.leaf 676537) (.leaf 76811)) (.fork 2 1338710 (.leaf 758441) (.fork 16 93199 (.fork 20 2003952 (.leaf 93199) (.leaf 1270446)) (.leaf 658109))))) (.leaf 166077)))))))) (.fork 5 1217085 (.leaf 1217085) (.leaf 690909))))))))) (.leaf 690877)))))))))))))))))))))))))))))
end PEqualNP.Outside.L_lib_29296_aux

theorem PEqualNP.Outside.L_lib_29296 : (
let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [5, 6], [6, 7], [7, 8], [8, 17], [9, 18], [19, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [8, 9], [9, 10], [0, 10, 20], [0, 10]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N M _ ext
  exact PEqualNP.Outside.L_lib_29296_aux.walk (N:=N) (M:=M) (n:=21) (s:=3) (t:=8) (by decide) (by decide) ext PEqualNP.Outside.L_lib_29296_aux.cert (by decide +kernel)
