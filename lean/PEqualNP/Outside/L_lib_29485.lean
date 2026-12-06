import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_29485_aux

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

end PEqualNP.Outside.L_lib_29485_aux

namespace PEqualNP.Outside.L_lib_29485_aux
def cert : Tree := (.fork 15 4053669 (.leaf 4053669) (.fork 6 3594837 (.leaf 3594837) (.fork 17 3594901 (.leaf 3594901) (.fork 19 2995498 (.leaf 1198805) (.fork 16 2864458 (.leaf 1329845) (.fork 4 3463829 (.leaf 3463829) (.fork 2 4004517 (.leaf 4004517) (.fork 13 2798962 (.leaf 1395341) (.fork 3 2798922 (.leaf 1395381) (.fork 1 2856274 (.leaf 1338029) (.fork 16 1535306 (.leaf 2658997) (.fork 1 1985906 (.leaf 2208397) (.fork 1 3415939 (.fork 6 778364 (.leaf 778364) (.fork 12 4045737 (.leaf 148566) (.fork 21 4041390 (.leaf 4041390) (.fork 0 4039593 (.leaf 154710) (.fork 19 780348 (.leaf 780348) (.fork 21 2245456 (.fork 7 1948847 (.leaf 1948847) (.fork 7 147668 (.leaf 147668) (.fork 12 1727313 (.leaf 2466990) (.fork 21 3138302 (.leaf 3138302) (.leaf 154711))))) (.fork 0 1721681 (.leaf 2472622) (.fork 19 1944875 (.leaf 2249428) (.fork 13 1469906 (.leaf 2724397) (.fork 9 895662 (.leaf 895662) (.fork 7 1497301 (.leaf 1497301) (.fork 12 1465169 (.leaf 2729134) (.fork 7 614574 (.leaf 614574) (.fork 9 672592 (.leaf 3521711) (.fork 17 253982 (.leaf 253982) (.fork 3 1469898 (.leaf 2724405) (.fork 5 256062 (.leaf 256062) (.fork 4 122910 (.leaf 122910) (.fork 6 147542 (.leaf 147542) (.leaf 150613)))))))))))))))))))) (.fork 13 1469778 (.leaf 2724525) (.fork 5 2209066 (.leaf 1985237) (.fork 10 3048816 (.leaf 1145487) (.fork 16 3520459 (.fork 19 673844 (.leaf 673844) (.fork 5 149556 (.leaf 149556) (.fork 3 1469770 (.leaf 2724533) (.fork 16 2602954 (.fork 19 1591349 (.leaf 1591349) (.fork 7 1497301 (.leaf 1497301) (.fork 12 1481553 (.leaf 2712750) (.fork 16 2602442 (.leaf 1591861) (.fork 13 3424131 (.fork 6 770172 (.leaf 770172) (.fork 12 4021161 (.leaf 173142) (.fork 0 4031401 (.leaf 162902) (.fork 21 4031400 (.leaf 162903) (.fork 0 1459025 (.leaf 2735278) (.fork 21 3140350 (.fork 12 1053953 (.leaf 3140350) (.fork 6 148566 (.leaf 148566) (.leaf 155732))) (.fork 8 950768 (.leaf 3243535) (.fork 9 885672 (.leaf 3308631) (.fork 5 1067061 (.leaf 1067061) (.fork 6 178263 (.fork 10 4016040 (.leaf 178263) (.fork 6 147542 (.leaf 147542) (.leaf 155732))) (.leaf 150613))))))))))) (.leaf 1329837)))))) (.fork 21 4115188 (.leaf 4115188) (.fork 9 969460 (.leaf 969460) (.fork 7 968948 (.leaf 968948) (.fork 13 4110322 (.leaf 83981) (.fork 13 2864466 (.leaf 1329837) (.fork 6 770172 (.leaf 770172) (.fork 12 4037545 (.leaf 156758) (.fork 0 4031401 (.leaf 162902) (.fork 12 1727825 (.fork 21 2466478 (.leaf 2466478) (.fork 12 2775889 (.fork 7 1418414 (.leaf 1418414) (.fork 19 1945386 (.leaf 2248917) (.fork 15 41990 (.leaf 41990) (.fork 21 4097008 (.leaf 97295) (.leaf 2249428))))) (.fork 6 155734 (.leaf 155734) (.leaf 150613)))) (.fork 6 148566 (.leaf 148566) (.leaf 155732))))))))))))))) (.fork 12 4104177 (.leaf 90126) (.fork 13 4112371 (.leaf 81932) (.leaf 1329837))))))))))))))))))))
end PEqualNP.Outside.L_lib_29485_aux

theorem PEqualNP.Outside.L_lib_29485 : (
let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 17], [18, 19], [7, 8], [8, 9], [9, 10], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6], [6, 7, 19], [6, 7], [0, 10, 21], [0, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N M _ ext
  exact PEqualNP.Outside.L_lib_29485_aux.walk (N:=N) (M:=M) (n:=22) (s:=2) (t:=8) (by decide) (by decide) ext PEqualNP.Outside.L_lib_29485_aux.cert (by decide +kernel)
