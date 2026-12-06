import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_30797_aux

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

end PEqualNP.Outside.L_lib_30797_aux

namespace PEqualNP.Outside.L_lib_30797_aux
theorem template_credit_kokoro_aya_L_lib_28962 : True := trivial
def cert : Tree :=
  (.fork 11 89430 (.leaf 172713) (.fork 11 36118 (.leaf 226025) (.fork 13 93494 (.leaf 168649)
  (.fork 11 85462 (.leaf 176681) (.fork 13 44342 (.leaf 217801) (.fork 4 116182 (.leaf 145961) (.fork 4 21846
  (.leaf 240297) (.fork 16 109750 (.leaf 152393) (.fork 11 3862 (.leaf 258281) (.fork 4 1814 (.leaf 260329)
  (.fork 13 12086 (.leaf 250057) (.fork 10 116678 (.leaf 145465) (.fork 10 21830 (.leaf 240313)
  (.fork 1 115654 (.leaf 146489) (.fork 1 20806 (.leaf 241337) (.fork 5 85302 (.leaf 176841) (.fork 11 27990
  (.leaf 234153) (.fork 16 127201 (.leaf 127201) (.fork 13 12321 (.leaf 12321) (.fork 4 25942 (.leaf 236201)
  (.fork 10 25926 (.leaf 236217) (.fork 9 127969 (.leaf 127969) (.fork 9 516 (.leaf 261627) (.fork 9 121793
  (.leaf 121793) (.fork 1 131078 (.leaf 131065) (.fork 1 24902 (.leaf 237241) (.fork 5 4129 (.leaf 4129)
  (.fork 5 36662 (.leaf 225481) (.fork 8 127457 (.leaf 127457) (.fork 8 184649 (.leaf 184649) (.fork 8 63809
  (.leaf 63809) (.fork 3 240300 (.leaf 21843) (.fork 9 109233 (.leaf 109233) (.fork 17 240305 (.leaf 240305)
  (.fork 17 131588 (.leaf 130555) (.fork 4 30 (.leaf 262113) (.fork 3 14 (.leaf 262129) (.fork 16 239795
  (.leaf 239795) (.fork 4 132886 (.leaf 129257) (.fork 11 134934 (.leaf 127209) (.fork 10 260065
  (.leaf 260065) (.leaf 188225))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.L_lib_30797_aux

theorem PEqualNP.Outside.L_lib_30797 : (
let N : List (List ℕ) := [[5, 12], [3, 10], [1, 9], [0, 4], [0, 11], [6, 13], [7, 14], [15, 16], [2, 9], [1, 17], [3, 4], [0, 5], [5, 6], [6, 7], [7, 8], [8, 9, 16], [8, 9], [1, 3]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N M _ ext
  exact PEqualNP.Outside.L_lib_30797_aux.walk (N:=N) (M:=M) (n:=18) (s:=0) (t:=2) (by decide) (by decide) ext PEqualNP.Outside.L_lib_30797_aux.cert (by decide +kernel)
