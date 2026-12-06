import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_29079_aux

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

end PEqualNP.Outside.L_lib_29079_aux

namespace PEqualNP.Outside.L_lib_29079_aux
def cert : Tree := (.fork 8 5801 (.leaf 6057) (.fork 13 2516 (.leaf 5675) (.fork 7 5673 (.leaf 5801) (.fork 5 5646 (.leaf 10705) (.fork 5 2452 (.fork 12 9803 (.leaf 13899) (.fork 10 8819 (.leaf 9843) (.fork 9 8307 (.leaf 8819) (.fork 3 9795 (.leaf 9803) (.fork 0 5672 (.leaf 5673) (.fork 0 8304 (.leaf 8305) (.fork 6 2452 (.leaf 13867) (.fork 1 8305 (.leaf 8307) (.fork 12 3854 (.fork 7 8305 (.leaf 8433) (.fork 8 8433 (.fork 12 3598 (.leaf 8689) (.fork 5 2196 (.leaf 14155) (.fork 7 2097 (.leaf 2225) (.fork 10 10963 (.leaf 11987) (.fork 3 2180 (.leaf 14195) (.fork 9 14547 (.leaf 15059) (.fork 10 12883 (.leaf 13907) (.fork 13 6268 (.leaf 1923) (.fork 1 4521 (.leaf 4523) (.fork 13 3156 (.leaf 5035) (.fork 11 5539 (.leaf 7587) (.fork 2 9168 (.leaf 7211) (.fork 4 3459 (.leaf 3475) (.fork 4 6156 (.leaf 10211) (.fork 11 9734 (.fork 8 4345 (.leaf 4601) (.leaf 8577)) (.leaf 3555)))))))))))))))) (.fork 11 6049 (.leaf 8097) (.fork 2 9810 (.leaf 6569) (.fork 4 10625 (.leaf 10641) (.fork 11 8673 (.leaf 10721) (.fork 11 388 (.leaf 13947) (.fork 1 2433 (.leaf 2435) (.fork 13 5244 (.fork 9 2435 (.leaf 2947) (.fork 10 2947 (.fork 13 4220 (.leaf 3971) (.leaf 4651)) (.fork 3 2436 (.leaf 13939) (.fork 5 2444 (.leaf 13907) (.fork 12 12227 (.leaf 16323) (.leaf 2481)))))) (.leaf 5163)))))))))) (.fork 5 2324 (.leaf 14027) (.fork 0 10576 (.leaf 10577) (.fork 11 4516 (.leaf 9819) (.fork 13 3708 (.fork 1 4481 (.leaf 4483) (.fork 2 5024 (.leaf 11355) (.fork 13 3196 (.fork 9 4483 (.leaf 4995) (.fork 9 10323 (.leaf 10835) (.fork 13 3444 (.leaf 4747) (.fork 10 5027 (.leaf 6051) (.leaf 11859))))) (.fork 1 5161 (.leaf 5163) (.leaf 10323))))) (.fork 3 1955 (.leaf 1963) (.fork 8 12529 (.leaf 12785) (.fork 10 13299 (.leaf 14323) (.leaf 11859))))))))))))))))) (.fork 8 2257 (.leaf 2513) (.fork 6 7742 (.leaf 8577) (.leaf 13867))))))))
end PEqualNP.Outside.L_lib_29079_aux

theorem PEqualNP.Outside.L_lib_29079 : (
let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 12], [5, 6], [0, 6], [0, 13], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)
) := by
  intro N M _ ext
  exact PEqualNP.Outside.L_lib_29079_aux.walk (N:=N) (M:=M) (n:=14) (s:=0) (t:=2) (by decide) (by decide) ext PEqualNP.Outside.L_lib_29079_aux.cert (by decide +kernel)
