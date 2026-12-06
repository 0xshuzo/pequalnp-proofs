import Mathlib.Data.Finset.Card
import Mathlib.Data.Tree.Basic

namespace PEqualNP.Outside.L_lib_28984

abbrev Vertex := Fin 10
abbrev Domains := Vertex → Vertex → Bool
abbrev Tree := BinaryTree (ℕ ⊕ (Vertex × ℕ))

def base : List (List ℕ) :=
  [[5, 6], [2, 3], [7, 8], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 1]]

def forbidden (v : Vertex) : Finset ℕ :=
  if (base.getD v.val []).length ≤ 2 then (base.getD v.val []).toFinset else ∅

def initial (v w : Vertex) : Bool :=
  decide (w.val ∉ forbidden v ∧ w.val ≠ v.val)

def color (mask : ℕ) (v : Vertex) : Bool := mask.testBit v.val

def restrict (domains : Domains) (v : Vertex) (mask : ℕ) (side : Bool) : Domains :=
  fun x y => domains x y && (x != v || color mask y == side)

def check : Tree → Domains → Bool
  | .nil, _ => false
  | .node (.inl c) _ _, domains => decide (
      color c 8 ≠ color c 9 ∧ ∀ v : Vertex,
        (∃ w : Vertex, w.val ∈ base.getD v.val [] ∧ color c w = color c v) ∨
          (∀ w : Vertex, domains v w = true → color c w = color c v))
  | .node (.inr (v, mask)) yes no, domains =>
      check yes (restrict domains v mask true) && check no (restrict domains v mask false)

lemma check_sound (tree : Tree) (extra : Vertex → Vertex) (domains : Domains)
    (hdom : ∀ v, domains v (extra v) = true) (hok : check tree domains = true) :
    ∃ c : ℕ, color c 8 ≠ color c 9 ∧ ∀ v : Vertex, ∃ w : Vertex,
      (w.val ∈ base.getD v.val [] ∨ w = extra v) ∧ color c w = color c v := by
  induction tree generalizing domains with
  | nil => simp [check] at hok
  | node rule yes no ihYes ihNo =>
    rcases rule with c | ⟨v, mask⟩
    · simp only [check, decide_eq_true_eq] at hok
      refine ⟨c, hok.1, fun v => ?_⟩
      rcases hok.2 v with ⟨w, hw, hc⟩ | hall
      · exact ⟨w, Or.inl hw, hc⟩
      · exact ⟨extra v, Or.inr rfl, hall _ (hdom v)⟩
    · simp only [check, Bool.and_eq_true] at hok
      have hrestrict (side : Bool) (hs : color mask (extra v) = side) (x : Vertex) :
          restrict domains v mask side x (extra x) = true := by
        by_cases hx : x = v
        · subst x
          simp [restrict, hdom, hs]
        · simp [restrict, hdom, hx]
      cases hs : color mask (extra v)
      · exact ihNo _ (hrestrict false hs) hok.2
      · exact ihYes _ (hrestrict true hs) hok.1

def leaf (c : ℕ) : Tree := .node (.inl c) .nil .nil

def branch (v : Vertex) (mask : ℕ) (yes no : Tree) : Tree :=
  .node (.inr (v, mask)) yes no

def certificate : Tree :=
  (branch 0 414
    (branch 1 497
      (branch 3 486
        (branch 4 430
          (branch 6 441
            (branch 2 633
              (branch 0 8
                (leaf 758)
                (branch 1 369
                  (branch 2 512
                    (leaf 518)
                    (branch 3 230
                      (branch 4 398
                        (branch 6 1
                          (leaf 577)
                          (branch 8 229
                            (leaf 538)
                            (branch 0 16
                              (leaf 529)
                              (branch 1 305
                                (branch 3 102
                                  (branch 4 256
                                    (leaf 555)
                                    (branch 6 8
                                      (leaf 662)
                                      (branch 9 180
                                        (leaf 692)
                                        (branch 0 128
                                          (leaf 657)
                                          (branch 1 16
                                            (leaf 690)
                                            (branch 3 2
                                              (leaf 682)
                                              (branch 4 4
                                                (leaf 555)
                                                (branch 2 1
                                                  (leaf 549)
                                                  (branch 2 32
                                                    (leaf 549)
                                                    (branch 6 32
                                                      (leaf 609)
                                                      (branch 0 6
                                                        (branch 1 32
                                                          (leaf 690)
                                                          (branch 2 24
                                                            (branch 3 32
                                                              (leaf 682)
                                                              (branch 4 128
                                                                (leaf 555)
                                                                (branch 6 144
                                                                  (branch 3 4
                                                                    (leaf 721)
                                                                    (leaf 693))
                                                                  (leaf 662))))
                                                            (leaf 581)))
                                                        (leaf 750))))))))))))
                                  (leaf 682))
                                (leaf 722)))))
                        (leaf 587))
                      (leaf 693)))
                  (leaf 690)))
              (leaf 518))
            (leaf 577))
          (leaf 555))
        (leaf 682))
      (leaf 690))
    (leaf 513))

lemma certificate_valid : check certificate initial = true := by decide +kernel

lemma choose_extra (M : List (List ℕ)) (v : Vertex)
    (hvalid : ∀ w ∈ M.getD v.val [], w < 10 ∧ w ≠ v.val)
    (hcard : 3 ≤ (M.getD v.val []).toFinset.card) :
    ∃ w : Vertex, w.val ∈ M.getD v.val [] ∧ initial v w = true := by
  have hbound : (forbidden v).card ≤ 2 := by
    unfold forbidden
    split
    · exact (base.getD v.val []).toFinset_card_le.trans (by assumption)
    · simp
  have hnot : ¬ (M.getD v.val []).toFinset ⊆ forbidden v := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨w, hw, hnew⟩ := Finset.not_subset.mp hnot
  have hwM := List.mem_toFinset.mp hw
  obtain ⟨hlt, hne⟩ := hvalid w hwM
  exact ⟨⟨w, hlt⟩, hwM, decide_eq_true ⟨hnew, hne⟩⟩

end PEqualNP.Outside.L_lib_28984

open PEqualNP.Outside.L_lib_28984 in
theorem PEqualNP.Outside.L_lib_28984 : (
  let N : List (List ℕ) := [[5, 6], [2, 3], [7, 8], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 1]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  classical
  have hextra (v : Vertex) : ∃ w : Vertex, w.val ∈ M.getD v.val [] ∧ initial v w = true :=
    choose_extra M v (hM v.val v.isLt).2.1 (hM v.val v.isLt).2.2
  choose extra hedge hdom using hextra
  obtain ⟨c, hsep, hsucc⟩ := check_sound certificate extra initial hdom certificate_valid
  choose next hnext hcolor using hsucc
  have edge (v : Vertex) : (next v).val ∈ M.getD v.val [] := by
    rcases hnext v with hb | he
    · exact (hM v.val v.isLt).1 _ hb
    · rw [he]
      exact hedge v
  have stays (v : Vertex) (i : ℕ) : color c (next^[i] v) = color c v := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hcolor, ih]
  refine ⟨fun i => (next^[i] (8 : Vertex)).val, fun i => (next^[i] (9 : Vertex)).val,
    rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨edge _, edge _⟩
  · intro i j hij
    exact hsep ((stays 8 i).symm.trans ((congrArg (color c) (Fin.ext hij)).trans (stays 9 j)))
