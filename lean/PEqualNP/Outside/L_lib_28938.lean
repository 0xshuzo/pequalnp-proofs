import Mathlib.Data.Finset.Card
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28938

def N0 : List (List ℕ) :=
  [[2, 9], [0, 8], [1, 5], [1, 4], [1, 2], [1, 6], [0, 7], [0, 1], [0, 2], [2, 3]]

def hasArc (extra : List (ℕ × ℕ)) (u w : ℕ) : Bool :=
  (N0.getD u []).elem w || extra.elem (u, w)

inductive Tree where
  | leaf (pMap qMap : List (ℕ × ℕ))
  | branch (v : ℕ) (cases : List (ℕ × Tree))

def checkMap (extra : List (ℕ × ℕ)) (m : List (ℕ × ℕ)) (start : ℕ) : Bool :=
  let vs := m.map Prod.fst
  vs.elem start && m.all (fun p => decide (p.1 < 10) && vs.elem p.2 && hasArc extra p.1 p.2)

def checkDisjoint (pMap qMap : List (ℕ × ℕ)) : Bool :=
  let pv := pMap.map Prod.fst
  let qv := qMap.map Prod.fst
  pv.all (fun u => !(qv.elem u))

mutual
def checkTree (extra : List (ℕ × ℕ)) : Tree → Bool
  | Tree.leaf pMap qMap =>
      checkMap extra pMap 1 && checkMap extra qMap 9 && checkDisjoint pMap qMap
  | Tree.branch v cases =>
      decide (v < 10) &&
      (List.range 10).all (fun w =>
        if w == v || (N0.getD v []).elem w then true
        else (cases.map Prod.fst).elem w) &&
      checkBranches extra v cases

def checkBranches (extra : List (ℕ × ℕ)) (v : ℕ) : List (ℕ × Tree) → Bool
  | [] => true
  | (w, t) :: rest => checkTree ((v, w) :: extra) t && checkBranches extra v rest
end

def step (m : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  ((m.find? (fun p => p.1 == u)).map Prod.snd).getD 0

lemma step_mem (m : List (ℕ × ℕ)) (u : ℕ) (hu : u ∈ m.map Prod.fst) :
    (u, step m u) ∈ m := by
  have hex : ∃ p ∈ m, (p.1 == u) = true := by
    rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
    exact ⟨p, hp, beq_self_eq_true p.1⟩
  cases hfind : m.find? (fun p => p.1 == u) with
  | none =>
    rcases hex with ⟨p, hp, hpu⟩
    exact absurd hpu (by simpa using List.find?_eq_none.mp hfind p hp)
  | some p =>
    have hpm : p ∈ m := List.mem_of_find?_eq_some hfind
    have hp1_beq := List.find?_some hfind
    have hp1 : p.1 = u := eq_of_beq hp1_beq
    have hstep : step m u = p.2 := by simp [step, hfind]
    rw [hstep, ← hp1]
    exact hpm

lemma hasArc_sound {M : List (List ℕ)} {extra : List (ℕ × ℕ)}
    (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ N0.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hex : ∀ e ∈ extra, e.2 ∈ M.getD e.1 [])
    {u w : ℕ} (hu : u < 10) (h : hasArc extra u w = true) :
    w ∈ M.getD u [] := by
  simp only [hasArc, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h
  rcases h with hN | hE
  · exact (hM u hu).1 w hN
  · exact hex (u, w) hE

lemma walk_of_checkMap {M : List (List ℕ)} {extra : List (ℕ × ℕ)}
    (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ N0.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hex : ∀ e ∈ extra, e.2 ∈ M.getD e.1 [])
    {m : List (ℕ × ℕ)} {start : ℕ} (hcm : checkMap extra m start = true) :
    let f : ℕ → ℕ := fun i => Nat.iterate (step m) i start
    f 0 = start ∧ (∀ i, f i ∈ m.map Prod.fst) ∧ (∀ i, f (i + 1) ∈ M.getD (f i) []) := by
  simp only [checkMap, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq,
    List.all_eq_true] at hcm
  rcases hcm with ⟨hstart, hall⟩
  have hmem : ∀ i, Nat.iterate (step m) i start ∈ m.map Prod.fst := by
    intro i
    induction i with
    | zero => exact hstart
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hpair := step_mem m _ ih
      exact ((hall _ hpair).1).2
  refine ⟨rfl, hmem, fun i => ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  have hpair := step_mem m _ (hmem i)
  have hinfo := hall _ hpair
  exact hasArc_sound hM hex hinfo.1.1 hinfo.2

lemma N0_len : ∀ v < 10, (N0.getD v []).length = 2 := by decide

lemma exists_extra_arc {M : List (List ℕ)}
    (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ N0.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    {v : ℕ} (hv : v < 10) :
    ∃ w, w < 10 ∧ w ≠ v ∧ w ∉ N0.getD v [] ∧ w ∈ M.getD v [] := by
  by_contra h
  push_neg at h
  have hsub : (M.getD v []).toFinset ⊆ (N0.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    have hbounds := (hM v hv).2.1 w hw
    by_contra hnotN
    exact h w hbounds.1 hbounds.2 hnotN hw
  have hcard1 : 3 ≤ (M.getD v []).toFinset.card := (hM v hv).2.2
  have hcard2 : (M.getD v []).toFinset.card ≤ (N0.getD v []).toFinset.card :=
    Finset.card_le_card hsub
  have hcard3 : (N0.getD v []).toFinset.card ≤ (N0.getD v []).length :=
    List.toFinset_card_le _
  have hlen : (N0.getD v []).length = 2 := N0_len v hv
  omega

lemma checkBranches_mem {extra : List (ℕ × ℕ)} {v : ℕ} {cases : List (ℕ × Tree)}
    (hb : checkBranches extra v cases = true) {w : ℕ} {t : Tree} (hmem : (w, t) ∈ cases) :
    checkTree ((v, w) :: extra) t = true := by
  induction cases with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨w0, t0⟩
    simp only [checkBranches, Bool.and_eq_true] at hb
    rcases List.mem_cons.mp hmem with h1 | h2
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      exact hb.1
    · exact ih hb.2 h2

lemma checkTree_sound {M : List (List ℕ)}
    (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ N0.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∀ (t : Tree) (extra : List (ℕ × ℕ)),
      (∀ e ∈ extra, e.2 ∈ M.getD e.1 []) →
      checkTree extra t = true →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
        (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
        (∀ i j : ℕ, p i ≠ q j)
  | Tree.leaf pMap qMap, extra, hex, hct => by
    simp only [checkTree, Bool.and_eq_true] at hct
    rcases hct with ⟨⟨hp, hq⟩, hdisj⟩
    have hwp := walk_of_checkMap hM hex hp
    have hwq := walk_of_checkMap hM hex hq
    refine ⟨fun i => Nat.iterate (step pMap) i 1, fun i => Nat.iterate (step qMap) i 9,
      hwp.1, hwq.1, fun i => ⟨hwp.2.2 i, hwq.2.2 i⟩, fun i j heq => ?_⟩
    simp only [checkDisjoint, List.all_eq_true, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at hdisj
    have hpi := hwp.2.1 i
    have hqj := hwq.2.1 j
    rw [← heq] at hqj
    exact hdisj _ hpi hqj
  | Tree.branch v cases, extra, hex, hct => by
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hct
    rcases hct with ⟨⟨hv, hall⟩, hbr⟩
    obtain ⟨w, hw10, hwne, hwnotN, hwM⟩ := exists_extra_arc hM hv
    have hw_cov := hall w (List.mem_range.mpr hw10)
    have hcond : (w == v || (N0.getD v []).elem w) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.elem_eq_mem,
        decide_eq_false_iff_not]
      exact ⟨hwne, hwnotN⟩
    rw [hcond] at hw_cov
    simp only [Bool.false_eq_true, ↓reduceIte, List.elem_eq_mem, decide_eq_true_eq] at hw_cov
    rcases List.mem_map.mp hw_cov with ⟨⟨w', t'⟩, hmem, hweq⟩
    dsimp only at hweq
    subst hweq
    have ht' := checkBranches_mem hbr hmem
    have hex' : ∀ e ∈ (v, w') :: extra, e.2 ∈ M.getD e.1 [] := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he2
      · exact hwM
      · exact hex e he2
    have hlt : sizeOf t' < sizeOf (Tree.branch v cases) := by
      have h1 : sizeOf (w', t') < sizeOf cases := List.sizeOf_lt_of_mem hmem
      have h2 : sizeOf t' < sizeOf (w', t') := by simp
      have h3 : sizeOf cases < sizeOf (Tree.branch v cases) := by simp
      omega
    exact checkTree_sound hM t' ((v, w') :: extra) hex' ht'
termination_by t => sizeOf t
decreasing_by simpa using hlt

def myTree : Tree :=
  Tree.branch 4 [
    (0, Tree.leaf [(1, 8), (2, 1), (8, 2)] [(0, 9), (3, 4), (4, 0), (9, 3)]),
    (3, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 3), (9, 3)]),
    (5, Tree.leaf [(1, 8), (2, 1), (8, 2)] [(0, 9), (3, 4), (4, 5), (5, 6), (6, 0), (9, 3)]),
    (6, Tree.leaf [(1, 8), (2, 1), (8, 2)] [(0, 9), (3, 4), (4, 6), (6, 0), (9, 3)]),
    (7, Tree.leaf [(1, 8), (2, 1), (8, 2)] [(0, 9), (3, 4), (4, 7), (7, 0), (9, 3)]),
    (8, Tree.branch 1 [
        (2, Tree.leaf [(1, 2), (2, 1)] [(0, 9), (3, 4), (4, 8), (8, 0), (9, 3)]),
        (3, Tree.leaf [(1, 3), (3, 1)] [(0, 2), (2, 5), (5, 6), (6, 0), (9, 2)]),
        (4, Tree.leaf [(1, 4), (4, 1)] [(0, 2), (2, 5), (5, 6), (6, 0), (9, 2)]),
        (5, Tree.leaf [(1, 5), (5, 1)] [(0, 9), (3, 4), (4, 8), (8, 0), (9, 3)]),
        (6, Tree.leaf [(1, 6), (6, 7), (7, 1)] [(0, 9), (3, 4), (4, 8), (8, 0), (9, 3)]),
        (7, Tree.leaf [(1, 7), (7, 1)] [(0, 2), (2, 5), (5, 6), (6, 0), (9, 2)]),
        (9, Tree.branch 8 [
            (1, Tree.leaf [(1, 8), (8, 1)] [(0, 2), (2, 5), (5, 6), (6, 0), (9, 2)]),
            (3, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (8, 3), (9, 3)]),
            (4, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (8, 4), (9, 3)]),
            (5, Tree.branch 2 [
                (0, Tree.leaf [(1, 8), (5, 1), (8, 5)] [(0, 2), (2, 0), (9, 2)]),
                (3, Tree.leaf [(1, 8), (5, 1), (8, 5)] [(2, 3), (3, 4), (4, 2), (9, 2)]),
                (4, Tree.leaf [(1, 8), (5, 1), (8, 5)] [(2, 4), (4, 2), (9, 2)]),
                (6, Tree.leaf [(1, 8), (5, 1), (8, 5)] [(0, 2), (2, 6), (6, 0), (9, 2)]),
                (7, Tree.leaf [(1, 8), (5, 1), (8, 5)] [(0, 2), (2, 7), (7, 0), (9, 2)]),
                (8, Tree.branch 0 [
                    (1, Tree.leaf [(0, 1), (1, 0)] [(2, 8), (8, 2), (9, 2)]),
                    (3, Tree.leaf [(0, 3), (1, 0), (3, 1)] [(2, 8), (8, 2), (9, 2)]),
                    (4, Tree.leaf [(0, 4), (1, 0), (4, 1)] [(2, 8), (8, 2), (9, 2)]),
                    (5, Tree.leaf [(0, 5), (1, 0), (5, 1)] [(2, 8), (8, 2), (9, 2)]),
                    (6, Tree.leaf [(0, 6), (1, 0), (6, 0)] [(2, 8), (8, 2), (9, 2)]),
                    (7, Tree.leaf [(0, 7), (1, 0), (7, 0)] [(2, 8), (8, 2), (9, 2)]),
                    (8, Tree.branch 7 [
                        (2, Tree.leaf [(0, 8), (1, 0), (8, 0)] [(2, 5), (5, 6), (6, 7), (7, 2), (9, 2)]),
                        (3, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (5, 6), (6, 7), (7, 3), (8, 5), (9, 3)]),
                        (4, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (5, 6), (6, 7), (7, 4), (8, 5), (9, 3)]),
                        (5, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (5, 6), (6, 7), (7, 5), (8, 5), (9, 3)]),
                        (6, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (5, 6), (6, 7), (7, 6), (8, 5), (9, 3)]),
                        (8, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (5, 6), (6, 7), (7, 8), (8, 5), (9, 3)]),
                        (9, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (5, 6), (6, 7), (7, 9), (8, 5), (9, 3)])
                      ])
                  ]),
                (9, Tree.leaf [(1, 8), (5, 1), (8, 5)] [(2, 9), (9, 2)])
              ]),
            (6, Tree.branch 2 [
                (0, Tree.leaf [(1, 8), (6, 7), (7, 1), (8, 6)] [(0, 2), (2, 0), (9, 2)]),
                (3, Tree.leaf [(1, 8), (6, 7), (7, 1), (8, 6)] [(2, 3), (3, 4), (4, 2), (9, 2)]),
                (4, Tree.leaf [(1, 8), (6, 7), (7, 1), (8, 6)] [(2, 4), (4, 2), (9, 2)]),
                (6, Tree.branch 7 [
                    (2, Tree.branch 0 [
                        (1, Tree.leaf [(0, 1), (1, 0)] [(2, 6), (6, 7), (7, 2), (9, 2)]),
                        (3, Tree.leaf [(0, 3), (1, 0), (3, 1)] [(2, 6), (6, 7), (7, 2), (9, 2)]),
                        (4, Tree.leaf [(0, 4), (1, 0), (4, 1)] [(2, 6), (6, 7), (7, 2), (9, 2)]),
                        (5, Tree.leaf [(0, 5), (1, 0), (5, 1)] [(2, 6), (6, 7), (7, 2), (9, 2)]),
                        (6, Tree.branch 5 [
                            (0, Tree.leaf [(1, 8), (6, 7), (7, 1), (8, 6)] [(0, 2), (2, 5), (5, 0), (9, 2)]),
                            (2, Tree.leaf [(0, 6), (1, 0), (6, 0)] [(2, 5), (5, 2), (9, 2)]),
                            (3, Tree.leaf [(0, 6), (1, 0), (6, 0)] [(2, 5), (3, 4), (4, 2), (5, 3), (9, 2)]),
                            (4, Tree.leaf [(0, 6), (1, 0), (6, 0)] [(2, 5), (4, 2), (5, 4), (9, 2)]),
                            (7, Tree.leaf [(0, 6), (1, 0), (6, 0)] [(2, 5), (5, 7), (7, 2), (9, 2)]),
                            (8, Tree.leaf [(0, 6), (1, 0), (6, 0)] [(2, 5), (5, 8), (8, 2), (9, 2)]),
                            (9, Tree.leaf [(0, 6), (1, 0), (6, 0)] [(2, 5), (5, 9), (9, 2)])
                          ]),
                        (7, Tree.branch 5 [
                            (0, Tree.leaf [(1, 8), (6, 7), (7, 1), (8, 6)] [(0, 2), (2, 5), (5, 0), (9, 2)]),
                            (2, Tree.leaf [(0, 7), (1, 0), (7, 0)] [(2, 5), (5, 2), (9, 2)]),
                            (3, Tree.leaf [(0, 7), (1, 0), (7, 0)] [(2, 5), (3, 4), (4, 2), (5, 3), (9, 2)]),
                            (4, Tree.leaf [(0, 7), (1, 0), (7, 0)] [(2, 5), (4, 2), (5, 4), (9, 2)]),
                            (7, Tree.branch 6 [
                                (1, Tree.leaf [(1, 8), (6, 1), (8, 6)] [(2, 5), (5, 7), (7, 2), (9, 2)]),
                                (2, Tree.leaf [(0, 7), (1, 0), (7, 0)] [(2, 6), (6, 2), (9, 2)]),
                                (3, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 3), (8, 6), (9, 3)]),
                                (4, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 4), (8, 6), (9, 3)]),
                                (5, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (5, 6), (6, 5), (8, 6), (9, 3)]),
                                (8, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 8), (8, 6), (9, 3)]),
                                (9, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 9), (8, 6), (9, 3)])
                              ]),
                            (8, Tree.leaf [(0, 7), (1, 0), (7, 0)] [(2, 5), (5, 8), (8, 2), (9, 2)]),
                            (9, Tree.leaf [(0, 7), (1, 0), (7, 0)] [(2, 5), (5, 9), (9, 2)])
                          ]),
                        (8, Tree.leaf [(0, 8), (1, 0), (8, 0)] [(2, 6), (6, 7), (7, 2), (9, 2)])
                      ]),
                    (3, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 3), (8, 6), (9, 3)]),
                    (4, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 4), (8, 6), (9, 3)]),
                    (5, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (5, 6), (6, 7), (7, 5), (8, 6), (9, 3)]),
                    (6, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 6), (8, 6), (9, 3)]),
                    (8, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 8), (8, 6), (9, 3)]),
                    (9, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 9), (8, 6), (9, 3)])
                  ]),
                (7, Tree.branch 6 [
                    (1, Tree.leaf [(1, 8), (6, 1), (8, 6)] [(0, 2), (2, 7), (7, 0), (9, 2)]),
                    (2, Tree.branch 7 [
                        (2, Tree.branch 0 [
                            (1, Tree.leaf [(0, 1), (1, 0)] [(2, 7), (7, 2), (9, 2)]),
                            (3, Tree.leaf [(0, 3), (1, 0), (3, 1)] [(2, 7), (7, 2), (9, 2)]),
                            (4, Tree.leaf [(0, 4), (1, 0), (4, 1)] [(2, 7), (7, 2), (9, 2)]),
                            (5, Tree.leaf [(0, 5), (1, 0), (5, 1)] [(2, 7), (7, 2), (9, 2)]),
                            (6, Tree.leaf [(0, 6), (1, 0), (6, 0)] [(2, 7), (7, 2), (9, 2)]),
                            (7, Tree.leaf [(0, 7), (1, 0), (7, 0)] [(2, 5), (5, 6), (6, 2), (9, 2)]),
                            (8, Tree.leaf [(0, 8), (1, 0), (8, 0)] [(2, 7), (7, 2), (9, 2)])
                          ]),
                        (3, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 3), (8, 6), (9, 3)]),
                        (4, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 4), (8, 6), (9, 3)]),
                        (5, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (5, 6), (6, 7), (7, 5), (8, 6), (9, 3)]),
                        (6, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 6), (8, 6), (9, 3)]),
                        (8, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 8), (8, 6), (9, 3)]),
                        (9, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 9), (8, 6), (9, 3)])
                      ]),
                    (3, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 3), (8, 6), (9, 3)]),
                    (4, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 4), (8, 6), (9, 3)]),
                    (5, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (5, 6), (6, 5), (8, 6), (9, 3)]),
                    (8, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 8), (8, 6), (9, 3)]),
                    (9, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 9), (8, 6), (9, 3)])
                  ]),
                (8, Tree.branch 0 [
                    (1, Tree.leaf [(0, 1), (1, 0)] [(2, 8), (8, 2), (9, 2)]),
                    (3, Tree.leaf [(0, 3), (1, 0), (3, 1)] [(2, 8), (8, 2), (9, 2)]),
                    (4, Tree.leaf [(0, 4), (1, 0), (4, 1)] [(2, 8), (8, 2), (9, 2)]),
                    (5, Tree.leaf [(0, 5), (1, 0), (5, 1)] [(2, 8), (8, 2), (9, 2)]),
                    (6, Tree.leaf [(0, 6), (1, 0), (6, 0)] [(2, 8), (8, 2), (9, 2)]),
                    (7, Tree.leaf [(0, 7), (1, 0), (7, 0)] [(2, 8), (8, 2), (9, 2)]),
                    (8, Tree.branch 7 [
                        (2, Tree.leaf [(0, 8), (1, 0), (8, 0)] [(2, 5), (5, 6), (6, 7), (7, 2), (9, 2)]),
                        (3, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 3), (8, 6), (9, 3)]),
                        (4, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 4), (8, 6), (9, 3)]),
                        (5, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (5, 6), (6, 7), (7, 5), (8, 6), (9, 3)]),
                        (6, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 6), (8, 6), (9, 3)]),
                        (8, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 8), (8, 6), (9, 3)]),
                        (9, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (6, 7), (7, 9), (8, 6), (9, 3)])
                      ])
                  ]),
                (9, Tree.leaf [(1, 8), (6, 7), (7, 1), (8, 6)] [(2, 9), (9, 2)])
              ]),
            (7, Tree.leaf [(1, 8), (7, 1), (8, 7)] [(0, 2), (2, 5), (5, 6), (6, 0), (9, 2)]),
            (9, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 8), (8, 9), (9, 3)])
          ])
      ]),
    (9, Tree.leaf [(0, 2), (1, 0), (2, 1)] [(3, 4), (4, 9), (9, 3)])
  ]

lemma myTree_ok : checkTree [] myTree = true := by decide

end PEqualNP.Outside.L_lib_28938

theorem PEqualNP.Outside.L_lib_28938 : (let N : List (List ℕ) := [[2, 9], [0, 8], [1, 5], [1, 4], [1, 2], [1, 6], [0, 7], [0, 1], [0, 2], [2, 3]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28938.checkTree_sound hM
    PEqualNP.Outside.L_lib_28938.myTree [] (fun _ h => nomatch h)
    PEqualNP.Outside.L_lib_28938.myTree_ok
