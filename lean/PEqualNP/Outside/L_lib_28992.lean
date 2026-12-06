import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28992_aux

private inductive PTree where
  | leaf : List (ℕ × ℕ) → List (ℕ × ℕ) → PTree
  | splitArc : ℕ → ℕ → PTree → PTree → PTree
  | contradict : ℕ → PTree

private def hasKey (ps : List (ℕ × ℕ)) (u : ℕ) : Bool :=
  ps.any (fun x => x.1 == u)

private def nextOf (ps : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  match ps.find? (fun x => x.1 == u) with
  | some p => p.2
  | none => 0

private def checkClosed (adj : List (List ℕ)) (ps : List (ℕ × ℕ)) : Bool :=
  ps.all (fun p => (adj.getD p.1 []).contains p.2 && hasKey ps p.2)

private def checkDisjoint (ps qs : List (ℕ × ℕ)) : Bool :=
  ps.all (fun p => qs.all (fun q => p.1 != q.1))

private def checkLeaf (adj : List (List ℕ)) (s t : ℕ) (ps qs : List (ℕ × ℕ)) : Bool :=
  hasKey ps s && hasKey qs t && checkClosed adj ps && checkClosed adj qs && checkDisjoint ps qs

private def addArc (adj : List (List ℕ)) (v w : ℕ) : List (List ℕ) :=
  adj.set v (w :: adj.getD v [])

private def checkTree (n s t d : ℕ) : List (List ℕ) → List (List ℕ) → PTree → Bool
  | adj, _, PTree.leaf ps qs => checkLeaf adj s t ps qs
  | adj, forb, PTree.splitArc v w tYes tNo =>
      (v < n) &&
      checkTree n s t d (addArc adj v w) forb tYes &&
      checkTree n s t d adj (addArc forb v w) tNo
  | _, forb, PTree.contradict v =>
      (v < n) &&
      (((List.range n).filter (fun w => !(forb.getD v []).contains w)).length < d)

private theorem find?_some_of_hasKey (ps : List (ℕ × ℕ)) (u : ℕ) (h : hasKey ps u = true) :
    ∃ p, ps.find? (fun x => x.1 == u) = some p ∧ p ∈ ps ∧ p.1 = u := by
  unfold hasKey at h
  rw [List.any_eq_true] at h
  rcases h with ⟨q, hq, hqu⟩
  cases hf : ps.find? (fun x => x.1 == u) with
  | none =>
    have hnone := List.find?_eq_none.mp hf q hq
    exact absurd hqu hnone
  | some p =>
    refine ⟨p, rfl, List.mem_of_find?_eq_some hf, ?_⟩
    exact beq_iff_eq.mp (List.find?_some (p := fun x : ℕ × ℕ => x.1 == u) hf)

private theorem walk_of_closed (adj M : List (List ℕ)) (ps : List (ℕ × ℕ)) (start : ℕ)
    (hsub : ∀ u w, w ∈ adj.getD u [] → w ∈ M.getD u [])
    (hstart : hasKey ps start = true)
    (hclosed : checkClosed adj ps = true) :
    let f : ℕ → ℕ := Nat.rec start (fun _ cur => nextOf ps cur)
    f 0 = start ∧ (∀ i, hasKey ps (f i) = true) ∧ (∀ i, f (i + 1) ∈ M.getD (f i) []) := by
  intro f
  have hkey : ∀ i, hasKey ps (f i) = true := by
    intro i
    induction i with
    | zero => exact hstart
    | succ i ih =>
      rcases find?_some_of_hasKey ps (f i) ih with ⟨p, hfind, hmem, _⟩
      have hstep : f (i + 1) = p.2 := by
        show nextOf ps (f i) = p.2
        unfold nextOf
        rw [hfind]
      rw [hstep]
      have hall := List.all_eq_true.mp hclosed p hmem
      simp only [Bool.and_eq_true] at hall
      exact hall.2
  refine ⟨rfl, hkey, ?_⟩
  intro i
  rcases find?_some_of_hasKey ps (f i) (hkey i) with ⟨p, hfind, hmem, hp1⟩
  have hstep : f (i + 1) = p.2 := by
    show nextOf ps (f i) = p.2
    unfold nextOf
    rw [hfind]
  rw [hstep]
  have hall := List.all_eq_true.mp hclosed p hmem
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hall
  rw [← hp1]
  exact hsub p.1 p.2 hall.1

private theorem leaf_sound (adj M : List (List ℕ)) (s t : ℕ) (ps qs : List (ℕ × ℕ))
    (hsub : ∀ u w, w ∈ adj.getD u [] → w ∈ M.getD u [])
    (hleaf : checkLeaf adj s t ps qs = true) :
    ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [checkLeaf, Bool.and_eq_true] at hleaf
  rcases hleaf with ⟨⟨⟨⟨hs, ht⟩, hcp⟩, hcq⟩, hdisj⟩
  obtain ⟨hp0, hpK, hpStep⟩ := walk_of_closed adj M ps s hsub hs hcp
  obtain ⟨hq0, hqK, hqStep⟩ := walk_of_closed adj M qs t hsub ht hcq
  refine ⟨_, _, hp0, hq0, fun i => ⟨hpStep i, hqStep i⟩, ?_⟩
  intro i j heq
  rcases find?_some_of_hasKey ps _ (hpK i) with ⟨p', _, hpm, hp1⟩
  rcases find?_some_of_hasKey qs _ (hqK j) with ⟨q', _, hqm, hq1⟩
  have hd := List.all_eq_true.mp (List.all_eq_true.mp hdisj p' hpm) q' hqm
  simp only [bne_iff_ne] at hd
  exact hd (hp1.trans (heq.trans hq1.symm))

private theorem getD_set_eq (adj : List (List ℕ)) (v : ℕ) (row : List ℕ) (hv : v < adj.length) :
    (adj.set v row).getD v [] = row := by
  simp [List.getD, List.getElem?_set_self hv]

private theorem getD_set_ne (adj : List (List ℕ)) (v u : ℕ) (row : List ℕ) (hne : v ≠ u) :
    (adj.set v row).getD u [] = adj.getD u [] := by
  simp [List.getD, List.getElem?_set_ne hne]

private theorem tree_sound (n s t d : ℕ) (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < n → (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ d ≤ (M.getD v []).toFinset.card)
    (tr : PTree) :
    ∀ (adj forb : List (List ℕ)),
      adj.length = n →
      forb.length = n →
      (∀ u w, w ∈ adj.getD u [] → w ∈ M.getD u []) →
      (∀ u w, w ∈ forb.getD u [] → w ∉ M.getD u []) →
      checkTree n s t d adj forb tr = true →
      ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  induction tr with
  | leaf ps qs =>
    intro adj _ _ _ hsub _ hchk
    exact leaf_sound adj M s t ps qs hsub hchk
  | splitArc v w tYes tNo ihYes ihNo =>
    intro adj forb hadjLen hforbLen hsub hforb hchk
    unfold checkTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hv, hYes⟩, hNo⟩
    by_cases hw : w ∈ M.getD v []
    · apply ihYes (addArc adj v w) forb (by simp [addArc, hadjLen]) hforbLen _ hforb hYes
      intro u z hz
      unfold addArc at hz
      by_cases huv : v = u
      · subst huv
        rw [getD_set_eq adj v _ (by omega)] at hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hw
        · exact hsub v z hz'
      · rw [getD_set_ne adj v u _ huv] at hz
        exact hsub u z hz
    · apply ihNo adj (addArc forb v w) hadjLen (by simp [addArc, hforbLen]) hsub _ hNo
      intro u z hz
      unfold addArc at hz
      by_cases huv : v = u
      · subst huv
        rw [getD_set_eq forb v _ (by omega)] at hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hw
        · exact hforb v z hz'
      · rw [getD_set_ne forb v u _ huv] at hz
        exact hforb u z hz
  | contradict v =>
    intro _ forb _ _ _ hforb hchk
    unfold checkTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hv, hlt⟩
    obtain ⟨hMbound, hMcard⟩ := hM v hv
    have hsub : (M.getD v []).toFinset ⊆ ((List.range n).filter (fun w => !(forb.getD v []).contains w)).toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw ⊢
      rw [List.mem_filter, List.mem_range]
      refine ⟨(hMbound w hw).1, ?_⟩
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      intro hwf
      exact hforb v w hwf hw
    have hc1 := Finset.card_le_card hsub
    have hc2 := List.toFinset_card_le ((List.range n).filter (fun w => !(forb.getD v []).contains w))
    omega

private def baseN : List (List ℕ) := [[5,6],[4,8],[3,7],[1,4],[0,9],[2,3,6],[2,3],[1,3],[0,4],[0,2]]

private def baseForb : List (List ℕ) := [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]]

private theorem baseForb_getD : ∀ u < 10, baseForb.getD u [] = [u] := by
  decide

private abbrev L := PTree.leaf
private abbrev S := PTree.splitArc
private abbrev C := PTree.contradict



set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private def certTree : PTree :=
 S 3 0 (L [(1,4),(4,9),(9,2),(2,7),(7,1)] [(6,3),(3,0),(0,6)])
 (S 3 2 (S 9 1 (L [(1,4),(4,9),(9,1)] [(6,2),(2,3),(3,2)])
 (S 9 3 (L [(1,8),(8,0),(0,5),(5,2),(2,7),(7,1)] [(6,3),(3,4),(4,9),(9,3)])
 (S 9 4 (L [(1,8),(8,0),(0,5),(5,2),(2,7),(7,1)] [(6,3),(3,4),(4,9),(9,4)])
 (S 9 5 (S 0 1 (L [(1,8),(8,0),(0,1)] [(6,3),(3,4),(4,9),(9,5),(5,3)])
 (S 0 2 (L [(1,8),(8,0),(0,2),(2,7),(7,1)] [(6,3),(3,4),(4,9),(9,5),(5,3)])
 (S 0 3 (S 7 0 (L [(1,4),(4,9),(9,5),(5,3),(3,1)] [(6,2),(2,7),(7,0),(0,6)])
 (S 7 2 (L [(1,4),(4,0),(0,5),(5,3),(3,1)] [(6,2),(2,7),(7,2)])
 (S 7 4 (L [(1,8),(8,0),(0,5),(5,3),(3,1)] [(6,2),(2,7),(7,4),(4,9),(9,2)])
 (S 7 5 (L [(1,4),(4,0),(0,3),(3,1)] [(6,2),(2,7),(7,5),(5,2)])
 (S 7 6 (L [(1,4),(4,0),(0,5),(5,3),(3,1)] [(6,2),(2,7),(7,6)])
 (S 7 8 (L [(1,4),(4,9),(9,5),(5,3),(3,1)] [(6,2),(2,7),(7,8),(8,0),(0,6)])
 (S 7 9 (L [(1,4),(4,0),(0,5),(5,3),(3,1)] [(6,2),(2,7),(7,9),(9,2)])
 (C 7))))))))
 (S 0 4 (L [(1,4),(4,0),(0,4)] [(6,2),(2,3),(3,2)])
 (S 0 7 (L [(1,8),(8,0),(0,7),(7,1)] [(6,3),(3,4),(4,9),(9,5),(5,3)])
 (S 0 8 (L [(1,8),(8,0),(0,8)] [(6,3),(3,4),(4,9),(9,5),(5,3)])
 (S 0 9 (L [(1,4),(4,0),(0,9),(9,0)] [(6,2),(2,3),(3,2)])
 (C 0))))))))
 (S 9 6 (L [(1,8),(8,0),(0,5),(5,2),(2,7),(7,1)] [(6,3),(3,4),(4,9),(9,6)])
 (S 9 7 (L [(1,4),(4,9),(9,7),(7,1)] [(6,2),(2,3),(3,2)])
 (S 9 8 (L [(1,4),(4,9),(9,8),(8,4)] [(6,2),(2,3),(3,2)])
 (C 9))))))))
 (S 3 5 (L [(1,4),(4,9),(9,2),(2,7),(7,1)] [(6,3),(3,5),(5,3)])
 (S 3 6 (L [(1,4),(4,0),(0,5),(5,2),(2,7),(7,1)] [(6,3),(3,6)])
 (S 3 7 (S 2 0 (L [(1,4),(4,0),(0,5),(5,2),(2,0)] [(6,3),(3,7),(7,3)])
 (S 2 1 (L [(1,4),(4,0),(0,5),(5,2),(2,1)] [(6,3),(3,7),(7,3)])
 (S 2 4 (L [(1,4),(4,0),(0,5),(5,2),(2,4)] [(6,3),(3,7),(7,3)])
 (S 2 5 (L [(1,4),(4,0),(0,5),(5,2),(2,5)] [(6,3),(3,7),(7,3)])
 (S 2 6 (L [(1,4),(4,0),(0,5),(5,3),(3,1)] [(6,2),(2,6)])
 (S 2 8 (L [(1,4),(4,0),(0,5),(5,2),(2,8),(8,0)] [(6,3),(3,7),(7,3)])
 (S 2 9 (L [(1,4),(4,0),(0,5),(5,2),(2,9),(9,0)] [(6,3),(3,7),(7,3)])
 (C 2))))))))
 (S 3 8 (L [(1,4),(4,9),(9,2),(2,7),(7,1)] [(6,3),(3,8),(8,0),(0,6)])
 (S 3 9 (S 4 1 (L [(1,4),(4,1)] [(6,3),(3,9),(9,0),(0,6)])
 (S 4 2 (L [(1,4),(4,2),(2,7),(7,1)] [(6,3),(3,9),(9,0),(0,6)])
 (S 4 3 (L [(1,8),(8,0),(0,5),(5,2),(2,7),(7,1)] [(6,3),(3,4),(4,3)])
 (S 4 5 (L [(1,4),(4,5),(5,2),(2,7),(7,1)] [(6,3),(3,9),(9,0),(0,6)])
 (S 4 6 (L [(1,8),(8,0),(0,5),(5,2),(2,7),(7,1)] [(6,3),(3,4),(4,6)])
 (S 4 7 (L [(1,4),(4,7),(7,1)] [(6,3),(3,9),(9,0),(0,6)])
 (S 4 8 (L [(1,4),(4,8),(8,4)] [(6,3),(3,9),(9,0),(0,6)])
 (C 4))))))))
 (C 3)))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem cert_ok : checkTree 10 1 6 3 baseN baseForb certTree = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28992_aux

theorem PEqualNP.Outside.L_lib_28992 : (
  let N : List (List ℕ) := [[5, 6], [4, 8], [3, 7], [1, 4], [0, 9], [2, 3, 6], [2, 3], [1, 3], [0, 4], [0, 2]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro _N M _ hM
  apply PEqualNP.Outside.L_lib_28992_aux.tree_sound 10 1 6 3 M
    (fun v hv => ⟨(hM v hv).2.1, (hM v hv).2.2⟩)
    PEqualNP.Outside.L_lib_28992_aux.certTree
    PEqualNP.Outside.L_lib_28992_aux.baseN
    PEqualNP.Outside.L_lib_28992_aux.baseForb
    rfl
    rfl
  · intro u w hw
    by_cases hu : u < 10
    · exact (hM u hu).1 w hw
    · have hlen : PEqualNP.Outside.L_lib_28992_aux.baseN.length = 10 := rfl
      have hnone : PEqualNP.Outside.L_lib_28992_aux.baseN[u]? = none := List.getElem?_eq_none (by omega)
      simp [List.getD, hnone] at hw
  · intro u w hw
    by_cases hu : u < 10
    · rw [PEqualNP.Outside.L_lib_28992_aux.baseForb_getD u hu] at hw
      simp only [List.mem_singleton] at hw
      intro hmem
      rw [hw] at hmem
      exact ((hM u hu).2.1 u hmem).2 rfl
    · have hlen : PEqualNP.Outside.L_lib_28992_aux.baseForb.length = 10 := rfl
      have hnone : PEqualNP.Outside.L_lib_28992_aux.baseForb[u]? = none := List.getElem?_eq_none (by omega)
      simp [List.getD, hnone] at hw
  · exact PEqualNP.Outside.L_lib_28992_aux.cert_ok
