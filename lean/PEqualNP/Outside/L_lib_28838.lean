import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28838

private inductive Node where
  | win (maskA maskB packP packQ : ℕ)
  | branch (v : ℕ) (children : List (ℕ × ℕ))

private inductive CTree where
  | leaf (val : Node)
  | node (sz : ℕ) (l r : CTree)

private def CTree.get : CTree → ℕ → Node
  | CTree.leaf v, _ => v
  | CTree.node sz l r, i => if i < sz then l.get i else r.get (i - sz)

private def nextOf (pack u : ℕ) : ℕ := (pack >>> (4 * u)) &&& 15

private def hasEdge (N : List (List ℕ)) (added : List (ℕ × ℕ)) (u y : ℕ) : Bool :=
  (N.getD u []).contains y || added.contains (u, y)

private def checkMask (N : List (List ℕ)) (n : ℕ) (added : List (ℕ × ℕ)) (mask pack : ℕ) : Bool :=
  (List.range n).all fun u =>
    if mask.testBit u then
      let y := nextOf pack u
      decide (y < n) && mask.testBit y && hasEdge N added u y
    else true

private def checkDAG (N : List (List ℕ)) (n s t : ℕ) (dag : CTree) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, added, idx =>
    match dag.get idx with
    | Node.win maskA maskB packP packQ =>
        (maskA &&& maskB == 0) &&
        maskA.testBit s && maskB.testBit t &&
        checkMask N n added maskA packP &&
        checkMask N n added maskB packQ
    | Node.branch v children =>
        decide (v < n) &&
        (List.range n).all fun w =>
          if w == v || (N.getD v []).contains w then true
          else match children.lookup w with
            | none => false
            | some cid => checkDAG N n s t dag fuel ((v, w) :: added) cid

private lemma hasEdge_sound {N M : List (List ℕ)} {added : List (ℕ × ℕ)} {u y : ℕ}
    (hN : ∀ w ∈ N.getD u [], w ∈ M.getD u [])
    (hAdd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    (h : hasEdge N added u y = true) : y ∈ M.getD u [] := by
  unfold hasEdge at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact hN y (by simpa [List.contains_iff_mem] using h1)
  · exact hAdd (u, y) (by simpa [List.contains_iff_mem] using h2)

private lemma checkMask_step {N M : List (List ℕ)} {n : ℕ} {added : List (ℕ × ℕ)} {mask pack : ℕ}
    (hNM : ∀ v < n, ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hAdd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    (hchk : checkMask N n added mask pack = true)
    {u : ℕ} (hu_lt : u < n) (hu_bit : mask.testBit u = true) :
    nextOf pack u < n ∧ mask.testBit (nextOf pack u) = true ∧ nextOf pack u ∈ M.getD u [] := by
  unfold checkMask at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk u (List.mem_range.mpr hu_lt)
  simp only [hu_bit, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, hasEdge_sound (hNM u hu_lt) hAdd h1.2⟩

private lemma bit_disjoint_ne {a b x y : ℕ} (hd : (a &&& b) = 0)
    (hx : a.testBit x = true) (hy : b.testBit y = true) : x ≠ y := by
  intro hxy; subst hxy
  have h0 : (a &&& b).testBit x = false := by rw [hd]; simp
  rw [Nat.testBit_and, hx, hy] at h0
  exact Bool.noConfusion h0

private lemma checkDAG_sound {N M : List (List ℕ)} {n s t : ℕ} {dag : CTree}
    (hs : s < n) (ht : t < n)
    (hN2 : ∀ v < n, (N.getD v []).length ≤ 2)
    (hM : ∀ v < n, (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (fuel : ℕ) (added : List (ℕ × ℕ)) (idx : ℕ)
    (hAdd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    (hchk : checkDAG N n s t dag fuel added idx = true) :
    ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel generalizing added idx with
  | zero => exact Bool.noConfusion hchk
  | succ fuel ih =>
    unfold checkDAG at hchk
    cases hnd : dag.get idx with
    | win maskA maskB packP packQ =>
      rw [hnd] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨hd, hsA⟩, htB⟩, hchkA⟩, hchkB⟩ := hchk
      let p : ℕ → ℕ := fun i => (nextOf packP)^[i] s
      let q : ℕ → ℕ := fun i => (nextOf packQ)^[i] t
      have hNM : ∀ v < n, ∀ w ∈ N.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
      have hp : ∀ i, p i < n ∧ maskA.testBit (p i) = true := by
        intro i; induction i with
        | zero => exact ⟨hs, hsA⟩
        | succ i ihp =>
          have hstep := checkMask_step hNM hAdd hchkA ihp.1 ihp.2
          simpa [p, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      have hq : ∀ i, q i < n ∧ maskB.testBit (q i) = true := by
        intro i; induction i with
        | zero => exact ⟨ht, htB⟩
        | succ i ihq =>
          have hstep := checkMask_step hNM hAdd hchkB ihq.1 ihq.2
          simpa [q, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      refine ⟨p, q, rfl, rfl, fun i => ?_, fun i j => bit_disjoint_ne hd (hp i).2 (hq j).2⟩
      have hpS := checkMask_step hNM hAdd hchkA (hp i).1 (hp i).2
      have hqS := checkMask_step hNM hAdd hchkB (hq i).1 (hq i).2
      exact ⟨by simpa [p, Function.iterate_succ_apply'] using hpS.2.2, by simpa [q, Function.iterate_succ_apply'] using hqS.2.2⟩
    | branch v children =>
      rw [hnd] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      obtain ⟨hv_lt, hall⟩ := hchk
      have hcardN : (N.getD v []).toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) (hN2 v hv_lt)
      have hcardM : 3 ≤ (M.getD v []).toFinset.card := (hM v hv_lt).2.2
      have hlt : (N.getD v []).toFinset.card < (M.getD v []).toFinset.card := by omega
      obtain ⟨w, hwM, hwN⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [List.mem_toFinset] at hwM hwN
      obtain ⟨hw_lt, hw_ne⟩ := (hM v hv_lt).2.1 w hwM
      have hbranch := hall w (List.mem_range.mpr hw_lt)
      have hcond : (w == v || (N.getD v []).contains w) = false := by
        rw [Bool.or_eq_false_iff]
        refine ⟨beq_false_of_ne hw_ne, ?_⟩
        cases hc : (N.getD v []).contains w with
        | false => rfl
        | true => exact False.elim (hwN (List.contains_iff_mem.mp hc))
      rw [hcond] at hbranch
      simp only [Bool.false_eq_true, ↓reduceIte] at hbranch
      cases hlu : children.lookup w with
      | none => rw [hlu] at hbranch; exact Bool.noConfusion hbranch
      | some cid =>
        rw [hlu] at hbranch
        have hAdd' : ∀ p ∈ (v, w) :: added, p.2 ∈ M.getD p.1 [] := by
          intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
          · exact hwM
          · exact hAdd p hp'
        exact ih ((v, w) :: added) cid hAdd' hbranch

private def baseN : List (List ℕ) := [[1, 5], [2, 6], [3, 8], [0, 4], [0, 10], [1, 9], [2, 7], [2, 3], [3, 4], [1, 2], [0, 1]]

private def proofDAG : CTree :=
  CTree.node 141 (CTree.node 70 (CTree.node 35 (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1054 545 1099512300320 9437189)) (CTree.leaf (Node.win 1302 553 1116692154400 206167867397))) (CTree.node 1 (CTree.leaf (Node.win 49 526 5 68719481632)) (CTree.leaf (Node.win 309 714 17181968389 69642227808)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1242 805 1100435034208 137448392709)) (CTree.leaf (Node.win 57 774 3145733 73014446112))) (CTree.node 1 (CTree.leaf (Node.win 211 772 117440609 146028890112)) (CTree.leaf (Node.win 211 804 117440609 158923229184))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 57 838 3145733 94522837024)) (CTree.leaf (Node.win 57 902 3145733 99321120800))) (CTree.node 1 (CTree.leaf (Node.win 211 772 117440609 176093661184)) (CTree.leaf (Node.win 57 1798 3145733 1211180779552)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 4), (1, 5), (2, 6), (5, 7), (6, 8), (7, 9), (9, 10), (10, 11)])) (CTree.leaf (Node.win 49 526 4194309 68719481632))) (CTree.node 1 (CTree.leaf (Node.win 241 526 123731973 68719481632)) (CTree.node 1 (CTree.leaf (Node.win 177 526 7340037 68719481632)) (CTree.leaf (Node.win 305 526 17188257797 68719481632))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1073 526 10485765 68719481632)) (CTree.leaf (Node.branch 5 [(0, 2), (2, 3), (3, 12), (4, 13), (6, 14), (7, 15), (8, 16), (10, 17)]))) (CTree.node 1 (CTree.leaf (Node.win 211 524 117440609 137438962432)) (CTree.leaf (Node.win 211 556 117440609 137448411904)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 19 588 1 137472533248)) (CTree.leaf (Node.win 49 590 5 68753056544))) (CTree.node 1 (CTree.leaf (Node.win 309 714 17181968389 69642248240)) (CTree.node 1 (CTree.leaf (Node.win 1050 805 1099512299568 137448392709)) (CTree.leaf (Node.win 27 772 49 146028890112)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27 804 49 158923229184)) (CTree.leaf (Node.win 27 836 49 163242313728))) (CTree.node 1 (CTree.leaf (Node.win 27 900 49 168040597504)) (CTree.leaf (Node.win 27 772 49 176093661184)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 24), (1, 5), (2, 25), (5, 26), (6, 27), (7, 28), (9, 29), (10, 11)])) (CTree.leaf (Node.win 49 590 4194309 68753056544))) (CTree.node 1 (CTree.leaf (Node.win 1050 869 1099512299568 137478801413)) (CTree.node 1 (CTree.leaf (Node.win 241 774 123731973 73014446112)) (CTree.leaf (Node.win 27 868 49 158953637888)))))))) (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 241 1798 123731973 1211180779552)) (CTree.leaf (Node.branch 8 [(0, 32), (1, 33), (2, 25), (5, 34), (6, 27), (7, 28), (9, 29), (10, 35)]))) (CTree.node 1 (CTree.leaf (Node.win 177 590 7340037 68753056544)) (CTree.leaf (Node.win 305 590 17188257797 68753056544)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1073 590 10485765 68753056544)) (CTree.leaf (Node.branch 5 [(0, 22), (2, 23), (3, 30), (4, 31), (6, 36), (7, 37), (8, 38), (10, 39)]))) (CTree.node 1 (CTree.leaf (Node.win 19 588 65 137472533248)) (CTree.leaf (Node.win 51 588 1048657 137472533248))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 147 588 113 137472533248)) (CTree.leaf (Node.win 275 588 17179869313 137472533248))) (CTree.node 1 (CTree.leaf (Node.win 61 514 2097925 68719476880)) (CTree.leaf (Node.win 57 514 3145733 68719476880)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 125 514 39846661 68719476880)) (CTree.leaf (Node.win 313 514 12893290501 68719476880))) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 22), (2, 45), (3, 46), (4, 31), (6, 47), (7, 37), (8, 48), (10, 39)])) (CTree.node 1 (CTree.leaf (Node.win 1043 588 161 137472533248)) (CTree.leaf (Node.branch 1 [(0, 21), (3, 40), (4, 41), (5, 42), (7, 43), (8, 44), (9, 49), (10, 50)]))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 83 652 97 137975853824)) (CTree.leaf (Node.win 83 652 16777313 137975853824))) (CTree.node 1 (CTree.leaf (Node.win 19 652 1 137975853824)) (CTree.leaf (Node.win 49 654 5 69256377120)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 309 650 17181968389 69524811824)) (CTree.leaf (Node.win 49 654 4194309 69256377120))) (CTree.node 1 (CTree.leaf (Node.win 373 650 17219717125 69524811824)) (CTree.node 1 (CTree.leaf (Node.win 1050 933 1099512299568 137446295557)) (CTree.leaf (Node.win 177 774 7340037 73014446112)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27 932 49 159458002944)) (CTree.leaf (Node.win 177 1798 7340037 1211180779552))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 59), (1, 60), (2, 25), (5, 61), (6, 27), (7, 28), (9, 29), (10, 62)])) (CTree.leaf (Node.win 305 654 17188257797 69256377120)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1073 654 10485765 69256377120)) (CTree.leaf (Node.branch 5 [(0, 55), (2, 56), (3, 30), (4, 57), (6, 58), (7, 63), (8, 64), (10, 65)]))) (CTree.node 1 (CTree.leaf (Node.win 19 652 65 137975853824)) (CTree.node 1 (CTree.leaf (Node.win 51 652 1048657 137975853824)) (CTree.leaf (Node.win 309 714 17181968389 69575143520))))))))) (CTree.node 35 (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1114 805 1099562631264 137448392709)) (CTree.leaf (Node.win 91 772 50331745 146028890112))) (CTree.node 1 (CTree.leaf (Node.win 91 804 50331745 158923229184)) (CTree.leaf (Node.win 147 836 113 163242313728)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 91 900 50331745 168040597504)) (CTree.leaf (Node.win 91 772 50331745 176093661184))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 70), (1, 5), (2, 71), (5, 72), (6, 73), (7, 74), (9, 75), (10, 11)])) (CTree.leaf (Node.win 373 650 17219717125 69524811888))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1114 933 1099562631264 137446295557)) (CTree.leaf (Node.win 91 932 50331745 159458002944))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 78), (1, 60), (2, 71), (5, 79), (6, 73), (7, 74), (9, 75), (10, 62)])) (CTree.leaf (Node.branch 5 [(0, 55), (2, 69), (3, 76), (4, 57), (6, 77), (7, 80), (8, 64), (10, 65)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 275 652 17179869313 137975853824)) (CTree.leaf (Node.win 177 514 7340037 68719476880))) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 55), (2, 45), (3, 46), (4, 57), (6, 47), (7, 83), (8, 48), (10, 65)])) (CTree.node 1 (CTree.leaf (Node.win 1043 652 161 137975853824)) (CTree.leaf (Node.branch 1 [(0, 54), (3, 66), (4, 67), (5, 68), (7, 81), (8, 82), (9, 84), (10, 85)]))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 83 652 67108961 137975853824)) (CTree.leaf (Node.win 115 652 84934753 137975853824))) (CTree.node 1 (CTree.leaf (Node.win 339 652 17314087009 137975853824)) (CTree.leaf (Node.win 61 578 2097925 68870471776)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 57 578 3145733 68870471776)) (CTree.leaf (Node.branch 1 [(0, 54), (3, 58), (4, 67), (5, 68), (7, 77), (8, 82), (9, 47), (10, 85)]))) (CTree.node 1 (CTree.leaf (Node.win 177 578 7340037 68870471776)) (CTree.node 1 (CTree.leaf (Node.win 313 578 12893290501 68870471776)) (CTree.leaf (Node.branch 5 [(0, 55), (2, 90), (3, 91), (4, 57), (6, 92), (7, 93), (8, 94), (10, 65)])))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1107 652 167772257 137975853824)) (CTree.leaf (Node.branch 6 [(0, 52), (1, 53), (3, 86), (4, 87), (5, 88), (8, 89), (9, 95), (10, 96)]))) (CTree.node 1 (CTree.leaf (Node.win 211 780 117440609 150323888896)) (CTree.leaf (Node.win 211 524 117440609 137438991104)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 49 1550 5 1168231146272)) (CTree.leaf (Node.win 309 1738 17181968389 1169153892448))) (CTree.node 1 (CTree.leaf (Node.win 1242 805 1100435046496 137448392709)) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 102), (1, 5), (2, 6), (5, 7), (6, 8), (7, 9), (9, 10), (10, 11)])) (CTree.leaf (Node.win 49 1550 4194309 1168231146272)))))))) (CTree.node 18 (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 241 1550 123731973 1168231146272)) (CTree.leaf (Node.win 177 1550 7340037 1168231146272))) (CTree.node 1 (CTree.leaf (Node.win 305 1550 17188257797 1168231146272)) (CTree.leaf (Node.win 1073 774 10485765 73014446112)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1073 838 10485765 94522837024)) (CTree.leaf (Node.win 1073 902 10485765 99321120800))) (CTree.node 1 (CTree.leaf (Node.win 277 1738 17179871234 1169153892448)) (CTree.node 1 (CTree.leaf (Node.win 25 1798 3 1211180779552)) (CTree.leaf (Node.win 17 1550 4 1168231146272)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 209 1550 117440518 1168231146272)) (CTree.leaf (Node.win 145 1550 7 1168231146272))) (CTree.node 1 (CTree.leaf (Node.win 273 1550 17179869192 1168231146272)) (CTree.leaf (Node.win 218 1829 922828896 180398065669)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 28 707 148224 68836917345)) (CTree.leaf (Node.win 24 1799 212992 111669151777))) (CTree.node 1 (CTree.leaf (Node.win 250 1797 924139616 180388628489)) (CTree.node 1 (CTree.leaf (Node.win 216 1799 923156480 111669151777)) (CTree.leaf (Node.win 152 1799 805781504 111669151777))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 280 707 12885442560 68836917345)) (CTree.leaf (Node.win 1242 549 1100435046496 137448390661))) (CTree.node 1 (CTree.leaf (Node.win 1073 518 10485765 68719477024)) (CTree.leaf (Node.win 83 1548 97 2336462250752)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 83 1548 97 3435973878528)) (CTree.leaf (Node.win 1040 527 4398047166464 68719477537))) (CTree.node 1 (CTree.leaf (Node.win 83 1580 97 5635006571264)) (CTree.node 1 (CTree.leaf (Node.win 19 1612 1 6734542316288)) (CTree.leaf (Node.win 27 1860 49 6777491949568)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 19 1612 65 6734542316288)) (CTree.leaf (Node.win 51 1612 1048657 6734542316288))) (CTree.node 1 (CTree.leaf (Node.win 147 1612 113 6734542316288)) (CTree.leaf (Node.win 275 1612 17179869313 6734542316288)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1073 514 10485765 68719476880)) (CTree.leaf (Node.win 1042 557 1099512283296 137448391429))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 130), (3, 131), (4, 132), (5, 133), (7, 134), (8, 135), (9, 136), (10, 137)])) (CTree.node 1 (CTree.leaf (Node.win 83 1676 97 7834557260544)) (CTree.leaf (Node.win 83 1804 97 8946416919296)))))))))) (CTree.node 71 (CTree.node 35 (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 83 1548 97 10033043645184)) (CTree.leaf (Node.branch 10 [(2, 126), (3, 127), (4, 128), (5, 129), (6, 138), (7, 139), (8, 140), (9, 141)]))) (CTree.node 1 (CTree.leaf (Node.win 1073 578 10485765 68736254048)) (CTree.leaf (Node.win 91 1796 50331745 2379411884032)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 211 1548 117440609 3435973878528)) (CTree.leaf (Node.win 91 1828 50331745 5677956204544))) (CTree.node 1 (CTree.leaf (Node.win 91 1924 50331745 7877506893824)) (CTree.leaf (Node.win 91 1796 50331745 8976481650688))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 91 1796 50331745 10075993278464)) (CTree.leaf (Node.branch 10 [(2, 144), (3, 145), (4, 128), (5, 146), (6, 138), (7, 147), (8, 148), (9, 149)]))) (CTree.node 1 (CTree.leaf (Node.win 1106 557 1099579392096 137448391429)) (CTree.leaf (Node.win 1138 525 1099597217888 137438954249)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1362 557 1116826370144 137448391429)) (CTree.leaf (Node.win 1073 578 10485765 68870471776))) (CTree.node 1 (CTree.leaf (Node.win 1106 557 1099680055392 137448391429)) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 142), (1, 143), (3, 150), (4, 151), (5, 152), (8, 153), (9, 154), (10, 155)])) (CTree.leaf (Node.win 211 548 117440609 137448391936))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1073 582 10485765 68753032736)) (CTree.leaf (Node.win 1073 646 10485765 69256349472))) (CTree.node 1 (CTree.leaf (Node.win 211 516 117440609 137438955776)) (CTree.leaf (Node.win 283 1604 12884902017 6734542277120)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 130), (3, 131), (4, 132), (5, 133), (7, 134), (8, 161), (9, 136), (10, 137)])) (CTree.leaf (Node.branch 10 [(2, 126), (3, 127), (4, 128), (5, 129), (6, 162), (7, 139), (8, 140), (9, 141)]))) (CTree.node 1 (CTree.leaf (Node.branch 10 [(2, 144), (3, 145), (4, 128), (5, 146), (6, 162), (7, 147), (8, 148), (9, 149)])) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 163), (1, 143), (3, 164), (4, 151), (5, 152), (8, 153), (9, 154), (10, 155)])) (CTree.leaf (Node.branch 2 [(0, 124), (1, 125), (4, 156), (5, 157), (6, 158), (7, 159), (9, 160), (10, 165)])))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 117), (2, 118), (3, 119), (5, 120), (6, 121), (7, 122), (8, 123), (9, 166)])) (CTree.leaf (Node.win 250 1797 924139616 180388628490))) (CTree.node 1 (CTree.leaf (Node.win 1041 610 10 68804411488)) (CTree.leaf (Node.branch 6 [(0, 142), (1, 143), (3, 150), (4, 151), (5, 169), (8, 153), (9, 154), (10, 155)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 163), (1, 143), (3, 164), (4, 151), (5, 169), (8, 153), (9, 154), (10, 155)])) (CTree.leaf (Node.branch 2 [(0, 124), (1, 125), (4, 170), (5, 157), (6, 158), (7, 159), (9, 160), (10, 171)]))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 117), (2, 118), (3, 119), (5, 168), (6, 121), (7, 122), (8, 123), (9, 172)])) (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 111), (3, 112), (4, 113), (6, 114), (7, 115), (8, 116), (9, 167), (10, 173)])) (CTree.leaf (Node.branch 8 [(0, 102), (1, 108), (2, 6), (5, 7), (6, 109), (7, 110), (9, 10), (10, 174)])))))))) (CTree.node 18 (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 100), (2, 101), (3, 103), (4, 104), (6, 105), (7, 106), (8, 107), (10, 175)])) (CTree.leaf (Node.branch 3 [(1, 18), (2, 19), (5, 20), (6, 51), (7, 97), (8, 98), (9, 99), (10, 176)]))) (CTree.node 1 (CTree.leaf (Node.win 31 544 801 343606820864)) (CTree.leaf (Node.win 1054 737 1099512300320 412443738117)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1054 673 1099512300320 481045774341)) (CTree.leaf (Node.win 1046 809 1099512283424 562650152965))) (CTree.node 1 (CTree.leaf (Node.win 1046 809 1099512284192 562650152965)) (CTree.node 1 (CTree.leaf (Node.win 1110 809 1099545839136 562650152965)) (CTree.leaf (Node.win 1174 809 1100049155872 562650152965)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1046 809 1099512285728 562650152965)) (CTree.leaf (Node.branch 2 [(0, 124), (1, 181), (4, 182), (5, 157), (6, 183), (7, 184), (9, 160), (10, 185)]))) (CTree.node 1 (CTree.leaf (Node.win 30 1569 82720 687204204549)) (CTree.leaf (Node.win 24 707 212992 68836917345)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1052 707 2199023928064 68836917345)) (CTree.leaf (Node.win 1048 707 3298535555072 68836917345))) (CTree.node 1 (CTree.leaf (Node.win 31 1568 801 6184762343424)) (CTree.node 1 (CTree.leaf (Node.win 1116 515 6597103993600 68719476737)) (CTree.leaf (Node.win 1364 523 6614283847680 68719476785))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1042 557 1099512283200 137448391429)) (CTree.leaf (Node.win 1116 546 6597103993600 68720525392))) (CTree.node 1 (CTree.leaf (Node.win 1116 643 6597103993600 68719476849)) (CTree.leaf (Node.win 1298 557 1116692152448 137448391429)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1116 514 6597103993600 68719476880)) (CTree.leaf (Node.branch 1 [(0, 192), (3, 193), (4, 194), (5, 195), (7, 196), (8, 197), (9, 198), (10, 137)]))) (CTree.node 1 (CTree.leaf (Node.win 1180 579 7697118937856 68719476833)) (CTree.node 1 (CTree.leaf (Node.win 1106 557 1099529060448 137448391429)) (CTree.leaf (Node.win 1428 587 7714298791936 68769808481)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1180 610 7697118937856 68804411488)) (CTree.leaf (Node.win 1180 578 7697118937856 68870471776))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 200), (1, 201), (3, 202), (4, 151), (5, 203), (8, 153), (9, 204), (10, 155)])) (CTree.leaf (Node.win 1304 707 8808978595840 68836917345)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 31 1536 801 10582799417344)) (CTree.leaf (Node.branch 10 [(2, 189), (3, 190), (4, 128), (5, 191), (6, 199), (7, 205), (8, 206), (9, 207)]))) (CTree.node 1 (CTree.leaf (Node.win 92 1569 33964800 687204204549)) (CTree.node 1 (CTree.leaf (Node.win 156 1569 537346816 687204204549)) (CTree.leaf (Node.branch 4 [(1, 187), (2, 118), (3, 188), (5, 208), (6, 209), (7, 210), (8, 123), (9, 208)]))))))))) (CTree.node 35 (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 0), (3, 1), (4, 177), (5, 178), (6, 179), (7, 180), (8, 186), (10, 211)])) (CTree.leaf (Node.win 1234 557 1099898159200 137448391429))) (CTree.node 1 (CTree.leaf (Node.win 1234 557 1100703465568 137448391429)) (CTree.leaf (Node.win 29 738 770 70180143200)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 25 738 3 70180143200)) (CTree.leaf (Node.win 17 738 4 70180143200))) (CTree.node 1 (CTree.leaf (Node.win 217 774 922746886 73014446112)) (CTree.leaf (Node.win 19 772 1 146028890112))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 19 804 1 158923229184)) (CTree.leaf (Node.win 19 836 1 163242313728))) (CTree.node 1 (CTree.leaf (Node.win 19 900 1 168040597504)) (CTree.leaf (Node.win 19 772 1 176093661184)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 217 1798 922746886 1211180779552)) (CTree.leaf (Node.branch 8 [(0, 102), (1, 218), (2, 219), (5, 220), (6, 221), (7, 222), (9, 223), (10, 224)]))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 24), (1, 218), (2, 25), (5, 26), (6, 27), (7, 28), (9, 29), (10, 224)])) (CTree.node 1 (CTree.leaf (Node.win 93 546 33555206 68720525392)) (CTree.leaf (Node.win 93 674 33555206 70062702704))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 93 514 33555206 68719476880)) (CTree.leaf (Node.win 93 1538 33555206 1168231104672))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 225), (3, 226), (4, 194), (5, 227), (7, 228), (8, 197), (9, 229), (10, 230)])) (CTree.leaf (Node.win 153 774 805306375 73014446112)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 219 772 922746977 146028890112)) (CTree.leaf (Node.win 219 804 922746977 158923229184))) (CTree.node 1 (CTree.leaf (Node.win 153 838 805306375 94522837024)) (CTree.node 1 (CTree.leaf (Node.win 83 900 97 168040597504)) (CTree.leaf (Node.win 83 900 16777313 168040597504)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 83 900 67108961 168040597504)) (CTree.leaf (Node.win 115 900 84934753 168040597504))) (CTree.node 1 (CTree.leaf (Node.win 157 578 536871687 68870471776)) (CTree.leaf (Node.win 1107 900 167772257 168040597504)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 236), (1, 237), (3, 74), (4, 238), (5, 239), (8, 153), (9, 240), (10, 241)])) (CTree.leaf (Node.win 219 772 922746977 176093661184))) (CTree.node 1 (CTree.leaf (Node.win 153 1798 805306375 1211180779552)) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 102), (1, 232), (2, 233), (5, 234), (6, 235), (7, 242), (9, 243), (10, 244)])) (CTree.leaf (Node.win 281 738 12884901896 70180143200)))))))) (CTree.node 18 (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1266 525 1100972949600 137438954249)) (CTree.leaf (Node.win 1041 738 10 70180143200))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 215), (3, 216), (4, 217), (6, 231), (7, 245), (8, 246), (9, 247), (10, 248)])) (CTree.leaf (Node.win 1234 557 1101240336480 137448391429)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1490 557 1118957076576 137448391429)) (CTree.leaf (Node.win 49 706 5 71252836448))) (CTree.node 1 (CTree.leaf (Node.win 61 706 2097925 71252836448)) (CTree.node 1 (CTree.leaf (Node.win 57 706 3145733 71252836448)) (CTree.leaf (Node.win 49 706 4194309 71252836448)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 249 774 929038341 73014446112)) (CTree.leaf (Node.win 19 836 65 163242313728))) (CTree.node 1 (CTree.leaf (Node.win 51 836 1048657 163242313728)) (CTree.leaf (Node.win 155 836 805306481 163242313728)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1298 621 1116692152448 137478800133)) (CTree.leaf (Node.win 1043 836 161 163242313728))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 221), (3, 27), (4, 257), (5, 258), (7, 259), (8, 260), (9, 47), (10, 261)])) (CTree.node 1 (CTree.leaf (Node.win 19 900 65 168040597504)) (CTree.leaf (Node.win 51 900 1048657 168040597504))))))) (CTree.node 9 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 125 642 39846661 71135395952)) (CTree.leaf (Node.win 125 898 39846661 101200167040))) (CTree.node 1 (CTree.leaf (Node.win 1043 900 161 168040597504)) (CTree.leaf (Node.branch 1 [(0, 222), (3, 28), (4, 263), (5, 264), (7, 265), (8, 266), (9, 47), (10, 267)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 249 1798 929038341 1211180779552)) (CTree.leaf (Node.branch 8 [(0, 102), (1, 256), (2, 233), (5, 234), (6, 262), (7, 268), (9, 243), (10, 269)]))) (CTree.node 1 (CTree.leaf (Node.win 185 774 812646405 73014446112)) (CTree.node 1 (CTree.leaf (Node.win 185 838 812646405 94522837024)) (CTree.leaf (Node.win 1362 685 1116826370144 137983165189)))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 189 578 544211717 68870471776)) (CTree.leaf (Node.branch 6 [(0, 236), (1, 237), (3, 74), (4, 238), (5, 239), (8, 273), (9, 274), (10, 241)]))) (CTree.node 1 (CTree.leaf (Node.win 185 1798 812646405 1211180779552)) (CTree.leaf (Node.branch 8 [(0, 102), (1, 271), (2, 233), (5, 234), (6, 272), (7, 275), (9, 243), (10, 276)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 313 706 12893290501 71252836448)) (CTree.leaf (Node.win 1073 706 10485765 71252836448))) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 252), (2, 253), (3, 254), (4, 255), (6, 270), (7, 277), (8, 278), (10, 279)])) (CTree.node 1 (CTree.leaf (Node.win 1234 557 1102314078304 137448391429)) (CTree.leaf (Node.branch 7 [(0, 212), (1, 213), (4, 214), (5, 249), (6, 250), (8, 251), (9, 280), (10, 281)]))))))))))

private lemma proofDAG_ok : checkDAG baseN 11 4 9 proofDAG 13 [] 282 = true := by
  decide +kernel

private lemma baseN_len : ∀ v < 11, (baseN.getD v []).length ≤ 2 := by
  decide

end PEqualNP.Outside.L_lib_28838

theorem PEqualNP.Outside.L_lib_28838 :
    let N : List (List ℕ) := [[1, 5], [2, 6], [3, 8], [0, 4], [0, 10], [1, 9], [2, 7], [2, 3], [3, 4], [1, 2], [0, 1]]
    ∀ M : List (List ℕ), M.length = 11 →
      (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28838.checkDAG_sound (by omega) (by omega) PEqualNP.Outside.L_lib_28838.baseN_len hM 13 [] 282 (by simp) PEqualNP.Outside.L_lib_28838.proofDAG_ok
