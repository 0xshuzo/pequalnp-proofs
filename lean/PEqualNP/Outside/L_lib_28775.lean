import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28775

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

private def baseN : List (List ℕ) := [[1, 7], [3, 8], [4, 6], [2, 9], [6, 10], [0, 1], [0, 5], [1, 3], [2, 3], [2, 4], [5, 6]]

private def proofDAG : CTree :=
  CTree.node 105 (CTree.node 52 (CTree.node 26 (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1563 100 274878599217 85984768)) (CTree.node 1 (CTree.leaf (Node.win 1562 100 1374390226992 85984768)) (CTree.leaf (Node.win 539 100 274877943857 85984768)))) (CTree.node 1 (CTree.leaf (Node.win 538 100 274878009392 85984768)) (CTree.node 1 (CTree.leaf (Node.win 28 193 140288 7)) (CTree.leaf (Node.win 1594 197 5772437786672 536872455))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 523 116 36913 86115328)) (CTree.node 1 (CTree.leaf (Node.win 522 213 68719513648 1073873927)) (CTree.leaf (Node.win 520 343 206158467072 8590066817)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 554 213 343598469168 1073873927)) (CTree.leaf (Node.win 28 323 140288 129))) (CTree.node 1 (CTree.leaf (Node.win 28 323 140288 4294967425)) (CTree.leaf (Node.win 141 370 805314567 17265197184)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 14 209 8496 1074135047)) (CTree.node 1 (CTree.leaf (Node.win 12 339 8960 17180262529)) (CTree.leaf (Node.win 46 209 1058096 1074135047)))) (CTree.node 1 (CTree.leaf (Node.win 140 339 805316352 17180262529)) (CTree.node 1 (CTree.leaf (Node.win 268 209 8589944832 1074135047)) (CTree.leaf (Node.win 524 339 137438963968 17180262529))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1036 339 2199023266304 17180262529)) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 12), (1, 13), (3, 14), (5, 15), (7, 16), (8, 17), (9, 18), (10, 19)])) (CTree.leaf (Node.win 28 355 140288 21474836609)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 28 323 140288 25769803905)) (CTree.leaf (Node.win 28 451 140288 30333206657))) (CTree.node 1 (CTree.leaf (Node.win 28 835 140288 450971566209)) (CTree.leaf (Node.win 28 1379 140288 5540507811969))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 10), (1, 11), (4, 20), (5, 21), (6, 22), (7, 23), (9, 24), (10, 25)])) (CTree.node 1 (CTree.leaf (Node.win 650 116 481304809520 86115328)) (CTree.leaf (Node.win 776 213 562640752640 1073873927)))) (CTree.node 1 (CTree.leaf (Node.win 1578 213 6184753991728 1073873927)) (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 6), (1, 7), (3, 8), (5, 9), (6, 26), (7, 27), (8, 28), (10, 29)])) (CTree.leaf (Node.win 28 225 140288 1342177287))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 28 193 140288 1610612743)) (CTree.node 1 (CTree.leaf (Node.win 1594 453 5772437786672 10737419783)) (CTree.leaf (Node.win 28 705 140288 2415919111)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 522 116 68719513648 86115328)) (CTree.leaf (Node.win 28 737 140288 346013302791))) (CTree.node 1 (CTree.leaf (Node.win 28 705 140288 414732779527)) (CTree.leaf (Node.win 28 705 140288 483452256263)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 776 116 562640752640 86115328)) (CTree.node 1 (CTree.leaf (Node.win 28 1761 140288 6187168825351)) (CTree.leaf (Node.branch 9 [(0, 34), (1, 35), (3, 8), (5, 36), (6, 37), (7, 38), (8, 39), (10, 40)])))) (CTree.node 1 (CTree.leaf (Node.win 28 1249 140288 5500242493447)) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 4), (2, 5), (4, 30), (5, 31), (6, 32), (8, 33), (9, 41), (10, 42)])) (CTree.leaf (Node.win 536 327 274878140416 8589936257))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 62 193 1385520 7)) (CTree.node 1 (CTree.leaf (Node.win 570 197 274879320112 536872455)) (CTree.leaf (Node.win 523 116 36913 86311936)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 522 241 68719513648 1074069511)) (CTree.leaf (Node.win 520 375 206158467072 8590263425))) (CTree.node 1 (CTree.leaf (Node.win 554 209 343598469168 1074135047)) (CTree.leaf (Node.win 60 323 2434048 129)))))))) (CTree.node 26 (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 60 323 2434048 4294967425)) (CTree.node 1 (CTree.leaf (Node.win 141 370 805314567 17265131648)) (CTree.leaf (Node.win 14 241 8496 1074069511)))) (CTree.node 1 (CTree.leaf (Node.win 12 371 8960 17180196993)) (CTree.node 1 (CTree.leaf (Node.win 140 371 805316352 17180196993)) (CTree.leaf (Node.win 268 241 8589944832 1074069511))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 524 371 137438963968 17180196993)) (CTree.node 1 (CTree.leaf (Node.win 1036 371 2199023266304 17180196993)) (CTree.leaf (Node.branch 2 [(0, 53), (1, 54), (3, 55), (5, 15), (7, 56), (8, 57), (9, 58), (10, 59)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1052 355 2199023920128 21474836609)) (CTree.leaf (Node.win 60 323 2434048 25769803905))) (CTree.node 1 (CTree.leaf (Node.win 60 451 2434048 30333206657)) (CTree.leaf (Node.win 60 835 2434048 450971566209)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 60 1347 2434048 6640019439745)) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 51), (1, 52), (4, 60), (5, 61), (6, 62), (7, 63), (9, 64), (10, 65)])) (CTree.leaf (Node.win 650 116 481304809520 86311936)))) (CTree.node 1 (CTree.leaf (Node.win 776 241 562640752640 1074069511)) (CTree.node 1 (CTree.leaf (Node.win 1578 209 6184753991728 1074135047)) (CTree.leaf (Node.branch 9 [(0, 47), (1, 48), (3, 49), (5, 50), (6, 66), (7, 67), (8, 68), (10, 69)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1052 225 2199023920128 1342177287)) (CTree.node 1 (CTree.leaf (Node.win 62 193 1385520 1610612743)) (CTree.leaf (Node.win 570 453 274879320112 10737419783)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 62 705 1385520 2415919111)) (CTree.leaf (Node.win 522 116 68719513648 86311936))) (CTree.node 1 (CTree.leaf (Node.win 1052 737 2199023920128 346013302791)) (CTree.leaf (Node.win 62 705 1385520 414732779527))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 62 705 1385520 483452256263)) (CTree.node 1 (CTree.leaf (Node.win 776 116 562640752640 86311936)) (CTree.leaf (Node.win 62 1729 1385520 7286680453127)))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 74), (1, 75), (3, 49), (5, 76), (6, 77), (7, 78), (8, 79), (10, 80)])) (CTree.node 1 (CTree.leaf (Node.win 62 1217 1385520 6599754121223)) (CTree.leaf (Node.branch 7 [(0, 45), (2, 46), (4, 70), (5, 71), (6, 72), (8, 73), (9, 81), (10, 82)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 666 100 275146838064 85984768)) (CTree.node 1 (CTree.leaf (Node.win 792 100 287763369984 85984768)) (CTree.leaf (Node.win 536 327 274878533632 8589936257)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 2), (1, 3), (2, 43), (3, 44), (5, 83), (7, 84), (8, 85), (9, 86)])) (CTree.leaf (Node.win 1560 327 3573413482496 8589936257))) (CTree.node 1 (CTree.leaf (Node.win 1560 327 4672925110272 8589936257)) (CTree.leaf (Node.win 1690 100 7971728429104 85984768)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1816 100 9083856523264 85984768)) (CTree.node 1 (CTree.leaf (Node.win 1560 327 10170483249152 8589936257)) (CTree.leaf (Node.branch 10 [(0, 0), (1, 1), (2, 87), (3, 88), (4, 89), (7, 90), (8, 91), (9, 92)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1592 327 5772439883776 8589936257)) (CTree.leaf (Node.win 1592 327 5772440932352 8589936257))) (CTree.node 1 (CTree.leaf (Node.win 1055 96 664625 90177536)) (CTree.leaf (Node.win 1054 96 1099512292400 90177536))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1052 96 2199023920128 90177536)) (CTree.node 1 (CTree.leaf (Node.win 1052 96 3298535547904 90177536)) (CTree.leaf (Node.win 1052 96 4398047175680 90177536)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1182 96 7696850494512 90177536)) (CTree.leaf (Node.win 1308 96 8804683621376 90177536))) (CTree.node 1 (CTree.leaf (Node.win 1564 96 10033044268032 90177536)) (CTree.leaf (Node.branch 10 [(0, 96), (1, 97), (2, 98), (3, 99), (4, 100), (7, 101), (8, 102), (9, 103)]))))))))) (CTree.node 52 (CTree.node 26 (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1720 327 5773249384448 8589936257)) (CTree.node 1 (CTree.leaf (Node.win 1563 356 274878599217 8682210816)) (CTree.leaf (Node.win 1562 356 1374390226992 8682210816)))) (CTree.node 1 (CTree.leaf (Node.win 1052 67 2199023920128 1)) (CTree.node 1 (CTree.leaf (Node.win 1848 71 5785330028544 1569)) (CTree.leaf (Node.win 141 114 805314567 85327936))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 14 193 8496 7)) (CTree.node 1 (CTree.leaf (Node.win 14 225 8496 1342177287)) (CTree.leaf (Node.win 14 193 8496 1610612743)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 721 8496 277294219271)) (CTree.leaf (Node.win 14 1249 8496 5500242493447))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 111), (2, 5), (4, 13), (5, 112), (6, 113), (8, 33), (9, 114), (10, 115)])) (CTree.leaf (Node.win 12 83 8960 393281)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 300 83 8598332672 393281)) (CTree.node 1 (CTree.leaf (Node.win 140 83 805316352 393281)) (CTree.leaf (Node.win 268 83 8589944832 393281)))) (CTree.node 1 (CTree.leaf (Node.win 524 83 137438963968 393281)) (CTree.node 1 (CTree.leaf (Node.win 1036 83 2199023266304 393281)) (CTree.leaf (Node.branch 2 [(0, 110), (1, 116), (3, 117), (5, 118), (7, 119), (8, 120), (9, 121), (10, 122)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1052 99 2199023920128 81)) (CTree.node 1 (CTree.leaf (Node.win 1052 67 2199023920128 97)) (CTree.leaf (Node.win 1052 195 2199023920128 268435569)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 11 372 49 8682603520)) (CTree.leaf (Node.win 10 372 4144 8682603520))) (CTree.node 1 (CTree.leaf (Node.win 1336 583 5510452101120 137438955153)) (CTree.leaf (Node.win 296 599 12893310976 137439347857))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 141 626 805314567 274963234960)) (CTree.node 1 (CTree.leaf (Node.win 12 595 8960 274878300305)) (CTree.leaf (Node.win 300 595 8598332672 274878300305)))) (CTree.node 1 (CTree.leaf (Node.win 140 595 805316352 274878300305)) (CTree.node 1 (CTree.leaf (Node.win 268 595 8589944832 274878300305)) (CTree.leaf (Node.win 1052 193 2199023920128 7))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 524 209 137438963968 1074135047)) (CTree.node 1 (CTree.leaf (Node.win 1052 193 2199023920128 1610612743)) (CTree.leaf (Node.win 1052 323 2199023920128 129)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1052 323 2199023920128 4294967425)) (CTree.leaf (Node.win 1052 323 2199023920128 25769803905))) (CTree.node 1 (CTree.leaf (Node.win 1052 451 2199023920128 30333206657)) (CTree.leaf (Node.win 1052 835 2199023920128 38654705793)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1052 835 2199023920128 107374182529)) (CTree.node 1 (CTree.leaf (Node.win 520 343 206158467072 8590328961)) (CTree.leaf (Node.win 1052 867 2199023920128 382252089473)))) (CTree.node 1 (CTree.leaf (Node.win 1052 835 2199023920128 450971566209)) (CTree.node 1 (CTree.leaf (Node.win 1052 963 2199023920128 519959478401)) (CTree.leaf (Node.win 1052 835 2199023920128 588410519681))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 31 1888 9265 6223499886592)) (CTree.node 1 (CTree.leaf (Node.win 30 1761 74800 6187168825351)) (CTree.leaf (Node.win 28 1891 140288 6223407612033)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 28 1891 205824 6223407612033)) (CTree.leaf (Node.win 158 1888 268903472 6223499886592))) (CTree.node 1 (CTree.leaf (Node.win 284 1635 8590468096 6184752906385)) (CTree.leaf (Node.branch 4 [(0, 150), (1, 151), (2, 152), (3, 153), (5, 80), (7, 154), (8, 155), (9, 86)])))))))) (CTree.node 26 (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 143), (1, 144), (3, 145), (5, 146), (6, 147), (7, 148), (8, 149), (10, 156)])) (CTree.node 1 (CTree.leaf (Node.win 524 1379 137438963968 5540507811969)) (CTree.leaf (Node.branch 8 [(0, 139), (1, 140), (4, 18), (5, 61), (6, 141), (7, 142), (9, 157), (10, 158)])))) (CTree.node 1 (CTree.leaf (Node.win 524 1249 137438963968 5500242493447)) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 136), (2, 5), (4, 137), (5, 71), (6, 138), (8, 33), (9, 159), (10, 160)])) (CTree.leaf (Node.win 1036 595 2199023266304 274878300305))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 131), (1, 116), (3, 132), (5, 133), (7, 134), (8, 135), (9, 161), (10, 162)])) (CTree.node 1 (CTree.leaf (Node.win 138 372 268464176 8682603520)) (CTree.leaf (Node.win 264 599 12884934656 137439347857)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1320 599 5510451470336 137439347857)) (CTree.leaf (Node.branch 3 [(0, 127), (1, 128), (4, 129), (5, 130), (6, 163), (7, 164), (8, 165), (10, 166)]))) (CTree.node 1 (CTree.leaf (Node.win 157 1122 805315591 5497643073696)) (CTree.leaf (Node.win 538 356 274878009392 8682210816)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 28 1123 140288 5497558139041)) (CTree.node 1 (CTree.leaf (Node.win 28 1123 205824 5497558139041)) (CTree.leaf (Node.win 316 1091 8598660096 6597069766817)))) (CTree.node 1 (CTree.leaf (Node.win 156 1123 805774336 5497558139041)) (CTree.node 1 (CTree.leaf (Node.win 284 1123 8590468096 5497558139041)) (CTree.leaf (Node.win 540 1123 137439552512 5497558139041))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 168), (1, 169), (2, 170), (3, 171), (5, 172), (7, 173), (8, 174), (9, 175)])) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 108), (2, 109), (4, 123), (5, 124), (6, 125), (7, 126), (9, 167), (10, 176)])) (CTree.leaf (Node.win 1690 356 7971728429104 8682210816)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1340 67 5506157126656 1)) (CTree.leaf (Node.win 1324 83 5506156472832 393281))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 110), (1, 116), (3, 117), (5, 118), (7, 119), (8, 120), (9, 121), (10, 180)])) (CTree.leaf (Node.win 1308 99 8804683621376 81))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1340 67 5506157126656 97)) (CTree.node 1 (CTree.leaf (Node.win 1340 195 5506157126656 268435569)) (CTree.leaf (Node.win 1086 193 5497559852080 7)))) (CTree.node 1 (CTree.leaf (Node.win 1308 225 8804683621376 1342177287)) (CTree.node 1 (CTree.leaf (Node.win 1086 193 5497559852080 1610612743)) (CTree.leaf (Node.win 524 323 137438963968 129))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 524 323 137438963968 4294967425)) (CTree.node 1 (CTree.leaf (Node.win 524 355 137438963968 21474836609)) (CTree.leaf (Node.win 524 323 137438963968 25769803905)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 524 451 137438963968 30333206657)) (CTree.leaf (Node.win 1086 705 5497559852080 2415919111))) (CTree.node 1 (CTree.leaf (Node.win 1340 579 5506157126656 68719476881)) (CTree.leaf (Node.win 1308 611 8804683621376 343597383825)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1086 705 5497559852080 414732779527)) (CTree.node 1 (CTree.leaf (Node.win 1086 705 5497559852080 483452256263)) (CTree.leaf (Node.win 1086 961 5497559852080 590826438663)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 193), (1, 194), (3, 145), (5, 195), (6, 196), (7, 197), (8, 198), (10, 156)])) (CTree.leaf (Node.branch 8 [(0, 188), (1, 189), (4, 18), (5, 190), (6, 191), (7, 192), (9, 199), (10, 158)]))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 185), (2, 5), (4, 137), (5, 186), (6, 187), (8, 33), (9, 200), (10, 160)])) (CTree.leaf (Node.win 1324 595 5506156472832 274878300305))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 131), (1, 116), (3, 132), (5, 133), (7, 134), (8, 135), (9, 201), (10, 202)])) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 127), (1, 128), (4, 129), (5, 130), (6, 203), (7, 164), (8, 165), (10, 166)])) (CTree.leaf (Node.branch 1 [(0, 179), (2, 109), (4, 181), (5, 182), (6, 183), (7, 184), (9, 204), (10, 176)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 10 [(0, 106), (1, 107), (2, 177), (3, 88), (4, 89), (7, 178), (8, 205), (9, 92)])) (CTree.leaf (Node.win 1592 327 5772446175232 8589936257))) (CTree.node 1 (CTree.leaf (Node.win 1592 327 5772447223808 8589936257)) (CTree.leaf (Node.branch 5 [(2, 93), (3, 94), (4, 95), (6, 104), (7, 105), (8, 206), (9, 207), (10, 208)])))))))))

private lemma proofDAG_ok : checkDAG baseN 11 3 6 proofDAG 11 [] 209 = true := by
  decide +kernel

private lemma baseN_len : ∀ v < 11, (baseN.getD v []).length ≤ 2 := by
  decide

end PEqualNP.Outside.L_lib_28775

theorem PEqualNP.Outside.L_lib_28775 :
    let N : List (List ℕ) := [[1, 7], [3, 8], [4, 6], [2, 9], [6, 10], [0, 1], [0, 5], [1, 3], [2, 3], [2, 4], [5, 6]]
    ∀ M : List (List ℕ), M.length = 11 →
      (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28775.checkDAG_sound (by omega) (by omega) PEqualNP.Outside.L_lib_28775.baseN_len hM 11 [] 209 (by simp) PEqualNP.Outside.L_lib_28775.proofDAG_ok
