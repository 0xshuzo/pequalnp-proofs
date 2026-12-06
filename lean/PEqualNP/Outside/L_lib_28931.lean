import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28931

private inductive Node where
  | win (maskA maskB packP packQ : ℕ)
  | branch (v : ℕ) (children : List (ℕ × ℕ))

private inductive CTree where
  | leaf (val : Node)
  | node (sz : ℕ) (l r : CTree)

private def CTree.get : CTree → ℕ → Node
  | CTree.leaf v, _ => v
  | CTree.node sz l r, i => if i < sz then l.get i else r.get (i - sz)

private def nextOf (pack u : ℕ) : ℕ := (pack >>> (5 * u)) &&& 31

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
        decide (v < n) && decide ((N.getD v []).length ≤ 2) &&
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
      obtain ⟨⟨hv_lt, hv_len⟩, hall⟩ := hchk
      have hcardN : (N.getD v []).toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) hv_len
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

private def baseN : List (List ℕ) := [[1, 5], [2, 8], [0, 4], [0, 2], [0, 9], [1, 6], [2, 7], [1, 2], [2, 3], [0, 1]]

private def dagChunk0 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 233 534 7717519365 35184381530176)) (CTree.leaf (Node.win 233 534 110796734469 35184381530176))) (CTree.node 1 (CTree.leaf (Node.win 267 532 3298534883585 70368753618944)) (CTree.leaf (Node.win 14 241 66624 145156472837)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 12 241 68608 145156472837)) (CTree.leaf (Node.win 108 275 2348880896 257))) (CTree.node 1 (CTree.leaf (Node.win 13 786 2 36283893154048)) (CTree.leaf (Node.win 13 786 2 39582428037376))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 818 2 40681973219584)) (CTree.leaf (Node.win 13 978 2 41823327224064))) (CTree.node 1 (CTree.leaf (Node.win 13 914 2 42915322659072)) (CTree.leaf (Node.win 13 786 2 45079986176256)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 5), (1, 6), (4, 7), (5, 8), (6, 9), (7, 10), (9, 11)])) (CTree.leaf (Node.win 9 534 3 35184381530176))) (CTree.node 1 (CTree.leaf (Node.win 46 17 33625152 4)) (CTree.leaf (Node.win 46 209 33625152 144955146246)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 46 145 33625152 137438953479)) (CTree.leaf (Node.win 265 534 3298534883336 35184381530176))) (CTree.node 1 (CTree.leaf (Node.win 46 529 33625152 9)) (CTree.leaf (Node.branch 0 [(2, 12), (3, 13), (4, 14), (6, 15), (7, 16), (8, 17), (9, 18)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 41 534 5 35184381530176)) (CTree.leaf (Node.win 76 275 2147555328 257))) (CTree.node 1 (CTree.leaf (Node.win 45 786 67108869 36283893154048)) (CTree.leaf (Node.win 45 786 67108869 39582428037376))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 76 307 2147555328 5497591693569)) (CTree.leaf (Node.win 45 978 67108869 41823327224064))) (CTree.node 1 (CTree.leaf (Node.win 45 914 67108869 42915322659072)) (CTree.leaf (Node.win 45 786 67108869 45079986176256)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 21), (1, 22), (4, 23), (5, 24), (6, 25), (7, 26), (9, 27)])) (CTree.leaf (Node.win 41 534 100663301 35184381530176))) (CTree.node 1 (CTree.leaf (Node.win 76 49 2147555328 134217733)) (CTree.leaf (Node.win 76 177 2147555328 137673834501))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 297 534 3298803318789 35184381530176)) (CTree.leaf (Node.win 76 561 2147555328 301989893))) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 20), (2, 28), (3, 29), (4, 30), (7, 31), (8, 32), (9, 33)])) (CTree.leaf (Node.win 105 534 201326597 35184381530176)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 140 275 68719549440 257)) (CTree.leaf (Node.win 109 786 2348810245 36283893154048))) (CTree.node 1 (CTree.leaf (Node.win 109 786 2348810245 39582428037376)) (CTree.leaf (Node.win 140 307 68719549440 5497591693569))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 140 339 68719549440 6598143508737)) (CTree.leaf (Node.win 109 914 2348810245 42915322659072))) (CTree.node 1 (CTree.leaf (Node.win 109 786 2348810245 45079986176256)) (CTree.leaf (Node.branch 8 [(0, 36), (1, 37), (4, 38), (5, 39), (6, 40), (7, 41), (9, 42)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 105 534 3422552069 35184381530176)) (CTree.leaf (Node.win 142 113 34359811136 4496293893))) (CTree.node 1 (CTree.leaf (Node.win 105 534 5570035717 35184381530176)) (CTree.leaf (Node.win 361 534 3307326144517 35184381530176)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 142 625 34359811136 9865003013)) (CTree.leaf (Node.branch 6 [(0, 35), (1, 43), (3, 44), (4, 45), (5, 46), (8, 47), (9, 48)]))) (CTree.node 1 (CTree.leaf (Node.win 268 241 2199023329280 145156472837)) (CTree.leaf (Node.win 526 241 35184372163648 145156472837)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 3), (3, 4), (5, 19), (6, 34), (7, 49), (8, 50), (9, 51)])) (CTree.leaf (Node.win 15 528 65 140737497792512))) (CTree.node 1 (CTree.leaf (Node.win 15 752 65 176067026354176)) (CTree.leaf (Node.win 15 720 65 211251197116416))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 15 656 65 246428053012480)) (CTree.leaf (Node.win 11 788 1 283674009407488))) (CTree.node 1 (CTree.leaf (Node.win 11 788 97 283674009407488)) (CTree.leaf (Node.win 109 530 2348810245 35184381526144)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 43 788 33554593 283674009407488)) (CTree.leaf (Node.win 203 788 41875931329 283674009407488))) (CTree.node 1 (CTree.leaf (Node.win 139 788 34359738593 283674009407488)) (CTree.leaf (Node.win 109 530 2348810245 35184381526304)))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 57), (3, 58), (4, 59), (5, 60), (6, 61), (7, 62), (9, 63)])) (CTree.leaf (Node.branch 9 [(2, 2), (3, 52), (4, 53), (5, 54), (6, 55), (7, 56), (8, 64)]))) (CTree.node 1 (CTree.leaf (Node.win 233 534 179516211205 35184381530176)) (CTree.leaf (Node.win 233 534 213875949573 35184381530176)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 489 534 3581130309637 35184381530176)) (CTree.leaf (Node.win 745 22 316955164677 1052736))) (CTree.node 1 (CTree.leaf (Node.win 267 20 3298534883585 2101248)) (CTree.leaf (Node.win 266 117 3298534916352 2348810245))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 753 66624 316955164677)) (CTree.leaf (Node.win 12 275 68608 257))) (CTree.node 1 (CTree.leaf (Node.win 268 753 2199023329280 316955164677)) (CTree.leaf (Node.win 524 275 105553116341248 257)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 72), (3, 73), (5, 5), (6, 21), (7, 36), (8, 74), (9, 75)])) (CTree.leaf (Node.win 12 307 68608 5497591693569))) (CTree.node 1 (CTree.leaf (Node.win 77 818 2147483654 40681973219584)) (CTree.leaf (Node.win 141 818 68719476743 40681973219584)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 8), (3, 13), (4, 14), (6, 78), (7, 79), (8, 17), (9, 18)])) (CTree.leaf (Node.win 524 307 105553116341248 5497591693569))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 72), (3, 77), (5, 80), (6, 24), (7, 39), (8, 74), (9, 81)])) (CTree.leaf (Node.win 12 339 68608 6598143508737)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 850 2 41782525034752)) (CTree.leaf (Node.win 46 721 33625152 316753838086))) (CTree.node 1 (CTree.leaf (Node.win 141 850 68719476743 41782525034752)) (CTree.leaf (Node.branch 0 [(2, 84), (3, 13), (4, 14), (6, 85), (7, 86), (8, 17), (9, 18)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 45 850 67108869 41782525034752)) (CTree.leaf (Node.win 78 49 1073813568 134217733))) (CTree.node 1 (CTree.leaf (Node.win 173 850 68954357765 41782525034752)) (CTree.leaf (Node.win 78 561 1073813568 301989893)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 20), (2, 88), (3, 29), (4, 89), (7, 90), (8, 32), (9, 91)])) (CTree.leaf (Node.win 524 339 105553116341248 6598143508737))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 72), (3, 83), (5, 87), (6, 92), (7, 40), (8, 74), (9, 93)])) (CTree.leaf (Node.branch 8 [(0, 76), (1, 37), (4, 38), (5, 82), (6, 94), (7, 41), (9, 42)]))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14 113 66624 4496293893)) (CTree.leaf (Node.win 12 113 68608 4496293893))) (CTree.node 1 (CTree.leaf (Node.win 13 850 2 41785746260224)) (CTree.leaf (Node.branch 8 [(0, 5), (1, 6), (4, 7), (5, 8), (6, 98), (7, 10), (9, 11)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 46 81 33625152 4294967302)) (CTree.leaf (Node.win 46 657 33625152 309237645319))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 99), (3, 13), (4, 14), (6, 100), (7, 101), (8, 17), (9, 18)])) (CTree.leaf (Node.win 45 850 67108869 41785746260224))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 21), (1, 22), (4, 23), (5, 24), (6, 103), (7, 26), (9, 27)])) (CTree.leaf (Node.win 76 689 2147555328 309472526341))) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 20), (2, 104), (3, 29), (4, 30), (7, 105), (8, 32), (9, 33)])) (CTree.leaf (Node.win 268 113 2199023329280 4496293893)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 526 113 35184372163648 4496293893)) (CTree.leaf (Node.branch 2 [(1, 96), (3, 97), (5, 102), (6, 106), (7, 45), (8, 107), (9, 108)]))) (CTree.node 1 (CTree.leaf (Node.win 12 753 68608 316955164677)) (CTree.leaf (Node.branch 0 [(2, 12), (3, 13), (4, 14), (6, 85), (7, 101), (8, 17), (9, 18)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 20), (2, 28), (3, 29), (4, 30), (7, 105), (8, 32), (9, 33)])) (CTree.leaf (Node.win 524 467 105553116341248 6638945698049))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 75), (1, 37), (4, 38), (5, 81), (6, 113), (7, 41), (9, 42)])) (CTree.leaf (Node.branch 2 [(1, 72), (3, 110), (5, 111), (6, 112), (7, 48), (8, 74), (9, 114)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 35), (1, 95), (3, 44), (4, 109), (5, 46), (8, 47), (9, 115)])) (CTree.leaf (Node.win 744 23 105870071595008 65))) (CTree.node 1 (CTree.leaf (Node.win 712 23 105869870301184 65)) (CTree.leaf (Node.win 394 117 3332894851328 2348810245))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 264 23 3298535145472 65)) (CTree.leaf (Node.win 778 117 38482907267328 2348810245))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(1, 71), (4, 116), (5, 117), (6, 118), (7, 119), (8, 120), (9, 121)])) (CTree.leaf (Node.win 15 752 65 176238825046016)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 15 720 65 211422995808256)) (CTree.leaf (Node.win 15 656 65 246599851704320))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(2, 2), (3, 122), (4, 53), (5, 123), (6, 124), (7, 125), (8, 64)])) (CTree.leaf (Node.win 267 116 3298534883585 2354057216))))))))

private def dagChunk1 : CTree :=
  CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 267 84 3298534883585 2153779200)) (CTree.leaf (Node.win 267 148 3298534883585 68726820864))) (CTree.node 1 (CTree.leaf (Node.win 745 276 316955164677 2199031648256)) (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 69), (2, 70), (3, 126), (5, 127), (6, 128), (7, 129), (8, 130)])) (CTree.leaf (Node.branch 7 [(0, 0), (3, 1), (4, 65), (5, 66), (6, 67), (8, 68), (9, 131)]))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (dagChunk1)

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 3 4 proofDAG 10 [] 132 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28931

theorem PEqualNP.Outside.L_lib_28931 :
    let N : List (List ℕ) := [[1, 5], [2, 8], [0, 4], [0, 2], [0, 9], [1, 6], [2, 7], [1, 2], [2, 3], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28931.checkDAG_sound (by omega) (by omega) hM 10 [] 132 (by simp) PEqualNP.Outside.L_lib_28931.proofDAG_ok
