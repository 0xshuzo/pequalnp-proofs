import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28814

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

private def baseN : List (List ℕ) := [[1, 7], [2, 8], [3, 9], [4, 5], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [3, 4], [5, 6]]

private def proofDAG : CTree :=
  CTree.node 98 (CTree.node 49 (CTree.node 24 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1748 299 6872518756608 12884922497)) (CTree.node 1 (CTree.leaf (Node.win 252 259 593838848 129)) (CTree.leaf (Node.win 189 258 537215751 4294967424)))) (CTree.node 1 (CTree.leaf (Node.win 173 1362 536892167 6614267068544)) (CTree.node 1 (CTree.leaf (Node.win 1244 291 6597657641728 21474836609)) (CTree.leaf (Node.win 189 322 537215751 25786581120))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1687 360 275147000097 12941545472)) (CTree.node 1 (CTree.leaf (Node.win 1686 360 1374658627872 12941545472)) (CTree.leaf (Node.win 1686 360 2474170255648 12941545472)))) (CTree.node 1 (CTree.leaf (Node.win 647 376 268437793 12941869056)) (CTree.node 1 (CTree.leaf (Node.win 646 376 68987914528 12941869056)) (CTree.leaf (Node.win 646 376 137707391264 12941869056)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 679 1304 343865821473 3311420456960)) (CTree.node 1 (CTree.leaf (Node.win 711 1304 412585298209 3311420456960)) (CTree.leaf (Node.win 646 376 481304774944 12941869056)))) (CTree.node 1 (CTree.leaf (Node.win 131 380 268435457 8646902528)) (CTree.node 1 (CTree.leaf (Node.win 187 772 268779569 558345750784)) (CTree.leaf (Node.win 179 772 268763201 558345750784))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 163 1308 268435537 3307125490432)) (CTree.node 1 (CTree.leaf (Node.win 195 1308 268435553 3307125490432)) (CTree.leaf (Node.win 130 380 268435568 8646902528)))) (CTree.node 1 (CTree.leaf (Node.win 135 376 268435489 12941869056)) (CTree.node 1 (CTree.leaf (Node.win 134 376 268435744 12941869056)) (CTree.leaf (Node.win 129 382 7 8613348128))))))) (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 185 772 805650439 558345750784)) (CTree.node 1 (CTree.leaf (Node.win 177 772 1074069511 558345750784)) (CTree.leaf (Node.win 161 1308 1342177287 3307125490432)))) (CTree.node 1 (CTree.leaf (Node.win 193 1308 1610612743 3307125490432)) (CTree.node 1 (CTree.leaf (Node.win 1237 298 6597607293959 12885971072)) (CTree.leaf (Node.win 651 308 206426865809 8592360448))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1239 296 6597338858529 12888068096)) (CTree.node 1 (CTree.leaf (Node.win 651 308 206426865809 8594457600)) (CTree.leaf (Node.win 180 267 544539648 12884902017)))) (CTree.node 1 (CTree.leaf (Node.win 1239 296 6597338858529 12893310976)) (CTree.node 1 (CTree.leaf (Node.win 1239 808 6597338858529 219052789760)) (CTree.leaf (Node.win 651 1332 206426865809 5506158887936)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 5 [(1, 28), (2, 29), (3, 30), (4, 31), (7, 32), (8, 33), (9, 34), (10, 35)])) (CTree.node 1 (CTree.leaf (Node.win 181 266 537199623 12884906112)) (CTree.leaf (Node.win 691 268 275146670225 8589943552)))) (CTree.node 1 (CTree.leaf (Node.win 183 328 268764193 12935258112)) (CTree.node 1 (CTree.leaf (Node.win 650 309 206426894480 8590263298)) (CTree.leaf (Node.win 1238 297 6597355635744 12884922371))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 650 309 206426894480 8590263300)) (CTree.node 1 (CTree.leaf (Node.win 1238 297 6597355635744 12884922373)) (CTree.leaf (Node.win 650 373 206426894480 8590263302)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1238 297 6597355635744 12884922376)) (CTree.leaf (Node.win 1238 809 6597355635744 219043352585))) (CTree.node 1 (CTree.leaf (Node.win 650 1333 206426894480 5506148402186)) (CTree.leaf (Node.branch 0 [(2, 40), (3, 41), (4, 42), (5, 43), (6, 44), (8, 45), (9, 46), (10, 47)])))))))) (CTree.node 24 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 183 264 268764193 12884934656)) (CTree.node 1 (CTree.leaf (Node.win 183 776 268764193 219043368960)) (CTree.leaf (Node.win 183 1288 268764193 3311419826176)))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 36), (1, 37), (2, 38), (6, 39), (7, 48), (8, 49), (9, 50), (10, 51)])) (CTree.node 1 (CTree.leaf (Node.win 681 1366 208574369799 6605677134880)) (CTree.leaf (Node.win 1209 772 3301219581959 558345750784))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 23), (3, 24), (4, 25), (5, 26), (6, 27), (8, 52), (9, 53), (10, 54)])) (CTree.node 1 (CTree.leaf (Node.win 167 1304 268436769 3311420456960)) (CTree.leaf (Node.win 199 1304 268437025 3311420456960)))) (CTree.node 1 (CTree.leaf (Node.win 134 376 268437280 12941869056)) (CTree.node 1 (CTree.leaf (Node.win 699 260 206427209873 8589936640)) (CTree.leaf (Node.win 663 360 275146344737 12941545472)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 662 360 275146410272 12941545472)) (CTree.node 1 (CTree.leaf (Node.win 662 360 275146475808 12941545472)) (CTree.leaf (Node.win 1191 280 5497826576929 12885114880)))) (CTree.node 1 (CTree.leaf (Node.win 1191 344 5497826576929 12935643136)) (CTree.node 1 (CTree.leaf (Node.win 662 360 275146803488 12941545472)) (CTree.leaf (Node.win 1191 280 5497826576929 12885442560))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 662 360 275146934560 12941545472)) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 60), (1, 61), (2, 62), (3, 63), (6, 64), (7, 65), (8, 66), (9, 67)])) (CTree.leaf (Node.branch 2 [(0, 21), (1, 22), (4, 55), (5, 56), (6, 57), (7, 58), (8, 59), (10, 68)])))) (CTree.node 1 (CTree.leaf (Node.win 1211 772 3298803663009 558345750784)) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 15), (3, 16), (4, 17), (5, 18), (6, 19), (7, 20), (9, 69), (10, 70)])) (CTree.leaf (Node.win 1703 280 6185021344033 12885114880))))))) (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1703 344 6185021344033 12935643136)) (CTree.node 1 (CTree.leaf (Node.win 1703 280 6185021344033 12885442560)) (CTree.leaf (Node.branch 4 [(0, 60), (1, 61), (2, 62), (3, 72), (6, 73), (7, 65), (8, 74), (9, 67)])))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 9), (1, 10), (2, 11), (5, 12), (6, 13), (7, 14), (8, 71), (10, 75)])) (CTree.node 1 (CTree.leaf (Node.win 1686 360 4673193511200 12941545472)) (CTree.leaf (Node.win 1686 360 7971728394528 12941545472))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 679 1368 343865821473 6610005671936)) (CTree.node 1 (CTree.leaf (Node.win 711 1304 412585298209 8808978595840)) (CTree.leaf (Node.win 163 1372 268435537 6605710705408)))) (CTree.node 1 (CTree.leaf (Node.win 195 1308 268435553 8804683629312)) (CTree.node 1 (CTree.leaf (Node.win 683 1300 206426886289 8804683613184)) (CTree.leaf (Node.win 167 1368 268436769 6610005671936)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 199 1304 268437025 8808978595840)) (CTree.node 1 (CTree.leaf (Node.win 699 1284 206427209873 8804682959360)) (CTree.leaf (Node.branch 2 [(0, 21), (1, 22), (4, 83), (5, 84), (6, 85), (7, 58), (8, 59), (10, 86)])))) (CTree.node 1 (CTree.leaf (Node.win 1187 772 5497826574497 558345750784)) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 15), (3, 16), (4, 17), (5, 81), (6, 82), (7, 20), (9, 87), (10, 88)])) (CTree.leaf (Node.branch 9 [(0, 9), (1, 10), (2, 11), (5, 79), (6, 80), (7, 14), (8, 89), (10, 75)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1686 360 10170751650080 12941545472)) (CTree.node 1 (CTree.leaf (Node.branch 10 [(0, 6), (1, 7), (2, 8), (3, 76), (4, 77), (7, 78), (8, 90), (9, 91)])) (CTree.leaf (Node.win 173 1874 536892167 6910619811968)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 189 1346 537215751 6640036216960)) (CTree.leaf (Node.branch 8 [(0, 1), (1, 2), (4, 3), (5, 4), (6, 5), (7, 92), (9, 93), (10, 94)]))) (CTree.node 1 (CTree.leaf (Node.win 1748 299 6872552311040 12884922497)) (CTree.leaf (Node.win 252 259 627393280 129))))))))) (CTree.node 49 (CTree.node 24 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 143 352 268436257 21565014016)) (CTree.node 1 (CTree.leaf (Node.win 142 352 268440352 21565014016)) (CTree.leaf (Node.win 142 352 268444448 21565014016)))) (CTree.node 1 (CTree.leaf (Node.win 693 330 275415107847 12901703808)) (CTree.node 1 (CTree.leaf (Node.win 142 352 268464928 21565014016)) (CTree.leaf (Node.win 695 264 275146672417 12884934656))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 654 352 206426903328 21565014016)) (CTree.node 1 (CTree.leaf (Node.win 693 1354 275415107847 6609971486848)) (CTree.leaf (Node.branch 3 [(0, 98), (1, 99), (2, 100), (6, 101), (7, 102), (8, 103), (9, 104), (10, 105)])))) (CTree.node 1 (CTree.leaf (Node.win 1687 360 275147000097 12975099904)) (CTree.node 1 (CTree.leaf (Node.win 1686 360 1374658627872 12975099904)) (CTree.leaf (Node.win 1686 360 2474170255648 12975099904)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 647 376 268437793 12975423488)) (CTree.node 1 (CTree.leaf (Node.win 646 376 68987914528 12975423488)) (CTree.leaf (Node.win 646 376 137707391264 12975423488)))) (CTree.node 1 (CTree.leaf (Node.win 646 376 481304774944 12975423488)) (CTree.node 1 (CTree.leaf (Node.win 131 380 268435457 8680456960)) (CTree.leaf (Node.win 130 380 268435568 8680456960))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 135 376 268435489 12975423488)) (CTree.node 1 (CTree.leaf (Node.win 134 376 268435744 12975423488)) (CTree.leaf (Node.win 651 372 206426865809 8680440832)))) (CTree.node 1 (CTree.leaf (Node.win 650 372 206426869904 8680440832)) (CTree.node 1 (CTree.leaf (Node.win 181 330 537199623 12901703808)) (CTree.leaf (Node.win 650 372 206426894480 8680440832))))))) (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 118), (1, 119), (2, 38), (6, 120), (7, 121), (8, 49), (9, 50), (10, 51)])) (CTree.node 1 (CTree.leaf (Node.win 134 376 268437280 12975423488)) (CTree.leaf (Node.win 651 1380 206426865809 5506238253568)))) (CTree.node 1 (CTree.leaf (Node.win 650 1380 206426869904 5506238253568)) (CTree.node 1 (CTree.leaf (Node.win 650 1380 206426894480 5506238253568)) (CTree.leaf (Node.win 1191 776 5497826576929 219043368960))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 695 1288 275146672417 3311419826176)) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 124), (1, 125), (2, 38), (6, 101), (7, 126), (8, 103), (9, 127), (10, 128)])) (CTree.leaf (Node.branch 2 [(0, 116), (1, 117), (4, 122), (5, 56), (6, 57), (7, 123), (8, 59), (10, 129)])))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 114), (3, 16), (4, 17), (5, 18), (6, 19), (7, 115), (9, 130), (10, 70)])) (CTree.node 1 (CTree.leaf (Node.win 663 360 275146344737 12975099904)) (CTree.leaf (Node.win 662 360 275146410272 12975099904)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 662 360 275146475808 12975099904)) (CTree.node 1 (CTree.leaf (Node.win 1701 346 6185289779463 12902088832)) (CTree.leaf (Node.win 662 360 275146803488 12975099904)))) (CTree.node 1 (CTree.leaf (Node.win 662 360 275146934560 12975099904)) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 132), (1, 133), (2, 134), (3, 72), (6, 135), (7, 136), (8, 74), (9, 137)])) (CTree.leaf (Node.branch 9 [(0, 110), (1, 111), (2, 112), (5, 12), (6, 13), (7, 113), (8, 131), (10, 138)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1686 360 4673193511200 12975099904)) (CTree.node 1 (CTree.leaf (Node.win 1686 360 7971728394528 12975099904)) (CTree.leaf (Node.win 679 1304 343865821473 8808978595840)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 163 1308 268435537 8804683629312)) (CTree.leaf (Node.win 167 1304 268436769 8808978595840))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 116), (1, 117), (4, 83), (5, 144), (6, 85), (7, 123), (8, 59), (10, 86)])) (CTree.leaf (Node.branch 1 [(0, 114), (3, 16), (4, 17), (5, 143), (6, 82), (7, 115), (9, 145), (10, 88)])))))))) (CTree.node 24 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 110), (1, 111), (2, 112), (5, 142), (6, 80), (7, 113), (8, 146), (10, 138)])) (CTree.node 1 (CTree.leaf (Node.win 1686 360 10170751650080 12975099904)) (CTree.leaf (Node.branch 10 [(0, 107), (1, 108), (2, 109), (3, 139), (4, 140), (7, 141), (8, 147), (9, 148)])))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 97), (1, 2), (4, 3), (5, 106), (6, 5), (7, 149), (9, 93), (10, 94)])) (CTree.node 1 (CTree.leaf (Node.win 1748 299 6872602642688 12884922497)) (CTree.leaf (Node.win 1687 360 275147000097 13025431552))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1686 360 1374658627872 13025431552)) (CTree.node 1 (CTree.leaf (Node.win 1686 360 2474170255648 13025431552)) (CTree.leaf (Node.win 1180 259 3299072426752 129)))) (CTree.node 1 (CTree.leaf (Node.win 175 1360 268456737 6614384508928)) (CTree.node 1 (CTree.leaf (Node.win 1182 352 3298803991328 21615345664)) (CTree.leaf (Node.win 191 320 268780321 25904021504)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 647 376 268437793 13025755136)) (CTree.node 1 (CTree.leaf (Node.win 646 376 68987914528 13025755136)) (CTree.leaf (Node.win 646 376 137707391264 13025755136)))) (CTree.node 1 (CTree.leaf (Node.win 646 376 481304774944 13025755136)) (CTree.node 1 (CTree.leaf (Node.win 131 380 268435457 8730788608)) (CTree.leaf (Node.win 130 380 268435568 8730788608))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 135 376 268435489 13025755136)) (CTree.node 1 (CTree.leaf (Node.win 134 376 268435744 13025755136)) (CTree.leaf (Node.win 683 1364 206426886289 6605794575360)))) (CTree.node 1 (CTree.leaf (Node.win 134 376 268437280 13025755136)) (CTree.node 1 (CTree.leaf (Node.win 699 1348 206427209873 6605793921536)) (CTree.leaf (Node.branch 2 [(0, 165), (1, 166), (4, 167), (5, 56), (6, 57), (7, 168), (8, 59), (10, 169)]))))))) (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 163), (3, 16), (4, 17), (5, 18), (6, 19), (7, 164), (9, 170), (10, 70)])) (CTree.node 1 (CTree.leaf (Node.win 663 360 275146344737 13025431552)) (CTree.leaf (Node.win 662 360 275146410272 13025431552)))) (CTree.node 1 (CTree.leaf (Node.win 662 360 275146475808 13025431552)) (CTree.node 1 (CTree.leaf (Node.win 1703 344 6185021344033 13019529216)) (CTree.leaf (Node.win 662 360 275146803488 13025431552))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 662 360 275146934560 13025431552)) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 172), (1, 173), (2, 174), (3, 72), (6, 175), (7, 176), (8, 74), (9, 177)])) (CTree.leaf (Node.branch 9 [(0, 159), (1, 160), (2, 161), (5, 12), (6, 13), (7, 162), (8, 171), (10, 178)])))) (CTree.node 1 (CTree.leaf (Node.win 175 1872 268456737 6910737252352)) (CTree.node 1 (CTree.leaf (Node.win 191 1344 268780321 6640153657344)) (CTree.leaf (Node.branch 8 [(0, 155), (1, 2), (4, 156), (5, 157), (6, 158), (7, 179), (9, 180), (10, 181)])))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1686 360 4673193511200 13025431552)) (CTree.node 1 (CTree.leaf (Node.win 1686 360 7971728394528 13025431552)) (CTree.leaf (Node.win 679 1368 343865821473 6610089558016)))) (CTree.node 1 (CTree.leaf (Node.win 163 1372 268435537 6605794591488)) (CTree.node 1 (CTree.leaf (Node.win 167 1368 268436769 6610089558016)) (CTree.leaf (Node.branch 2 [(0, 165), (1, 166), (4, 167), (5, 187), (6, 85), (7, 168), (8, 59), (10, 169)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 163), (3, 16), (4, 17), (5, 186), (6, 82), (7, 164), (9, 188), (10, 88)])) (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 159), (1, 160), (2, 161), (5, 185), (6, 80), (7, 162), (8, 189), (10, 178)])) (CTree.leaf (Node.win 1686 360 10170751650080 13025431552)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 10 [(0, 152), (1, 153), (2, 154), (3, 182), (4, 183), (7, 184), (8, 190), (9, 191)])) (CTree.leaf (Node.win 1748 299 6872636197120 12884922497))) (CTree.node 1 (CTree.leaf (Node.win 1748 299 6872652974336 12884922497)) (CTree.leaf (Node.branch 6 [(2, 0), (3, 95), (4, 96), (5, 150), (7, 151), (8, 192), (9, 193), (10, 194)])))))))))

private lemma proofDAG_ok : checkDAG baseN 11 7 8 proofDAG 11 [] 195 = true := by
  decide +kernel

private lemma baseN_len : ∀ v < 11, (baseN.getD v []).length ≤ 2 := by
  decide

end PEqualNP.Outside.L_lib_28814

theorem PEqualNP.Outside.L_lib_28814 :
    let N : List (List ℕ) := [[1, 7], [2, 8], [3, 9], [4, 5], [5, 10], [0, 6], [0, 1], [1, 2], [2, 3], [3, 4], [5, 6]]
    ∀ M : List (List ℕ), M.length = 11 →
      (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28814.checkDAG_sound (by omega) (by omega) PEqualNP.Outside.L_lib_28814.baseN_len hM 11 [] 195 (by simp) PEqualNP.Outside.L_lib_28814.proofDAG_ok
