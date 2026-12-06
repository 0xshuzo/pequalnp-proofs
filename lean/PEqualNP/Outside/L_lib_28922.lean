import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28922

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

private def baseN : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]

private def proofDAG : CTree :=
  CTree.node 58 (CTree.node 29 (CTree.node 14 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 29 194 2228227 41875931328)) (CTree.node 1 (CTree.leaf (Node.win 21 202 2097154 110595440832)) (CTree.leaf (Node.win 21 202 2097156 110595440832)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 53 202 69206021 110595440832)) (CTree.leaf (Node.win 790 193 45079978844224 7516192774))) (CTree.node 1 (CTree.leaf (Node.win 790 129 45079978844224 7)) (CTree.leaf (Node.win 277 202 2097160 110595440832))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 533 202 2097161 110595440832)) (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 1), (4, 2), (5, 3), (6, 4), (7, 5), (8, 6), (9, 7)])) (CTree.leaf (Node.win 788 195 80264350932992 7516192961)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 796 195 115448723152896 7516192961)) (CTree.leaf (Node.win 788 195 150633095110656 7516192961))) (CTree.node 1 (CTree.leaf (Node.win 820 195 185817534308352 7516192961)) (CTree.leaf (Node.win 852 131 221003986771968 1)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 852 139 221003986771968 32865)) (CTree.node 1 (CTree.leaf (Node.win 50 964 38797440 221072704151552)) (CTree.leaf (Node.win 852 163 221003986771968 33554593)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 852 131 221003986771968 225)) (CTree.leaf (Node.win 22 137 2098240 3))) (CTree.node 1 (CTree.leaf (Node.win 818 141 45080015536384 65539)) (CTree.leaf (Node.win 22 169 2098240 163843))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 22 169 2098240 100827139)) (CTree.leaf (Node.win 48 135 139460608 65))) (CTree.node 1 (CTree.leaf (Node.win 22 233 2098240 7717683203)) (CTree.leaf (Node.win 22 169 2098240 235044867)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 22 425 2098240 268599299)) (CTree.leaf (Node.win 22 681 2098240 302153731))) (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 20), (3, 21), (4, 22), (6, 23), (7, 24), (8, 25), (9, 26)])) (CTree.leaf (Node.win 22 201 2098240 7516389379))))))) (CTree.node 14 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 22 137 2098240 229379)) (CTree.node 1 (CTree.leaf (Node.win 22 393 2098240 262147)) (CTree.leaf (Node.win 22 649 2098240 294915)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 18), (2, 19), (5, 27), (6, 28), (7, 29), (8, 30), (9, 31)])) (CTree.leaf (Node.win 28 195 2231296 7516192961))) (CTree.node 1 (CTree.leaf (Node.win 20 195 2101248 7516192961)) (CTree.leaf (Node.win 52 195 69211136 7516192961))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 84 387 2149586944 257)) (CTree.node 1 (CTree.leaf (Node.win 307 132 38797569 68719483904)) (CTree.leaf (Node.win 596 387 211108382123008 257)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 32), (3, 33), (4, 34), (5, 35), (6, 36), (7, 37), (9, 38)])) (CTree.leaf (Node.win 278 137 1099513733184 3))) (CTree.node 1 (CTree.leaf (Node.win 562 141 35184410886432 65539)) (CTree.leaf (Node.win 278 169 1099513733184 163843)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 278 169 1099513733184 100827139)) (CTree.node 1 (CTree.leaf (Node.win 278 233 1099513733184 7717683203)) (CTree.leaf (Node.win 278 169 1099513733184 235044867)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 84 643 2149586944 289)) (CTree.leaf (Node.win 563 132 38797601 68719483904))) (CTree.node 1 (CTree.leaf (Node.win 534 425 35184374195264 268599299)) (CTree.leaf (Node.branch 2 [(1, 25), (3, 33), (4, 34), (5, 35), (6, 46), (7, 47), (9, 48)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 278 681 1099513733184 302153731)) (CTree.leaf (Node.branch 5 [(0, 42), (3, 43), (4, 22), (6, 44), (7, 45), (8, 49), (9, 50)]))) (CTree.node 1 (CTree.leaf (Node.win 278 201 1099513733184 7516389379)) (CTree.leaf (Node.win 278 137 1099513733184 229379)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 562 393 35184410886432 262147)) (CTree.leaf (Node.win 278 649 1099513733184 294915))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 40), (2, 41), (5, 51), (6, 52), (7, 53), (8, 54), (9, 55)])) (CTree.leaf (Node.win 276 195 2199025360896 7516192961)))))))) (CTree.node 29 (CTree.node 14 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 284 195 3298537119744 7516192961)) (CTree.node 1 (CTree.leaf (Node.win 276 195 4398048616448 7516192961)) (CTree.leaf (Node.win 308 195 5497627353088 7516192961)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 340 643 6599219355648 289)) (CTree.leaf (Node.win 563 388 38797601 7765300879360))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 56), (2, 57), (3, 58), (4, 59), (5, 60), (6, 61), (7, 62)])) (CTree.leaf (Node.branch 1 [(0, 13), (3, 14), (4, 15), (5, 16), (7, 17), (8, 39), (9, 63)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 115 900 38797505 256254928756736)) (CTree.node 1 (CTree.leaf (Node.win 114 900 1112539328 256254928756736)) (CTree.leaf (Node.win 122 900 3260055744 256254928756736)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 114 900 4333764800 256254928756736)) (CTree.leaf (Node.win 114 900 5407506624 256254928756736))) (CTree.node 1 (CTree.leaf (Node.win 882 141 45088605470912 65539)) (CTree.leaf (Node.branch 3 [(0, 18), (2, 70), (5, 27), (6, 28), (7, 29), (8, 30), (9, 31)])))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 84 131 2149586944 1)) (CTree.node 1 (CTree.leaf (Node.win 84 139 2149586944 32865)) (CTree.leaf (Node.win 50 196 38797440 70866966528)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 84 163 2149586944 33554593)) (CTree.leaf (Node.win 84 131 2149586944 225))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 72), (3, 73), (4, 74), (5, 75), (7, 76), (8, 36), (9, 46)])) (CTree.leaf (Node.win 371 132 8628732097 68719483904))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 371 644 8628732097 246359324107776)) (CTree.leaf (Node.branch 2 [(1, 71), (3, 33), (4, 34), (5, 35), (6, 77), (7, 78), (9, 79)]))) (CTree.node 1 (CTree.leaf (Node.win 790 137 45079978844224 3)) (CTree.leaf (Node.win 626 141 35194074562752 65539)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 25 902 131075 45148696223808)) (CTree.leaf (Node.win 594 173 35194036814016 67272707))) (CTree.node 1 (CTree.leaf (Node.win 24 135 3276800 65)) (CTree.leaf (Node.win 594 173 35194042056896 67272707))))))) (CTree.node 14 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 790 169 45079978844224 163843)) (CTree.node 1 (CTree.leaf (Node.win 790 169 45079978844224 100827139)) (CTree.leaf (Node.win 790 233 45079978844224 7717683203)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 790 169 45079978844224 235044867)) (CTree.leaf (Node.win 84 425 2149586944 268599299))) (CTree.node 1 (CTree.leaf (Node.win 627 132 9702473921 68719483904)) (CTree.leaf (Node.branch 2 [(1, 25), (3, 33), (4, 34), (5, 35), (6, 91), (7, 92), (9, 48)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 340 681 6599219355648 302153731)) (CTree.node 1 (CTree.leaf (Node.win 627 388 9702473921 7765300879360)) (CTree.leaf (Node.branch 8 [(1, 50), (2, 57), (3, 58), (4, 59), (5, 60), (6, 94), (7, 95)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 87), (3, 88), (4, 22), (6, 89), (7, 90), (8, 93), (9, 96)])) (CTree.leaf (Node.win 850 173 45089648804032 67272707))) (CTree.node 1 (CTree.leaf (Node.win 594 173 35194045202624 67272707)) (CTree.leaf (Node.branch 4 [(0, 83), (1, 84), (3, 85), (6, 86), (7, 97), (8, 98), (9, 99)])))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 790 201 45079978844224 7516389379)) (CTree.node 1 (CTree.leaf (Node.win 790 137 45079978844224 229379)) (CTree.leaf (Node.win 626 393 35194074562752 262147)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 310 649 5497593798720 294915)) (CTree.leaf (Node.win 340 649 6599219355648 294915))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 55), (2, 57), (3, 58), (4, 59), (5, 104), (6, 105), (7, 95)])) (CTree.leaf (Node.branch 3 [(0, 81), (2, 82), (5, 100), (6, 101), (7, 102), (8, 103), (9, 106)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 65), (1, 66), (3, 67), (4, 68), (5, 69), (8, 80), (9, 107)])) (CTree.leaf (Node.win 788 195 291370583465984 7516192961))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(2, 9), (3, 10), (4, 11), (5, 12), (6, 64), (7, 108), (8, 109)])) (CTree.leaf (Node.win 29 226 2228227 179348439232)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 23 192 2097217 213674622976)) (CTree.leaf (Node.win 29 962 2228227 45362370838720))) (CTree.node 1 (CTree.leaf (Node.win 29 706 2228227 35501125927104)) (CTree.leaf (Node.branch 7 [(1, 0), (3, 8), (4, 110), (5, 111), (6, 112), (8, 113), (9, 114)]))))))))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 4 7 proofDAG 9 [] 115 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28922

theorem PEqualNP.Outside.L_lib_28922 :
    let N : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28922.checkDAG_sound (by omega) (by omega) hM 9 [] 115 (by simp) PEqualNP.Outside.L_lib_28922.proofDAG_ok
