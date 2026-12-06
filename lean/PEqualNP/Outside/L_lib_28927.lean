import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28927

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
  CTree.node 58 (CTree.node 29 (CTree.node 14 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 57 774 5373955 45079976747072)) (CTree.node 1 (CTree.leaf (Node.win 56 263 106037248 65)) (CTree.leaf (Node.win 48 263 139460608 65)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 249 774 7722893315 45079976747072)) (CTree.leaf (Node.win 185 774 240254979 45079976747072))) (CTree.node 1 (CTree.leaf (Node.win 226 285 41909485760 2228227)) (CTree.leaf (Node.win 234 261 110628995264 2))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 234 277 110628995264 2097156)) (CTree.node 1 (CTree.leaf (Node.win 37 970 67108869 45190572179648)) (CTree.leaf (Node.win 38 449 33555520 7516192774)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 46 449 33590336 7516192774)) (CTree.leaf (Node.win 54 449 35655744 7516192774))) (CTree.node 1 (CTree.leaf (Node.win 38 449 33559616 7516192774)) (CTree.leaf (Node.win 100 259 2214598656 1)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 164 259 68786592768 1)) (CTree.node 1 (CTree.leaf (Node.win 550 449 35184405652544 7516192774)) (CTree.leaf (Node.branch 2 [(1, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (9, 15)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 42 325 33587296 2147483654)) (CTree.leaf (Node.win 50 325 38797440 2147483654))) (CTree.node 1 (CTree.leaf (Node.win 34 285 33554592 2228227)) (CTree.leaf (Node.win 170 325 103112802528 2147483654))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 61 770 69337091 45079976739072)) (CTree.leaf (Node.win 546 285 35184405643552 2228227))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 16), (3, 17), (4, 18), (5, 19), (7, 20), (8, 21), (9, 22)])) (CTree.leaf (Node.win 38 385 33555520 7)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 46 385 33590336 7)) (CTree.leaf (Node.win 54 385 35655744 7))) (CTree.node 1 (CTree.leaf (Node.win 38 385 33559616 7)) (CTree.leaf (Node.win 102 385 2181044288 7))))))) (CTree.node 14 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 164 323 68786592768 193)) (CTree.node 1 (CTree.leaf (Node.win 98 285 1107296448 2228227)) (CTree.leaf (Node.win 106 385 3254812864 7)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 114 385 4333764800 7)) (CTree.leaf (Node.win 98 285 5402263744 2228227))) (CTree.node 1 (CTree.leaf (Node.win 61 834 69337091 45088566673600)) (CTree.leaf (Node.win 610 285 35194069319872 2228227))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 29), (1, 30), (3, 31), (4, 32), (5, 33), (8, 34), (9, 35)])) (CTree.node 1 (CTree.leaf (Node.win 550 385 35184405652544 7)) (CTree.leaf (Node.branch 2 [(1, 24), (3, 25), (4, 26), (5, 27), (6, 28), (7, 36), (9, 37)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 234 257 110628995264 8)) (CTree.leaf (Node.win 234 769 110628995264 9))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(2, 6), (4, 7), (5, 8), (6, 23), (7, 38), (8, 39), (9, 40)])) (CTree.leaf (Node.win 242 265 144993943744 3)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 242 269 144993943744 65539)) (CTree.node 1 (CTree.leaf (Node.win 38 281 33555520 131075)) (CTree.leaf (Node.win 60 451 69340160 7516192961)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 52 451 69210112 7516192961)) (CTree.leaf (Node.win 38 281 33559616 131075))) (CTree.node 1 (CTree.leaf (Node.win 102 281 2181044288 131075)) (CTree.leaf (Node.win 166 281 68753038400 131075))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 550 281 35184405652544 131075)) (CTree.leaf (Node.branch 2 [(1, 44), (3, 45), (4, 46), (5, 47), (6, 48), (7, 49), (9, 50)]))) (CTree.node 1 (CTree.leaf (Node.win 45 978 67272707 45224932933824)) (CTree.leaf (Node.win 38 281 33555520 3276803)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 38 281 33559616 3276803)) (CTree.leaf (Node.win 102 281 2181044288 3276803))) (CTree.node 1 (CTree.leaf (Node.win 166 281 68753038400 3276803)) (CTree.leaf (Node.win 550 281 35184405652544 3276803)))))))) (CTree.node 29 (CTree.node 14 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 53), (3, 45), (4, 46), (5, 54), (6, 55), (7, 56), (9, 57)])) (CTree.node 1 (CTree.leaf (Node.win 45 978 67272707 45224938176704)) (CTree.leaf (Node.win 45 978 67272707 45224939225280)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 45 978 67272707 45224940273856)) (CTree.leaf (Node.win 45 978 67272707 45224941322432))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 51), (1, 52), (3, 58), (6, 59), (7, 60), (8, 61), (9, 62)])) (CTree.leaf (Node.win 38 457 33555520 7516389379))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 60 259 69340160 1)) (CTree.node 1 (CTree.leaf (Node.win 54 457 35655744 7516389379)) (CTree.leaf (Node.win 38 457 33559616 7516389379)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 550 457 35184405652544 7516389379)) (CTree.leaf (Node.branch 2 [(1, 64), (3, 65), (4, 66), (5, 67), (6, 13), (7, 14), (9, 68)]))) (CTree.node 1 (CTree.leaf (Node.win 42 261 33587296 2)) (CTree.leaf (Node.win 42 277 33587296 2097156)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 37 778 67108869 45079976771680)) (CTree.node 1 (CTree.leaf (Node.win 42 385 33587296 7)) (CTree.leaf (Node.win 42 257 33587296 8)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 42 769 33587296 9)) (CTree.leaf (Node.branch 0 [(2, 70), (4, 71), (5, 72), (6, 17), (7, 73), (8, 74), (9, 75)]))) (CTree.node 1 (CTree.leaf (Node.win 50 333 38797440 2147680259)) (CTree.leaf (Node.win 178 333 137477751008 2147680259))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 69), (3, 76), (4, 77), (5, 19), (7, 78), (8, 21), (9, 22)])) (CTree.leaf (Node.win 38 393 33555520 229379))) (CTree.node 1 (CTree.leaf (Node.win 54 393 35655744 229379)) (CTree.leaf (Node.win 38 393 33559616 229379)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 102 393 2181044288 229379)) (CTree.leaf (Node.win 164 331 68786592768 3221258433))) (CTree.node 1 (CTree.leaf (Node.win 114 393 4333764800 229379)) (CTree.leaf (Node.branch 6 [(0, 29), (1, 30), (3, 84), (4, 85), (5, 33), (8, 34), (9, 35)]))))))) (CTree.node 15 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 550 393 35184405652544 229379)) (CTree.node 1 (CTree.leaf (Node.branch 2 [(1, 80), (3, 45), (4, 81), (5, 82), (6, 83), (7, 86), (9, 87)])) (CTree.leaf (Node.win 242 265 144993943744 262147)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 242 777 144993943744 294915)) (CTree.leaf (Node.branch 3 [(0, 42), (2, 43), (5, 63), (6, 79), (7, 88), (8, 89), (9, 90)]))) (CTree.node 1 (CTree.leaf (Node.win 226 285 179348439232 2228227)) (CTree.leaf (Node.win 226 285 213708177600 2228227))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 61 962 69337091 45362370838720)) (CTree.leaf (Node.win 738 285 35501159481536 2228227))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(1, 5), (3, 41), (4, 91), (5, 92), (6, 93), (8, 94), (9, 95)])) (CTree.leaf (Node.win 569 262 307363843 1099511636032)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 227 260 7549747393 2199023263744)) (CTree.leaf (Node.win 227 284 7549747393 3298537119744))) (CTree.node 1 (CTree.leaf (Node.win 227 276 7549747393 4398048616448)) (CTree.leaf (Node.win 227 772 7549747393 80264348835840)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 227 796 7549747393 115448723152896)) (CTree.node 1 (CTree.leaf (Node.win 227 788 7549747393 150633095110656)) (CTree.leaf (Node.win 544 263 175922162434048 65)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 760 263 211217135304704 65)) (CTree.leaf (Node.win 696 263 246393991200768 65))) (CTree.node 1 (CTree.leaf (Node.win 39 768 33554497 291370581360640)) (CTree.leaf (Node.branch 9 [(2, 101), (3, 102), (4, 103), (5, 104), (6, 105), (7, 106), (8, 107)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 752 263 211251494912000 65)) (CTree.leaf (Node.win 688 263 246428350808064 65))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(2, 101), (3, 102), (4, 103), (5, 104), (6, 109), (7, 110), (8, 107)])) (CTree.leaf (Node.branch 7 [(1, 5), (3, 108), (4, 111), (5, 92), (6, 93), (8, 94), (9, 95)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 569 324 307363843 6599217258496)) (CTree.leaf (Node.win 569 388 307363843 7765300879360))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 97), (2, 98), (3, 99), (4, 100), (5, 112), (6, 113), (7, 114)])) (CTree.leaf (Node.branch 5 [(0, 0), (3, 1), (4, 2), (6, 3), (7, 4), (8, 96), (9, 115)]))))))))

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 5 8 proofDAG 7 [] 116 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28927

theorem PEqualNP.Outside.L_lib_28927 :
    let N : List (List ℕ) := [[1, 3], [2, 6], [0, 8], [1, 4], [2, 5], [1, 2], [2, 7], [0, 2], [0, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28927.checkDAG_sound (by omega) (by omega) hM 7 [] 116 (by simp) PEqualNP.Outside.L_lib_28927.proofDAG_ok
