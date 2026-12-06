import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28820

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

private def baseN : List (List ℕ) := [[3, 6], [2, 4], [3, 8], [1, 5], [0, 2], [1, 2], [2, 7], [2, 3], [3, 9], [1, 10], [3, 11], [1, 3]]

private def proofDAG : CTree :=
  CTree.node 135 (CTree.node 67 (CTree.node 33 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 193 46 117440518 1053472)) (CTree.leaf (Node.win 211 44 385876038 2118400))) (CTree.node 1 (CTree.leaf (Node.win 209 46 1191182342 1053472)) (CTree.leaf (Node.win 65 46 6 1053472)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 83 44 16777286 2118400)) (CTree.leaf (Node.win 19 44 65 2118400))) (CTree.node 1 (CTree.leaf (Node.win 9 806 3 107375233056)) (CTree.leaf (Node.win 13 50 8962 1114176))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3845 58 12820477380610 1249344)) (CTree.leaf (Node.win 13 50 8962 1376320))) (CTree.node 1 (CTree.leaf (Node.win 13 242 8962 1461059648)) (CTree.leaf (Node.win 13 178 8962 1343684672)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 818 8962 107375755328)) (CTree.leaf (Node.win 13 562 8962 68721115200))) (CTree.node 1 (CTree.leaf (Node.win 13 3122 8962 29686815653952)) (CTree.leaf (Node.win 13 2098 8962 17592187813952)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 7), (3, 8), (5, 9), (6, 10), (7, 11), (8, 12), (9, 13), (10, 14), (11, 15)])) (CTree.leaf (Node.win 25 806 16387 107375233056))) (CTree.node 1 (CTree.leaf (Node.win 73 806 50356227 107375233056)) (CTree.leaf (Node.win 137 806 805335043 107375233056)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 5 50 2 1114176)) (CTree.leaf (Node.win 5 58 2 1249344))) (CTree.node 1 (CTree.leaf (Node.win 5 50 2 1376320)) (CTree.leaf (Node.win 5 122 2 51777600))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 5 186 2 806817856)) (CTree.leaf (Node.win 5 314 2 12886478912))) (CTree.node 1 (CTree.leaf (Node.win 5 562 2 68721115200)) (CTree.leaf (Node.win 5 1082 2 3298536591424)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 5 2098 2 17592187813952)) (CTree.leaf (Node.branch 4 [(1, 20), (3, 21), (5, 22), (6, 23), (7, 24), (8, 25), (9, 26), (10, 27), (11, 28)]))) (CTree.node 1 (CTree.leaf (Node.win 265 38 12884934659 1048864)) (CTree.node 1 (CTree.leaf (Node.win 265 54 12884934659 1180704)) (CTree.leaf (Node.win 27 36 4163 2098432)))))))) (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27 100 4163 35653120)) (CTree.leaf (Node.win 27 164 4163 538969856))) (CTree.node 1 (CTree.leaf (Node.win 265 550 12884934659 68720527648)) (CTree.leaf (Node.win 265 3110 12884934659 29686815001120)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 265 2086 12884934659 17592187095840)) (CTree.leaf (Node.branch 2 [(0, 29), (1, 30), (4, 31), (5, 32), (6, 33), (7, 34), (9, 35), (10, 36), (11, 37)]))) (CTree.node 1 (CTree.leaf (Node.win 1549 50 3985729688322 1114176)) (CTree.leaf (Node.win 261 58 2050 1249344))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1549 50 3985729688322 1376320)) (CTree.leaf (Node.win 1549 242 3985729688322 1461059648))) (CTree.node 1 (CTree.leaf (Node.win 1549 178 3985729688322 1343684672)) (CTree.leaf (Node.win 1545 38 3985729687555 1048864)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1545 54 3985729687555 1180704)) (CTree.leaf (Node.win 69 314 33555970 12886478912))) (CTree.node 1 (CTree.leaf (Node.win 133 314 536872706 12886478912)) (CTree.node 1 (CTree.leaf (Node.win 3589 314 12781822675202 12886478912)) (CTree.leaf (Node.win 3077 314 12094627908098 12886478912))))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 2053 314 2818 12886478912)) (CTree.leaf (Node.branch 2 [(0, 25), (1, 44), (4, 45), (5, 32), (6, 46), (7, 47), (9, 48), (10, 49), (11, 50)]))) (CTree.node 1 (CTree.leaf (Node.win 261 562 2050 68721115200)) (CTree.leaf (Node.win 261 1082 2050 3298536591424)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1549 2098 3985729688322 17592187813952)) (CTree.leaf (Node.branch 4 [(1, 39), (3, 40), (5, 41), (6, 42), (7, 43), (8, 51), (9, 52), (10, 53), (11, 54)]))) (CTree.node 1 (CTree.leaf (Node.win 1545 294 3985729687555 4296017952)) (CTree.leaf (Node.win 27 292 4163 8592033792))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1545 310 3985729687555 17181050912)) (CTree.leaf (Node.win 27 292 4163 21476935680))) (CTree.node 1 (CTree.leaf (Node.win 27 356 4163 25805457408)) (CTree.leaf (Node.win 27 420 4163 30603741184)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 521 3366 36867 29729764673568)) (CTree.leaf (Node.win 27 804 4163 176095758336))) (CTree.node 1 (CTree.leaf (Node.win 521 3366 206158467075 29729764673568)) (CTree.node 1 (CTree.leaf (Node.win 537 3366 274877943811 29729764673568)) (CTree.leaf (Node.win 27 804 4163 382254188544))))))))) (CTree.node 34 (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27 868 4163 451007219712)) (CTree.leaf (Node.win 27 932 4163 520230012928))) (CTree.node 1 (CTree.leaf (Node.win 27 804 4163 588412618752)) (CTree.leaf (Node.win 3333 562 12137577580546 68721115200)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 2821 1082 794568951810 3298536591424)) (CTree.leaf (Node.branch 4 [(1, 39), (3, 8), (5, 41), (6, 42), (7, 43), (8, 51), (9, 70), (10, 71), (11, 54)]))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 62), (2, 63), (3, 64), (4, 65), (5, 66), (6, 67), (7, 68), (8, 69), (11, 72)])) (CTree.leaf (Node.win 1545 2342 3985729687555 17639431735328))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 55), (1, 56), (2, 57), (4, 58), (5, 59), (6, 60), (7, 61), (10, 73), (11, 74)])) (CTree.leaf (Node.win 1033 806 3298534924291 107375233056))) (CTree.node 1 (CTree.leaf (Node.win 2057 806 45059 107375233056)) (CTree.leaf (Node.branch 3 [(0, 6), (2, 16), (4, 17), (6, 18), (7, 19), (8, 38), (9, 75), (10, 76), (11, 77)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 17 46 4 1053472)) (CTree.leaf (Node.win 13 50 8963 1114176))) (CTree.node 1 (CTree.leaf (Node.win 3909 58 12820510935046 1249344)) (CTree.node 1 (CTree.leaf (Node.win 13 50 8963 1376320)) (CTree.leaf (Node.win 13 242 8963 1461059648))))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 178 8963 1343684672)) (CTree.leaf (Node.win 13 818 8963 107375755328))) (CTree.node 1 (CTree.leaf (Node.win 13 562 8963 68721115200)) (CTree.leaf (Node.win 13 3122 8963 29686815653952)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 2098 8963 17592187813952)) (CTree.leaf (Node.branch 4 [(1, 80), (3, 81), (5, 82), (6, 83), (7, 84), (8, 85), (9, 86), (10, 87), (11, 88)]))) (CTree.node 1 (CTree.leaf (Node.win 265 50 12884934659 1114176)) (CTree.leaf (Node.win 69 58 33554438 1249344))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 265 50 12884934659 1376320)) (CTree.leaf (Node.win 265 242 12884934659 1461059648))) (CTree.node 1 (CTree.leaf (Node.win 265 178 12884934659 1343684672)) (CTree.leaf (Node.win 69 314 33554438 12886478912)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 265 562 12884934659 68721115200)) (CTree.leaf (Node.win 265 3122 12884934659 29686815653952))) (CTree.node 1 (CTree.leaf (Node.win 265 2098 12884934659 17592187813952)) (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 90), (3, 91), (5, 92), (6, 93), (7, 94), (8, 95), (9, 96), (10, 97), (11, 98)])) (CTree.leaf (Node.branch 2 [(0, 99), (1, 30), (4, 31), (5, 32), (6, 33), (7, 34), (9, 35), (10, 36), (11, 37)])))))))) (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1545 50 3985729687555 1114176)) (CTree.leaf (Node.win 325 58 33556486 1249344))) (CTree.node 1 (CTree.leaf (Node.win 1545 50 3985729687555 1376320)) (CTree.leaf (Node.win 1545 242 3985729687555 1461059648)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1545 178 3985729687555 1343684672)) (CTree.leaf (Node.win 3653 314 12781856229638 12886478912))) (CTree.node 1 (CTree.leaf (Node.win 3141 314 12094661462534 12886478912)) (CTree.leaf (Node.win 1545 2086 3985729687555 17592187095840))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 95), (1, 44), (4, 45), (5, 32), (6, 33), (7, 34), (9, 106), (10, 107), (11, 108)])) (CTree.leaf (Node.win 325 562 33556486 68721115200))) (CTree.node 1 (CTree.leaf (Node.win 325 1082 33556486 3298536591424)) (CTree.leaf (Node.win 1545 2098 3985729687555 17592187813952)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 101), (3, 102), (5, 103), (6, 104), (7, 105), (8, 109), (9, 110), (10, 111), (11, 112)])) (CTree.leaf (Node.win 3397 562 12137611134982 68721115200))) (CTree.node 1 (CTree.leaf (Node.win 2885 1082 794602506246 3298536591424)) (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 101), (3, 81), (5, 103), (6, 104), (7, 105), (8, 109), (9, 114), (10, 115), (11, 112)])) (CTree.leaf (Node.branch 9 [(0, 62), (2, 63), (3, 64), (4, 65), (5, 66), (6, 67), (7, 68), (8, 69), (11, 116)]))))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 113), (1, 56), (2, 57), (4, 58), (5, 59), (6, 60), (7, 61), (10, 117), (11, 74)])) (CTree.leaf (Node.branch 3 [(0, 6), (2, 89), (4, 17), (6, 18), (7, 19), (8, 100), (9, 118), (10, 76), (11, 77)]))) (CTree.node 1 (CTree.leaf (Node.win 787 44 107374182472 2118400)) (CTree.leaf (Node.win 531 44 68719476809 2118400)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3073 46 12094627905546 1053472)) (CTree.leaf (Node.win 2049 46 11 1053472))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 5), (2, 78), (4, 79), (5, 119), (7, 119), (8, 120), (9, 121), (10, 122), (11, 123)])) (CTree.leaf (Node.win 27 3876 4163 48004851566592))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 11 3892 4099 83189223786496)) (CTree.leaf (Node.win 3861 42 83189221558274 1052720))) (CTree.node 1 (CTree.leaf (Node.win 13 34 8962 1048656)) (CTree.leaf (Node.win 13 226 8962 1460666464)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 162 8962 1343225968)) (CTree.leaf (Node.win 13 802 8962 107375231104))) (CTree.node 1 (CTree.leaf (Node.win 13 546 8962 68720525456)) (CTree.node 1 (CTree.leaf (Node.win 13 3106 8962 29686814998688)) (CTree.leaf (Node.win 13 2082 8962 17592187093168)))))))))) (CTree.node 67 (CTree.node 33 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 126), (3, 127), (5, 128), (6, 129), (7, 130), (8, 131), (9, 132), (10, 133), (11, 134)])) (CTree.leaf (Node.win 269 34 12884935426 1048656))) (CTree.node 1 (CTree.leaf (Node.win 269 226 12884935426 1460666464)) (CTree.leaf (Node.win 269 162 12884935426 1343225968)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 5 298 2 12885954688)) (CTree.leaf (Node.win 21 298 1026 12885954688))) (CTree.node 1 (CTree.leaf (Node.win 69 298 33555970 12885954688)) (CTree.leaf (Node.win 133 298 536872706 12885954688))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3605 298 83150566852866 12885954688)) (CTree.leaf (Node.win 3093 298 82463372085762 12885954688))) (CTree.node 1 (CTree.leaf (Node.win 2069 298 70368744180482 12885954688)) (CTree.leaf (Node.branch 2 [(0, 139), (1, 30), (4, 140), (5, 32), (6, 141), (7, 142), (9, 143), (10, 144), (11, 145)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 269 546 12884935426 68720525456)) (CTree.leaf (Node.win 269 3106 12884935426 29686814998688))) (CTree.node 1 (CTree.leaf (Node.win 269 2082 12884935426 17592187093168)) (CTree.leaf (Node.branch 1 [(0, 126), (3, 127), (5, 136), (6, 137), (7, 138), (8, 146), (9, 147), (10, 148), (11, 149)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 261 42 2050 1052720)) (CTree.leaf (Node.win 1549 34 3985729688322 1048656))) (CTree.node 1 (CTree.leaf (Node.win 1549 226 3985729688322 1460666464)) (CTree.leaf (Node.win 1549 162 3985729688322 1343225968)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 139), (1, 44), (4, 140), (5, 32), (6, 141), (7, 142), (9, 143), (10, 144), (11, 145)])) (CTree.leaf (Node.win 261 546 2050 68720525456))) (CTree.node 1 (CTree.leaf (Node.win 261 1066 2050 3298535936160)) (CTree.leaf (Node.win 1549 2082 3985729688322 17592187093168))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 126), (3, 151), (5, 152), (6, 153), (7, 154), (8, 155), (9, 156), (10, 157), (11, 158)])) (CTree.leaf (Node.win 3349 546 82506321758210 68720525456))) (CTree.node 1 (CTree.leaf (Node.win 2837 1066 71163313129474 3298535936160)) (CTree.leaf (Node.branch 1 [(0, 126), (3, 127), (5, 152), (6, 153), (7, 154), (8, 155), (9, 160), (10, 161), (11, 158)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 62), (2, 63), (3, 64), (4, 65), (5, 66), (6, 67), (7, 68), (8, 69), (11, 162)])) (CTree.leaf (Node.branch 8 [(0, 159), (1, 56), (2, 57), (4, 58), (5, 59), (6, 60), (7, 61), (10, 163), (11, 74)]))) (CTree.node 1 (CTree.leaf (Node.win 2057 806 52776558178307 107375233056)) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 6), (2, 135), (4, 17), (6, 18), (7, 19), (8, 150), (9, 164), (10, 76), (11, 165)])) (CTree.leaf (Node.win 11 3892 4147 83189223786496)))))))) (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 34 8963 1048656)) (CTree.leaf (Node.win 75 3892 50335843 83189223786496))) (CTree.node 1 (CTree.leaf (Node.win 139 3892 805310579 83189223786496)) (CTree.leaf (Node.win 13 802 8963 107375231104)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 546 8963 68720525456)) (CTree.leaf (Node.win 13 3106 8963 29686814998688))) (CTree.node 1 (CTree.leaf (Node.win 13 2082 8963 17592187093168)) (CTree.leaf (Node.branch 1 [(0, 126), (3, 167), (5, 168), (6, 169), (7, 170), (8, 171), (9, 172), (10, 173), (11, 174)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 265 34 12884934659 1048656)) (CTree.leaf (Node.win 69 298 33554438 12885954688))) (CTree.node 1 (CTree.leaf (Node.win 267 52 12884906115 2229248)) (CTree.leaf (Node.win 267 3636 12884906115 83150569081088)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 267 3124 12884906115 82463374313984)) (CTree.leaf (Node.win 267 2100 12884906115 70368746408704))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 177), (1, 30), (4, 178), (5, 32), (6, 33), (7, 34), (9, 179), (10, 180), (11, 181)])) (CTree.node 1 (CTree.leaf (Node.win 265 546 12884934659 68720525456)) (CTree.leaf (Node.win 265 3106 12884934659 29686814998688))))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 265 2082 12884934659 17592187093168)) (CTree.leaf (Node.branch 1 [(0, 126), (3, 167), (5, 176), (6, 169), (7, 170), (8, 182), (9, 183), (10, 184), (11, 185)]))) (CTree.node 1 (CTree.leaf (Node.win 1545 34 3985729687555 1048656)) (CTree.leaf (Node.win 267 52 4227 2229248)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 267 3636 4227 83150569081088)) (CTree.leaf (Node.win 267 3124 4227 82463374313984))) (CTree.node 1 (CTree.leaf (Node.win 267 2100 4227 70368746408704)) (CTree.leaf (Node.branch 2 [(0, 177), (1, 44), (4, 188), (5, 32), (6, 33), (7, 34), (9, 189), (10, 190), (11, 191)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 325 546 33556486 68720525456)) (CTree.leaf (Node.win 325 1066 33556486 3298535936160))) (CTree.node 1 (CTree.leaf (Node.win 1545 2082 3985729687555 17592187093168)) (CTree.leaf (Node.branch 1 [(0, 126), (3, 167), (5, 187), (6, 169), (7, 170), (8, 192), (9, 193), (10, 194), (11, 195)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 177), (1, 44), (4, 178), (5, 32), (6, 33), (7, 34), (9, 179), (10, 180), (11, 181)])) (CTree.leaf (Node.win 523 3380 68719480979 82506323986432))) (CTree.node 1 (CTree.leaf (Node.win 1035 2868 3298534887587 71163315357696)) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 126), (3, 167), (5, 187), (6, 169), (7, 170), (8, 197), (9, 198), (10, 199), (11, 195)])) (CTree.leaf (Node.branch 9 [(0, 62), (2, 63), (3, 64), (4, 65), (5, 66), (6, 67), (7, 68), (8, 69), (11, 200)]))))))))) (CTree.node 34 (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 196), (1, 56), (2, 57), (4, 58), (5, 59), (6, 60), (7, 61), (10, 201), (11, 74)])) (CTree.leaf (Node.branch 3 [(0, 6), (2, 175), (4, 17), (6, 18), (7, 19), (8, 186), (9, 202), (10, 76), (11, 165)]))) (CTree.node 1 (CTree.leaf (Node.win 3091 44 29686813950026 2118400)) (CTree.leaf (Node.win 2067 44 17592186044491 2118400)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 5), (2, 166), (4, 79), (5, 203), (7, 203), (8, 120), (9, 121), (10, 204), (11, 205)])) (CTree.leaf (Node.win 27 3876 4163 100781409699840))) (CTree.node 1 (CTree.leaf (Node.win 27 3940 4163 118373629298688)) (CTree.leaf (Node.win 27 4004 4163 135966318659584))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27 3876 4163 153557967833088)) (CTree.leaf (Node.win 27 3876 4163 171150153877504))) (CTree.node 1 (CTree.leaf (Node.win 27 3876 4163 188742339921920)) (CTree.leaf (Node.branch 11 [(0, 124), (2, 125), (4, 206), (5, 207), (6, 208), (7, 209), (8, 210), (9, 211), (10, 212)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 81 46 67108870 1053472)) (CTree.leaf (Node.win 13 114 8962 85327936))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 7), (3, 8), (5, 9), (6, 215), (7, 11), (8, 12), (9, 13), (10, 14), (11, 15)])) (CTree.node 1 (CTree.leaf (Node.win 201 806 922771459 107375233056)) (CTree.leaf (Node.win 5 114 2 85327936))))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 20), (3, 21), (5, 22), (6, 218), (7, 24), (8, 25), (9, 26), (10, 27), (11, 28)])) (CTree.leaf (Node.branch 2 [(0, 219), (1, 30), (4, 31), (5, 32), (6, 33), (7, 34), (9, 35), (10, 36), (11, 37)]))) (CTree.node 1 (CTree.leaf (Node.win 1549 114 3985729688322 85327936)) (CTree.leaf (Node.branch 4 [(1, 39), (3, 40), (5, 41), (6, 221), (7, 43), (8, 51), (9, 52), (10, 53), (11, 54)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 39), (3, 8), (5, 41), (6, 221), (7, 43), (8, 51), (9, 70), (10, 71), (11, 54)])) (CTree.leaf (Node.branch 9 [(0, 62), (2, 63), (3, 64), (4, 65), (5, 66), (6, 67), (7, 68), (8, 69), (11, 223)]))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 222), (1, 56), (2, 57), (4, 58), (5, 59), (6, 60), (7, 61), (10, 224), (11, 74)])) (CTree.leaf (Node.branch 3 [(0, 6), (2, 216), (4, 17), (6, 217), (7, 19), (8, 220), (9, 225), (10, 76), (11, 77)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13 114 8963 85327936)) (CTree.leaf (Node.branch 4 [(1, 80), (3, 81), (5, 82), (6, 227), (7, 84), (8, 85), (9, 86), (10, 87), (11, 88)]))) (CTree.node 1 (CTree.leaf (Node.win 265 114 12884934659 85327936)) (CTree.leaf (Node.branch 4 [(1, 90), (3, 91), (5, 92), (6, 229), (7, 94), (8, 95), (9, 96), (10, 97), (11, 98)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 230), (1, 30), (4, 31), (5, 32), (6, 33), (7, 34), (9, 35), (10, 36), (11, 37)])) (CTree.leaf (Node.win 1545 114 3985729687555 85327936))) (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 101), (3, 102), (5, 103), (6, 232), (7, 105), (8, 109), (9, 110), (10, 111), (11, 112)])) (CTree.node 1 (CTree.leaf (Node.branch 4 [(1, 101), (3, 81), (5, 103), (6, 232), (7, 105), (8, 109), (9, 114), (10, 115), (11, 112)])) (CTree.leaf (Node.branch 9 [(0, 62), (2, 63), (3, 64), (4, 65), (5, 66), (6, 67), (7, 68), (8, 69), (11, 234)])))))))) (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 233), (1, 56), (2, 57), (4, 58), (5, 59), (6, 60), (7, 61), (10, 235), (11, 74)])) (CTree.leaf (Node.branch 3 [(0, 6), (2, 228), (4, 17), (6, 217), (7, 19), (8, 231), (9, 236), (10, 76), (11, 77)]))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 5), (2, 226), (4, 79), (5, 237), (7, 237), (8, 120), (9, 121), (10, 122), (11, 123)])) (CTree.leaf (Node.win 13 98 8962 84934752)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 126), (3, 127), (5, 128), (6, 239), (7, 130), (8, 131), (9, 132), (10, 133), (11, 134)])) (CTree.leaf (Node.win 269 98 12884935426 84934752))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 126), (3, 127), (5, 136), (6, 241), (7, 138), (8, 146), (9, 147), (10, 148), (11, 149)])) (CTree.leaf (Node.win 1549 98 3985729688322 84934752))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 126), (3, 151), (5, 152), (6, 243), (7, 154), (8, 155), (9, 156), (10, 157), (11, 158)])) (CTree.leaf (Node.branch 1 [(0, 126), (3, 127), (5, 152), (6, 243), (7, 154), (8, 155), (9, 160), (10, 161), (11, 158)]))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 62), (2, 63), (3, 64), (4, 65), (5, 66), (6, 67), (7, 68), (8, 69), (11, 245)])) (CTree.leaf (Node.branch 8 [(0, 244), (1, 56), (2, 57), (4, 58), (5, 59), (6, 60), (7, 61), (10, 246), (11, 74)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 6), (2, 240), (4, 17), (6, 217), (7, 19), (8, 242), (9, 247), (10, 76), (11, 165)])) (CTree.leaf (Node.win 203 3892 922751075 83189223786496))) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 126), (3, 167), (5, 168), (6, 249), (7, 170), (8, 171), (9, 172), (10, 173), (11, 174)])) (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 126), (3, 167), (5, 176), (6, 249), (7, 170), (8, 182), (9, 183), (10, 184), (11, 185)])) (CTree.leaf (Node.branch 1 [(0, 126), (3, 167), (5, 187), (6, 249), (7, 170), (8, 192), (9, 193), (10, 194), (11, 195)]))))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 1 [(0, 126), (3, 167), (5, 187), (6, 249), (7, 170), (8, 197), (9, 198), (10, 199), (11, 195)])) (CTree.leaf (Node.branch 9 [(0, 62), (2, 63), (3, 64), (4, 65), (5, 66), (6, 67), (7, 68), (8, 69), (11, 253)]))) (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 252), (1, 56), (2, 57), (4, 58), (5, 59), (6, 60), (7, 61), (10, 254), (11, 74)])) (CTree.leaf (Node.branch 3 [(0, 6), (2, 250), (4, 17), (6, 217), (7, 19), (8, 251), (9, 255), (10, 76), (11, 165)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 5), (2, 248), (4, 79), (5, 256), (7, 256), (8, 120), (9, 121), (10, 204), (11, 205)])) (CTree.leaf (Node.branch 11 [(0, 238), (2, 125), (4, 257), (5, 207), (6, 208), (7, 209), (8, 210), (9, 211), (10, 212)]))) (CTree.node 1 (CTree.leaf (Node.win 851 44 107508400198 2118400)) (CTree.leaf (Node.win 595 44 68870471750 2118400))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3155 44 29686981722182 2118400)) (CTree.leaf (Node.win 2131 44 17592370593862 2118400))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 3), (1, 4), (3, 213), (4, 214), (5, 258), (8, 259), (9, 260), (10, 261), (11, 262)])) (CTree.leaf (Node.win 193 46 1728053254 1053472)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 979 44 109639106630 2118400)) (CTree.leaf (Node.win 723 44 71252836422 2118400))) (CTree.node 1 (CTree.leaf (Node.win 3283 44 29689615745094 2118400)) (CTree.node 1 (CTree.leaf (Node.win 2259 44 17595256275014 2118400)) (CTree.leaf (Node.branch 7 [(0, 0), (1, 1), (4, 2), (5, 263), (6, 264), (8, 265), (9, 266), (10, 267), (11, 268)]))))))))))

private lemma proofDAG_ok : checkDAG baseN 12 0 5 proofDAG 11 [] 269 = true := by
  decide +kernel

private lemma baseN_len : ∀ v < 12, (baseN.getD v []).length ≤ 2 := by
  decide

end PEqualNP.Outside.L_lib_28820

theorem PEqualNP.Outside.L_lib_28820 :
    let N : List (List ℕ) := [[3, 6], [2, 4], [3, 8], [1, 5], [0, 2], [1, 2], [2, 7], [2, 3], [3, 9], [1, 10], [3, 11], [1, 3]]
    ∀ M : List (List ℕ), M.length = 12 →
      (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28820.checkDAG_sound (by omega) (by omega) PEqualNP.Outside.L_lib_28820.baseN_len hM 11 [] 269 (by simp) PEqualNP.Outside.L_lib_28820.proofDAG_ok
