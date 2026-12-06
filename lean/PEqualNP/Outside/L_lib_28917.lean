import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28917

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

private def baseN : List (List ℕ) := [[2, 5], [0, 8], [1, 6], [1, 4], [1, 2], [2, 3], [1, 7], [0, 1], [0, 9], [0, 2]]

private def dagChunk0 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 774 57 80264348828928 100794373)) (CTree.leaf (Node.win 7 56 1026 103940096))) (CTree.node 1 (CTree.leaf (Node.win 7 56 1026 106037248)) (CTree.leaf (Node.win 774 249 80264348828928 7623278597)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 774 185 80264348828928 108134405)) (CTree.leaf (Node.win 6 313 1088 109182981))) (CTree.node 1 (CTree.leaf (Node.win 10 229 32864 7583307778)) (CTree.leaf (Node.win 18 229 1048704 7583307778))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 770 229 45079976739072 7583307778)) (CTree.leaf (Node.win 7 824 1026 115448830099456))) (CTree.node 1 (CTree.leaf (Node.win 7 824 1026 150633202188288)) (CTree.leaf (Node.win 7 824 1026 185817574277120)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 3 228 1 76302784512)) (CTree.leaf (Node.win 11 228 32771 76302784512))) (CTree.node 1 (CTree.leaf (Node.win 19 228 1048580 76302784512)) (CTree.leaf (Node.win 834 37 221002910925056 67108866)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 67 60 1073741830 69340160)) (CTree.leaf (Node.win 67 52 1073741830 69210112))) (CTree.node 1 (CTree.leaf (Node.win 67 36 1073741830 67113984)) (CTree.leaf (Node.win 67 164 1073741830 68786592768)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 67 804 1073741830 80264415944704)) (CTree.leaf (Node.win 67 548 1073741830 70368811295744))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 15), (3, 16), (4, 17), (5, 18), (7, 19), (8, 20), (9, 21)])) (CTree.leaf (Node.win 131 60 7 69340160))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 131 52 7 69210112)) (CTree.leaf (Node.win 131 36 7 67113984))) (CTree.node 1 (CTree.leaf (Node.win 834 165 221002910925056 67116034)) (CTree.leaf (Node.win 131 804 7 80264415944704)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 131 548 7 70368811295744)) (CTree.leaf (Node.branch 2 [(0, 15), (3, 23), (4, 24), (5, 25), (7, 26), (8, 27), (9, 28)]))) (CTree.node 1 (CTree.leaf (Node.win 259 228 8 76302784512)) (CTree.leaf (Node.win 515 228 9 76302784512))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 12), (3, 13), (4, 14), (6, 22), (7, 29), (8, 30), (9, 31)])) (CTree.leaf (Node.win 7 1016 1026 221112541773824))) (CTree.node 1 (CTree.leaf (Node.win 7 1016 1026 221146901512192)) (CTree.leaf (Node.win 7 1016 1026 221181261250560)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 1016 1026 221215620988928)) (CTree.leaf (Node.win 7 1016 1026 221284340465664))) (CTree.node 1 (CTree.leaf (Node.win 7 1016 1026 221318700204032)) (CTree.leaf (Node.branch 7 [(2, 32), (3, 33), (4, 34), (5, 35), (6, 36), (8, 37), (9, 38)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 898 37 256220569010432 67108866)) (CTree.leaf (Node.branch 2 [(0, 40), (3, 16), (4, 17), (5, 18), (7, 19), (8, 20), (9, 21)]))) (CTree.node 1 (CTree.leaf (Node.win 898 101 256220569010432 67115010)) (CTree.leaf (Node.win 131 100 7 2214598656)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 131 124 7 3290568704)) (CTree.leaf (Node.win 131 116 7 4364179456))) (CTree.node 1 (CTree.leaf (Node.win 131 100 7 5435824128)) (CTree.leaf (Node.win 131 868 7 80273005877248)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 131 612 7 70378474969088)) (CTree.leaf (Node.branch 6 [(0, 42), (2, 43), (3, 44), (4, 45), (5, 46), (8, 47), (9, 48)]))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 12), (3, 13), (4, 14), (6, 41), (7, 49), (8, 30), (9, 31)])) (CTree.leaf (Node.win 7 952 1026 256289397669888)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 952 1026 256323757408256)) (CTree.leaf (Node.win 7 952 1026 256358117146624))) (CTree.node 1 (CTree.leaf (Node.win 7 1016 1026 256399993077760)) (CTree.leaf (Node.win 7 952 1026 256461196361728))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 952 1026 256495556100096)) (CTree.leaf (Node.branch 7 [(2, 50), (3, 51), (4, 52), (5, 53), (6, 54), (8, 55), (9, 56)]))) (CTree.node 1 (CTree.leaf (Node.win 7 824 1026 291370690543616)) (CTree.leaf (Node.branch 9 [(1, 8), (3, 9), (4, 10), (5, 11), (6, 39), (7, 57), (8, 58)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 66 313 1073742016 109182981)) (CTree.leaf (Node.win 130 313 34359738592 109182981))) (CTree.node 1 (CTree.leaf (Node.win 518 313 70368744178976 109182981)) (CTree.leaf (Node.branch 1 [(2, 5), (3, 6), (4, 7), (5, 59), (6, 60), (7, 61), (9, 62)])))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 258 229 1099511628032 7583307778)) (CTree.leaf (Node.win 262 569 2199023256832 110231557))) (CTree.node 1 (CTree.leaf (Node.win 266 229 3298534916352 7583307778)) (CTree.leaf (Node.win 274 229 4398047559936 7583307778)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 6 569 1088 110231557)) (CTree.leaf (Node.win 774 41 80264348828928 100663301))) (CTree.node 1 (CTree.leaf (Node.win 7 568 1026 105553226498048)) (CTree.leaf (Node.win 7 568 1026 140737598586880))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 568 1026 175921970675712)) (CTree.leaf (Node.win 67 44 1073741830 67177472))) (CTree.node 1 (CTree.leaf (Node.win 67 292 1073741830 5497625255936)) (CTree.leaf (Node.branch 2 [(0, 15), (3, 73), (4, 17), (5, 18), (7, 19), (8, 74), (9, 21)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 131 44 7 67177472)) (CTree.leaf (Node.win 131 292 7 5497625255936))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 15), (3, 76), (4, 24), (5, 25), (7, 26), (8, 77), (9, 28)])) (CTree.leaf (Node.branch 0 [(1, 12), (3, 13), (4, 14), (6, 75), (7, 78), (8, 30), (9, 31)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 760 1026 211216938172416)) (CTree.leaf (Node.win 7 760 1026 211251297910784))) (CTree.node 1 (CTree.leaf (Node.win 7 760 1026 211285657649152)) (CTree.leaf (Node.win 7 760 1026 211320017387520)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 1016 1026 216886295003136)) (CTree.leaf (Node.win 7 760 1026 211423096602624))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(2, 79), (3, 80), (4, 81), (5, 82), (6, 83), (8, 84), (9, 85)])) (CTree.leaf (Node.branch 2 [(0, 40), (3, 73), (4, 17), (5, 18), (7, 19), (8, 74), (9, 21)]))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 131 108 7 3288406016)) (CTree.leaf (Node.win 131 356 7 5506215188480))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 42), (2, 43), (3, 88), (4, 45), (5, 46), (8, 89), (9, 48)])) (CTree.leaf (Node.branch 0 [(1, 12), (3, 13), (4, 14), (6, 87), (7, 90), (8, 30), (9, 31)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 696 1026 246393794068480)) (CTree.leaf (Node.win 7 696 1026 246428153806848))) (CTree.node 1 (CTree.leaf (Node.win 7 696 1026 246462513545216)) (CTree.leaf (Node.win 7 760 1026 246504389476352))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 952 1026 252063150899200)) (CTree.leaf (Node.win 7 696 1026 246599952498688))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(2, 91), (3, 92), (4, 93), (5, 94), (6, 95), (8, 96), (9, 97)])) (CTree.leaf (Node.win 7 824 1026 286972645081088)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 9 [(1, 8), (3, 70), (4, 71), (5, 72), (6, 86), (7, 98), (8, 99)])) (CTree.leaf (Node.win 7 40 1026 100827136))) (CTree.node 1 (CTree.leaf (Node.win 774 233 80264348828928 7617052677)) (CTree.leaf (Node.win 774 169 80264348828928 100892677))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 7 296 1026 5497659064320)) (CTree.leaf (Node.branch 2 [(0, 15), (3, 16), (4, 17), (5, 18), (7, 19), (8, 74), (9, 21)]))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 15), (3, 23), (4, 24), (5, 25), (7, 26), (8, 77), (9, 28)])) (CTree.leaf (Node.branch 0 [(1, 12), (3, 13), (4, 14), (6, 105), (7, 106), (8, 30), (9, 31)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 7 [(2, 107), (3, 80), (4, 81), (5, 82), (6, 83), (8, 84), (9, 85)])) (CTree.leaf (Node.branch 2 [(0, 40), (3, 16), (4, 17), (5, 18), (7, 19), (8, 74), (9, 21)]))) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 42), (2, 43), (3, 44), (4, 45), (5, 46), (8, 89), (9, 48)])) (CTree.leaf (Node.branch 0 [(1, 12), (3, 13), (4, 14), (6, 109), (7, 110), (8, 30), (9, 31)])))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 7 [(2, 111), (3, 92), (4, 93), (5, 94), (6, 95), (8, 96), (9, 97)])) (CTree.leaf (Node.branch 9 [(1, 8), (3, 70), (4, 71), (5, 72), (6, 108), (7, 112), (8, 99)]))) (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 69), (2, 100), (5, 101), (6, 102), (7, 103), (8, 104), (9, 113)])) (CTree.leaf (Node.win 66 569 1073742016 110231557)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 130 569 34359738592 110231557)) (CTree.leaf (Node.win 834 44 221002910925056 67177472))) (CTree.node 1 (CTree.leaf (Node.win 834 52 221002910925056 69210112)) (CTree.leaf (Node.win 834 36 221002910925056 67113984))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 578 293 211107306275104 67117058)) (CTree.leaf (Node.win 3 548 1 70368811295744))) (CTree.node 1 (CTree.leaf (Node.win 11 548 32771 70368811295744)) (CTree.leaf (Node.win 19 548 1048580 70368811295744)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 259 548 8 70368811295744)) (CTree.leaf (Node.branch 7 [(2, 31), (3, 80), (4, 81), (5, 82), (6, 83), (8, 84), (9, 85)]))) (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 121), (3, 122), (4, 123), (6, 21), (7, 28), (8, 124), (9, 125)])) (CTree.leaf (Node.branch 2 [(0, 15), (3, 117), (4, 118), (5, 119), (7, 26), (8, 120), (9, 126)]))))))))

private def dagChunk1 : CTree :=
  CTree.node 11 (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 898 100 256220569010432 2214598656)) (CTree.leaf (Node.win 898 108 256220569010432 3288406016))) (CTree.node 1 (CTree.leaf (Node.win 898 116 256220569010432 4364179456)) (CTree.node 1 (CTree.leaf (Node.win 898 100 256220569010432 5435824128)) (CTree.leaf (Node.win 642 357 246324964360480 8657049602))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 0 [(1, 12), (3, 13), (4, 14), (6, 87), (7, 48), (8, 30), (9, 31)])) (CTree.node 1 (CTree.leaf (Node.branch 7 [(2, 133), (3, 92), (4, 93), (5, 94), (6, 95), (8, 96), (9, 97)])) (CTree.leaf (Node.branch 6 [(0, 42), (2, 128), (3, 129), (4, 130), (5, 131), (8, 132), (9, 134)])))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(1, 8), (3, 70), (4, 71), (5, 72), (6, 127), (7, 135), (8, 99)])) (CTree.node 1 (CTree.leaf (Node.win 834 60 221002910925056 69340160)) (CTree.leaf (Node.branch 2 [(0, 15), (3, 137), (4, 118), (5, 119), (7, 26), (8, 120), (9, 126)])))))) (CTree.node 5 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 898 124 256220569010432 3290568704)) (CTree.leaf (Node.branch 0 [(1, 12), (3, 13), (4, 14), (6, 109), (7, 48), (8, 30), (9, 31)]))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(2, 140), (3, 92), (4, 93), (5, 94), (6, 95), (8, 96), (9, 97)])) (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 42), (2, 128), (3, 139), (4, 130), (5, 131), (8, 132), (9, 141)])) (CTree.leaf (Node.branch 9 [(1, 8), (3, 70), (4, 71), (5, 72), (6, 138), (7, 142), (8, 99)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 69), (2, 136), (5, 101), (6, 102), (7, 103), (8, 104), (9, 143)])) (CTree.node 1 (CTree.leaf (Node.branch 1 [(2, 68), (3, 6), (4, 7), (5, 114), (6, 115), (7, 116), (9, 144)])) (CTree.leaf (Node.win 322 569 6598143508736 110231557)))) (CTree.node 1 (CTree.leaf (Node.win 386 569 7730941133056 110231557)) (CTree.node 1 (CTree.leaf (Node.branch 8 [(1, 64), (2, 65), (3, 66), (4, 67), (5, 145), (6, 146), (7, 147)])) (CTree.leaf (Node.branch 4 [(0, 0), (3, 1), (5, 2), (6, 3), (7, 4), (8, 63), (9, 148)]))))))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (dagChunk1)

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseN 10 1 5 proofDAG 11 [] 149 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_28917

theorem PEqualNP.Outside.L_lib_28917 :
    let N : List (List ℕ) := [[2, 5], [0, 8], [1, 6], [1, 4], [1, 2], [2, 3], [1, 7], [0, 1], [0, 9], [0, 2]]
    ∀ M : List (List ℕ), M.length = 10 →
      (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28917.checkDAG_sound (by omega) (by omega) hM 11 [] 149 (by simp) PEqualNP.Outside.L_lib_28917.proofDAG_ok
