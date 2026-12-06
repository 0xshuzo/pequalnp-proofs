import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30115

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

private def checkMask (n adjMask mask pack : ℕ) : Bool :=
  (List.range n).all fun u =>
    if mask.testBit u then
      let y := nextOf pack u
      decide (y < n) && mask.testBit y && adjMask.testBit (32 * u + y)
    else true

private def checkDAG (baseAdj branchMask n s t : ℕ) (dag : CTree) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, adjMask, idx =>
    match dag.get idx with
    | Node.win maskA maskB packP packQ =>
        (maskA &&& maskB == 0) &&
        maskA.testBit s && maskB.testBit t &&
        checkMask n adjMask maskA packP &&
        checkMask n adjMask maskB packQ
    | Node.branch v children =>
        decide (v < n) && branchMask.testBit v &&
        (List.range n).all fun w =>
          if w == v || baseAdj.testBit (32 * v + w) then true
          else match children.lookup w with
            | none => false
            | some cid => checkDAG baseAdj branchMask n s t dag fuel (adjMask ||| (1 <<< (32 * v + w))) cid

private lemma checkMask_step {M : List (List ℕ)} {n adjMask mask pack : ℕ}
    (hAdj : ∀ u < n, ∀ y < n, adjMask.testBit (32 * u + y) = true → y ∈ M.getD u [])
    (hchk : checkMask n adjMask mask pack = true)
    {u : ℕ} (hu_lt : u < n) (hu_bit : mask.testBit u = true) :
    nextOf pack u < n ∧ mask.testBit (nextOf pack u) = true ∧ nextOf pack u ∈ M.getD u [] := by
  unfold checkMask at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk u (List.mem_range.mpr hu_lt)
  simp only [hu_bit, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, hAdj u hu_lt (nextOf pack u) h1.1.1 h1.2⟩

private lemma bit_disjoint_ne {a b x y : ℕ} (hd : (a &&& b) = 0)
    (hx : a.testBit x = true) (hy : b.testBit y = true) : x ≠ y := by
  intro hxy; subst hxy
  have h0 : (a &&& b).testBit x = false := by rw [hd]; simp
  rw [Nat.testBit_and, hx, hy] at h0
  exact Bool.noConfusion h0

private lemma checkDAG_sound {N M : List (List ℕ)} {baseAdj branchMask n s t : ℕ} {dag : CTree}
    (hn32 : n ≤ 32) (hs : s < n) (ht : t < n)
    (hBase : ∀ u < n, ∀ y < n, baseAdj.testBit (32 * u + y) = true ↔ y ∈ N.getD u [])
    (hBr : ∀ v < n, branchMask.testBit v = true → (N.getD v []).length ≤ 2)
    (hM : ∀ v < n, (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (fuel : ℕ) (adjMask : ℕ) (idx : ℕ)
    (hAdj : ∀ u < n, ∀ y < n, adjMask.testBit (32 * u + y) = true → y ∈ M.getD u [])
    (hchk : checkDAG baseAdj branchMask n s t dag fuel adjMask idx = true) :
    ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel generalizing adjMask idx with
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
      have hp : ∀ i, p i < n ∧ maskA.testBit (p i) = true := by
        intro i; induction i with
        | zero => exact ⟨hs, hsA⟩
        | succ i ihp =>
          have hstep := checkMask_step hAdj hchkA ihp.1 ihp.2
          simpa [p, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      have hq : ∀ i, q i < n ∧ maskB.testBit (q i) = true := by
        intro i; induction i with
        | zero => exact ⟨ht, htB⟩
        | succ i ihq =>
          have hstep := checkMask_step hAdj hchkB ihq.1 ihq.2
          simpa [q, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      refine ⟨p, q, rfl, rfl, fun i => ?_, fun i j => bit_disjoint_ne hd (hp i).2 (hq j).2⟩
      have hpS := checkMask_step hAdj hchkA (hp i).1 (hp i).2
      have hqS := checkMask_step hAdj hchkB (hq i).1 (hq i).2
      exact ⟨by simpa [p, Function.iterate_succ_apply'] using hpS.2.2, by simpa [q, Function.iterate_succ_apply'] using hqS.2.2⟩
    | branch v children =>
      rw [hnd] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      obtain ⟨⟨hv_lt, hv_br⟩, hall⟩ := hchk
      have hcardN : (N.getD v []).toFinset.card ≤ 2 := le_trans (List.toFinset_card_le _) (hBr v hv_lt hv_br)
      have hcardM : 3 ≤ (M.getD v []).toFinset.card := (hM v hv_lt).2.2
      have hlt : (N.getD v []).toFinset.card < (M.getD v []).toFinset.card := by omega
      obtain ⟨w, hwM, hwN⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [List.mem_toFinset] at hwM hwN
      obtain ⟨hw_lt, hw_ne⟩ := (hM v hv_lt).2.1 w hwM
      have hbranch := hall w (List.mem_range.mpr hw_lt)
      have hcond : (w == v || baseAdj.testBit (32 * v + w)) = false := by
        rw [Bool.or_eq_false_iff]
        refine ⟨beq_false_of_ne hw_ne, ?_⟩
        cases hc : baseAdj.testBit (32 * v + w) with
        | false => rfl
        | true => exact False.elim (hwN ((hBase v hv_lt w hw_lt).mp hc))
      rw [hcond] at hbranch
      simp only [Bool.false_eq_true, ↓reduceIte] at hbranch
      cases hlu : children.lookup w with
      | none => rw [hlu] at hbranch; exact Bool.noConfusion hbranch
      | some cid =>
        rw [hlu] at hbranch
        have hAdj' : ∀ u < n, ∀ y < n, (adjMask ||| (1 <<< (32 * v + w))).testBit (32 * u + y) = true → y ∈ M.getD u [] := by
          intro u hu y hy hbit
          rw [Nat.testBit_lor, Bool.or_eq_true] at hbit
          rcases hbit with h1 | h2
          · exact hAdj u hu y hy h1
          · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
            have hsub : 32 * u + y - (32 * v + w) = 0 := by
              have h22 := h2.2
              cases hd : (32 * u + y - (32 * v + w)) with
              | zero => rfl
              | succ k => rw [hd, Nat.testBit_succ] at h22; simp at h22
            have huv : u = v ∧ y = w := by omega
            rw [huv.1, huv.2]; exact hwM
        exact ih (adjMask ||| (1 <<< (32 * v + w))) cid hAdj' hbranch

private def baseN : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [5, 6], [0, 1]]
private def baseAdj : ℕ := 507690987813503519289292695243681583377557127612197613297731670520191822901418824791040039273970885740828666796062355193069952
private def branchMask : ℕ := 15743

private def dagChunk0 : CTree :=
  CTree.node 64 (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 4565 2602 6917531295396401159 180249538245001504)) (CTree.leaf (Node.win 308 2699 2199095611392 105587476365607))) (CTree.node 1 (CTree.leaf (Node.win 5079 2088 6917600530269212967 180143985195843584)) (CTree.leaf (Node.win 308 2699 2199162720256 105587476365607)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 4437 2730 6917531226676924424 180249572806066464)) (CTree.leaf (Node.win 308 2699 2199296937984 105587476365607))) (CTree.node 1 (CTree.leaf (Node.win 5591 2600 6919781961338720583 180249538513436672)) (CTree.leaf (Node.win 5079 3112 6917600530269212967 183521685151252480))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 5087 2080 6917600530269343015 180143985463918592)) (CTree.leaf (Node.win 4404 2699 5764609722465390592 105587476365607))) (CTree.node 1 (CTree.leaf (Node.win 4565 10794 6917531295396401159 37073737686066757920)) (CTree.leaf (Node.branch 5 [(1, 0), (2, 1), (3, 2), (4, 3), (7, 4), (8, 5), (9, 6), (10, 7), (11, 8), (12, 9), (13, 10)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 437 2570 2267747979271 36134350135591200)) (CTree.leaf (Node.win 1923 2060 352977592254759 72057594038291456))) (CTree.node 1 (CTree.leaf (Node.win 1794 2237 1478843139359008 72057662762781703)) (CTree.leaf (Node.win 1971 2060 4856577224868135 72057594038291456)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1955 2060 5982477126467879 72057594038291456)) (CTree.leaf (Node.win 1987 2060 7108377033310503 72057594038291456))) (CTree.node 1 (CTree.leaf (Node.win 1922 2060 8234276940153120 72057594038291456)) (CTree.leaf (Node.win 1794 2237 9360142487257376 72057662762781703)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1794 2237 10486042394100000 72057662762781703)) (CTree.leaf (Node.win 397 11890 2267742735367 37050340092356329760))) (CTree.node 1 (CTree.leaf (Node.win 778 2229 106652627927328 72057662762651655)) (CTree.leaf (Node.win 268 3763 2199023324160 156851965136994599))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 429 15954 2267742899207 43967869119803425056)) (CTree.leaf (Node.win 9034 2229 36893594814005838112 72057662762651655))) (CTree.node 1 (CTree.leaf (Node.win 396 11890 2267742964736 37050340092356329760)) (CTree.leaf (Node.win 778 2229 106652628156704 72057662762651655)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 778 2229 106652628189472 72057662762651655)) (CTree.leaf (Node.win 1802 2229 3484352348750112 72057662762651655))) (CTree.node 1 (CTree.leaf (Node.win 13130 2229 43811123841647116576 72057662762651655)) (CTree.leaf (Node.win 8970 2229 36893594800047423776 72057662762651655))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 3 [(0, 21), (1, 22), (2, 23), (5, 24), (6, 25), (7, 26), (8, 27), (9, 28), (10, 29), (12, 30), (13, 31)])) (CTree.leaf (Node.win 6051 2060 5778471299508601127 72057594038291456))) (CTree.node 1 (CTree.leaf (Node.win 10115 2060 14989676381208871 72057594038291456)) (CTree.leaf (Node.branch 10 [(0, 13), (1, 14), (4, 15), (5, 16), (6, 17), (7, 18), (8, 19), (9, 20), (11, 32), (12, 33), (13, 34)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 951 2056 71502620791079 108086391057252352)) (CTree.leaf (Node.win 437 10826 2267747979271 37109766496608157984))) (CTree.node 1 (CTree.leaf (Node.win 309 2698 2199028502536 252307166609113376)) (CTree.leaf (Node.win 13146 2213 43811123841659437344 180144053814296583))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 12628 2731 80704507535473774592 180249572571185447)) (CTree.leaf (Node.win 774 10360 71468255806752 110824579644498509824))) (CTree.node 1 (CTree.leaf (Node.win 774 10352 71468255806752 147718067791917481984)) (CTree.leaf (Node.win 774 10352 71468255806752 184611555939336585216)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 774 10352 71468255806752 221505044086755688448)) (CTree.leaf (Node.win 12756 2603 265171948341288767488 180249538211447073))) (CTree.node 1 (CTree.leaf (Node.win 779 10484 106652627894568 258398532302894272512)) (CTree.leaf (Node.win 778 2101 106652627927328 144115188081102850)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1795 10492 352943232516392 258398532302894337024)) (CTree.leaf (Node.win 1794 2109 1478843139359008 144115188081167362))) (CTree.node 1 (CTree.leaf (Node.win 14162 2093 43815873731891298592 180143985094888450)) (CTree.leaf (Node.win 1827 14556 5982442766729512 265316061330341432320)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 10050 2109 36900596504051319072 144115188081167362)) (CTree.leaf (Node.win 1922 2109 8234276940153120 144115188081167362))) (CTree.node 1 (CTree.leaf (Node.win 1794 2109 9360142487257376 144115188081167362)) (CTree.leaf (Node.win 1794 2109 10486042394100000 144115188081167362))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 14146 2109 43824880931133456672 144115188081167362)) (CTree.leaf (Node.win 9986 2109 36908477789440573728 144115188081167362))) (CTree.node 1 (CTree.leaf (Node.branch 10 [(0, 48), (1, 49), (4, 50), (5, 51), (6, 52), (7, 53), (8, 54), (9, 55), (11, 23), (12, 56), (13, 57)])) (CTree.leaf (Node.win 811 14548 106652628058408 265316061330341367808)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 9034 2101 36893594814005838112 144115188081102850)) (CTree.leaf (Node.win 906 2101 106686987862304 144115188081102850))) (CTree.node 1 (CTree.leaf (Node.win 778 2101 106652628156704 144115188081102850)) (CTree.leaf (Node.win 778 2101 106652628189472 144115188081102850)))))))) (CTree.node 32 (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1802 2101 3484352348750112 144115188081102850)) (CTree.leaf (Node.win 13130 2101 43811123841647116576 144115188081102850))) (CTree.node 1 (CTree.leaf (Node.win 8970 2101 36893594800047423776 144115188081102850)) (CTree.leaf (Node.branch 3 [(0, 46), (1, 47), (2, 58), (5, 59), (6, 60), (7, 61), (8, 62), (9, 63), (10, 64), (12, 65), (13, 66)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 774 2105 71468255806752 144115188081229827)) (CTree.leaf (Node.win 774 2097 71468255806752 144115188081098756))) (CTree.node 1 (CTree.leaf (Node.win 774 2097 71468255806752 144115188081098757)) (CTree.leaf (Node.win 774 2161 71468255806752 144115188081098758))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1286 2617 2252899325314368 144220741197496329)) (CTree.leaf (Node.win 774 3129 71468255806752 147492887801757706))) (CTree.node 1 (CTree.leaf (Node.win 774 2097 71468255806752 144115188081098763)) (CTree.leaf (Node.win 774 6193 71468255806752 5908722711115333644)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 774 10289 71468255806752 144115188081098765)) (CTree.leaf (Node.branch 0 [(1, 45), (2, 67), (3, 68), (4, 69), (5, 70), (6, 71), (9, 72), (10, 73), (11, 74), (12, 75), (13, 76)]))) (CTree.node 1 (CTree.leaf (Node.win 12628 2731 302065436419988393984 180249572571185447)) (CTree.leaf (Node.win 1286 10872 2252899325314368 332185614082129395712)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 774 11384 71468255806752 369082374376152760320)) (CTree.leaf (Node.win 774 10352 71468255806752 405972484823851204608))) (CTree.node 1 (CTree.leaf (Node.win 774 14448 71468255806752 448630580494304542720)) (CTree.leaf (Node.branch 13 [(2, 40), (3, 41), (4, 42), (5, 43), (6, 44), (7, 77), (8, 78), (9, 79), (10, 80), (11, 81), (12, 82)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13146 2213 43811123841659437344 180144053814301703)) (CTree.leaf (Node.win 4501 10858 2267755319303 37073737699790520608))) (CTree.node 1 (CTree.leaf (Node.win 4890 2277 1153028157247455520 180144053814302727)) (CTree.leaf (Node.win 4372 2731 2305845208249536512 180249572571185447))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 967 6168 71502615550247 3602879701909110784)) (CTree.leaf (Node.win 967 6160 71502615550247 4755801206515826688))) (CTree.node 1 (CTree.leaf (Node.win 4500 10858 8070452800003248128 37073737699790520608)) (CTree.leaf (Node.win 4890 2277 9223478689495384352 180144053814302727)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 4890 2277 10376400194102231328 180144053814302727)) (CTree.leaf (Node.win 967 7192 71502615550247 11676707933877567488))) (CTree.node 1 (CTree.leaf (Node.win 967 6160 71502615550247 12826251738763755520)) (CTree.leaf (Node.win 13082 2277 51881574359948722464 180144053814302727))))))) (CTree.node 16 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 12 [(0, 85), (1, 86), (2, 87), (3, 88), (4, 89), (7, 90), (8, 91), (9, 92), (10, 93), (11, 94), (13, 95)])) (CTree.leaf (Node.win 13146 2213 43811123841659437344 180144053814303751))) (CTree.node 1 (CTree.leaf (Node.win 260 2747 2199023263744 144220775557234983)) (CTree.leaf (Node.win 13658 2725 43814395988263698752 180214422558483463)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 13146 3237 43811123841659437344 182395853627992071)) (CTree.leaf (Node.win 13146 2213 43811123841659437344 180144053814307847))) (CTree.node 1 (CTree.leaf (Node.win 405 10858 2267742736391 37073737699790520608)) (CTree.leaf (Node.win 794 6309 106652629074208 5944751576848543751))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 276 2731 2199025356800 180249572571185447)) (CTree.leaf (Node.win 5031 2072 5764679025649791271 144115188079132672))) (CTree.node 1 (CTree.leaf (Node.win 9050 6309 36893594814012064032 5944751576848543751)) (CTree.leaf (Node.win 404 10858 2267750076416 37073737699790520608)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 794 6309 106652636414240 5944751576848543751)) (CTree.leaf (Node.win 794 6309 106652637462816 5944751576848543751))) (CTree.node 1 (CTree.leaf (Node.win 5031 3096 5764679025649791271 147492887807000576)) (CTree.leaf (Node.win 5031 2064 5764679025649791271 144115188087390208)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 8986 6309 36893594800060760352 5944751576848543751)) (CTree.leaf (Node.branch 4 [(0, 102), (1, 103), (2, 104), (3, 105), (6, 106), (7, 107), (8, 108), (9, 109), (10, 110), (11, 111), (13, 112)]))) (CTree.node 1 (CTree.leaf (Node.win 4954 10405 6917635681355432224 180144053814309895)) (CTree.leaf (Node.win 4436 2731 6917531228824408064 180249572571185447)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 9095 2168 71502615557415 144115191503781888)) (CTree.leaf (Node.win 9095 2160 71502615557415 144115192577392640))) (CTree.node 1 (CTree.leaf (Node.win 9095 2160 71502615557415 144115193651134464)) (CTree.leaf (Node.win 8453 2810 2199023268872 144220783274754336))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 4954 10405 6917635688871624992 180144053814309895)) (CTree.leaf (Node.win 4954 10405 6917635689945366816 180144053814309895))) (CTree.node 1 (CTree.leaf (Node.win 9095 3192 71502615557415 147492898740502528)) (CTree.leaf (Node.win 9095 2160 71502615557415 144115200093585408)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 9095 6256 71502615557415 5908722724201562112)) (CTree.leaf (Node.branch 6 [(1, 114), (2, 115), (3, 116), (4, 117), (5, 118), (7, 119), (8, 120), (9, 121), (10, 122), (11, 123), (12, 124)]))) (CTree.node 1 (CTree.leaf (Node.branch 2 [(0, 39), (1, 83), (5, 84), (6, 96), (7, 97), (8, 98), (9, 99), (10, 100), (11, 101), (12, 113), (13, 125)])) (CTree.leaf (Node.win 1463 2568 2252933690298695 324364726287302656))))))))

private def dagChunk1 : CTree :=
  CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 951 3080 71502620791079 363665669910528000)) (CTree.leaf (Node.win 437 14922 2267747979271 44243468306363023648))) (CTree.node 1 (CTree.leaf (Node.win 437 10762 2267747979271 37361968061782262048)) (CTree.leaf (Node.branch 11 [(0, 11), (1, 12), (2, 35), (3, 36), (6, 37), (7, 38), (8, 126), (9, 127), (10, 128), (12, 129), (13, 130)])))

private def proofDAG : CTree :=
  CTree.node 128 (dagChunk0) (dagChunk1)

private lemma baseAdj_iff : ∀ u < 14, ∀ y < 14, baseAdj.testBit (32 * u + y) = true ↔ y ∈ baseN.getD u [] := by
  decide +kernel

private lemma baseBr_ok : ∀ v < 14, branchMask.testBit v = true → (baseN.getD v []).length ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseAdj branchMask 14 8 11 proofDAG 8 baseAdj 131 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30115

theorem PEqualNP.Outside.L_lib_30115 :
    let N : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [5, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_30115.checkDAG_sound (by omega) (by omega) (by omega) PEqualNP.Outside.L_lib_30115.baseAdj_iff PEqualNP.Outside.L_lib_30115.baseBr_ok hM 8 PEqualNP.Outside.L_lib_30115.baseAdj 131 (fun u hu y hy hb => (hM u hu).1 y ((PEqualNP.Outside.L_lib_30115.baseAdj_iff u hu y hy).mp hb)) PEqualNP.Outside.L_lib_30115.proofDAG_ok
