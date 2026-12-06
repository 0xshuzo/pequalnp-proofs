import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30628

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

private def baseN : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [17, 18], [7, 19], [8, 9], [9, 20], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [6, 7, 18], [6, 7], [7, 8], [9, 10], [0, 10, 22], [0, 10], [0, 1]]
private def baseAdj : ℕ := 1084421446410266513930666588197874599789742499297304308718040576100476063222697094147827848104247325459249939504864067048093205874707019015623609325413337366824762517364127480412485741998810680525020360697059006828360243200
private def branchMask : ℕ := 14505983

private def proofDAG : CTree :=
  CTree.node 53 (CTree.node 26 (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 1576277 14852778 12993418652339423444945885728779 43728875376461390368225618595119520)) (CTree.node 1 (CTree.leaf (Node.win 6456316 8415235 3488574684092960407128607800396800 516544862860886409643)) (CTree.leaf (Node.win 6456316 8415235 4786648898726667314261231882701824 516544862860886409643)))) (CTree.node 1 (CTree.leaf (Node.win 6456316 8415235 6084723113360374221393855965006848 516544862860886409643)) (CTree.node 1 (CTree.leaf (Node.win 6456316 8415235 7382797327994081128526480047311872 516544862860886409643)) (CTree.leaf (Node.win 6456316 8415235 8680871542627788035659104129616896 516544862860886409643))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 6456316 8415235 9978945757261494942791728211921920 516544862860886409643)) (CTree.node 1 (CTree.leaf (Node.win 6456316 8415235 11277019971895201849924352294226944 516544862860886409643)) (CTree.leaf (Node.win 6456316 8415235 12575094186528908757056976376531968 516544862860886409643)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 6458364 8417283 15171242615796322643379818579069952 517661755568474292652)) (CTree.leaf (Node.win 6460412 8415235 16469316830430031784297857837140992 516544862860886409643))) (CTree.node 1 (CTree.leaf (Node.win 6464508 8407043 17767391045063810172563767543958528 36028797018964427)) (CTree.leaf (Node.win 1576277 14869162 12993418652339423444945885728779 60603840166703121935811883898995104)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 6456316 8415235 20363539474331150199852720870362112 516544862860886409643)) (CTree.node 1 (CTree.leaf (Node.win 6521852 8415235 21661613693800560385443861651491840 516544862860886409643)) (CTree.leaf (Node.win 6456316 8415235 22959687903598564014117969034972160 516544862860886409643)))) (CTree.node 1 (CTree.leaf (Node.win 6718460 8415235 24257769545872506633532242512022528 516544862860886409643)) (CTree.node 1 (CTree.leaf (Node.win 6980604 8415235 25556113631434777753564794603408384 516544862860886409643)) (CTree.leaf (Node.win 7504892 8415235 26865319402901738800129311610735616 516544862860886409643))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 6456316 8415235 28151984762133391642648465364192256 516544862860886409643)) (CTree.node 1 (CTree.leaf (Node.win 1576277 14852778 12993418652339423444945885728779 72286508098402942325143348405830048)) (CTree.leaf (Node.branch 22 [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (9, 8), (11, 9), (12, 10), (13, 11), (14, 12), (15, 13), (16, 14), (17, 15), (18, 16), (19, 17), (20, 18), (21, 19), (23, 20)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 2264061 8413186 232264873166267274617129995 41538374868280318128698751912509856)) (CTree.leaf (Node.win 2263725 9987410 270988278325788496603089931 41551368286936199280843953851597216))) (CTree.node 1 (CTree.leaf (Node.win 100365 10643426 604462981864908625775627 41944023292471831296314116367450528)) (CTree.leaf (Node.win 2231285 8495114 232113757438815445969801227 41538374870092120438130356653621664))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 98316 10644451 3022314549036572937260032 232120176869724299869553067)) (CTree.node 1 (CTree.leaf (Node.win 98316 10644451 4231240368651202111966208 232120176869724299869553067)) (CTree.leaf (Node.win 2230965 10069322 270799383666473710799294475 41551368294789088913486552226038176)))) (CTree.node 1 (CTree.leaf (Node.win 2198157 10118498 9066943719906493900229643 41551368519051137238473473370620320)) (CTree.node 1 (CTree.leaf (Node.win 2231029 9544970 232113757438805584724889611 41551051384556883495365415998554528)) (CTree.leaf (Node.win 2198029 9594338 11484795359135443011996683 41551051606401080181123361187824032))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 2231285 8496138 232113757438815445969801227 41538374880972452840557717083357600)) (CTree.node 1 (CTree.leaf (Node.win 100364 10646499 13902646997625829547543552 232120177986617007457436076)) (CTree.leaf (Node.win 102412 10644451 15111575051025873898015744 232120176869724299869553067)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 106508 10636259 16320572351773788697234432 232119660360890236002107851)) (CTree.leaf (Node.win 2231285 8511498 232113757438815445969801227 41538374885811697867982688158712224))) (CTree.node 1 (CTree.leaf (Node.win 98316 10644451 18738350204026752208440320 232120176869724299869553067)) (CTree.leaf (Node.win 2329229 10249570 291955585509729720781474827 41551375714577615584746321255334304)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 2460301 10118498 8687945402733329339115867147 41551368519051137238473473370620320)) (CTree.node 1 (CTree.leaf (Node.win 2231029 10069258 232113757438805584724889611 41551368310505124568476711096123808)) (CTree.leaf (Node.win 2231285 9544714 232113757438815445969801227 41551051399063993330718975862473120)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 2197517 12740578 25991905193772121294605323 54519117246735866959196596536869280)) (CTree.leaf (Node.win 4294669 10643426 27200831013386750469311499 41944023292471831296314116367450528))) (CTree.node 1 (CTree.leaf (Node.win 2231285 8495114 232113757438815445969801227 41538374896688488469652198497157536)) (CTree.leaf (Node.branch 16 [(0, 24), (1, 25), (2, 26), (3, 27), (6, 28), (7, 29), (8, 30), (9, 31), (10, 32), (11, 33), (12, 34), (13, 35), (14, 36), (15, 37), (17, 38), (18, 39), (19, 40), (20, 41), (21, 42), (22, 43), (23, 44)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 2263741 9987394 270950499393925539446623243 41551368286938560464085388667912608)) (CTree.node 1 (CTree.leaf (Node.win 428093 10512258 696492387897535827891686411 41944023060360435113546741559853472)) (CTree.leaf (Node.win 2100181 8822826 72806643856838667 41538376802748937751429878800417184)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 426044 10513283 3172372466396238783652006912 8780686956925061956011)) (CTree.leaf (Node.win 426044 10513283 4410312505681619058551131136 8780686956925061956011))) (CTree.node 1 (CTree.leaf (Node.win 426044 10513283 5648252544966999333450255360 8780686956925061956011)) (CTree.leaf (Node.win 426044 10513283 6886192584252379608349379584 8780686956925061956011)))))))) (CTree.node 26 (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 2099925 9872682 72796782611927051 41551061974331495069024458216276384)) (CTree.node 1 (CTree.leaf (Node.win 2525757 9463170 11837952741466697173797669899 41551051374289683998355986380226976)) (CTree.leaf (Node.win 2100181 8823850 72806643856838667 41538387944209291345748050749915552)))) (CTree.node 1 (CTree.leaf (Node.win 428092 10515331 14313832820036718851782052864 8781803849632649839020)) (CTree.node 1 (CTree.leaf (Node.win 430140 10513283 15551772861555884541856943104 8780686956925061956011)) (CTree.leaf (Node.win 434236 10505091 16789712972322398102380579840 8264178122861194510795))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 2100181 8839210 72806643856838667 41538392895972990236235604722942368)) (CTree.node 1 (CTree.leaf (Node.win 426044 10513283 19265592977106182357340621824 8780686956925061956011)) (CTree.leaf (Node.win 491580 10513283 20508368719670021148938570752 8780686956925061956011)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 426044 10513283 21741473055676942907138870272 8780686956925061956011)) (CTree.leaf (Node.win 2099925 10396970 72796782611927051 41551392504321984265557856282444192))) (CTree.node 1 (CTree.leaf (Node.win 2100181 9872426 72806643856838667 41551076829611966493565766773211552)) (CTree.leaf (Node.win 2525245 12609410 26693233212890521600773295115 54519117014624470776429221729272224)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 4622397 10512258 27931173252175901875672419339 41944023060360435113546741559853472)) (CTree.node 1 (CTree.leaf (Node.win 2100181 8822826 72806643856838667 41538404037429802029795926581150112)) (CTree.leaf (Node.branch 18 [(0, 47), (1, 48), (2, 49), (3, 50), (4, 51), (5, 52), (8, 53), (9, 54), (10, 55), (11, 56), (12, 57), (13, 58), (14, 59), (15, 60), (16, 61), (17, 62), (19, 63), (20, 64), (21, 65), (22, 66), (23, 67)])))) (CTree.node 1 (CTree.leaf (Node.win 2263805 9463042 232264873166257413372218379 41551051374290864589976428913623456)) (CTree.node 1 (CTree.leaf (Node.win 166141 10511874 232264873165518232320707595 41944023060362796296778005899903392)) (CTree.leaf (Node.win 2624341 8560810 316912650057130156756039634955 41538375139267009961700168764457376))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 164092 10512899 232264873093460707002256384 11141870188189402005931)) (CTree.node 1 (CTree.leaf (Node.win 164092 10512899 232264873093460741361994752 11141870188189402005931)) (CTree.leaf (Node.win 164092 10512899 232264873093460775721733120 11141870188189402005931)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 164092 10512899 232264873093460810081471488 11141870188189402005931)) (CTree.leaf (Node.win 164092 10512899 232264873093460844441209856 11141870188189402005931))) (CTree.node 1 (CTree.leaf (Node.win 2624341 8561834 316912650057130156756039634955 41538375139267009987596175859483040)) (CTree.leaf (Node.win 166140 10514947 232264873165518610277829632 11142987080896989888940))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 168188 10512899 232264875399304059813334016 11141870188189402005931)) (CTree.node 1 (CTree.leaf (Node.win 172284 10504707 232264946880437379797584896 10625361354125534560715)) (CTree.leaf (Node.win 2624341 8577194 316912650057130156756039634955 41538375139270551736562767674966432)))) (CTree.node 1 (CTree.leaf (Node.win 164092 10512899 232264873093461153678855168 11141870188189402005931)) (CTree.node 1 (CTree.leaf (Node.win 229628 10512899 237100576371919704737418240 11141870188189402005931)) (CTree.leaf (Node.win 164092 10512899 232264873093461222398331904 11141870188189402005931))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 426236 10512899 7659905108805742906152815616 11141870188189402005931)) (CTree.node 1 (CTree.leaf (Node.win 688380 10512899 277530833673018642868521634816 11141870188189402005931)) (CTree.leaf (Node.win 2624341 9610410 316912650057130156756039634955 41551051645269292281611486488920480)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 2263293 12609026 232264873165518953875213323 54519117014626831959660486069322144)) (CTree.leaf (Node.win 4360445 10511874 232264873165518988234951691 41944023060362796296778005899903392))) (CTree.node 1 (CTree.leaf (Node.win 2624341 8560810 316912650057130156756039634955 41538375139267009961700924678701472)) (CTree.leaf (Node.branch 7 [(0, 70), (1, 71), (2, 72), (3, 73), (4, 74), (5, 75), (6, 76), (10, 77), (11, 78), (12, 79), (13, 80), (14, 81), (15, 82), (16, 83), (17, 84), (18, 85), (19, 86), (20, 87), (21, 88), (22, 89), (23, 90)])))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 2264061 8414210 232264873166267274617129995 41538374868290943479180906471621024)) (CTree.node 1 (CTree.leaf (Node.win 2266109 8415234 232264875400052689792896012 41538374868292124080934723044508064)) (CTree.leaf (Node.win 2264061 8417282 232264873166267274617129995 41538374868293305789448148043694496)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 2264061 8413186 232264873166267274617129995 41538374868294485228147360848150944)) (CTree.leaf (Node.win 2296493 10020178 276844012764546856668105739 41551368287100301516123674022773152))) (CTree.node 1 (CTree.leaf (Node.win 2263725 10052946 270988278325788496603089931 41551368291786069658751079486063008)) (CTree.leaf (Node.win 2394813 10118466 8665731390797910528639863819 41551368519065304337922081735836064))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 2263741 10249538 270950499393925539446623243 41551375714592963275815646998299040)) (CTree.node 1 (CTree.leaf (Node.win 2263805 9987330 232264873166257413372218379 41551368286953908155154694613762464)) (CTree.leaf (Node.win 2264061 9462786 232264873166267274617129995 41551051374305031689403047616709024)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 4361213 10511362 232264873166302458989218827 41944023060376963395487743021679008)) (CTree.leaf (Node.win 2264061 12608514 232264873166267274617129995 54519117014642179649955756230312352))) (CTree.node 1 (CTree.leaf (Node.win 2264061 8413186 232264873166267274617129995 41538374868306291144354534961185184)) (CTree.leaf (Node.branch 14 [(0, 21), (1, 22), (4, 23), (5, 45), (6, 46), (7, 68), (8, 69), (9, 91), (10, 92), (11, 93), (12, 94), (13, 95), (15, 96), (16, 97), (17, 98), (18, 99), (19, 100), (20, 101), (21, 102), (22, 103), (23, 104)]))))))))

private lemma baseAdj_iff : ∀ u < 24, ∀ y < 24, baseAdj.testBit (32 * u + y) = true ↔ y ∈ baseN.getD u [] := by
  decide +kernel

private lemma baseBr_ok : ∀ v < 24, branchMask.testBit v = true → (baseN.getD v []).length ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseAdj branchMask 24 2 23 proofDAG 4 baseAdj 105 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30628

theorem PEqualNP.Outside.L_lib_30628 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [17, 18], [7, 19], [8, 9], [9, 20], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [6, 7, 18], [6, 7], [7, 8], [9, 10], [0, 10, 22], [0, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 24 →
      (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 23 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_30628.checkDAG_sound (by omega) (by omega) (by omega) PEqualNP.Outside.L_lib_30628.baseAdj_iff PEqualNP.Outside.L_lib_30628.baseBr_ok hM 4 PEqualNP.Outside.L_lib_30628.baseAdj 105 (fun u hu y hy hb => (hM u hu).1 y ((PEqualNP.Outside.L_lib_30628.baseAdj_iff u hu y hy).mp hb)) PEqualNP.Outside.L_lib_30628.proofDAG_ok
