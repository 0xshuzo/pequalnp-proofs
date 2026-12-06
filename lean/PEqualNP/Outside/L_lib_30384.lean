import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30384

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

private def baseN : List (List ℕ) := [[9, 10], [11, 12], [13, 14], [4, 15], [5, 16], [6, 17], [7, 8], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6], [6, 7], [0, 8]]
private def baseAdj : ℕ := 63563913189644395796305656893868840527509543894463514178487805577307536586367555875712449471690581836731366019379456094979220856847771737768976420813233564148470113305200952832
private def branchMask : ℕ := 513535

private def proofDAG : CTree :=
  CTree.node 61 (CTree.node 30 (CTree.node 15 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 25093 6650 516508904432611636233 3566852286989861216)) (CTree.node 1 (CTree.leaf (Node.win 74325 170410 7253702491710733485618185 270988281819844000780616032)) (CTree.leaf (Node.win 428715 78164 270988278361113915417919849 7253704797485581568324608)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 76375 168360 7253702563733144225199465 270988281711759808746979328)) (CTree.leaf (Node.win 27143 4600 1697172547559688779113 3458769194467852288))) (CTree.node 1 (CTree.leaf (Node.win 76375 168360 7253702563733144225199465 270988281711762007770234880)) (CTree.leaf (Node.win 27143 4600 1697172547559688779113 3458771393491107840))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 76375 168360 7253702563733144225199465 270988281711764206793490432)) (CTree.leaf (Node.win 429227 78676 270988278362204630952673642 7253704797563646893896704))) (CTree.node 1 (CTree.leaf (Node.win 428715 79188 270988278361113915417919849 7253704799746177475032064)) (CTree.leaf (Node.win 515 14844 35184372088841 113058377422737650688)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 74327 170408 7253702491675550187271241 270988281819854995896893440)) (CTree.leaf (Node.win 426667 80212 270988278253027524361027689 7253704869553071210902528))) (CTree.node 1 (CTree.leaf (Node.win 66131 178604 7253554917722960510845065 270988391311369136528405504)) (CTree.leaf (Node.win 393891 80220 270799383593712738551988393 7253667976064923791930368)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 579 145852 35185445830857 270799496652054350724740096)) (CTree.node 1 (CTree.leaf (Node.win 262787 14716 35802847379689 113058377148933485568)) (CTree.leaf (Node.win 74581 432298 7253702491710742075552777 1508928321105223519765496160)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 771 274684 35184372089097 2475880191557068627467449344)) (CTree.leaf (Node.win 771 274684 35184372089097 3713820230842448902366573568))) (CTree.node 1 (CTree.leaf (Node.win 771 274684 35184372089097 4951760270127829177265697792)) (CTree.leaf (Node.win 771 274684 35184372089097 6189700309413209452164822016))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 771 274684 35184372089097 7427640348698589727063946240)) (CTree.leaf (Node.win 771 274684 35184372089097 8665580387983970001963070464))) (CTree.node 1 (CTree.leaf (Node.win 1283 275196 1125899906842890 11141460466554800920505496576)) (CTree.leaf (Node.win 771 275708 35184372089097 12379400505842362626474128384)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 771 276732 35184372089097 13617340545197548695597495296)) (CTree.leaf (Node.win 771 274684 35184372089097 14855280584410871376458691584))) (CTree.node 1 (CTree.leaf (Node.win 771 274684 35184372089097 16093220623696251651357815808)) (CTree.leaf (Node.win 771 291068 35184372089097 17331164204756494078490850304))))))) (CTree.node 15 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 771 307452 35184372089097 18569251817994464029802902528)) (CTree.node 1 (CTree.leaf (Node.win 771 340220 35184372089097 19813085370650465621928719360)) (CTree.leaf (Node.win 771 405756 35184372089097 21277094538203781552497898496)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 18 [(1, 17), (2, 18), (3, 19), (4, 20), (5, 21), (6, 22), (7, 23), (9, 24), (10, 25), (11, 26), (12, 27), (13, 28), (14, 29), (15, 30), (16, 31), (17, 32)])) (CTree.leaf (Node.win 515 14844 35184372089129 113058377422737650688))) (CTree.node 1 (CTree.leaf (Node.win 1539 14844 1161084278931785 113058377422737650688)) (CTree.leaf (Node.win 434859 88404 270988388933491966618337705 7258279662083351179704320))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 16899 14844 1180591655901783392713 113058377422737650688)) (CTree.leaf (Node.win 426659 80220 270988278253027524360536553 7253667976064923791930368))) (CTree.node 1 (CTree.leaf (Node.win 66115 145852 7253554917722960494068233 270799496652054350724740096)) (CTree.leaf (Node.win 393859 14716 270799383593712737981563433 113058377148933485568)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 262659 14844 35184372089417 113058377422737650688)) (CTree.leaf (Node.branch 1 [(0, 10), (2, 11), (3, 12), (4, 13), (5, 14), (6, 15), (7, 16), (8, 33), (9, 34), (10, 35), (13, 36), (14, 37), (15, 38), (16, 39), (17, 40), (18, 41)]))) (CTree.node 1 (CTree.leaf (Node.win 76375 168360 7253702563733144225199465 270988281711769704351629312)) (CTree.leaf (Node.win 18951 12792 1180663713495821334889 114139243532329811968)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 76375 184744 7253702563733144225199465 270991823486634055608795136)) (CTree.leaf (Node.win 76375 168360 7253702563733144225199465 270988281711773002886512640))) (CTree.node 1 (CTree.leaf (Node.win 27143 70136 1697172547559688779113 6044632556855534480916480)) (CTree.leaf (Node.win 76375 168360 7253702563733144225199465 270988281711775201909768192)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 76375 430504 7253702563733144225199465 10174508595994818500614389760)) (CTree.leaf (Node.branch 8 [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 8), (10, 9), (11, 42), (12, 43), (13, 44), (14, 45), (15, 46), (16, 47), (17, 48), (18, 49)]))) (CTree.node 1 (CTree.leaf (Node.win 166827 77908 270988278361113571820536169 7253704797483376102618112)) (CTree.leaf (Node.win 27143 4216 1697172547559688779113 3458764517248466944))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27143 4216 1697172547559688779113 3458764518322208768)) (CTree.leaf (Node.win 27143 4216 1697172547559688779113 3458764519395950592))) (CTree.node 1 (CTree.leaf (Node.win 74325 170410 7253702491710743149294601 270988281819844000780616032)) (CTree.leaf (Node.win 166827 78932 270988278361113571820536169 7253704799735184506237952)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 76373 168362 7253702563768339334706185 270988281711757609723724160)) (CTree.leaf (Node.win 27143 4216 1697172547559688779113 3458764526912143360))) (CTree.node 1 (CTree.leaf (Node.win 18951 12408 1180663713495821334889 114139228970243194880)) (CTree.leaf (Node.win 166827 94292 270988278361113571820536169 7258427163966258632733696)))))))) (CTree.node 30 (CTree.node 15 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 27143 36984 1697172547559688779113 151119186216358780207104)) (CTree.node 1 (CTree.leaf (Node.win 27143 69752 1697172547559688779113 6044632556837677080641536)) (CTree.leaf (Node.win 27143 135288 1697172547559688779113 232113760824773333824438272)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 336469 170410 7253702491710752812971017 270988281819844000780616032)) (CTree.leaf (Node.branch 6 [(0, 1), (1, 50), (2, 51), (3, 52), (4, 53), (5, 54), (9, 55), (10, 56), (11, 57), (12, 58), (13, 59), (14, 60), (15, 61), (16, 62), (17, 63), (18, 64)]))) (CTree.node 1 (CTree.leaf (Node.win 3067 28676 108121858029781353 2879997918507903759360)) (CTree.leaf (Node.win 418469 72026 270805803060685573848052745 7253558484539788044140896))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 74261 39402 147574022958437381129 188898226167072793526624)) (CTree.leaf (Node.win 25541 71706 7600058629019473556489 1208929386465534069047648))) (CTree.node 1 (CTree.leaf (Node.win 35819 77844 188894767436643833446761 2418001519024857256309760)) (CTree.leaf (Node.win 27591 69656 7600130651429139395945 3626780917608401361567744)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27591 69656 7600130651429139395945 4835706737223030536273920)) (CTree.leaf (Node.win 336533 39274 8462628311325981135614985 188898226166798989361504))) (CTree.node 1 (CTree.leaf (Node.win 287429 71962 7600058629363070940169 9671410123769037803618656)) (CTree.leaf (Node.win 74261 39402 10880479950554621009736713 188898226167072793526624)))))) (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 35819 78868 188894767436643833446761 12089408078193690467644416)) (CTree.node 1 (CTree.leaf (Node.win 76309 37354 13298331661841473397077001 188898118080681736634752)) (CTree.leaf (Node.win 27591 69656 7600130651429139395945 14507113294140063933923328)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 19399 77848 7083621817365271951721 15716149794219135365939200)) (CTree.leaf (Node.win 35819 94228 188894767436643833446761 16929833720883276997997568))) (CTree.node 1 (CTree.leaf (Node.win 27591 102424 7600130651429139395945 18285006480435780104880128)) (CTree.leaf (Node.win 467605 39274 291351270101149208016860169 188898226166798989361504))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 336405 39402 21760812327086283582092297 188898226167072793526624)) (CTree.leaf (Node.branch 16 [(0, 68), (1, 69), (2, 70), (3, 71), (4, 72), (7, 73), (8, 74), (9, 75), (10, 76), (11, 77), (12, 78), (13, 79), (14, 80), (15, 81), (17, 82), (18, 83)]))) (CTree.node 1 (CTree.leaf (Node.win 287365 6522 8780650250072966050825 3566852013185696096)) (CTree.leaf (Node.win 25349 6266 9961241870171902063625 3566850906157875552)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27399 4216 9961313892581567903081 3458764517248466944)) (CTree.leaf (Node.win 27399 4216 9961313892581567903081 3458764518322208768))) (CTree.node 1 (CTree.leaf (Node.win 27399 4216 9961313892581567903081 3458764519395950592)) (CTree.leaf (Node.win 27399 4216 9961313892581567903081 3458764526912143360))))))) (CTree.node 15 (CTree.node 7 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 19207 12408 9444805058517700458857 114139228970243194880)) (CTree.node 1 (CTree.leaf (Node.win 27399 36984 9961313892581567903081 151119186216358780207104)) (CTree.leaf (Node.win 27399 69752 9961313892581567903081 6044632556837677080641536)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27399 135288 9961313892581567903081 232113760824773333824438272)) (CTree.leaf (Node.branch 6 [(0, 1), (1, 86), (2, 51), (3, 87), (4, 88), (5, 89), (9, 55), (10, 56), (11, 57), (12, 90), (13, 91), (14, 60), (15, 92), (16, 93), (17, 94), (18, 64)]))) (CTree.node 1 (CTree.leaf (Node.win 25093 6650 11141833490889313367049 3566852286989861216)) (CTree.leaf (Node.win 3067 29700 108121858029781353 12324733136047007872000))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 27141 4602 13503088789918173901833 3458765895932969344)) (CTree.leaf (Node.win 3067 28676 108121858029781353 14685914125682016793600))) (CTree.node 1 (CTree.leaf (Node.win 3067 28676 108121858029781353 15866505746399428097024)) (CTree.leaf (Node.win 451237 72026 271006503636207533769634825 7253558484539788044140896)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 8725 39402 147574022958420603913 188898226167072793526624)) (CTree.leaf (Node.win 91109 6170 6064035072909339661448201 3566850904878612832))) (CTree.node 1 (CTree.leaf (Node.win 35819 12308 188894767436643833446761 149879795598892217344)) (CTree.leaf (Node.win 93159 4120 6064035144931749327287657 3458764513823817728)))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 484005 6490 276863418666586611245921289 3566852012985418080)) (CTree.leaf (Node.win 270997 39274 147574023576903234569 188898226166798989361504))) (CTree.node 1 (CTree.leaf (Node.win 352997 6426 6064035072909683258831881 3566852004397580640)) (CTree.leaf (Node.win 8725 39402 147574022958430041097 188898226167072793526624)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 35819 13332 188894767436643833446761 149882047398714291200)) (CTree.leaf (Node.win 10773 37354 147646080552470066185 188898118080681736634752))) (CTree.node 1 (CTree.leaf (Node.win 93159 4120 6064035144931749327287657 3458764513833254912)) (CTree.leaf (Node.win 84967 12312 6063518636097685459843433 114139228956091613184))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 35819 28692 188894767436643833446761 4872246278468550013952)) (CTree.leaf (Node.win 93159 36888 6064035144931749327287657 151119186216342483238912))) (CTree.node 1 (CTree.leaf (Node.win 402069 39274 270799531167700512047903753 188898226166798989361504)) (CTree.leaf (Node.win 270869 39402 147574022958439478281 188898226167072793526624)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 4 [(0, 102), (1, 103), (2, 104), (3, 105), (6, 106), (7, 107), (8, 108), (9, 109), (10, 110), (11, 111), (12, 112), (13, 113), (14, 114), (15, 115), (17, 116), (18, 117)])) (CTree.leaf (Node.win 418437 6522 270819970160134182213268489 3566852013185696096))) (CTree.node 1 (CTree.leaf (Node.win 287237 6650 21767158077346015097865 3566852286989861216)) (CTree.leaf (Node.branch 14 [(0, 0), (1, 65), (2, 66), (5, 67), (6, 84), (7, 85), (8, 95), (9, 96), (10, 97), (11, 98), (12, 99), (13, 100), (15, 101), (16, 118), (17, 119), (18, 120)]))))))))

private lemma baseAdj_iff : ∀ u < 19, ∀ y < 19, baseAdj.testBit (32 * u + y) = true ↔ y ∈ baseN.getD u [] := by
  decide +kernel

private lemma baseBr_ok : ∀ v < 19, branchMask.testBit v = true → (baseN.getD v []).length ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseAdj branchMask 19 0 12 proofDAG 7 baseAdj 121 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30384

theorem PEqualNP.Outside.L_lib_30384 :
    let N : List (List ℕ) := [[9, 10], [11, 12], [13, 14], [4, 15], [5, 16], [6, 17], [7, 8], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6], [6, 7], [0, 8]]
    ∀ M : List (List ℕ), M.length = 19 →
      (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_30384.checkDAG_sound (by omega) (by omega) (by omega) PEqualNP.Outside.L_lib_30384.baseAdj_iff PEqualNP.Outside.L_lib_30384.baseBr_ok hM 7 PEqualNP.Outside.L_lib_30384.baseAdj 121 (fun u hu y hy hb => (hM u hu).1 y ((PEqualNP.Outside.L_lib_30384.baseAdj_iff u hu y hy).mp hb)) PEqualNP.Outside.L_lib_30384.proofDAG_ok
