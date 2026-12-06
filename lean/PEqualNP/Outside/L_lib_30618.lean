import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30618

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

private def baseN : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [15, 16], [5, 6], [6, 17], [7, 18], [8, 9], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [6, 7], [7, 8], [0, 1]]
private def baseAdj : ℕ := 3186828051875476768866200860660714251291260701062730442649857656324997599110662749201340292467124511212720597643322813866319938777999431450268951730373734113765662094135120138520762368
private def branchMask : ℕ := 1013759

private def proofDAG : CTree :=
  CTree.node 51 (CTree.node 25 (CTree.node 12 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 176810 806229 270988390086413161987539360 9903525036721593677326071819)) (CTree.node 1 (CTree.leaf (Node.win 37884 534531 151118033375384810523648 36028797018964395)) (CTree.leaf (Node.win 176810 806229 270988390086483530731717024 9903525036721593677326071819)))) (CTree.node 1 (CTree.leaf (Node.win 37884 534531 151118033445753554701312 36028797018964395)) (CTree.node 1 (CTree.leaf (Node.win 176810 806229 270988390086553899475894688 9903525036721593677326071819)) (CTree.leaf (Node.win 37884 534531 151118033516122298878976 36028797018964395))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 176810 806229 270988390086624268220072352 9903525036721593677326071819)) (CTree.node 1 (CTree.leaf (Node.win 37884 534531 151118033586491043056640 36028797018964395)) (CTree.leaf (Node.win 283989 699050 9903525038955379092501837836 39885069646102041094892519840)))) (CTree.node 1 (CTree.leaf (Node.win 176810 806229 270988390086800190080516512 9903525036721593677326071819)) (CTree.node 1 (CTree.leaf (Node.win 176810 806229 270988390086835374452605344 9903525036721593677326071819)) (CTree.leaf (Node.win 54268 534531 154659808659749509499904 36028797018964395)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 176810 806229 270988390086905743196783008 9903525036721593677326071819)) (CTree.node 1 (CTree.leaf (Node.win 242346 806229 277033019185014073442402720 9903525036721593677326071819)) (CTree.leaf (Node.win 176810 806229 270988390086976111940960672 9903525036721593677326071819)))) (CTree.node 1 (CTree.leaf (Node.win 300028 534531 8665731393031600259057814528 36028797018964395)) (CTree.node 1 (CTree.leaf (Node.win 286037 697002 9903525039027436686539765771 39885069646066293772850266528)) (CTree.leaf (Node.branch 9 [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (11, 8), (12, 9), (13, 10), (14, 11), (15, 12), (16, 13), (17, 14), (18, 15), (19, 16)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 12290 560125 38046409652025950624 151115799519600890579979)) (CTree.node 1 (CTree.leaf (Node.win 170669 795986 270988280630892634002918411 49517601719010566698321314208)) (CTree.leaf (Node.win 104461 534498 604465287707917839469579 39614081441621363654018466208)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 110602 543733 1813500562807890626707872 4722438550641888475147)) (CTree.leaf (Node.win 102412 535523 3022316854879582150953984 184503479712314556843))) (CTree.node 1 (CTree.leaf (Node.win 110602 543733 4231352202037148976120224 4722438550641888475147)) (CTree.leaf (Node.win 154293 894282 270804108338060717844346891 49525459699944573640532001184))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 105101 796002 9066946025010631300058123 49517601755904054845935452576)) (CTree.node 1 (CTree.leaf (Node.win 23285 632074 4724744383789857257483 39624357237300760680361066912)) (CTree.leaf (Node.win 104973 533986 11484797664239580411825163 39614081441621012909809205664)))) (CTree.node 1 (CTree.leaf (Node.win 23541 631818 4724744393651102169099 39626775088939978943594201504)) (CTree.node 1 (CTree.leaf (Node.win 104460 534498 13902649303468838761237504 39614081441621363654018466208)) (CTree.leaf (Node.win 110602 543733 15111684578568811548475808 4722438550641888475147))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 110602 543733 16320610398183440723181984 4722438550641888475147)) (CTree.node 1 (CTree.leaf (Node.win 118796 535523 17532968465117284481338368 184503479712314556843)) (CTree.leaf (Node.win 110602 543733 18738462037412699072594336 4722438550641888475147)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 236173 796002 291955587814833858181303307 49517601755904054845935452576)) (CTree.leaf (Node.win 23285 894218 4724744383789857257483 49539966809779949171301122464))) (CTree.node 1 (CTree.leaf (Node.win 23541 630794 4724744393651102169099 39637655421295118507936547232)) (CTree.leaf (Node.branch 16 [(0, 20), (1, 21), (2, 22), (3, 23), (6, 24), (7, 25), (8, 26), (9, 27), (10, 28), (11, 29), (12, 30), (13, 31), (14, 32), (15, 33), (17, 34), (18, 35), (19, 36)])))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 170685 795970 270950501699029676846451723 49517601792797542993153229216)) (CTree.node 1 (CTree.leaf (Node.win 170045 534402 151118105352432474622987 39614081515408339941139153312)) (CTree.leaf (Node.win 176170 543701 38874632720368866834219424 4722438550641688197131)))) (CTree.node 1 (CTree.leaf (Node.win 167996 535427 77522370488631105617890304 258290455999435243947)) (CTree.node 1 (CTree.leaf (Node.win 176170 543701 116245885175705134015414688 4722438550641688197131)) (CTree.leaf (Node.win 167996 535427 154893622943967372799085568 258290455999435243947))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 176170 543701 193617137631041401196609952 4722438550641688197131)) (CTree.node 1 (CTree.leaf (Node.win 23253 697642 4724744383789656979467 39923755272314696187479818656)) (CTree.leaf (Node.win 170557 533890 348321754154365634790001675 39614081515407989196929892768)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 23509 697386 4724744393650901891083 40001126524770021459544736160)) (CTree.leaf (Node.win 170044 534402 425693006609701901971196928 39614081515408339941139153312))) (CTree.node 1 (CTree.leaf (Node.win 176170 543701 464416521224718336330793376 4722438550641688197131)) (CTree.leaf (Node.win 176170 543701 503102147452386469921391008 4722438550641688197131)))))))) (CTree.node 26 (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 184380 535427 541753426995510860938972160 258290455999435243947)) (CTree.node 1 (CTree.leaf (Node.win 176170 543701 580473399907722737102586272 4722438550641688197131)) (CTree.leaf (Node.win 241706 543701 625203655233464016566714784 4722438550641688197131)))) (CTree.node 1 (CTree.leaf (Node.win 23253 959786 4724744383789656979467 50214131848874419722578788768)) (CTree.node 1 (CTree.leaf (Node.win 23509 696362 4724744393650901891083 40349297160797642563630104992)) (CTree.leaf (Node.branch 17 [(0, 39), (1, 40), (2, 41), (3, 42), (4, 43), (5, 44), (8, 45), (9, 46), (10, 47), (11, 48), (12, 49), (13, 50), (14, 51), (15, 52), (16, 53), (18, 54), (19, 55)]))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 39677 533762 151118105352748859362315 39614081552301477069471089056)) (CTree.node 1 (CTree.leaf (Node.win 39165 534018 151118105352439621717003 39614081589195306065494802848)) (CTree.leaf (Node.win 176298 805717 270988390086377702737543584 9903525036721592577814444043)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 37116 535043 151118033294914303265792 332077422123790893483)) (CTree.leaf (Node.win 176298 805717 270988390086377771457020320 9903525036721592577814444043))) (CTree.node 1 (CTree.leaf (Node.win 37116 535043 151118033294983022742528 332077422123790893483)) (CTree.leaf (Node.win 176298 805717 270988390086377840176497056 9903525036721592577814444043)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 37116 535043 151118033295051742219264 332077422123790893483)) (CTree.node 1 (CTree.leaf (Node.win 285525 697514 9903525039027435587028137995 39885069646087017402370326944)) (CTree.leaf (Node.win 39164 534018 151118105352817578839040 39614081589195306065494802848)))) (CTree.node 1 (CTree.leaf (Node.win 176298 805717 270988390086378080694665632 9903525036721592577814444043)) (CTree.node 1 (CTree.leaf (Node.win 176298 805717 270988390086378115054404000 9903525036721592577814444043)) (CTree.leaf (Node.win 53500 535043 154659808157478854036480 332077422123790893483))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 176298 805717 270988390086378183773880736 9903525036721592577814444043)) (CTree.node 1 (CTree.leaf (Node.win 241834 805717 277033019184451364007149984 9903525036721592577814444043)) (CTree.leaf (Node.win 176298 805717 270988390086378252493357472 9903525036721592577814444043)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 299260 535043 8665731393030957388352949248 332077422123790893483)) (CTree.leaf (Node.win 285525 696490 9903525039027435587028137995 39885069646065625613377962400))) (CTree.node 1 (CTree.leaf (Node.branch 7 [(0, 58), (1, 59), (2, 60), (3, 61), (4, 62), (5, 63), (6, 64), (10, 65), (11, 66), (12, 67), (13, 68), (14, 69), (15, 70), (16, 71), (17, 72), (18, 73), (19, 74)])) (CTree.leaf (Node.win 39933 533506 151118105362610104273931 39614081626088442369193017760))))))) (CTree.node 13 (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 37885 534530 151118033305016066345996 39614081662996567215401075104)) (CTree.node 1 (CTree.leaf (Node.win 12290 560125 443874779273636086176 151115799519600890579979)) (CTree.leaf (Node.win 170669 812370 270988280630892634002918411 49517606810311931042157560224)))) (CTree.node 1 (CTree.leaf (Node.win 203437 828754 276844015069650994067934219 49517753240566388148578288032)) (CTree.node 1 (CTree.leaf (Node.win 170669 861522 270988280630892634002918411 49522437865010882984049377696)) (CTree.leaf (Node.win 38973 665538 151118105352431904197643 39846195641709230224389964192))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 45098 543701 189006492700732706750880 4722438550641688197131)) (CTree.node 1 (CTree.leaf (Node.win 36924 666563 151118033294837933378560 232114384591346282686054827)) (CTree.leaf (Node.win 45098 543701 189006492700732773859744 4722438550641688197131)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 36924 666563 151118033294838000487424 232114384591346282686054827)) (CTree.leaf (Node.win 39613 927042 151118105352741376723979 49749715955991921416306950560))) (CTree.node 1 (CTree.leaf (Node.win 23253 566570 4724744383789656979467 39614270262493351118453047712)) (CTree.leaf (Node.win 39485 665026 151118105352432206187531 39846195641708879480180703648)))))) (CTree.node 6 (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 23509 566314 4724744393650901891083 39614270262493340123403878816)) (CTree.node 1 (CTree.leaf (Node.win 38972 665538 151118105352432273296384 39846195641709230224389964192)) (CTree.leaf (Node.win 45098 543701 189006492700733075849632 4722438550641688197131)))) (CTree.node 1 (CTree.leaf (Node.win 45098 543701 189006492700733109404064 4722438550641688197131)) (CTree.node 1 (CTree.leaf (Node.win 53308 666563 154659808156990569942016 232114384591346282686054827)) (CTree.leaf (Node.win 45098 543701 189006492700733176512928 4722438550641688197131))))) (CTree.node 3 (CTree.node 1 (CTree.leaf (Node.win 110634 543701 6233635590773879083598240 4722438550641688197131)) (CTree.node 1 (CTree.leaf (Node.win 23253 828714 4724744383789656979467 49517790576776393317981585824)) (CTree.leaf (Node.win 23509 565290 4724744393650901891083 39614270262471948025475858848)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 5 [(0, 82), (1, 83), (2, 84), (3, 85), (4, 86), (7, 87), (8, 88), (9, 89), (10, 90), (11, 91), (12, 92), (13, 93), (14, 94), (15, 95), (16, 96), (18, 97), (19, 98)])) (CTree.leaf (Node.win 39677 795906 151118105352748859362315 49517602235519400742855115168))) (CTree.node 1 (CTree.leaf (Node.win 39933 532482 151118105362610104273931 39614081958108443597734936992)) (CTree.leaf (Node.branch 13 [(0, 17), (1, 18), (4, 19), (5, 37), (6, 38), (7, 56), (8, 57), (9, 75), (10, 76), (11, 77), (12, 78), (14, 79), (15, 80), (16, 81), (17, 99), (18, 100), (19, 101)]))))))))

private lemma baseAdj_iff : ∀ u < 20, ∀ y < 20, baseAdj.testBit (32 * u + y) = true ↔ y ∈ baseN.getD u [] := by
  decide +kernel

private lemma baseBr_ok : ∀ v < 20, branchMask.testBit v = true → (baseN.getD v []).length ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma proofDAG_ok : checkDAG baseAdj branchMask 20 12 19 proofDAG 4 baseAdj 102 = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_30618

theorem PEqualNP.Outside.L_lib_30618 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [15, 16], [5, 6], [6, 17], [7, 18], [8, 9], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [6, 7], [7, 8], [0, 1]]
    ∀ M : List (List ℕ), M.length = 20 →
      (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 19 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_30618.checkDAG_sound (by omega) (by omega) (by omega) PEqualNP.Outside.L_lib_30618.baseAdj_iff PEqualNP.Outside.L_lib_30618.baseBr_ok hM 4 PEqualNP.Outside.L_lib_30618.baseAdj 102 (fun u hu y hy hb => (hM u hu).1 y ((PEqualNP.Outside.L_lib_30618.baseAdj_iff u hu y hy).mp hb)) PEqualNP.Outside.L_lib_30618.proofDAG_ok
