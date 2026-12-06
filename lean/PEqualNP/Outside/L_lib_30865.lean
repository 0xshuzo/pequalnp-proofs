import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30865

def n0 : ℕ := 21
def a0 : ℕ := 0
def b0 : ℕ := 7
def NN : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 1]]

inductive Tree where
  | leaf (T S : ℕ)
  | node (v : ℕ) (ones : List (ℕ × Tree)) (sets : List (ℕ × Tree))
  | cut (k : ℕ)

def mask (l : List ℕ) : ℕ := l.foldr (fun w acc => 2 ^ w ||| acc) 0

def cnt (x : ℕ) : ℕ := ((List.range n0).filter fun w => x.testBit w).length

def cl (succ : List ℕ) (K : List (ℕ × ℕ)) (U : ℕ) : Bool :=
  (List.range n0).all fun v =>
    !U.testBit v || (succ.getD v 0 &&& U != 0) || K.any fun e => e.1 == v && (e.2 &&& U == e.2)

def cov (x v : ℕ) (ones sets : List (ℕ × Tree)) : Bool :=
  (List.range n0).all fun w =>
    w == v || x.testBit w || ones.any (fun e => e.1 == w) || sets.any (fun e => e.1.testBit w)

def chk (ob : ℕ → List ℕ → List (ℕ × ℕ) → Bool) : ℕ → Tree → List ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _ => false
  | _ + 1, .cut k, succ, K => ob k succ K
  | _ + 1, .leaf T S, succ, K =>
    T.testBit a0 && S.testBit b0 && (T &&& S == 0) && cl succ K T && cl succ K S
  | f + 1, .node v ones sets, succ, K =>
    decide (v < n0) && decide (cnt (succ.getD v 0) < 3) && cov (succ.getD v 0) v ones sets &&
      ones.all (fun e => chk ob f e.2 (succ.set v (succ.getD v 0 ||| 2 ^ e.1)) K) &&
      sets.all (fun e => chk ob f e.2 succ ((v, e.1) :: K))

abbrev Inv (M : List (List ℕ)) (succ : List ℕ) (K : List (ℕ × ℕ)) : Prop :=
  (∀ v w, (succ.getD v 0).testBit w = true → w ∈ M.getD v []) ∧
    (∀ e ∈ K, ∃ w ∈ M.getD e.1 [], e.2.testBit w = true)

abbrev Q (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = a0 ∧ q 0 = b0 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

theorem mask_bit {l : List ℕ} {w : ℕ} (h : (mask l).testBit w = true) : w ∈ l := by
  induction l with
  | nil => simp [mask] at h
  | cons x l ih =>
    simp only [mask, List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem walk {M : List (List ℕ)} {P : ℕ → Prop} (hP : ∀ v, P v → ∃ w ∈ M.getD v [], P w)
    {a : ℕ} (ha : P a) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) ∧ ∀ i, P (p i) := by
  classical
  let step : {x // P x} → {x // P x} := fun x => ⟨(hP x.1 x.2).choose, (hP x.1 x.2).choose_spec.2⟩
  let r : ℕ → {x // P x} := fun i => Nat.rec ⟨a, ha⟩ (fun _ x => step x) i
  exact ⟨fun i => (r i).1, rfl, fun i => (hP (r i).1 (r i).2).choose_spec.1, fun i => (r i).2⟩

theorem sound (M : List (List ℕ))
    (hM : ∀ v, v < n0 → (∀ w ∈ M.getD v [], w < n0 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (ob : ℕ → List ℕ → List (ℕ × ℕ) → Bool)
    (hob : ∀ k succ K, ob k succ K = true → Inv M succ K → Q M) :
    ∀ (f : ℕ) (t : Tree) (succ : List ℕ) (K : List (ℕ × ℕ)),
      Inv M succ K → chk ob f t succ K = true → Q M := by
  intro f
  induction f with
  | zero => intro t succ K _ h; simp [chk] at h
  | succ f ih =>
    intro t succ K hI h
    obtain ⟨hs, hK⟩ := hI
    cases t with
    | cut k =>
      simp only [chk] at h
      exact hob k succ K h ⟨hs, hK⟩
    | leaf T S =>
      simp only [chk, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hT, hS⟩, hTS⟩, cT⟩, cS⟩ := h
      have clo : ∀ U, cl succ K U = true → ∀ v, (v < n0 ∧ U.testBit v = true) →
          ∃ w ∈ M.getD v [], (w < n0 ∧ U.testBit w = true) := by
        intro U hU v hvU
        obtain ⟨hv, hUv⟩ := hvU
        simp only [cl, List.all_eq_true, List.mem_range] at hU
        have hc := hU v hv
        simp only [hUv, Bool.not_true, Bool.false_or, Bool.or_eq_true, bne_iff_ne, ne_eq,
          List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with h1 | ⟨e, he, hev, heU⟩
        · obtain ⟨w, hw⟩ := Nat.exists_testBit_of_ne_zero h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hw
          have hwM := hs v w hw.1
          exact ⟨w, hwM, ((hM v hv).1 w hwM).1, hw.2⟩
        · obtain ⟨w, hwM, hwX⟩ := hK e he
          rw [hev] at hwM
          refine ⟨w, hwM, ((hM v hv).1 w hwM).1, ?_⟩
          have hb : (e.2 &&& U).testBit w = e.2.testBit w := by rw [heU]
          rw [Nat.testBit_and, hwX, Bool.true_and] at hb
          exact hb
      obtain ⟨p, hp0, hp, hpT⟩ := walk (clo T cT) ⟨(by decide : a0 < n0), hT⟩
      obtain ⟨q, hq0, hq, hqS⟩ := walk (clo S cS) ⟨(by decide : b0 < n0), hS⟩
      refine ⟨p, q, hp0, hq0, fun i => ⟨hp i, hq i⟩, fun i j hij => ?_⟩
      have h1 := (hpT i).2
      have h2 := (hqS j).2
      rw [hij] at h1
      have hb : (T &&& S).testBit (q j) = true := by rw [Nat.testBit_and, h1, h2]; rfl
      rw [hTS] at hb
      simp at hb
    | node v ones sets =>
      simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hv, hc⟩, hcov⟩, hones⟩, hsets⟩ := h
      have hex : ∃ w ∈ M.getD v [], (succ.getD v 0).testBit w = false := by
        by_contra hno
        push Not at hno
        have sub : (M.getD v []).toFinset ⊆
            ((List.range n0).filter fun w => (succ.getD v 0).testBit w).toFinset := by
          intro w hw
          rw [List.mem_toFinset] at hw ⊢
          rw [List.mem_filter, List.mem_range]
          exact ⟨((hM v hv).1 w hw).1, by simpa using hno w hw⟩
        have c1 := Finset.card_le_card sub
        have c2 := List.toFinset_card_le ((List.range n0).filter fun w => (succ.getD v 0).testBit w)
        have c3 := (hM v hv).2
        unfold cnt at hc
        omega
      obtain ⟨w, hwM, hwb⟩ := hex
      have hwn := (hM v hv).1 w hwM
      simp only [cov, List.all_eq_true, List.mem_range] at hcov
      have hcw := hcov w hwn.1
      simp only [hwb, Bool.or_false, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcw
      rcases hcw with ((hwv | ⟨e, he, hew⟩) | ⟨e, he, hew⟩)
      · exact absurd hwv hwn.2
      · refine ih e.2 _ K ⟨?_, hK⟩ (hones e he)
        intro u x hx
        rw [List.getD_eq_getElem?_getD, List.getElem?_set] at hx
        split_ifs at hx with h1 h2
        · subst h1
          simp only [Option.getD_some, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
            decide_eq_true_eq] at hx
          rcases hx with hx | hx
          · exact hs v x hx
          · rw [← hx, hew]; exact hwM
        · simp at hx
        · rw [← List.getD_eq_getElem?_getD] at hx; exact hs u x hx
      · refine ih e.2 succ _ ⟨hs, ?_⟩ (hsets e he)
        intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact ⟨w, hwM, hew⟩
        · exact hK e' he'

def nob : ℕ → List ℕ → List (ℕ × ℕ) → Bool := fun _ _ _ => false

theorem nob_ok (M : List (List ℕ)) : ∀ k succ K, nob k succ K = true → Inv M succ K → Q M := by
  intro k succ K h
  simp [nob] at h

def P0 : Tree :=
  .node 18 [
    (1,
      .node 16 [
        (1,
          .node 14 [
            (1,
              .node 12 [
                (1,
                  .node 10 [
                    (1,
                      .node 8 [
                        (1,
                          .node 19 [
                            (2,
                              .node 2 [
                                (1,
                                  .node 0 [
                                    (7,
                                      .node 20 [
                                        (2,
                                          .node 1 [
                                            (5,
                                              .node 3 []
                                                [
                                                (2097028, .leaf 99 2097036),
                                                (67, .leaf 75 2097076)]),
                                            (7,
                                              .node 5 [
                                                (8, .leaf 299 2096852),
                                                (9, .leaf 555 2096596),
                                                (10, .leaf 1067 2096084),
                                                (12, .leaf 4139 2093012),
                                                (14, .leaf 16427 2080724),
                                                (16, .leaf 65579 2031572),
                                                (18, .leaf 262187 1834964),
                                                (20, .leaf 1048619 1048532)]
                                                [
                                                (698379, .leaf 698411 1398740),
                                                (20, .leaf 61 2097090)]),
                                            (8, .leaf 259 2096892),
                                            (9, .leaf 515 2096636),
                                            (10, .leaf 1027 2096124),
                                            (12, .leaf 4099 2093052),
                                            (14, .leaf 16387 2080764),
                                            (16, .leaf 65539 2031612),
                                            (18, .leaf 262147 1835004),
                                            (20, .leaf 1048579 1048572)]
                                            [
                                            (698369, .leaf 698371 1398780),
                                            (80, .leaf 83 2097068)])]
                                        [
                                        (1048568, .leaf 7 2097144)]),
                                    (9, .leaf 513 2096638)]
                                    [
                                    (1398136, .leaf 1398137 699014),
                                    (698368, .leaf 1047553 1049086)]),
                                (6,
                                  .node 4 []
                                    [
                                    (1048452, .leaf 107 1048468),
                                    (1048587, .leaf 1048603 1048548)])]
                                [
                                (1048480, .leaf 91 1048484),
                                (1048577, .leaf 1048581 524282)]),
                            (4,
                              .node 2 [
                                (5,
                                  .node 4 []
                                    [
                                    (1048452, .leaf 107 1048468),
                                    (10, .leaf 1398117 699034),
                                    (1048577, .leaf 1048597 524266)]),
                                (7,
                                  .node 4 [
                                    (1,
                                      .node 1 [
                                        (5,
                                          .node 3 [
                                            (7,
                                              .node 5 [
                                                (9, .leaf 559 1048016),
                                                (10, .leaf 1071 1047504),
                                                (20, .leaf 1048623 1048528)]
                                                [
                                                (1046549, .leaf 1046581 1050570),
                                                (266, .leaf 303 1048272)]),
                                            (8, .leaf 271 1048304),
                                            (9, .leaf 527 1048048),
                                            (10, .leaf 1039 1047536),
                                            (20, .leaf 1048591 1048560)]
                                            [
                                            (1046533, .leaf 1046541 1050610),
                                            (66, .leaf 79 1048496)]),
                                        (8, .leaf 259 1048316),
                                        (10, .leaf 1027 1047548),
                                        (12, .leaf 4099 1044476),
                                        (14, .leaf 16387 1032188),
                                        (16, .leaf 65539 983036),
                                        (18, .leaf 262147 786428),
                                        (20, .leaf 1048579 1048572)]
                                        [
                                        (699024, .leaf 1398125 699026),
                                        (65, .leaf 67 1048508)]),
                                    (3,
                                      .node 0 [
                                        (7,
                                          .node 1 [
                                            (4,
                                              .node 3 [
                                                (7,
                                                  .node 5 [
                                                    (4, .leaf 53 2097098),
                                                    (9, .leaf 559 1048016),
                                                    (10, .leaf 1071 1047504),
                                                    (20, .leaf 1048623 1048528)]
                                                    [
                                                    (1046541, .leaf 1046573 1050578),
                                                    (258, .leaf 303 1048272)]),
                                                (8, .leaf 271 1048304),
                                                (9, .leaf 527 1048048),
                                                (10, .leaf 1039 1047536),
                                                (20, .leaf 1048591 1048560)]
                                                [
                                                (1046533, .leaf 1046541 1050610),
                                                (66, .leaf 79 1048496)]),
                                            (0, .leaf 3 1048572)]
                                            [
                                            (2097120, .leaf 29 2097122)]),
                                        (9, .leaf 513 2096638)]
                                        [
                                        (1047552, .leaf 1047553 1049086),
                                        (1048928, .leaf 1398113 699038),
                                        (24, .leaf 25 2097126)])]
                                    [
                                    (1048452, .leaf 107 1048468),
                                    (1048577, .leaf 1048597 524266)]),
                                (8, .leaf 263 1048312),
                                (9, .leaf 519 1048056),
                                (10, .leaf 1031 1047544),
                                (20, .leaf 1048583 1048568)]
                                [
                                (1046529, .leaf 1046533 1050618),
                                (66, .leaf 71 1048504)]),
                            (6,
                              .node 4 [
                                (7,
                                  .node 20 [
                                    (6,
                                      .node 5 [
                                        (8, .leaf 319 2096832),
                                        (9, .leaf 575 2096576),
                                        (10, .leaf 1087 2096064),
                                        (12, .leaf 4159 2092992),
                                        (14, .leaf 16447 2080704),
                                        (16, .leaf 65599 2031552),
                                        (18, .leaf 262207 1834944),
                                        (20, .leaf 1048639 1048512)]
                                        [
                                        (698399, .leaf 698431 1398720)])]
                                    [
                                    (1048468, .leaf 107 2097044),
                                    (40, .leaf 87 2097064)]),
                                (9, .leaf 543 1048032),
                                (10, .leaf 1055 1047520),
                                (20, .leaf 1048607 1048544)]
                                [
                                (1046533, .leaf 1046549 1050602),
                                (266, .leaf 287 1048288)]),
                            (1, .leaf 1398101 699050)]
                            [
                            (524200, .leaf 87 1048488)]),
                        (20, .leaf 1048917 523946)]
                        [
                        (1046613, .leaf 1046869 1050282),
                        (168, .leaf 87 424)]),
                    (20, .leaf 1049941 522922)]
                    [
                    (1040725, .leaf 1041749 1055402),
                    (680, .leaf 87 1960)]),
                (20, .leaf 1054037 518826)]
                [
                (1017173, .leaf 1021269 1075882),
                (2728, .leaf 87 8104)]),
            (20, .leaf 1070421 502442)]
            [
            (922965, .leaf 939349 1157802),
            (10920, .leaf 87 32680)]),
        (20, .leaf 1135957 436906)]
        [
        (65448, .leaf 87 130984),
        (524373, .leaf 611669 1485482)])]
    [
    (262056, .leaf 87 524200),
    (85, .leaf 349525 1747626)]

def S0 : List ℕ := [6, 12, 24, 48, 96, 192, 386, 768, 1536, 3073, 6144, 12288, 24576, 49152, 98304, 196608, 393216, 786432, 1572864, 1048577, 3]

def K0 : List (ℕ × ℕ) := [(7, 698453)]

theorem A0 : chk nob 15 P0 S0 K0 = true := by decide +kernel

def P1 : Tree :=
  .node 12 [
    (1,
      .node 10 [
        (1,
          .node 8 [
            (1,
              .node 19 [
                (2,
                  .node 1 []
                    [
                    (2097056, .leaf 93 2097058),
                    (81, .leaf 339 1048236)]),
                (4,
                  .node 1 [
                    (4,
                      .node 3 [
                        (7,
                          .node 5 [
                            (4, .leaf 53 2097098),
                            (9, .leaf 559 1048016),
                            (10, .leaf 1071 1047504),
                            (20, .leaf 1048623 1048528)]
                            [
                            (1046541, .leaf 1046573 1050578),
                            (258, .leaf 303 1048272)]),
                        (8, .leaf 271 1048304),
                        (9, .leaf 527 1048048),
                        (10, .leaf 1039 1047536),
                        (20, .leaf 1048591 1048560)]
                        [
                        (1046533, .leaf 1046541 1050610),
                        (66, .leaf 79 1048496)])]
                    [
                    (2097056, .leaf 93 2097058),
                    (65, .leaf 323 1048252)]),
                (6,
                  .node 4 [
                    (7,
                      .node 1 [
                        (6,
                          .node 5 [
                            (9, .leaf 575 1048000),
                            (10, .leaf 1087 1047488),
                            (20, .leaf 1048639 1048512)]
                            [
                            (1046557, .leaf 1046589 1050562),
                            (258, .leaf 319 1048256)]),
                        (0, .leaf 3 1048572),
                        (5, .leaf 93 2097058)]
                        [
                        (2097040, .leaf 109 2097042)]),
                    (9, .leaf 543 1048032),
                    (10, .leaf 1055 1047520),
                    (20, .leaf 1048607 1048544)]
                    [
                    (1046533, .leaf 1046549 1050602),
                    (266, .leaf 287 1048288)]),
                (1, .leaf 1398101 699050),
                (8, .leaf 95 1048480)]
                [
                (523944, .leaf 343 1048232)]),
            (3,
              .node 1 [
                (4,
                  .node 4 [
                    (3,
                      .node 19 [
                        (4,
                          .node 2 [
                            (7,
                              .node 0 [
                                (7,
                                  .node 3 [
                                    (7,
                                      .node 5 [
                                        (9, .leaf 559 1048016),
                                        (10, .leaf 1071 1047504),
                                        (19, .leaf 524343 456),
                                        (20, .leaf 1048623 1048528)]
                                        [
                                        (6167, .leaf 6199 456),
                                        (264, .leaf 303 1048272),
                                        (24576, .leaf 24631 456),
                                        (98304, .leaf 98359 456),
                                        (393216, .leaf 393271 456)]),
                                    (8, .leaf 271 1048304),
                                    (9, .leaf 527 1048048),
                                    (10, .leaf 1039 1047536),
                                    (20, .leaf 1048591 1048560)]
                                    [
                                    (1046533, .leaf 1046541 1050610),
                                    (66, .leaf 79 1048496)]),
                                (9, .leaf 513 2096638),
                                (20, .leaf 1048577 1048574)]
                                [
                                (1047552, .leaf 1047553 1049086),
                                (104, .leaf 105 2097030),
                                (272, .leaf 281 2096870)]),
                            (9, .leaf 519 1048056),
                            (19, .leaf 524295 504),
                            (20, .leaf 1048583 1048568)]
                            [
                            (1379, .leaf 1383 1047192),
                            (6144, .leaf 6151 1040888),
                            (24576, .leaf 24583 1016312),
                            (98304, .leaf 98311 918008),
                            (393216, .leaf 393223 524792)]),
                        (2, .leaf 1363 1047212)]
                        [
                        (524256, .leaf 31 1048544),
                        (10, .leaf 1398101 699050)])]
                    [
                    (2097026, .leaf 109 2097042),
                    (5, .leaf 23 488)]),
                (6,
                  .node 4 [
                    (7,
                      .node 19 [
                        (6,
                          .node 5 [
                            (9, .leaf 575 1048000),
                            (10, .leaf 1087 1047488),
                            (20, .leaf 1048639 1048512)]
                            [
                            (1046557, .leaf 1046589 1050562),
                            (258, .leaf 319 1048256)])]
                        [
                        (524180, .leaf 107 1048468),
                        (42, .leaf 1398101 699050)]),
                    (9, .leaf 535 488),
                    (10, .leaf 1047 488),
                    (19, .leaf 524311 488),
                    (20, .leaf 1048599 488)]
                    [
                    (6151, .leaf 6167 488),
                    (264, .leaf 285 2096866),
                    (24576, .leaf 24599 488),
                    (98304, .leaf 98327 488),
                    (393216, .leaf 393239 488)]),
                (0, .leaf 3 508)]
                [
                (2097056, .leaf 93 2097058)]),
            (20, .leaf 1048917 523946)]
            [
            (1046613, .leaf 1046869 1050282),
            (160, .leaf 95 416)]),
        (3,
          .node 8 [
            (3,
              .node 1 [
                (4,
                  .node 4 [
                    (3,
                      .node 19 [
                        (4,
                          .node 2 [
                            (7,
                              .node 0 [
                                (7,
                                  .node 3 [
                                    (7,
                                      .node 5 [
                                        (9, .leaf 559 1048016),
                                        (10, .leaf 1071 1047504),
                                        (19, .leaf 524343 1992),
                                        (20, .leaf 1048623 1048528)]
                                        [
                                        (6167, .leaf 6199 1992),
                                        (264, .leaf 303 1048272),
                                        (24576, .leaf 24631 1992),
                                        (98304, .leaf 98359 1992),
                                        (393216, .leaf 393271 1992)]),
                                    (8, .leaf 271 1048304),
                                    (9, .leaf 527 1048048),
                                    (10, .leaf 1039 1047536),
                                    (12, .leaf 4111 1044464),
                                    (20, .leaf 1048591 1048560)]
                                    [
                                    (1042437, .leaf 1042445 1054706),
                                    (66, .leaf 79 1048496)]),
                                (9, .leaf 513 2096638),
                                (10, .leaf 1049 2096102),
                                (20, .leaf 1048577 1048574)]
                                [
                                (1046528, .leaf 1046529 1050622),
                                (104, .leaf 105 2097030),
                                (272, .leaf 281 2096870)]),
                            (9, .leaf 519 1048056),
                            (11, .leaf 7175 1040888),
                            (19, .leaf 524295 2040),
                            (20, .leaf 1048583 1048568)]
                            [
                            (5475, .leaf 5479 1043096),
                            (24576, .leaf 24583 1017848),
                            (98304, .leaf 98311 919544),
                            (393216, .leaf 393223 526328)]),
                        (2, .leaf 5459 1043116)]
                        [
                        (524256, .leaf 31 1048544),
                        (10, .leaf 1398101 699050)])]
                    [
                    (2097026, .leaf 109 2097042),
                    (5, .leaf 23 2024)]),
                (6,
                  .node 4 [
                    (7,
                      .node 19 [
                        (6,
                          .node 5 [
                            (9, .leaf 575 1048000),
                            (10, .leaf 1087 1047488),
                            (12, .leaf 4159 1044416),
                            (20, .leaf 1048639 1048512)]
                            [
                            (1042461, .leaf 1042493 1054658),
                            (258, .leaf 319 1048256)])]
                        [
                        (524180, .leaf 107 1048468),
                        (42, .leaf 1398101 699050)]),
                    (9, .leaf 535 1512),
                    (19, .leaf 524311 2024),
                    (20, .leaf 1048599 2024)]
                    [
                    (7175, .leaf 7191 488),
                    (264, .leaf 285 2096866),
                    (24576, .leaf 24599 2024),
                    (98304, .leaf 98327 2024),
                    (393216, .leaf 393239 2024)]),
                (0, .leaf 3 2044)]
                [
                (2097056, .leaf 93 2097058)]),
            (19, .leaf 524631 1704),
            (20, .leaf 1048919 1704)]
            [
            (6231, .leaf 6487 1704),
            (160, .leaf 95 416),
            (24576, .leaf 24919 1704),
            (98304, .leaf 98647 1704),
            (393216, .leaf 393559 1704)]),
        (20, .leaf 1049941 522922)]
        [
        (1040725, .leaf 1041749 1055402),
        (672, .leaf 95 1952)]),
    (3,
      .node 10 [
        (3,
          .node 8 [
            (3,
              .node 1 [
                (4,
                  .node 4 [
                    (3,
                      .node 19 [
                        (4,
                          .node 2 [
                            (7,
                              .node 0 [
                                (7,
                                  .node 3 [
                                    (7,
                                      .node 5 [
                                        (9, .leaf 559 1048016),
                                        (10, .leaf 1071 1047504),
                                        (19, .leaf 524343 8136),
                                        (20, .leaf 1048623 1048528)]
                                        [
                                        (30743, .leaf 30775 1992),
                                        (264, .leaf 303 1048272),
                                        (98304, .leaf 98359 8136),
                                        (393216, .leaf 393271 8136)]),
                                    (8, .leaf 271 1048304),
                                    (9, .leaf 527 1048048),
                                    (10, .leaf 1039 1047536),
                                    (12, .leaf 4111 1044464),
                                    (14, .leaf 16399 1032176),
                                    (20, .leaf 1048591 1048560)]
                                    [
                                    (1026053, .leaf 1026061 1071090),
                                    (66, .leaf 79 1048496)]),
                                (9, .leaf 513 2096638),
                                (10, .leaf 1049 2096102),
                                (20, .leaf 1048577 1048574)]
                                [
                                (1046528, .leaf 1046529 1050622),
                                (104, .leaf 105 2097030),
                                (272, .leaf 281 2096870)]),
                            (9, .leaf 519 1048056),
                            (19, .leaf 524295 8184),
                            (20, .leaf 1048583 1048568)]
                            [
                            (21859, .leaf 21863 1026712),
                            (10240, .leaf 31751 1016312),
                            (98304, .leaf 98311 925688),
                            (393216, .leaf 393223 532472)]),
                        (2, .leaf 21843 1026732)]
                        [
                        (524256, .leaf 31 1048544),
                        (10, .leaf 1398101 699050)])]
                    [
                    (2097026, .leaf 109 2097042),
                    (5, .leaf 23 8168)]),
                (6,
                  .node 4 [
                    (7,
                      .node 19 [
                        (6,
                          .node 5 [
                            (9, .leaf 575 1048000),
                            (10, .leaf 1087 1047488),
                            (12, .leaf 4159 1044416),
                            (14, .leaf 16447 1032128),
                            (20, .leaf 1048639 1048512)]
                            [
                            (1026077, .leaf 1026109 1071042),
                            (258, .leaf 319 1048256)])]
                        [
                        (524180, .leaf 107 1048468),
                        (42, .leaf 1398101 699050)]),
                    (9, .leaf 535 7656),
                    (19, .leaf 524311 8168),
                    (20, .leaf 1048599 8168)]
                    [
                    (31751, .leaf 31767 488),
                    (264, .leaf 285 2096866),
                    (98304, .leaf 98327 8168),
                    (393216, .leaf 393239 8168)]),
                (0, .leaf 3 8188)]
                [
                (2097056, .leaf 93 2097058)]),
            (19, .leaf 524631 7848),
            (20, .leaf 1048919 7848)]
            [
            (30807, .leaf 31063 1704),
            (160, .leaf 95 416),
            (98304, .leaf 98647 7848),
            (393216, .leaf 393559 7848)]),
        (19, .leaf 525655 6824),
        (20, .leaf 1049943 6824)]
        [
        (24919, .leaf 25943 6824),
        (672, .leaf 95 1952),
        (98304, .leaf 99671 6824),
        (393216, .leaf 394583 6824)]),
    (20, .leaf 1054037 518826)]
    [
    (1017173, .leaf 1021269 1075882),
    (2720, .leaf 95 8096)]

def S1 : List ℕ := [6, 12, 24, 48, 96, 192, 392, 768, 1536, 3073, 6144, 12288, 24576, 49152, 98306, 196608, 393218, 786432, 1572866, 1048577, 3]

def K1 : List (ℕ × ℕ) := [(7, 698453)]

theorem A1 : chk nob 12 P1 S1 K1 = true := by decide +kernel

def P2 : Tree :=
  .node 12 [
    (3,
      .node 10 [
        (3,
          .node 8 [
            (3,
              .node 1 [
                (4,
                  .node 4 [
                    (3,
                      .node 19 [
                        (4,
                          .node 2 [
                            (7,
                              .node 0 [
                                (7,
                                  .node 3 [
                                    (7,
                                      .node 5 [
                                        (9, .leaf 559 1048016),
                                        (10, .leaf 1071 1047504),
                                        (19, .leaf 524343 32712),
                                        (20, .leaf 1048623 1048528)]
                                        [
                                        (129047, .leaf 129079 1992),
                                        (264, .leaf 303 1048272),
                                        (393216, .leaf 393271 32712)]),
                                    (8, .leaf 271 1048304),
                                    (9, .leaf 527 1048048),
                                    (10, .leaf 1039 1047536),
                                    (12, .leaf 4111 1044464),
                                    (14, .leaf 16399 1032176),
                                    (16, .leaf 65551 983024),
                                    (20, .leaf 1048591 1048560)]
                                    [
                                    (960517, .leaf 960525 1136626),
                                    (66, .leaf 79 1048496)]),
                                (9, .leaf 513 2096638),
                                (10, .leaf 1049 2096102),
                                (20, .leaf 1048577 1048574)]
                                [
                                (1046528, .leaf 1046529 1050622),
                                (104, .leaf 105 2097030),
                                (272, .leaf 281 2096870)]),
                            (9, .leaf 519 1048056),
                            (19, .leaf 524295 32760),
                            (20, .leaf 1048583 1048568)]
                            [
                            (87395, .leaf 87399 961176),
                            (43008, .leaf 130055 918008),
                            (393216, .leaf 393223 557048)]),
                        (2, .leaf 87379 961196)]
                        [
                        (524256, .leaf 31 1048544),
                        (10, .leaf 1398101 699050)])]
                    [
                    (2097026, .leaf 109 2097042),
                    (5, .leaf 23 32744)]),
                (6,
                  .node 4 [
                    (7,
                      .node 19 [
                        (6,
                          .node 5 [
                            (9, .leaf 575 1048000),
                            (10, .leaf 1087 1047488),
                            (12, .leaf 4159 1044416),
                            (14, .leaf 16447 1032128),
                            (16, .leaf 65599 982976),
                            (20, .leaf 1048639 1048512)]
                            [
                            (960541, .leaf 960573 1136578),
                            (258, .leaf 319 1048256)])]
                        [
                        (524180, .leaf 107 1048468),
                        (42, .leaf 1398101 699050)]),
                    (9, .leaf 535 32232),
                    (19, .leaf 524311 32744),
                    (20, .leaf 1048599 32744)]
                    [
                    (130055, .leaf 130071 488),
                    (264, .leaf 285 2096866),
                    (393216, .leaf 393239 32744)]),
                (0, .leaf 3 32764)]
                [
                (2097056, .leaf 93 2097058)]),
            (19, .leaf 524631 32424),
            (20, .leaf 1048919 32424)]
            [
            (129111, .leaf 129367 1704),
            (160, .leaf 95 416),
            (393216, .leaf 393559 32424)]),
        (19, .leaf 525655 31400),
        (20, .leaf 1049943 31400)]
        [
        (123223, .leaf 124247 6824),
        (672, .leaf 95 1952),
        (393216, .leaf 394583 31400)]),
    (19, .leaf 529751 27304),
    (20, .leaf 1054039 27304)]
    [
    (99671, .leaf 103767 27304),
    (2720, .leaf 95 8096),
    (393216, .leaf 398679 27304)]

def S2 : List ℕ := [6, 12, 24, 48, 96, 192, 392, 768, 1536, 3073, 6144, 12288, 24576, 49152, 98312, 196608, 393218, 786432, 1572866, 1048577, 3]

def K2 : List (ℕ × ℕ) := [(7, 698453)]

theorem A2 : chk nob 12 P2 S2 K2 = true := by decide +kernel

def P3 : Tree :=
  .node 14 [
    (3,
      .node 12 [
        (3,
          .node 10 [
            (3,
              .node 8 [
                (3,
                  .node 1 [
                    (4,
                      .node 4 [
                        (3,
                          .node 19 [
                            (4,
                              .node 2 [
                                (7,
                                  .node 0 [
                                    (7,
                                      .node 3 [
                                        (7,
                                          .node 5 [
                                            (9, .leaf 559 1048016),
                                            (10, .leaf 1071 1047504),
                                            (19, .leaf 524343 131016),
                                            (20, .leaf 1048623 1048528)]
                                            [
                                            (522263, .leaf 522295 1992),
                                            (264, .leaf 303 1048272)]),
                                        (8, .leaf 271 1048304),
                                        (9, .leaf 527 1048048),
                                        (10, .leaf 1039 1047536),
                                        (12, .leaf 4111 1044464),
                                        (14, .leaf 16399 1032176),
                                        (16, .leaf 65551 983024),
                                        (18, .leaf 262159 786416),
                                        (20, .leaf 1048591 1048560)]
                                        [
                                        (698373, .leaf 698381 1398770),
                                        (66, .leaf 79 1048496)]),
                                    (9, .leaf 513 2096638),
                                    (10, .leaf 1049 2096102),
                                    (20, .leaf 1048577 1048574)]
                                    [
                                    (1046528, .leaf 1046529 1050622),
                                    (104, .leaf 105 2097030),
                                    (272, .leaf 281 2096870)]),
                                (9, .leaf 519 1048056),
                                (19, .leaf 524295 131064),
                                (20, .leaf 1048583 1048568)]
                                [
                                (523267, .leaf 523271 524792),
                                (352, .leaf 349543 699032)]),
                            (2, .leaf 349523 699052)]
                            [
                            (524256, .leaf 31 1048544),
                            (10, .leaf 1398101 699050)])]
                        [
                        (2097026, .leaf 109 2097042),
                        (5, .leaf 23 131048)]),
                    (6,
                      .node 4 [
                        (7,
                          .node 19 [
                            (6,
                              .node 5 [
                                (9, .leaf 575 1048000),
                                (10, .leaf 1087 1047488),
                                (12, .leaf 4159 1044416),
                                (14, .leaf 16447 1032128),
                                (16, .leaf 65599 982976),
                                (18, .leaf 262207 786368),
                                (20, .leaf 1048639 1048512)]
                                [
                                (698397, .leaf 698429 1398722),
                                (258, .leaf 319 1048256)])]
                            [
                            (524180, .leaf 107 1048468),
                            (42, .leaf 1398101 699050)]),
                        (9, .leaf 535 130536),
                        (19, .leaf 524311 131048),
                        (20, .leaf 1048599 131048)]
                        [
                        (523271, .leaf 523287 488),
                        (264, .leaf 285 2096866)]),
                    (0, .leaf 3 131068)]
                    [
                    (2097056, .leaf 93 2097058)]),
                (19, .leaf 524631 130728),
                (20, .leaf 1048919 130728)]
                [
                (522327, .leaf 522583 1704),
                (160, .leaf 95 416)]),
            (19, .leaf 525655 129704),
            (20, .leaf 1049943 129704)]
            [
            (516439, .leaf 517463 6824),
            (672, .leaf 95 1952)]),
        (19, .leaf 529751 125608),
        (20, .leaf 1054039 125608)]
        [
        (492887, .leaf 496983 27304),
        (2720, .leaf 95 8096)]),
    (19, .leaf 546135 109224),
    (20, .leaf 1070423 109224)]
    [
    (398679, .leaf 415063 109224),
    (10912, .leaf 95 32672)]

def S3 : List ℕ := [6, 12, 24, 48, 96, 192, 392, 768, 1536, 3073, 6144, 12288, 24576, 49152, 98304, 196608, 393224, 786432, 1572866, 1048577, 3]

def K3 : List (ℕ × ℕ) := [(7, 698453)]

theorem A3 : chk nob 13 P3 S3 K3 = true := by decide +kernel

def P4 : Tree :=
  .node 16 [
    (3,
      .node 14 [
        (3,
          .node 12 [
            (3,
              .node 10 [
                (3,
                  .node 8 [
                    (3,
                      .node 1 [
                        (4,
                          .node 4 [
                            (3,
                              .node 19 [
                                (4,
                                  .node 2 [
                                    (7,
                                      .node 0 [
                                        (7,
                                          .node 3 [
                                            (7,
                                              .node 5 [
                                                (9, .leaf 559 1048016),
                                                (10, .leaf 1071 1047504),
                                                (20, .leaf 1048623 1048528)]
                                                [
                                                (1046551, .leaf 1046583 1992),
                                                (264, .leaf 303 1048272)]),
                                            (8, .leaf 271 1048304),
                                            (9, .leaf 527 1048048),
                                            (10, .leaf 1039 1047536),
                                            (12, .leaf 4111 1044464),
                                            (14, .leaf 16399 1032176),
                                            (16, .leaf 65551 983024),
                                            (18, .leaf 262159 786416),
                                            (20, .leaf 1048591 1048560)]
                                            [
                                            (698373, .leaf 698381 1398770),
                                            (66, .leaf 79 1048496)]),
                                        (9, .leaf 513 2096638),
                                        (10, .leaf 1049 2096102),
                                        (20, .leaf 1048577 1048574)]
                                        [
                                        (1046528, .leaf 1046529 1050622),
                                        (104, .leaf 105 2097030),
                                        (272, .leaf 281 2096870)]),
                                    (9, .leaf 519 1048056)]
                                    [
                                    (1047555, .leaf 1047559 504),
                                    (1048928, .leaf 1398119 699032)]),
                                (2, .leaf 1398099 699052)]
                                [
                                (524256, .leaf 31 1048544),
                                (10, .leaf 1398101 699050)])]
                            [
                            (2097026, .leaf 109 2097042),
                            (5, .leaf 23 524264)]),
                        (6,
                          .node 4 [
                            (7,
                              .node 19 [
                                (6,
                                  .node 5 [
                                    (9, .leaf 575 1048000),
                                    (10, .leaf 1087 1047488),
                                    (12, .leaf 4159 1044416),
                                    (14, .leaf 16447 1032128),
                                    (16, .leaf 65599 982976),
                                    (18, .leaf 262207 786368),
                                    (20, .leaf 1048639 1048512)]
                                    [
                                    (698397, .leaf 698429 1398722),
                                    (258, .leaf 319 1048256)])]
                                [
                                (524180, .leaf 107 1048468),
                                (42, .leaf 1398101 699050)]),
                            (9, .leaf 535 523752),
                            (20, .leaf 1048599 524264)]
                            [
                            (1047559, .leaf 1047575 488),
                            (264, .leaf 285 2096866)]),
                        (0, .leaf 3 524284)]
                        [
                        (2097056, .leaf 93 2097058)]),
                    (20, .leaf 1048919 523944)]
                    [
                    (1046615, .leaf 1046871 1704),
                    (160, .leaf 95 416)]),
                (20, .leaf 1049943 522920)]
                [
                (1040727, .leaf 1041751 6824),
                (672, .leaf 95 1952)]),
            (20, .leaf 1054039 518824)]
            [
            (1017175, .leaf 1021271 27304),
            (2720, .leaf 95 8096)]),
        (20, .leaf 1070423 502440)]
        [
        (922967, .leaf 939351 109224),
        (10912, .leaf 95 32672)]),
    (20, .leaf 1135959 436904)]
    [
    (65440, .leaf 95 130976),
    (524375, .leaf 611671 436904)]

def S4 : List ℕ := [6, 12, 24, 48, 96, 192, 392, 768, 1536, 3073, 6144, 12288, 24576, 49152, 98304, 196608, 393216, 786432, 1572872, 1048577, 3]

def K4 : List (ℕ × ℕ) := [(7, 698453)]

theorem A4 : chk nob 14 P4 S4 K4 = true := by decide +kernel

def P5 : Tree :=
  .node 0 [
    (3,
      .node 3 [
        (2,
          .node 1 [
            (0, .leaf 3 1020)]
            [
            (2097136, .leaf 13 2097138)]),
        (7,
          .node 5 [
            (20, .leaf 1048619 980)]
            [
            (1047819, .leaf 1047851 724),
            (532, .leaf 565 2096586)]),
        (9, .leaf 698889 1398262),
        (20, .leaf 1048587 1012)]
        [
        (1047875, .leaf 1047883 692)]),
    (5,
      .node 3 []
        [
        (1047875, .leaf 1047883 692),
        (1049220, .leaf 1047905 1049230)]),
    (7,
      .node 1 [
        (5,
          .node 3 [
            (20, .leaf 1048587 1012)]
            [
            (1047875, .leaf 1047883 692),
            (644, .leaf 1047907 652)]),
        (7,
          .node 5 [
            (20, .leaf 1048619 980)]
            [
            (1047819, .leaf 1047851 724),
            (532, .leaf 573 2096578)]),
        (9,
          .node 5 [
            (9,
              .node 3 [
                (9,
                  .node 19 [
                    (2,
                      .node 17 [
                        (2,
                          .node 15 [
                            (2,
                              .node 13 [
                                (2,
                                  .node 11 [
                                    (2,
                                      .node 20 [
                                        (9,
                                          .node 18 [
                                            (9,
                                              .node 6 [
                                                (10,
                                                  .node 8 []
                                                    [
                                                    (2093226, .leaf 3157 2093482),
                                                    (2133, .leaf 2431 2094720)]),
                                                (13, .leaf 8319 2088832),
                                                (15, .leaf 32895 2064256),
                                                (17, .leaf 131199 1965952),
                                                (19, .leaf 524415 1572736),
                                                (20, .leaf 1048703 524160)]
                                                [
                                                (348693, .leaf 348757 1748394),
                                                (2090, .leaf 2175 2094976)])]
                                            [
                                            (87423, .leaf 349567 1747584),
                                            (174208, .leaf 575 523712)])]
                                        [
                                        (1048048, .leaf 527 2096624),
                                        (12, .leaf 698883 1398268)]),
                                    (20, .leaf 1051179 1045972)]
                                    [
                                    (1032747, .leaf 1034795 13780),
                                    (1488, .leaf 559 3536)]),
                                (20, .leaf 1059371 1037780)]
                                [
                                (985643, .leaf 993835 54740),
                                (5584, .leaf 559 15824)]),
                            (20, .leaf 1092139 1005012)]
                            [
                            (32208, .leaf 559 64976),
                            (786987, .leaf 829995 218580)])]
                        [
                        (130512, .leaf 559 261584),
                        (1049131, .leaf 1223211 873940)]),
                    (3, .leaf 1398135 699016),
                    (5, .leaf 1398111 699040)]
                    [
                    (523728, .leaf 559 1048016),
                    (514, .leaf 1398141 699010)])]
                [
                (2096578, .leaf 565 2096586),
                (5, .leaf 13 2097138)]),
            (20, .leaf 1048619 980)]
            [
            (1047819, .leaf 1047851 724),
            (20, .leaf 61 2097090)]),
        (20, .leaf 1048579 1020)]
        [
        (1047889, .leaf 1047891 684)]),
    (9, .leaf 698881 1398270),
    (20, .leaf 1048577 1022)]
    [
    (1047888, .leaf 1047889 1049262)]

def S5 : List ℕ := [6, 12, 24, 48, 96, 192, 384, 768, 1536, 3076, 6144, 12288, 24576, 49152, 98304, 196608, 393216, 786432, 1572864, 1048577, 3]

def K5 : List (ℕ × ℕ) := [(7, 698453)]

theorem A5 : chk nob 15 P5 S5 K5 = true := by decide +kernel

def P6 : Tree :=
  .node 2 [
    (5,
      .node 5 [
        (4,
          .node 3 []
            [
            (2097090, .leaf 53 2097098),
            (5, .leaf 15 1008)]),
        (9, .leaf 698917 1398234),
        (20, .leaf 1048623 976)]
        [
        (1047823, .leaf 1047855 720)]),
    (7,
      .node 3 [
        (7,
          .node 5 [
            (20, .leaf 1048623 976)]
            [
            (1047823, .leaf 1047855 720),
            (528, .leaf 565 2096586)]),
        (9,
          .node 1 [
            (9,
              .node 5 [
                (9,
                  .node 0 [
                    (7,
                      .node 19 [
                        (4,
                          .node 17 [
                            (4,
                              .node 15 [
                                (4,
                                  .node 13 [
                                    (4,
                                      .node 11 [
                                        (4,
                                          .node 20 [
                                            (9,
                                              .node 18 [
                                                (9,
                                                  .node 6 [
                                                    (10,
                                                      .node 8 []
                                                        [
                                                        (2093226, .leaf 3157 2093482),
                                                        (2133, .leaf 2431 2094720)]),
                                                    (13, .leaf 8319 2088832),
                                                    (15, .leaf 32895 2064256),
                                                    (17, .leaf 131199 1965952),
                                                    (19, .leaf 524415 1572736),
                                                    (20, .leaf 1048703 524160)]
                                                    [
                                                    (348693, .leaf 348757 1748394),
                                                    (2090, .leaf 2175 2094976)])]
                                                [
                                                (87423, .leaf 349567 1747584),
                                                (174208, .leaf 575 523712)])]
                                            [
                                            (1048004, .leaf 571 2096580),
                                            (56, .leaf 698883 1398268)]),
                                        (20, .leaf 1051183 1045968)]
                                        [
                                        (1032751, .leaf 1034799 13776),
                                        (1472, .leaf 575 3520)]),
                                    (20, .leaf 1059375 1037776)]
                                    [
                                    (985647, .leaf 993839 54736),
                                    (5568, .leaf 575 15808)]),
                                (20, .leaf 1092143 1005008)]
                                [
                                (797231, .leaf 829999 218576),
                                (21952, .leaf 575 64960)])]
                            [
                            (130496, .leaf 575 261568),
                            (1049135, .leaf 1223215 873936)]),
                        (2, .leaf 1398139 699012),
                        (3, .leaf 1398135 699016),
                        (5, .leaf 1398111 699040)]
                        [
                        (523712, .leaf 575 1048000),
                        (514, .leaf 1398141 699010)]),
                    (20, .leaf 1048577 1022)]
                    [
                    (1047872, .leaf 1047873 1049278),
                    (568, .leaf 569 2096582)]),
                (4, .leaf 61 2097090),
                (20, .leaf 1048623 976)]
                [
                (1047823, .leaf 1047855 720)])]
            [
            (1047873, .leaf 1047875 700),
            (1048752, .leaf 698893 1398258)]),
        (20, .leaf 1048591 1008)]
        [
        (1047879, .leaf 1047887 688)]),
    (9, .leaf 698885 1398266),
    (20, .leaf 1048583 1016)]
    [
    (1047875, .leaf 1047879 696)]

def S6 : List ℕ := [6, 12, 24, 48, 96, 192, 384, 768, 1536, 3088, 6144, 12288, 24576, 49152, 98304, 196608, 393216, 786432, 1572864, 1048577, 3]

def K6 : List (ℕ × ℕ) := [(7, 698453)]

theorem A6 : chk nob 16 P6 S6 K6 = true := by decide +kernel

def P7 : Tree :=
  .node 4 [
    (7,
      .node 5 [
        (9,
          .node 3 [
            (9,
              .node 1 [
                (9,
                  .node 2 [
                    (20, .leaf 1048583 1016)]
                    [
                    (192,
                      .node 0 [
                        (20, .leaf 1048577 1022)]
                        [
                        (192,
                          .node 8 [
                            (1,
                              .node 20 [
                                (4, .leaf 367 2096784),
                                (5, .leaf 351 2096800)]
                                [
                                (1048200, .leaf 375 2096776),
                                (324, .leaf 698939 1398212)]),
                            (12,
                              .node 10 []
                                [
                                (696701, .leaf 697725 1399426),
                                (1393282, .leaf 700797 1394306)]),
                            (14,
                              .node 12 []
                                [
                                (689533, .leaf 693629 1403522),
                                (1378946, .leaf 704893 1384066)]),
                            (16,
                              .node 14 []
                                [
                                (660861, .leaf 677245 1419906),
                                (1321602, .leaf 721277 1343106)]),
                            (18,
                              .node 16 []
                                [
                                (546173, .leaf 611709 1485442),
                                (1092226, .leaf 786813 1179266)]),
                            (20,
                              .node 18 []
                                [
                                (87421, .leaf 349565 1747586),
                                (174722, .leaf 1048957 523906)]),
                            (7, .leaf 1048123 452)]
                            [
                            (698493, .leaf 698749 1398402)]),
                        (1047808, .leaf 1047809 1049342),
                        (568, .leaf 698937 1398214)]),
                    (1047811, .leaf 1047815 760),
                    (544, .leaf 698917 1398234)])]
                [
                (1047809, .leaf 1047811 764),
                (1048816, .leaf 698893 1398258)])]
            [
            (1047815, .leaf 1047823 752),
            (1048768, .leaf 698933 1398218)]),
        (20, .leaf 1048639 960)]
        [
        (1047839, .leaf 1047871 704)]),
    (9, .leaf 698901 1398250),
    (20, .leaf 1048607 992)]
    [
    (1047823, .leaf 1047839 736)]

def S7 : List ℕ := [6, 12, 24, 48, 96, 192, 384, 768, 1536, 3136, 6144, 12288, 24576, 49152, 98304, 196608, 393216, 786432, 1572864, 1048577, 3]

def K7 : List (ℕ × ℕ) := [(7, 698453)]

theorem A7 : chk nob 10 P7 S7 K7 = true := by decide +kernel

def pcs : List Tree := [P0, P1, P2, P3, P4, P5, P6, P7]

def fuels : List ℕ := [15, 12, 12, 13, 14, 15, 16, 10]

def obs : List (List ℕ × List (ℕ × ℕ)) := [(S0, K0), (S1, K1), (S2, K2), (S3, K3), (S4, K4), (S5, K5), (S6, K6), (S7, K7)]

def tob (k : ℕ) (s : List ℕ) (K : List (ℕ × ℕ)) : Bool :=
  decide (k < pcs.length ∧ (s, K) = obs.getD k ([], []))

theorem pieces_ok : ∀ k, k < pcs.length →
    chk nob (fuels.getD k 0) (pcs.getD k (.leaf 0 0)) (obs.getD k ([], [])).1
      (obs.getD k ([], [])).2 = true := by
  intro k hk
  match k, hk with
  | 0, _ => exact A0
  | 1, _ => exact A1
  | 2, _ => exact A2
  | 3, _ => exact A3
  | 4, _ => exact A4
  | 5, _ => exact A5
  | 6, _ => exact A6
  | 7, _ => exact A7
  | k + 8, h => simp only [pcs, List.length_cons, List.length_nil] at h; omega

theorem tob_ok (M : List (List ℕ))
    (hM : ∀ v, v < n0 → (∀ w ∈ M.getD v [], w < n0 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∀ k s K, tob k s K = true → Inv M s K → Q M := by
  intro k s K h hI
  simp only [tob, decide_eq_true_eq] at h
  obtain ⟨hk, he⟩ := h
  have hA := pieces_ok k hk
  rw [← he] at hA
  exact sound M hM nob (nob_ok M) _ _ s K hI hA

def top : Tree :=
  .node 7 []
    [
    (698453,
      .node 9 [
        (0,
          .node 6 [
            (1, .cut 0),
            (3,
              .node 18 [
                (1,
                  .node 16 [
                    (1,
                      .node 14 [
                        (1, .cut 1),
                        (3, .cut 2),
                        (20, .leaf 1070421 502442)]
                        [
                        (922965, .leaf 939349 1157802),
                        (10912, .leaf 95 32672)]),
                    (3, .cut 3),
                    (20, .leaf 1135957 436906)]
                    [
                    (65440, .leaf 95 130976),
                    (524373, .leaf 611669 1485482)]),
                (3, .cut 4)]
                [
                (262048, .leaf 95 524192),
                (85, .leaf 349525 1747626)]),
            (5,
              .node 19 [
                (2,
                  .node 1 [
                    (5,
                      .node 3 []
                        [
                        (1048452, .leaf 99 1048460),
                        (1048643, .leaf 1398091 699060)])]
                    [
                    (2097024, .leaf 125 2097026),
                    (81, .leaf 1398099 699052)]),
                (4,
                  .node 3 []
                    [
                    (2097026, .leaf 117 2097034),
                    (69, .leaf 1398095 699056)]),
                (6,
                  .node 4 [
                    (7,
                      .node 2 [
                        (7,
                          .node 0 [
                            (7,
                              .node 3 [
                                (6,
                                  .node 5 [
                                    (9, .leaf 575 1048000)]
                                    [
                                    (1398047, .leaf 1398079 699072),
                                    (698368, .leaf 698421 1398730)])]
                                [
                                (2097026, .leaf 117 2097034),
                                (5, .leaf 15 1048560)]),
                            (9, .leaf 513 2096638)]
                            [
                            (1398016, .leaf 1398017 699134),
                            (698368, .leaf 698369 1398782),
                            (120, .leaf 121 2097030)]),
                        (9, .leaf 519 1048056)]
                        [
                        (1398019, .leaf 1398023 699128),
                        (698368, .leaf 698373 1398778),
                        (96, .leaf 101 2097050)]),
                    (9, .leaf 543 1048032)]
                    [
                    (1398031, .leaf 1398047 699104),
                    (698368, .leaf 698389 1398762)])]
                [
                (524160, .leaf 127 1048448),
                (42, .leaf 1398101 699050)]),
            (10,
              .node 8 []
                [
                (698453, .leaf 698709 1398442),
                (1396906, .leaf 699477 1397162)]),
            (12,
              .node 10 []
                [
                (1393578, .leaf 700501 1394602),
                (696405, .leaf 697685 1399466)]),
            (14,
              .node 12 []
                [
                (1380266, .leaf 704597 1384362),
                (688213, .leaf 693589 1403562)]),
            (16,
              .node 14 []
                [
                (1327018, .leaf 720981 1343402),
                (655445, .leaf 677205 1419946)]),
            (18,
              .node 16 []
                [
                (1114026, .leaf 786517 1179562),
                (524373, .leaf 611669 1485482)]),
            (20,
              .node 18 []
                [
                (262058, .leaf 1048661 524202),
                (85, .leaf 349525 1747626)]),
            (9, .leaf 597 2096554)]
            [
            (698389, .leaf 698453 1398698)]),
        (2, .cut 5),
        (4, .cut 6),
        (6, .cut 7),
        (8,
          .node 6 [
            (9, .leaf 698965 1398186),
            (20, .leaf 1048703 896)]
            [
            (1047615, .leaf 1047679 896)]),
        (13,
          .node 11 []
            [
            (1393322, .leaf 701781 1395370),
            (689493, .leaf 691541 1405610)]),
        (15,
          .node 13 []
            [
            (662869, .leaf 671061 1426090),
            (1376938, .leaf 709973 1387178)]),
        (17,
          .node 15 []
            [
            (556373, .leaf 589141 1508010),
            (1311402, .leaf 742741 1354410)]),
        (19,
          .node 17 []
            [
            (130389, .leaf 261461 1835690),
            (1049258, .leaf 873813 1223338)])]
        [
        (1396906, .leaf 699733 1397418)]),
    (1397802, .leaf 699221 1397930)]

theorem accepted : chk tob 11 top (NN.map mask) [] = true := by decide +kernel

theorem main (M : List (List ℕ))
    (h : ∀ v : ℕ, v < n0 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < n0 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) : Q M := by
  have hM : ∀ v, v < n0 → (∀ w ∈ M.getD v [], w < n0 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card :=
    fun v hv => (h v hv).2
  refine sound M hM tob (tob_ok M hM) 11 top (NN.map mask) [] ⟨?_, by simp⟩ accepted
  intro v w hw
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hw
  cases hN : NN[v]? with
  | none => rw [hN] at hw; simp at hw
  | some l =>
    rw [hN] at hw
    simp only [Option.map_some, Option.getD_some] at hw
    have hlen : NN.length = n0 := by decide
    have hv : v < n0 := hlen ▸ (List.getElem?_eq_some_iff.mp hN).1
    have hNv := (h v hv).1 w
    rw [List.getD_eq_getElem?_getD, hN, Option.getD_some] at hNv
    exact hNv (mask_bit hw)

end PEqualNP.Outside.L_lib_30865

theorem PEqualNP.Outside.L_lib_30865 : (let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30865.main M h
