import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30195

def baseList : List (List ℕ) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def baseAdj : Nat :=
  0x3004100600030001800060204010240012040102008100408000c0082

def baseDom : Nat :=
  0x3ffc5fbe6f9f77cf7be77df97cfb7e7d3fbe5f9f6fcf77e77bf37ff17f7c

inductive Cert where
  | leaf (mA mB : Nat)
  | split (v mask : Nat) (cIn cOut : Cert)
  | cuts (cs : List (Nat × Nat × Nat × Nat)) (tail : Cert)

def maskRow (dom v keepMask : Nat) : Nat :=
  let row := (dom >>> (v <<< 4)) &&& 0x7fff
  let drop := row &&& (0x7fff ^^^ keepMask)
  dom ^^^ (drop <<< (v <<< 4))

def closed (dom mask : Nat) : Nat → Bool
  | 0 => true
  | u + 1 =>
    (match Nat.beq ((mask >>> u) &&& 1) 0 with
     | true => true
     | false =>
       !(Nat.beq ((baseAdj >>> (u <<< 4)) &&& mask) 0) ||
       Nat.beq (((dom >>> (u <<< 4)) &&& 0x7fff) &&& (0x7fff ^^^ mask)) 0) &&
    closed dom mask u

def checkLeaf (dom mA mB : Nat) : Bool :=
  Nat.beq (mA &&& mB) 0 &&
  Nat.blt mA 32768 && Nat.blt mB 32768 &&
  Nat.beq ((mA >>> 5) &&& 1) 1 && Nat.beq ((mB >>> 8) &&& 1) 1 &&
  closed dom mA 15 && closed dom mB 15

def checkCuts (dom : Nat) : List (Nat × Nat × Nat × Nat) → Option Nat
  | [] => some dom
  | (v, mask, mA, mB) :: rest =>
    match Nat.blt v 15 && checkLeaf (maskRow dom v mask) mA mB with
    | true => checkCuts (maskRow dom v (0x7fff ^^^ mask)) rest
    | false => none

def verify (dom : Nat) : Cert → Bool
  | Cert.leaf mA mB => checkLeaf dom mA mB
  | Cert.split v mask cIn cOut =>
    Nat.blt v 15 &&
    verify (maskRow dom v mask) cIn &&
    verify (maskRow dom v (0x7fff ^^^ mask)) cOut
  | Cert.cuts cs tail =>
    match checkCuts dom cs with
    | none => false
    | some dom' => verify dom' tail

def baseCheck : Bool :=
  (List.range 15).all fun u =>
    Nat.ble (baseList.getD u []).length 2 &&
    (List.range 15).all fun w =>
      (!(Nat.beq ((baseAdj >>> ((u <<< 4) + w)) &&& 1) 1) || (baseList.getD u []).contains w) &&
      (Nat.beq w u || (baseList.getD u []).contains w || Nat.beq ((baseDom >>> ((u <<< 4) + w)) &&& 1) 1)

def AdjOk (M : List (List ℕ)) (adj : Nat) : Prop :=
  ∀ u w : ℕ, u < 15 → w < 15 → adj.testBit ((u <<< 4) + w) = true → w ∈ M.getD u []

def DomOk (M : List (List ℕ)) (dom : Nat) : Prop :=
  ∀ u : ℕ, u < 15 → ∃ w : ℕ, w < 15 ∧ dom.testBit ((u <<< 4) + w) = true ∧ w ∈ M.getD u []

def GoalProp (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

noncomputable def mkWalk (M : List (List ℕ)) (mask : Nat)
    (hstep : ∀ u : ℕ, u < 15 → mask.testBit u = true →
      ∃ w : ℕ, w < 15 ∧ mask.testBit w = true ∧ w ∈ M.getD u [])
    (s : Nat) (hs : s < 15 ∧ mask.testBit s = true) :
    ℕ → { u : ℕ // u < 15 ∧ mask.testBit u = true }
  | 0 => ⟨s, hs⟩
  | i + 1 =>
    let cur := mkWalk M mask hstep s hs i
    ⟨Classical.choose (hstep cur.1 cur.2.1 cur.2.2),
      (Classical.choose_spec (hstep cur.1 cur.2.1 cur.2.2)).1,
      (Classical.choose_spec (hstep cur.1 cur.2.1 cur.2.2)).2.1⟩

def cert : Cert :=
  .cuts [
    (0, 10280, 10281, 22486),
    (4, 10117, 18538, 10133),
    (6, 6036, 10283, 6100),
    (7, 8225, 8353, 24414),
    (7, 2056, 10409, 22358),
    (7, 4096, 12449, 20318),
    (9, 8577, 16510, 9089),
    (9, 16384, 10346, 17281),
    (10, 9093, 16506, 10117),
    (10, 16384, 10346, 18309),
    (12, 10133, 18538, 14229),
    (12, 16384, 10346, 22421),
    (13, 2090, 10282, 22485),
    (13, 128, 10410, 22357),
    (13, 512, 10794, 21973),
    (13, 4096, 12320, 20447),
    (13, 16384, 26666, 6101),
    (14, 6100, 10283, 22484),
    (14, 32, 16480, 16287),
    (14, 8192, 24672, 8095),
    (1, 9089, 18536, 9091),
    (1, 32, 8227, 24540),
    (3, 9093, 23666, 9101),
    (4, 2, 18536, 10135),
    (7, 64, 225, 32542),
    (7, 16384, 16609, 16158),
    (10, 2, 18536, 10119),
    (12, 2, 18536, 14231),
    (1, 64, 99, 32668),
    (1, 4096, 12323, 20444),
    (1, 16384, 16483, 16284)
  ] (
    .split 14 8 (
      .cuts [
        (1, 2048, 10275, 22492),
        (7, 4, 10413, 22354),
        (11, 13197, 17522, 15245),
        (11, 16448, 9267, 23500),
        (13, 16, 8240, 24527),
        (7, 16, 241, 32526),
        (10, 2048, 16504, 12167)
      ] (
        .split 1 16 (
          .cuts [
            (7, 1024, 11433, 21330),
            (9, 2088, 10921, 21846),
            (9, 80, 753, 32014),
            (9, 4096, 4833, 27918),
            (10, 96, 1761, 22814)
          ] (
            .leaf 13985 18782)) (
          .cuts [
            (10, 96, 1123, 23452)
          ] (
            .leaf 13347 19420)))) (
      .cuts [
        (3, 1026, 18528, 10127),
        (3, 32, 8235, 24532),
        (7, 1044, 9397, 21322),
        (9, 2088, 10921, 21846),
        (9, 16, 8881, 21838),
        (9, 64, 737, 32030),
        (9, 1024, 9905, 20814)
      ] (
        .leaf 12961 19806)))

theorem baseCheck_ok : baseCheck = true := by decide +kernel

theorem cert_ok : verify baseDom cert = true := by decide +kernel

theorem nat_beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem nat_beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b :=
  ⟨Nat.ne_of_beq_eq_false, fun h => by
    cases hb : Nat.beq a b
    · rfl
    · exact (h (Nat.eq_of_beq_eq_true hb)).elim⟩

theorem bit_one_iff (x k : Nat) : ((x >>> k) &&& 1 = 1) ↔ x.testBit k = true := by
  rw [Nat.testBit, Nat.and_comm 1 (x >>> k), Nat.and_one_is_mod]
  have hlt : (x >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
  constructor
  · intro h
    simp [h]
  · intro h
    simp only [bne_iff_ne, ne_eq] at h
    omega

theorem testBit_allMask (w : Nat) (hw : w < 15) : (0x7fff : Nat).testBit w = true := by
  have h : (0x7fff : Nat) = 2 ^ 15 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hw

theorem closed_spec (dom mask : Nat) :
    ∀ n : Nat, closed dom mask n = true →
      ∀ u < n, mask.testBit u = true →
        ((baseAdj >>> (u <<< 4)) &&& mask) ≠ 0 ∨
        (((dom >>> (u <<< 4)) &&& 0x7fff) &&& (0x7fff ^^^ mask)) = 0
  | 0, _, _, hu, _ => by omega
  | n + 1, h, u, hu, hbit => by
    simp only [closed, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
    · exact closed_spec dom mask n h.2 u hlt hbit
    · have h1 : ((mask >>> u) &&& 1) = 1 := (bit_one_iff mask u).mpr hbit
      have hne0 : Nat.beq ((mask >>> u) &&& 1) 0 = false := by
        rw [h1]
        rfl
      rw [hne0] at h
      have h2 := h.1
      simp only [Bool.or_eq_true, Bool.not_eq_true', nat_beq_false_iff, nat_beq_iff] at h2
      exact h2

theorem exists_bit_lt (x : Nat) (hx : x ≠ 0) (hlt : x < 32768) :
    ∃ w < 15, x.testBit w = true := by
  by_contra hno
  push Not at hno
  apply hx
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.zero_testBit]
  by_cases hw : w < 15
  · exact Bool.eq_false_iff.mpr (hno w hw)
  · apply Nat.testBit_lt_two_pow
    have hpow : 32768 ≤ 2 ^ w :=
      le_trans (by decide : 32768 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by decide) (by omega))
    omega

theorem leaf_step (M : List (List ℕ)) (dom mask : Nat)
    (hAdj : AdjOk M baseAdj) (hDom : DomOk M dom)
    (hlt : mask < 32768) (hcl : closed dom mask 15 = true)
    (u : Nat) (hu : u < 15) (hbit : mask.testBit u = true) :
    ∃ w : ℕ, w < 15 ∧ mask.testBit w = true ∧ w ∈ M.getD u [] := by
  rcases closed_spec dom mask 15 hcl u hu hbit with hbase | hdom
  · have hlt2 : ((baseAdj >>> (u <<< 4)) &&& mask) < 32768 :=
      lt_of_le_of_lt Nat.and_le_right hlt
    obtain ⟨w, hw, htb⟩ := exists_bit_lt _ hbase hlt2
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at htb
    exact ⟨w, hw, htb.2, hAdj u w hu hw htb.1⟩
  · obtain ⟨w, hw, hdw, hmem⟩ := hDom u hu
    refine ⟨w, hw, ?_, hmem⟩
    cases hmw : mask.testBit w
    · exfalso
      have htb : (((dom >>> (u <<< 4)) &&& 0x7fff) &&& (0x7fff ^^^ mask)).testBit w = true := by
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor,
            testBit_allMask w hw, hdw, hmw]
        rfl
      rw [hdom, Nat.zero_testBit] at htb
      exact Bool.false_ne_true htb
    · rfl

theorem checkLeaf_sound (M : List (List ℕ)) (hAdj : AdjOk M baseAdj)
    (dom mA mB : Nat) (hDom : DomOk M dom) (h : checkLeaf dom mA mB = true) :
    GoalProp M := by
  simp only [checkLeaf, Bool.and_eq_true, nat_beq_iff, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hdisj, hltA⟩, hltB⟩, h5⟩, h8⟩, hclA⟩, hclB⟩ := h
  have hbit5 : mA.testBit 5 = true := (bit_one_iff mA 5).mp h5
  have hbit8 : mB.testBit 8 = true := (bit_one_iff mB 8).mp h8
  have hstepA := leaf_step M dom mA hAdj hDom hltA hclA
  have hstepB := leaf_step M dom mB hAdj hDom hltB hclB
  let wA := mkWalk M mA hstepA 5 ⟨by decide, hbit5⟩
  let wB := mkWalk M mB hstepB 8 ⟨by decide, hbit8⟩
  refine ⟨fun i => (wA i).1, fun j => (wB j).1, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · exact (Classical.choose_spec (hstepA (wA i).1 (wA i).2.1 (wA i).2.2)).2.2
  · exact (Classical.choose_spec (hstepB (wB i).1 (wB i).2.1 (wB i).2.2)).2.2
  · dsimp only at hij
    have ha : mA.testBit (wA i).1 = true := (wA i).2.2
    have hb : mB.testBit (wA i).1 = true := by
      rw [hij]
      exact (wB j).2.2
    have hab : (mA &&& mB).testBit (wA i).1 = true := by
      rw [Nat.testBit_and, ha, hb]
      rfl
    rw [hdisj, Nat.zero_testBit] at hab
    exact Bool.false_ne_true hab

theorem drop_lt (dom v keepMask : Nat) :
    (((dom >>> (v <<< 4)) &&& 0x7fff) &&& (0x7fff ^^^ keepMask)) < 32768 := by
  have h1 : (((dom >>> (v <<< 4)) &&& 0x7fff) &&& (0x7fff ^^^ keepMask)) ≤
      ((dom >>> (v <<< 4)) &&& 0x7fff) := Nat.and_le_left
  have h2 : ((dom >>> (v <<< 4)) &&& 0x7fff) ≤ 0x7fff := Nat.and_le_right
  omega

theorem domOk_maskRow (M : List (List ℕ)) (dom v keepMask : Nat)
    (hDom : DomOk M dom) (hv : v < 15)
    (w : Nat) (hw : w < 15) (hdom_w : dom.testBit ((v <<< 4) + w) = true)
    (hmem_w : w ∈ M.getD v []) (hkeep : keepMask.testBit w = true) :
    DomOk M (maskRow dom v keepMask) := by
  intro u hu
  by_cases huv : u = v
  · subst huv
    refine ⟨w, hw, ?_, hmem_w⟩
    unfold maskRow
    dsimp only
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, hdom_w]
    have hle : (u <<< 4) ≤ (u <<< 4) + w := Nat.le_add_right _ _
    have hsub : (u <<< 4) + w - (u <<< 4) = w := Nat.add_sub_cancel_left _ _
    rw [decide_eq_true hle, hsub, Nat.testBit_and, Nat.testBit_xor,
        testBit_allMask w hw, hkeep]
    simp
  · obtain ⟨z, hz, hdz, hmz⟩ := hDom u hu
    refine ⟨z, hz, ?_, hmz⟩
    unfold maskRow
    dsimp only
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, hdz]
    by_cases hle : (v <<< 4) ≤ (u <<< 4) + z
    · have hge15 : 15 ≤ (u <<< 4) + z - (v <<< 4) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq] at hle ⊢
        omega
      have hpow : 32768 ≤ 2 ^ ((u <<< 4) + z - (v <<< 4)) :=
        le_trans (by decide : 32768 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by decide) hge15)
      have hlt : (((dom >>> (v <<< 4)) &&& 0x7fff) &&& (0x7fff ^^^ keepMask)) <
          2 ^ ((u <<< 4) + z - (v <<< 4)) := lt_of_lt_of_le (drop_lt dom v keepMask) hpow
      rw [Nat.testBit_lt_two_pow hlt]
      simp
    · rw [decide_eq_false hle]
      rfl

theorem checkCuts_sound (M : List (List ℕ)) (hAdj : AdjOk M baseAdj) :
    ∀ (cs : List (Nat × Nat × Nat × Nat)) (dom dom' : Nat),
      DomOk M dom → checkCuts dom cs = some dom' →
      DomOk M dom' ∨ GoalProp M
  | [], dom, dom', hDom, h => by
    simp only [checkCuts, Option.some.injEq] at h
    subst h
    exact Or.inl hDom
  | (v, mask, mA, mB) :: rest, dom, dom', hDom, h => by
    simp only [checkCuts] at h
    cases hc : (Nat.blt v 15 && checkLeaf (maskRow dom v mask) mA mB)
    · rw [hc] at h
      cases h
    · rw [hc] at h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨hvlt, hleaf⟩ := hc
      obtain ⟨w, hw, hdom_w, hmem_w⟩ := hDom v hvlt
      cases hmw : mask.testBit w
      · have hk : (0x7fff ^^^ mask).testBit w = true := by
          rw [Nat.testBit_xor, testBit_allMask w hw, hmw]
          rfl
        exact checkCuts_sound M hAdj rest (maskRow dom v (0x7fff ^^^ mask)) dom'
          (domOk_maskRow M dom v (0x7fff ^^^ mask) hDom hvlt w hw hdom_w hmem_w hk) h
      · exact Or.inr (checkLeaf_sound M hAdj (maskRow dom v mask) mA mB
          (domOk_maskRow M dom v mask hDom hvlt w hw hdom_w hmem_w hmw) hleaf)

theorem verify_sound (M : List (List ℕ)) (hAdj : AdjOk M baseAdj) :
    ∀ (c : Cert) (dom : Nat), DomOk M dom → verify dom c = true → GoalProp M
  | Cert.leaf mA mB, dom, hDom, hv =>
    checkLeaf_sound M hAdj dom mA mB hDom hv
  | Cert.split v mask cIn cOut, dom, hDom, hv => by
    simp only [verify, Bool.and_eq_true, Nat.blt_eq] at hv
    obtain ⟨⟨hvlt, hIn⟩, hOut⟩ := hv
    obtain ⟨w, hw, hdom_w, hmem_w⟩ := hDom v hvlt
    cases hmw : mask.testBit w
    · have hk : (0x7fff ^^^ mask).testBit w = true := by
        rw [Nat.testBit_xor, testBit_allMask w hw, hmw]
        rfl
      exact verify_sound M hAdj cOut (maskRow dom v (0x7fff ^^^ mask))
        (domOk_maskRow M dom v (0x7fff ^^^ mask) hDom hvlt w hw hdom_w hmem_w hk) hOut
    · exact verify_sound M hAdj cIn (maskRow dom v mask)
        (domOk_maskRow M dom v mask hDom hvlt w hw hdom_w hmem_w hmw) hIn
  | Cert.cuts cs tail, dom, hDom, hv => by
    simp only [verify] at hv
    cases hcc : checkCuts dom cs with
    | none =>
      rw [hcc] at hv
      exact (Bool.false_ne_true hv).elim
    | some dom' =>
      rw [hcc] at hv
      rcases checkCuts_sound M hAdj cs dom dom' hDom hcc with hDom' | hGoal
      · exact verify_sound M hAdj tail dom' hDom' hv
      · exact hGoal

theorem extra_arc (L K : List ℕ) (hK : K.length ≤ 2) (h3 : 3 ≤ L.toFinset.card) :
    ∃ w ∈ L, w ∉ K := by
  by_contra hno
  push Not at hno
  have hsub : L.toFinset ⊆ K.toFinset := by
    intro x hx
    simp only [List.mem_toFinset] at hx ⊢
    exact hno x hx
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le K
  omega

theorem baseList_len (u : Nat) (hu : u < 15) : (baseList.getD u []).length ≤ 2 := by
  have h := baseCheck_ok
  simp only [baseCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have hu' := (h u hu).1
  simpa [Nat.ble_eq] using hu'

theorem baseAdj_mem (u w : Nat) (hu : u < 15) (hw : w < 15)
    (hbit : baseAdj.testBit ((u <<< 4) + w) = true) : w ∈ baseList.getD u [] := by
  have h := baseCheck_ok
  simp only [baseCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have h2 := ((h u hu).2 w hw).1
  have h1 : ((baseAdj >>> ((u <<< 4) + w)) &&& 1) = 1 := (bit_one_iff _ _).mpr hbit
  simp only [Bool.or_eq_true, Bool.not_eq_true', nat_beq_false_iff] at h2
  rcases h2 with hne | hmem
  · exact (hne h1).elim
  · simpa using hmem

theorem baseDom_mem (u w : Nat) (hu : u < 15) (hw : w < 15)
    (hne : w ≠ u) (hnb : w ∉ baseList.getD u []) :
    baseDom.testBit ((u <<< 4) + w) = true := by
  have h := baseCheck_ok
  simp only [baseCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have h2 := ((h u hu).2 w hw).2
  simp only [Bool.or_eq_true, nat_beq_iff] at h2
  rcases h2 with (heq | hmem) | hbit
  · exact (hne heq).elim
  · exact (hnb (by simpa using hmem)).elim
  · exact (bit_one_iff _ _).mp hbit

end PEqualNP.Outside.L_lib_30195

theorem PEqualNP.Outside.L_lib_30195 : (
  let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _hlen hM
  have hAdj0 : PEqualNP.Outside.L_lib_30195.AdjOk M PEqualNP.Outside.L_lib_30195.baseAdj := by
    intro u w hu hw hbit
    exact (hM u hu).1 w (PEqualNP.Outside.L_lib_30195.baseAdj_mem u w hu hw hbit)
  have hDom0 : PEqualNP.Outside.L_lib_30195.DomOk M PEqualNP.Outside.L_lib_30195.baseDom := by
    intro u hu
    obtain ⟨w, hwmem, hwnot⟩ :=
      PEqualNP.Outside.L_lib_30195.extra_arc (M.getD u [])
        (PEqualNP.Outside.L_lib_30195.baseList.getD u [])
        (PEqualNP.Outside.L_lib_30195.baseList_len u hu) (hM u hu).2.2
    have hwb := (hM u hu).2.1 w hwmem
    exact ⟨w, hwb.1, PEqualNP.Outside.L_lib_30195.baseDom_mem u w hu hwb.1 hwb.2 hwnot, hwmem⟩
  exact PEqualNP.Outside.L_lib_30195.verify_sound M hAdj0
    PEqualNP.Outside.L_lib_30195.cert PEqualNP.Outside.L_lib_30195.baseDom hDom0
    PEqualNP.Outside.L_lib_30195.cert_ok
