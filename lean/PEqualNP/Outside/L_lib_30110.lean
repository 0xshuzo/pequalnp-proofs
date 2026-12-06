import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30110_aux

inductive Cert where
  | leaf (P Q : List ℕ) (i j : ℕ) : Cert
  | dead (v : ℕ) : Cert
  | split (v w : ℕ) (yes no : Cert) : Cert

def setBit (T u : ℕ) : ℕ := Nat.lor T (Nat.pow 2 u)

def bit (T l : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div T (Nat.pow 2 l)) 2) 1

theorem bit_eq_testBit (T l : ℕ) : bit T l = T.testBit l := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem setBit_testBit (T u l : ℕ) :
    (setBit T u).testBit l = (T.testBit l || decide (u = l)) := by
  change (T ||| 2 ^ u).testBit l = _
  rw [Nat.testBit_or, Nat.testBit_two_pow]

def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as => if Nat.beq x a then true else memNat x as

theorem memNat_true {x : ℕ} : ∀ {l : List ℕ}, memNat x l = true → x ∈ l
  | [], h => Bool.noConfusion h
  | a :: as, h => by
    unfold memNat at h
    cases hq : Nat.beq x a
    · rw [hq] at h; exact List.mem_cons_of_mem a (memNat_true h)
    · exact (Nat.eq_of_beq_eq_true hq) ▸ List.mem_cons_self

theorem sub_of_land {R G : ℕ} (h : Nat.beq (Nat.land R G) R = true) :
    ∀ l, R.testBit l = true → G.testBit l = true := by
  intro l hl
  have heq : Nat.land R G = R := Nat.eq_of_beq_eq_true h
  have htb : (R &&& G).testBit l = R.testBit l := congrArg (fun x => x.testBit l) heq
  rw [Nat.testBit_and, hl] at htb
  simpa using htb

def chainCodes : List ℕ → List ℕ
  | x :: y :: r => (32 * x + y) :: chainCodes (y :: r)
  | _ => []

def lastD : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | _ :: y :: r => lastD (y :: r)

def headIs (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: _ => Nat.beq x a

def maskOf (P : List ℕ) : ℕ := P.foldl setBit 0

def lassoCodes (P : List ℕ) (i : ℕ) : List ℕ := (32 * lastD P + P.getD i 0) :: chainCodes P

def lassoOK (n a : ℕ) (P : List ℕ) (i : ℕ) : Bool :=
  headIs a P && Nat.blt i P.length && P.all (fun x => Nat.blt x n)

def deadCodes (n : ℕ) (N : List (List ℕ)) (v : ℕ) : List ℕ :=
  ((List.range n).filter (fun w => !(Nat.beq w v || memNat w (N.getD v [])))).map (fun w => 32 * v + w)

def subB (R G : ℕ) : Bool := Nat.beq (Nat.land R G) R

def chk (n : ℕ) (N : List (List ℕ)) (a b : ℕ) : Cert → ℕ → ℕ → Bool
  | .leaf P Q i j, G, _ =>
      lassoOK n a P i && lassoOK n b Q j && subB (maskOf (lassoCodes P i ++ lassoCodes Q j)) G &&
        Nat.beq (Nat.land (maskOf P) (maskOf Q)) 0
  | .dead v, _, X =>
      Nat.blt v n && Nat.ble (N.getD v []).length 2 && subB (maskOf (deadCodes n N v)) X
  | .split v w y no, G, X =>
      Nat.blt v n && Nat.blt w n &&
        chk n N a b y (setBit G (32 * v + w)) X && chk n N a b no G (setBit X (32 * v + w))

def adjB (n : ℕ) (N : List (List ℕ)) (G : ℕ) : Bool :=
  (List.range n).all (fun u => (List.range n).all (fun w => !(bit G (32 * u + w)) || memNat w (N.getD u [])))

def chkTop (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (L : List ℕ) (c : Cert) : Bool :=
  adjB n N (maskOf L) && chk n N a b c (maskOf L) 0

theorem chain_closed (C : ℕ → Prop) :
    ∀ P : List ℕ, (∀ c ∈ chainCodes P, C c) → ∀ z ∈ P, (∃ y ∈ P, C (32 * z + y)) ∨ lastD P = z
  | [], _, z, hz => by cases hz
  | [x], _, z, hz => by
    right
    simp only [List.mem_singleton] at hz
    rw [hz]; rfl
  | x :: y :: r, h, z, hz => by
    simp only [chainCodes, List.mem_cons, forall_eq_or_imp] at h
    rcases List.mem_cons.mp hz with rfl | hz2
    · exact Or.inl ⟨y, by simp, h.1⟩
    · rcases chain_closed C (y :: r) h.2 z hz2 with ⟨y2, hy2, ha⟩ | hl
      · exact Or.inl ⟨y2, List.mem_cons_of_mem _ hy2, ha⟩
      · right
        simpa only [lastD] using hl

theorem lasso_closed (n a : ℕ) (C : ℕ → Prop)
    (P : List ℕ) (i : ℕ) (h : lassoOK n a P i = true) (hC : ∀ c ∈ lassoCodes P i, C c) :
    a ∈ P ∧ (∀ z ∈ P, z < n) ∧ ∀ z ∈ P, ∃ y ∈ P, C (32 * z + y) := by
  simp only [lassoOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hh, hi⟩, hr⟩ := h
  have hi2 : i < P.length := Nat.le_of_ble_eq_true hi
  simp only [lassoCodes, List.mem_cons, forall_eq_or_imp] at hC
  refine ⟨?_, fun z hz => Nat.le_of_ble_eq_true (hr z hz), ?_⟩
  · cases P with
    | nil => exact Bool.noConfusion hh
    | cons x r =>
      have hx : x = a := Nat.eq_of_beq_eq_true hh
      rw [← hx]; exact List.mem_cons_self
  · intro z hz
    rcases chain_closed C P hC.2 z hz with h1 | h2
    · exact h1
    · refine ⟨P.getD i 0, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
        exact List.getElem_mem hi2
      · rw [← h2]; exact hC.1

theorem walk_of_closed (M : List (List ℕ)) (S : List ℕ) (a : ℕ) (ha : a ∈ S)
    (hcl : ∀ z ∈ S, ∃ y ∈ S, y ∈ M.getD z []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ ∀ t, p t ∈ S ∧ p (t + 1) ∈ M.getD (p t) [] := by
  classical
  let f : ℕ → ℕ := fun x => if h : x ∈ S then Classical.choose (hcl x h) else x
  have hf : ∀ x, x ∈ S → f x ∈ S ∧ f x ∈ M.getD x [] := by
    intro x hx
    have hs := Classical.choose_spec (hcl x hx)
    simp only [f]
    split
    · exact hs
    · next h2 => exact absurd hx h2
  have hin : ∀ t, f^[t] a ∈ S := by
    intro t
    induction t with
    | zero => exact ha
    | succ t ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  refine ⟨fun t => f^[t] a, rfl, fun t => ⟨hin t, ?_⟩⟩
  show f^[t + 1] a ∈ M.getD (f^[t] a) []
  rw [Function.iterate_succ_apply']; exact (hf _ (hin t)).2

theorem mask_mem : ∀ (P : List ℕ) (acc x : ℕ),
    (acc.testBit x = true ∨ x ∈ P) → (P.foldl setBit acc).testBit x = true
  | [], acc, x, h => by
    rcases h with h | h
    · exact h
    · cases h
  | y :: r, acc, x, h => by
    rw [List.foldl_cons]
    apply mask_mem r
    rcases h with h | h
    · left; rw [setBit_testBit, h]; rfl
    · rcases List.mem_cons.mp h with rfl | h
      · left; rw [setBit_testBit]; simp
      · right; exact h

theorem mask_disj (P Q : List ℕ) (h : Nat.beq (Nat.land (maskOf P) (maskOf Q)) 0 = true) :
    ∀ x ∈ P, ∀ y ∈ Q, x ≠ y := by
  intro x hx y hy he
  subst he
  have h0 : maskOf P &&& maskOf Q = 0 := Nat.eq_of_beq_eq_true h
  have hp : (maskOf P).testBit x = true := mask_mem P 0 x (Or.inr hx)
  have hq : (maskOf Q).testBit x = true := mask_mem Q 0 x (Or.inr hy)
  have h1 : (maskOf P &&& maskOf Q).testBit x = true := by
    rw [Nat.testBit_and, hp, hq]; rfl
  rw [h0] at h1
  simp at h1

theorem mask_bit (P : List ℕ) (x : ℕ) (hx : x ∈ P) : (maskOf P).testBit x = true :=
  mask_mem P 0 x (Or.inr hx)

theorem sound (n : ℕ) (N : List (List ℕ)) (a b : ℕ) (L : List ℕ) (c : Cert) (hn : n ≤ 32)
    (h : chkTop n N a b L c = true) :
    ∀ M : List (List ℕ), M.length = n →
      (∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ hM
  let Goal := ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
    (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
    (∀ i j : ℕ, p i ≠ q j)
  rw [chkTop, Bool.and_eq_true] at h
  obtain ⟨hadj, h⟩ := h
  suffices aux : ∀ (d : Cert) (G X : ℕ),
      (∀ u x, u < n → x < n → G.testBit (32 * u + x) = true → x ∈ M.getD u []) →
      (∀ u x, u < n → x < n → X.testBit (32 * u + x) = true → x ∉ M.getD u []) →
      chk n N a b d G X = true → Goal by
    refine aux c (maskOf L) 0 ?_ ?_ h
    · intro u x hu hx hb
      simp only [adjB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        bit_eq_testBit] at hadj
      rcases hadj u hu x hx with h1 | h1
      · rw [h1] at hb; exact Bool.noConfusion hb
      · exact (hM u hu).1 _ (memNat_true h1)
    · intro u x _ _ hb
      simp at hb
  intro d
  induction d with
  | leaf Pl Ql i j =>
    intro G X hG _ hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hp, hq⟩, hs⟩, hd⟩ := hc
    have hC : ∀ k ∈ lassoCodes Pl i ++ lassoCodes Ql j, G.testBit k = true :=
      fun k hk => sub_of_land hs k (mask_bit _ k hk)
    obtain ⟨haP, hrP, hclP⟩ := lasso_closed n a (fun k => G.testBit k = true) Pl i hp
      (fun k hk => hC k (List.mem_append_left _ hk))
    obtain ⟨hbQ, hrQ, hclQ⟩ := lasso_closed n b (fun k => G.testBit k = true) Ql j hq
      (fun k hk => hC k (List.mem_append_right _ hk))
    obtain ⟨p, hp0, hpw⟩ := walk_of_closed M Pl a haP
      (fun z hz => by
        obtain ⟨y, hy, hk⟩ := hclP z hz
        exact ⟨y, hy, hG z y (hrP z hz) (hrP y hy) hk⟩)
    obtain ⟨q, hq0, hqw⟩ := walk_of_closed M Ql b hbQ
      (fun z hz => by
        obtain ⟨y, hy, hk⟩ := hclQ z hz
        exact ⟨y, hy, hG z y (hrQ z hz) (hrQ y hy) hk⟩)
    exact ⟨p, q, hp0, hq0, fun t => ⟨(hpw t).2, (hqw t).2⟩,
      fun s t => mask_disj Pl Ql hd _ (hpw s).1 _ (hqw t).1⟩
  | dead v =>
    intro G X _ hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨hv2, hlen2⟩, hs⟩ := hc
    have hv : v < n := Nat.le_of_ble_eq_true hv2
    have hlen : (N.getD v []).length ≤ 2 := Nat.le_of_ble_eq_true hlen2
    obtain ⟨_, hvalid, hcard⟩ := hM v hv
    have sub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
      intro w hw
      have hm := List.mem_toFinset.mp hw
      obtain ⟨hlt, hne⟩ := hvalid w hm
      by_contra hnot
      have hnm : memNat w (N.getD v []) = false := by
        cases hq : memNat w (N.getD v []) with
        | false => rfl
        | true => exact (hnot (List.mem_toFinset.mpr (memNat_true hq))).elim
      have hnv : Nat.beq w v = false := by
        cases hq : Nat.beq w v with
        | false => rfl
        | true => exact (hne (Nat.eq_of_beq_eq_true hq)).elim
      have hin : 32 * v + w ∈ deadCodes n N v := by
        unfold deadCodes
        refine List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩, rfl⟩
        rw [hnv, hnm]; rfl
      exact hX v w hv hlt (sub_of_land hs _ (mask_bit _ _ hin)) hm
    have hle := Finset.card_le_card sub
    have hbound := (N.getD v []).toFinset_card_le
    omega
  | split v w y no iy ino =>
    intro G X hG hX hc
    simp only [chk, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hv2, hw2⟩, hy⟩, hno⟩ := hc
    have hv : v < n := Nat.le_of_ble_eq_true hv2
    have hw : w < n := Nat.le_of_ble_eq_true hw2
    by_cases hm : w ∈ M.getD v []
    · apply iy (setBit G (32 * v + w)) X _ hX hy
      intro u x hu hx hb
      rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact hG u x hu hx hb
      · have h1 : v = u := by omega
        have h2 : w = x := by omega
        subst h1; subst h2; exact hm
    · apply ino G (setBit X (32 * v + w)) hG _ hno
      intro u x hu hx hb
      rw [setBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · exact hX u x hu hx hb
      · have h1 : v = u := by omega
        have h2 : w = x := by omega
        subst h1; subst h2; exact hm

def NN : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 12], [5, 6], [0, 6], [0, 13], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5], [0, 1]]

def arcs : List ℕ := [1,7,34,41,67,74,100,108,133,134,160,166,192,205,225,232,257,258,290,291,323,331,355,356,388,389,416,417]

noncomputable def l0 : Cert := (.leaf [2,3,12,5,0,7,8] [13,1,4,6] 0 0)
noncomputable def l1 : Cert := (.leaf [2,3,4,5,0,7,8] [13,1,6] 0 0)
noncomputable def l2 : Cert := (.leaf [2,3,12,5,0,7,8] [13,1,10,11,4,6] 0 0)
noncomputable def l3 : Cert := (.leaf [2,3,12,5,0,7,8] [13,1,11,4,6] 0 0)
noncomputable def l4 : Cert := (.leaf [2,3,4,5,0,7,8] [13,1] 0 0)
noncomputable def l5 : Cert := (.leaf [2,0,7,8] [13,1,9,3,4,6] 0 0)
noncomputable def l6 : Cert := (.leaf [2,5,0,7,8] [13,1,9,3,4,6] 0 0)
noncomputable def l7 : Cert := (.leaf [2,7,8] [13,1,9,3,4,6] 0 0)
noncomputable def l8 : Cert := (.leaf [2,8] [13,1,9,3,4,6] 0 0)
noncomputable def l9 : Cert := (.leaf [2,12,5,0,7,8] [13,1,9,3,4,6] 0 0)
noncomputable def l10 : Cert := (.leaf [2,10,11,4,5,0,7,8] [13,1,9,3] 0 1)
noncomputable def l11 : Cert := (.leaf [2,10,11,4,5,0,7,8] [13,1,9,3,6] 0 0)
noncomputable def l12 : Cert := (.leaf [2,10,11,4,5,0,7,8] [13,1,9,3] 0 2)
noncomputable def l13 : Cert := (.leaf [2,10,11,4,5,0,7,8] [13,1,9,3] 0 0)
noncomputable def l14 : Cert := (.leaf [2,10,11,4,0,7,8] [13,1,9,3,12,5,6] 0 0)
noncomputable def l15 : Cert := (.leaf [2,10,11,4] [13,0,1,9,3,12,5] 0 1)
noncomputable def l16 : Cert := (.leaf [2,10,11,4,7,8] [13,0,1,9,3,12,5] 0 1)
noncomputable def l17 : Cert := (.leaf [2,10,11,4,8] [13,0,1,9,3,12,5] 0 1)
noncomputable def l18 : Cert := (.leaf [2,10,11,4] [13,0,1,9,3,12,5] 1 1)
noncomputable def l19 : Cert := (.leaf [2,10,11,4] [13,0,1,9,3,12,5] 2 1)
noncomputable def l20 : Cert := (.leaf [2,10,11,4,6,0,7,8] [13,1,9,3,12,5] 0 1)
noncomputable def l21 : Cert := (.leaf [2,10,11,4,6,0,7,8] [13,1,9,3,12,5] 0 3)
noncomputable def l22 : Cert := (.leaf [2,10,11,4,6,0,7,8] [13,1,9,3,12,5] 0 2)
noncomputable def l23 : Cert := (.leaf [2,10,11,4,6,0,7,8] [13,1,9,3,12,5] 0 4)
noncomputable def l24 : Cert := (.leaf [2,10,11,4,6,0,7,8] [13,1,9,3,12,5] 0 0)
noncomputable def l25 : Cert := (.leaf [2,10,11,4,6] [13,0,1,9,3,12,5] 0 1)
noncomputable def l26 : Cert := (.leaf [2,10,11,4,6] [13,0,1,9,3,12,5] 3 1)
noncomputable def l27 : Cert := (.leaf [2,10,11,4,6,7,8] [13,0,1,9,3,12,5] 0 1)
noncomputable def l28 : Cert := (.leaf [2,10,11,4,6,8] [13,0,1,9,3,12,5] 0 1)
noncomputable def l29 : Cert := (.leaf [2,10,11,4,6] [13,0,1,9,3,12,5] 1 1)
noncomputable def l30 : Cert := (.leaf [2,10,11,4,6] [13,0,1,9,3,12,5] 2 1)
noncomputable def l31 : Cert := (.leaf [2,3,4,5,0,7,8] [13,1,9] 0 1)
noncomputable def l32 : Cert := (.leaf [2,3,12,5,0,7,8] [13,1,9,4,6] 0 0)
noncomputable def l33 : Cert := (.leaf [2,3,4,5,0,7,8] [13,1,9,6] 0 0)
noncomputable def l34 : Cert := (.leaf [2,3,12,5,0,7,8] [13,1,9,10,11,4,6] 0 0)
noncomputable def l35 : Cert := (.leaf [2,3,12,5,0,7,8] [13,1,9,11,4,6] 0 0)
noncomputable def l36 : Cert := (.leaf [2,3,4,5,0,7,8] [13,1,9] 0 0)
noncomputable def l37 : Cert := (.leaf [2,10,0,7,8] [13,1,9,3,4,6] 0 0)
noncomputable def l38 : Cert := (.leaf [2,10] [13,1,9,3,4,6] 0 0)
noncomputable def l39 : Cert := (.leaf [2,10,5,0,7,8] [13,1,9,3,4,6] 0 0)
noncomputable def l40 : Cert := (.leaf [2,10,7,8] [13,1,9,3,4,6] 0 0)
noncomputable def l41 : Cert := (.leaf [2,10,8] [13,1,9,3,4,6] 0 0)
noncomputable def l42 : Cert := (.leaf [2,10,12,5,0,7,8] [13,1,9,3,4,6] 0 0)
noncomputable def l50 : Cert := (.leaf [2,10,11,4,5,0,7,8] [13,1,9,3,12] 0 1)
noncomputable def l51 : Cert := (.leaf [2,10,11,4,5,0,7,8] [13,1,9,3,12] 0 3)
noncomputable def l52 : Cert := (.leaf [2,10,11,4,5,0,7,8] [13,1,9,3,12,6] 0 0)
noncomputable def l53 : Cert := (.leaf [2,10,11,4,5,0,7,8] [13,1,9,3,12] 0 2)
noncomputable def l54 : Cert := (.leaf [2,10,11,4,5,0,7,8] [13,1,9,3,12] 0 0)
noncomputable def l55 : Cert := (.leaf [2,3,12,5,0,1] [13,4,6] 0 0)
noncomputable def l56 : Cert := (.leaf [2,3,4,5,0,1] [13,6] 0 0)
noncomputable def l57 : Cert := (.leaf [2,3,12,5,0,1] [13,10,11,4,6] 0 0)
noncomputable def l58 : Cert := (.leaf [2,3,12,5,0,1] [13,11,4,6] 0 0)
noncomputable def l59 : Cert := (.leaf [2,10,11,1] [13,0,3,4,5] 0 1)
noncomputable def l60 : Cert := (.leaf [2,10,11,1] [13,0,4,5] 0 1)
noncomputable def l61 : Cert := (.leaf [2,10,11,1] [13,0,5] 0 1)
noncomputable def l62 : Cert := (.leaf [2,10,11,1] [13,0,6] 0 1)
noncomputable def l63 : Cert := (.leaf [2,10,11,1] [13,0,9,3,4,5] 0 1)
noncomputable def l64 : Cert := (.leaf [2,10,11,1] [13,0,12,5] 0 1)
noncomputable def l65 : Cert := (.leaf [2,10,11,1] [13,0] 0 0)
noncomputable def l66 : Cert := (.leaf [2,10,11,1] [13,0,7] 0 1)
noncomputable def l67 : Cert := (.leaf [2,10,11,1] [13,0,7,3,4,5] 0 1)
noncomputable def l68 : Cert := (.leaf [2,10,11,1] [13,0,7,4,5] 0 1)
noncomputable def l69 : Cert := (.leaf [2,10,11,1] [13,0,7,5] 0 1)
noncomputable def l70 : Cert := (.leaf [2,10,11,1] [13,0,7,6] 0 1)
noncomputable def l71 : Cert := (.leaf [2,10,11,1] [13,0,7,9,3,4,5] 0 1)
noncomputable def l72 : Cert := (.leaf [2,10,11,1] [13,0,7,12,5] 0 1)
noncomputable def l73 : Cert := (.leaf [2,10,11,1] [13,0,7] 0 0)
noncomputable def l83 : Cert := (.leaf [2,10,11,1] [13,3,4,6] 0 0)
noncomputable def l84 : Cert := (.leaf [2,10,11,1] [13,5,6] 0 0)
noncomputable def l85 : Cert := (.leaf [2,10,11,1] [13,9,3,4,6] 0 0)
noncomputable def l86 : Cert := (.leaf [2,10,11,1] [13,12,4,6] 0 0)
noncomputable def l87 : Cert := (.leaf [2,1] [13,0,7,8,10,3,4,5] 0 1)
noncomputable def l90 : Cert := (.leaf [2,3] [13,0,7,8,10,11,4,5] 0 1)
noncomputable def l91 : Cert := (.leaf [2,3,12,5] [13,0,7,8,10,11,4,6] 0 1)
noncomputable def l92 : Cert := (.leaf [2,3,12] [13,0,7,8,10,11,4,5] 0 1)
noncomputable def l95 : Cert := (.leaf [2,4,5,0,7,8] [13,1,9,3,10] 0 3)
noncomputable def l99 : Cert := (.leaf [2,4,6,0,7,8] [13,1,9,3,12,5,10] 0 3)
noncomputable def l103 : Cert := (.leaf [2,4,5,0,7,8] [13,1,9,3,12,10] 0 3)
noncomputable def l110 : Cert := (.leaf [2,3,4] [13,0,1,9] 1 1)
noncomputable def l111 : Cert := (.leaf [2,3,4] [13,0,1,9,5] 1 1)
noncomputable def l112 : Cert := (.leaf [2,3,4] [13,1,9,7] 1 1)
noncomputable def l113 : Cert := (.leaf [2,3,4] [13,1,9,8] 1 1)
noncomputable def l114 : Cert := (.leaf [2,3,4] [13,0,1,9,12,5] 1 1)
noncomputable def l131 : Cert := (.leaf [2,3,12,5,6] [13,0,7,8,10,11,4] 1 0)
noncomputable def l132 : Cert := (.leaf [2,3,12,5,6] [13,0,7,8,10,11,4] 3 0)
noncomputable def l133 : Cert := (.leaf [2,3,12,5,6] [13,0,7,8,10,11,4] 2 0)
noncomputable def l137 : Cert := (.leaf [2,6,0,7,8] [13,1,9,3,4] 0 1)
noncomputable def l138 : Cert := (.leaf [2,6,0,7,8] [13,1,9,3,4] 0 3)
noncomputable def l139 : Cert := (.leaf [2,6,0,7,8] [13,1,9,3,4] 0 2)
noncomputable def l140 : Cert := (.leaf [2,6,0,7,8] [13,1,9,3,4,12] 0 4)
noncomputable def l141 : Cert := (.leaf [2,6,0,7,8] [13,1,9,3,4] 0 0)
noncomputable def l150 : Cert := (.leaf [2,10,11,4,5,0,7] [13,1,9,3,8] 0 1)
noncomputable def l151 : Cert := (.leaf [2,10,11,4,6,0,7] [13,1,9,3,12,5,8] 0 1)
noncomputable def l152 : Cert := (.leaf [2,3,4,5,0,7] [13,1,9,8] 0 1)
noncomputable def l153 : Cert := (.leaf [2,10,11,4,5,0,7] [13,1,9,3,12,8] 0 1)
noncomputable def l155 : Cert := (.leaf [2,10,11,4,5,0] [13,1,9,3,7] 0 1)
noncomputable def l156 : Cert := (.leaf [2,10,11,4,6,0] [13,1,9,3,12,5,7] 0 1)
noncomputable def l157 : Cert := (.leaf [2,3,4,5,0] [13,1,9,7] 0 1)
noncomputable def l158 : Cert := (.leaf [2,10,11,4,5,0] [13,1,9,3,12,7] 0 1)
noncomputable def l160 : Cert := (.leaf [2,10,11,4,5] [13,0,1,9,3] 3 1)
noncomputable def l161 : Cert := (.leaf [2,3,4,5] [13,0,1,9] 2 1)
noncomputable def l162 : Cert := (.leaf [2,3,4,5] [13,0,7,8,10,6] 2 1)
noncomputable def l163 : Cert := (.leaf [2,3,4,5] [13,0,7,8,10] 2 0)
noncomputable def l164 : Cert := (.leaf [2,10,11,4,5] [13,0,1,9,3,12] 3 1)
noncomputable def l170 : Cert := (.leaf [2,3,12,10] [13,0,1,9,5] 1 1)
noncomputable def l171 : Cert := (.leaf [2,3,12,11] [13,0,1,9,5] 1 1)
noncomputable def l172 : Cert := (.leaf [2,3,5,0] [13,1,9,12,4,6] 0 0)
noncomputable def l173 : Cert := (.leaf [2,3,10] [13,0,1,9,12,5] 1 1)
noncomputable def l174 : Cert := (.leaf [2,3,11] [13,0,1,9,12,5] 1 1)
noncomputable def l177 : Cert := (.leaf [2,3,4,5] [13,1,9,12,11] 2 1)
noncomputable def l182 : Cert := (.leaf [2,3,4,5,10] [13,0,1,9] 1 1)
noncomputable def l183 : Cert := (.leaf [2,3,4,6,0] [13,1,9,5,10,11] 0 1)
noncomputable def l184 : Cert := (.leaf [2,3,4,6,0] [13,1,9,12,5,10,11] 0 1)
noncomputable def l190 : Cert := (.leaf [2,3,4,5,11] [13,0,1,9] 1 1)
noncomputable def l191 : Cert := (.leaf [2,3,4,6,0] [13,1,9,5,11] 0 1)
noncomputable def l192 : Cert := (.leaf [2,3,4,6,0] [13,1,9,12,5,11] 0 1)
noncomputable def l200 : Cert := (.leaf [2,3,4,5,0,8] [13,1,9,7] 0 1)
noncomputable def l202 : Cert := (.leaf [2,3,5,0,7] [13,1,9,12,4,6] 0 0)
noncomputable def l205 : Cert := (.leaf [2,3,4,6,0,7] [13,1,9,5,10,11] 0 1)
noncomputable def l206 : Cert := (.leaf [2,3,4,6,0,7] [13,1,9,12,5,10,11] 0 1)
noncomputable def l209 : Cert := (.leaf [2,3,4,6,0,7] [13,1,9,5,11] 0 1)
noncomputable def l210 : Cert := (.leaf [2,3,4,6,0,7] [13,1,9,12,5,11] 0 1)
noncomputable def l215 : Cert := (.leaf [2,3,4,5,0,10] [13,1,9,7] 1 1)
noncomputable def l222 : Cert := (.leaf [2,3,12,5,10] [13,0,11,4,6] 1 1)
noncomputable def l223 : Cert := (.leaf [2,3,4,5,0,11] [13,1,9,7] 1 1)
noncomputable def l224 : Cert := (.leaf [2,10,1] [13,0,11,4,5] 0 1)
noncomputable def l225 : Cert := (.leaf [2,10,9] [13,0,11,4,5] 0 1)
noncomputable def l227 : Cert := (.leaf [2,3,12,10] [13,0,11,4,5] 1 1)
noncomputable def l233 : Cert := (.leaf [2,3,12,11] [13,0,7,8,10,4,5] 1 1)
noncomputable def l236 : Cert := (.leaf [2,3,8] [13,0,7,10,11,4,5] 0 1)
noncomputable def l237 : Cert := (.leaf [2,3,12,5,8] [13,0,7,10,11,4,6] 0 1)
noncomputable def l238 : Cert := (.leaf [2,3,4,5,0,7,10] [13,1,9,8] 1 1)
noncomputable def l239 : Cert := (.leaf [2,3,12,8] [13,0,7,10,11,4,5] 0 1)
noncomputable def l241 : Cert := (.leaf [2,3,12,5,7,1] [13,0,8,10,11,4,6] 0 1)
noncomputable def l253 : Cert := (.leaf [2,3,12,5,7,1] [13,0,10,11,4,6] 0 1)
noncomputable def l254 : Cert := (.leaf [2,3,12,7,1] [13,0,10,11,4,5] 0 1)
noncomputable def l265 : Cert := (.leaf [2,3,12,5,7,1] [13,0,11,4,6] 0 1)
noncomputable def l266 : Cert := (.leaf [2,3,12,7,1] [13,0,11,4,5] 0 1)
noncomputable def l269 : Cert := (.leaf [2,3,4,6,0,7,8] [13,1,9,5,11] 0 1)
noncomputable def l270 : Cert := (.leaf [2,3,4,6,0,7,8] [13,1,9,12,5,11] 0 1)
noncomputable def l274 : Cert := (.leaf [2,3,12,5,8] [13,0,7,11,4,6] 0 1)
noncomputable def l276 : Cert := (.leaf [2,3,4,5,0,7,11] [13,1,9,8] 1 1)
noncomputable def l279 : Cert := (.leaf [2,3,12,8] [13,0,7,11,4,5] 0 1)
noncomputable def l283 : Cert := (.leaf [2,3,4,5] [13,1,9,7] 2 1)
noncomputable def l284 : Cert := (.leaf [2,10,11,4,5] [13,1,9,3,12,7] 3 1)
noncomputable def l289 : Cert := (.leaf [2,3,4,5,7,8] [13,0,1] 0 1)
noncomputable def l291 : Cert := (.leaf [2,3,4,5,7,8] [13,0,1,9] 0 1)
noncomputable def l295 : Cert := (.leaf [2,3,4,5,11] [13,1,9,7] 1 1)
noncomputable def l297 : Cert := (.leaf [2,1] [13,0,7,8,11,4,5] 0 1)
noncomputable def l301 : Cert := (.leaf [2,3,12,5] [13,0,7,8,11,4,6] 0 1)
noncomputable def l302 : Cert := (.leaf [2,3,12,5,10] [13,0,7,8,11,4,6] 1 1)
noncomputable def l303 : Cert := (.leaf [2,10,1] [13,0,7,8,11,4,5] 0 1)
noncomputable def l305 : Cert := (.leaf [2,3,12] [13,0,7,8,11,4,5] 0 1)
noncomputable def l306 : Cert := (.leaf [2,3,12,10] [13,0,7,8,11,4,5] 1 1)
noncomputable def l325 : Cert := (.leaf [2,4,6,0,8] [13,1,9,3,12,5,7] 0 1)
noncomputable def l326 : Cert := (.leaf [2,4,5,7,8] [13,0,1,9,3] 0 1)
noncomputable def l327 : Cert := (.leaf [2,4,5,7,8] [13,0,1,9,3,12] 0 1)
noncomputable def l337 : Cert := (.leaf [2,3,12,5,7,1] [13,0,8,11,4,6] 0 1)
noncomputable def l382 : Cert := (.leaf [2,10,11,4,1] [13,0,3,12,5] 0 1)
noncomputable def l383 : Cert := (.leaf [2,3,4,1] [13,0,5] 0 1)
noncomputable def l384 : Cert := (.leaf [2,3,4,1] [13,0,6] 0 1)
noncomputable def l385 : Cert := (.leaf [2,10,11,4,1] [13,0,9,3,12,5] 0 1)
noncomputable def l386 : Cert := (.leaf [2,3,4,1] [13,0,10,11] 0 0)
noncomputable def l387 : Cert := (.leaf [2,3,4,1] [13,0,11] 0 0)
noncomputable def l388 : Cert := (.leaf [2,3,4,1] [13,0,12,5] 0 1)
noncomputable def l389 : Cert := (.leaf [2,3,4,1] [13,0] 0 0)
noncomputable def l414 : Cert := (.leaf [2,1] [13,0,7,8,4,5] 0 1)
noncomputable def l419 : Cert := (.leaf [2,3,12,5] [13,0,7,8,4,6] 0 1)
noncomputable def l420 : Cert := (.leaf [2,3,12,5,10] [13,0,7,8,4,6] 1 1)
noncomputable def l421 : Cert := (.leaf [2,3,12,5,11] [13,0,7,8,4,6] 1 1)
noncomputable def l424 : Cert := (.leaf [2,3,12] [13,0,7,8,4,5] 0 1)
noncomputable def l425 : Cert := (.leaf [2,3,12,10] [13,0,7,8,4,5] 1 1)
noncomputable def l426 : Cert := (.leaf [2,3,12,11] [13,0,7,8,4,5] 1 1)
noncomputable def l434 : Cert := (.leaf [2,3,4,5,0,7] [13,1,9,8] 2 1)
noncomputable def l435 : Cert := (.leaf [2,3,12,8] [13,0,7,4,5] 0 1)
noncomputable def l436 : Cert := (.leaf [2,3,12,5,7,1] [13,0,4,6] 0 1)
noncomputable def l562 : Cert := (.leaf [2,3,4,6,1] [13,0,7,8,10,11] 0 0)
noncomputable def l564 : Cert := (.leaf [2,10,4,5,0,7,8] [13,1,9,3,11] 0 3)
noncomputable def l565 : Cert := (.leaf [2,10,4,6,0,7,8] [13,1,9,3,12,5,11] 0 3)
noncomputable def l566 : Cert := (.leaf [2,10,4,5,0,7,8] [13,1,9,3,12,11] 0 3)
noncomputable def l586 : Cert := (.leaf [2,1] [13,0,7,8] 0 1)
noncomputable def l587 : Cert := (.leaf [2,1] [13,0,7,8,3,4] 0 0)
noncomputable def l588 : Cert := (.leaf [2,1] [13,0,7,8,5] 0 1)
noncomputable def l589 : Cert := (.leaf [2,1] [13,0,7,8,6] 0 1)
noncomputable def l590 : Cert := (.leaf [2,1] [13,0,7,8] 0 2)
noncomputable def l591 : Cert := (.leaf [2,1] [13,0,7,8,9,3,4] 0 0)
noncomputable def l592 : Cert := (.leaf [2,1] [13,0,7,8,12,4] 0 0)
noncomputable def l593 : Cert := (.leaf [2,1] [13,0,7,8] 0 0)
noncomputable def l606 : Cert := (.leaf [2,4,5] [13,0,1,9,3] 0 1)
noncomputable def l622 : Cert := (.leaf [2,4,5] [13,0,1,9,3,12] 0 1)
noncomputable def l623 : Cert := (.leaf [2,4,5] [13,1,9,3,12,7] 0 1)
noncomputable def l624 : Cert := (.leaf [2,4,5] [13,1,9,3,12,8] 0 1)
noncomputable def l625 : Cert := (.leaf [2,3,12] [13,0,5] 0 1)
noncomputable def l629 : Cert := (.leaf [2,3,12] [13,0,1,9,5] 0 1)
noncomputable def l631 : Cert := (.leaf [2,3] [13,1,9,12,4] 0 0)
noncomputable def l650 : Cert := (.leaf [2,4,5] [13,1,9,3,12,8] 1 1)
noncomputable def l653 : Cert := (.leaf [2,3,5,0,7,8] [13,1,9,12,4] 0 0)
noncomputable def l654 : Cert := (.leaf [2,4,6,0] [13,1,9,3,12,5,7] 2 1)
noncomputable def l655 : Cert := (.leaf [2,4,5,7,1] [13,0] 0 0)
noncomputable def l667 : Cert := (.leaf [2,3,12] [13,1,9,7] 0 1)
noncomputable def l668 : Cert := (.leaf [2,3,12] [13,1,9,8] 0 1)
noncomputable def l669 : Cert := (.leaf [2,3,4,6,0] [13,1,9,12,5,7] 1 1)
noncomputable def l670 : Cert := (.leaf [2,3,7,8] [13,1,9,12,4] 0 0)
noncomputable def l671 : Cert := (.leaf [2,3,8] [13,1,9,12,4] 0 0)
noncomputable def l673 : Cert := (.leaf [2,3,12,7,8] [13,0,1,5] 0 1)
noncomputable def l675 : Cert := (.leaf [2,3,12,7,8] [13,0,1,9,5] 0 1)
noncomputable def l682 : Cert := (.leaf [2,3,4,5,0] [13,1,9,7] 1 1)
noncomputable def l683 : Cert := (.leaf [2,3,4,5,0] [13,1,9,8] 1 1)
noncomputable def l684 : Cert := (.leaf [2,4,5,0,9] [13,1,3,12,7] 0 1)
noncomputable def l686 : Cert := (.leaf [2,4,5,0,9] [13,1,8] 0 1)
noncomputable def l691 : Cert := (.leaf [2,3] [13,0,12,4] 0 0)
noncomputable def l692 : Cert := (.leaf [2,3,5,7,1] [13,0,12,4] 0 0)
noncomputable def l693 : Cert := (.leaf [2,3,7,1] [13,0,12,4] 0 0)
noncomputable def l694 : Cert := (.leaf [2,3,8] [13,0,12,4] 0 0)
noncomputable def l699 : Cert := (.leaf [2,3,12,5,0] [13,1,9,8] 2 1)
noncomputable def l700 : Cert := (.leaf [2,3,12,8] [13,0,5] 0 1)
noncomputable def l701 : Cert := (.leaf [2,3,12,8] [13,0,1,5] 0 1)
noncomputable def l705 : Cert := (.leaf [2,3,12,8] [13,0,7,5] 0 1)
noncomputable def l708 : Cert := (.leaf [2,3,12,8] [13,0,1,9,5] 0 1)
noncomputable def l709 : Cert := (.leaf [2,3,12,8] [13,1,9,7] 0 1)
noncomputable def l716 : Cert := (.leaf [2,4,5,0,9] [13,1,3,12,8] 0 1)
noncomputable def l736 : Cert := (.leaf [2,4,5,8] [13,0,1,9,3] 0 1)
noncomputable def l737 : Cert := (.leaf [2,4,5,8] [13,1,9,3,7] 0 1)
noncomputable def l741 : Cert := (.leaf [2,4,5,8] [13,0,1,9] 0 1)
noncomputable def l742 : Cert := (.leaf [2,4,5,8] [13,1,9,7] 0 1)
noncomputable def l743 : Cert := (.leaf [2,4,5,8] [13,0,1,9,3,12] 0 1)
noncomputable def l744 : Cert := (.leaf [2,4,5,8] [13,1,9,3,12,7] 0 1)
noncomputable def l747 : Cert := (.leaf [2,3,4,5,0,7] [13,1,9,8] 1 1)
noncomputable def l748 : Cert := (.leaf [2,3,12,5,0,7] [13,1,9,8] 2 1)
noncomputable def l749 : Cert := (.leaf [2,4,5,0,7,9] [13,1,3,12,8] 0 1)
noncomputable def l761 : Cert := (.leaf [2,9] [13,0,1] 0 1)
noncomputable def l762 : Cert := (.leaf [2,9] [13,1,3,4] 0 0)
noncomputable def l763 : Cert := (.leaf [2,9] [13,0,1,5] 0 1)
noncomputable def l764 : Cert := (.leaf [2,9] [13,1,7] 0 1)
noncomputable def l765 : Cert := (.leaf [2,9] [13,1,8] 0 1)
noncomputable def l766 : Cert := (.leaf [2,9] [13,1,12,4] 0 0)
noncomputable def l786 : Cert := (.leaf [2,11,4,5,0,7,8] [13,1,9,3,10] 0 3)
noncomputable def l787 : Cert := (.leaf [2,11,4,6,0,7,8] [13,1,9,3,12,5,10] 0 3)
noncomputable def l788 : Cert := (.leaf [2,11,4,5,0,7,8] [13,1,9,3,12,10] 0 3)
noncomputable def l796 : Cert := (.leaf [2,10,4,5] [13,0,1,9,3] 0 1)
noncomputable def l797 : Cert := (.leaf [2,10,4,5] [13,1,9,3,7] 0 1)
noncomputable def l798 : Cert := (.leaf [2,10,4,5] [13,1,9,3,8] 0 1)
noncomputable def l808 : Cert := (.leaf [2,3,4,5] [13,0,1,9] 0 1)
noncomputable def l809 : Cert := (.leaf [2,3,4,5] [13,1,9,7] 0 1)
noncomputable def l810 : Cert := (.leaf [2,3,4,5] [13,1,9,8] 0 1)
noncomputable def l811 : Cert := (.leaf [2,10,4,5] [13,0,1,9,3,12] 0 1)
noncomputable def l812 : Cert := (.leaf [2,10,4,5] [13,1,9,3,12,7] 0 1)
noncomputable def l813 : Cert := (.leaf [2,10,4,5] [13,1,9,3,12,8] 0 1)
noncomputable def l819 : Cert := (.leaf [2,10,4,5] [13,1,9,3,8] 2 1)
noncomputable def l830 : Cert := (.leaf [2,3,4,5] [13,1,9,8] 2 1)
noncomputable def l831 : Cert := (.leaf [2,10,4,5] [13,1,9,3,12,8] 2 1)
noncomputable def l832 : Cert := (.leaf [2,10,4,6,0] [13,1,9,3,12,5,7] 3 1)
noncomputable def l833 : Cert := (.leaf [2,10,4,6,0,8] [13,1,9,3,12,5,7] 0 1)
noncomputable def l834 : Cert := (.leaf [2,3,4,5,7,1] [13,0] 0 0)
noncomputable def l835 : Cert := (.leaf [2,10,4,5,7,8] [13,0,1,9,3] 0 1)
noncomputable def l836 : Cert := (.leaf [2,10,4,5,7,8] [13,0,1,9,3,12] 0 1)
noncomputable def l837 : Cert := (.leaf [2,3,12,7,1] [13,0,5] 0 1)
noncomputable def l842 : Cert := (.leaf [2,3,4,5,0,9] [13,1,7] 0 1)
noncomputable def l843 : Cert := (.leaf [2,3,4,5,0,9] [13,1,8] 0 1)
noncomputable def l866 : Cert := (.leaf [2,3,4,5,8] [13,0,1] 0 1)
noncomputable def l867 : Cert := (.leaf [2,3,4,5,8] [13,1,7] 0 1)
noncomputable def l868 : Cert := (.leaf [2,10,4,5,8] [13,0,1,9,3] 0 1)
noncomputable def l869 : Cert := (.leaf [2,10,4,5,8] [13,1,9,3,7] 0 1)
noncomputable def l870 : Cert := (.leaf [2,3,4,5,8] [13,0,7] 0 1)
noncomputable def l871 : Cert := (.leaf [2,3,4,5,8] [13,0,7,6] 0 1)
noncomputable def l872 : Cert := (.leaf [2,3,4,5,8] [13,0,7] 0 0)
noncomputable def l873 : Cert := (.leaf [2,3,4,5,8] [13,0,1,9] 0 1)
noncomputable def l874 : Cert := (.leaf [2,3,4,5,8] [13,1,9,7] 0 1)
noncomputable def l875 : Cert := (.leaf [2,10,4,5,8] [13,0,1,9,3,12] 0 1)
noncomputable def l876 : Cert := (.leaf [2,10,4,5,8] [13,1,9,3,12,7] 0 1)
noncomputable def l878 : Cert := (.leaf [2,3,4,5,0,7,9] [13,1,8] 0 1)
noncomputable def l884 : Cert := (.leaf [2,3,4,6,0] [13,1,9,5,7] 1 1)
noncomputable def l897 : Cert := (.leaf [2,3,12,10] [13,0,5] 1 1)
noncomputable def l899 : Cert := (.leaf [2,3,4,6,0,9] [13,1,5,7] 0 1)
noncomputable def l900 : Cert := (.leaf [2,3,4,6,0,9] [13,1,12,5,7] 0 1)
noncomputable def l902 : Cert := (.leaf [2,3,10] [13,0,12,4] 1 0)
noncomputable def l912 : Cert := (.leaf [2,3,4,5,0,7] [13,1,9,8] 3 1)
noncomputable def l915 : Cert := (.leaf [2,3,4,6,0,7,9] [13,1,5,8] 0 1)
noncomputable def l916 : Cert := (.leaf [2,3,4,6,0,7,9] [13,1,12,5,8] 0 1)
noncomputable def l972 : Cert := (.leaf [2,4,5,0,7,8] [13,1,9,3,11] 0 3)
noncomputable def l974 : Cert := (.leaf [2,4,5,0,7,8] [13,1,9,3,12,11] 0 3)
noncomputable def d24 : Cert := (.split 9 0 l110 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l111 (.split 9 6 l33 (.split 9 7 l112 (.split 9 8 l113 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l114 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d41 : Cert := (.split 3 0 (.leaf [2,4,12] [13,0,1,9,3] 1 1) (.split 3 1 l10 (.split 3 2 l90 (.split 3 5 (.leaf [2,4,12] [13,0,1,9,3,5] 1 1) (.split 3 6 l11 (.split 3 7 (.leaf [2,4,12] [13,1,9,3,7] 1 1) (.split 3 8 (.leaf [2,4,12] [13,1,9,3,8] 1 1) (.split 3 9 l12 (.split 3 10 l95 (.split 3 11 (.leaf [2,4,5,0,7,8] [13,1,9,3,11] 0 1) (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d53 : Cert := (.split 6 1 (.leaf [2,4,6,1] [13,0,7,8,10,3,12,5] 0 1) (.split 6 2 l25 (.split 6 3 l131 (.split 6 4 l26 (.split 6 5 l132 (.split 6 7 l27 (.split 6 8 l28 (.split 6 9 (.leaf [2,4,6,9] [13,0,7,8,10,3,12,5] 0 1) (.split 6 10 l29 (.split 6 11 l30 (.split 6 12 l133 (.dead 6))))))))))))
noncomputable def d54 : Cert := (.split 4 0 l14 (.split 4 1 (.leaf [2,4,1] [13,0,7,8,10,3,12,5] 0 1) (.split 4 2 l15 (.split 4 3 d24 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 (.leaf [2,4,9] [13,0,7,8,10,3,12,5] 0 1) (.split 4 10 l18 (.split 4 11 l19 (.split 4 12 d41 (.split 4 13 d53 (.dead 4))))))))))))
noncomputable def d67 : Cert := (.split 4 0 l14 (.split 4 1 l137 (.split 4 2 l15 (.split 4 3 l138 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l139 (.split 4 10 l18 (.split 4 11 l19 (.split 4 12 l140 (.split 4 13 l141 (.dead 4))))))))))))
noncomputable def d91 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l92 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l158 (.split 12 8 l153 (.split 12 9 l53 (.split 12 10 l170 (.split 12 11 l171 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d108 : Cert := (.split 3 0 l160 (.split 3 1 l10 (.split 3 2 l90 (.split 3 5 l172 (.split 3 6 l11 (.split 3 7 l155 (.split 3 8 l150 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l174 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d110 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d91 (.split 9 6 l33 (.split 9 7 l157 (.split 9 8 l152 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d108 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d125 : Cert := (.split 9 0 l182 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l183 (.split 9 6 l33 (.split 9 7 l157 (.split 9 8 l152 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l184 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d137 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l191 (.split 9 6 l33 (.split 9 7 l157 (.split 9 8 l152 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l192 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d140 : Cert := (.split 5 1 l20 (.split 5 2 l91 (.split 5 3 l21 (.split 5 4 d110 (.split 5 7 l156 (.split 5 8 l151 (.split 5 9 l22 (.split 5 10 d125 (.split 5 11 d137 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d162 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l92 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 (.leaf [2,3,12,7] [13,0,8,10,11,4,5] 0 1) (.split 12 8 l153 (.split 12 9 l53 (.split 12 10 l170 (.split 12 11 l171 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d179 : Cert := (.split 3 0 l160 (.split 3 1 l10 (.split 3 2 l90 (.split 3 5 l202 (.split 3 6 l11 (.split 3 7 (.leaf [2,3,7] [13,0,8,10,11,4,5] 0 1) (.split 3 8 l150 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l174 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d181 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d162 (.split 9 6 l33 (.split 9 7 l200 (.split 9 8 l152 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d179 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d196 : Cert := (.split 9 0 l182 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l205 (.split 9 6 l33 (.split 9 7 l200 (.split 9 8 l152 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l206 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d208 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l209 (.split 9 6 l33 (.split 9 7 l200 (.split 9 8 l152 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l210 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d211 : Cert := (.split 5 1 l20 (.split 5 2 l91 (.split 5 3 l21 (.split 5 4 d181 (.split 5 7 (.leaf [2,3,12,5,7] [13,0,8,10,11,4,6] 0 1) (.split 5 8 l151 (.split 5 9 l22 (.split 5 10 d196 (.split 5 11 d208 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d230 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l92 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 (.leaf [2,3,12,7] [13,0,10,11,4,5] 0 1) (.split 12 8 l153 (.split 12 9 l53 (.split 12 10 l170 (.split 12 11 l171 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d247 : Cert := (.split 3 0 l160 (.split 3 1 l10 (.split 3 2 l90 (.split 3 5 l202 (.split 3 6 l11 (.split 3 7 (.leaf [2,3,7] [13,0,10,11,4,5] 0 1) (.split 3 8 l150 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l174 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d249 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d230 (.split 9 6 l33 (.split 9 7 l215 (.split 9 8 l152 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d247 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d264 : Cert := (.split 9 0 l182 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l205 (.split 9 6 l33 (.split 9 7 l215 (.split 9 8 l152 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l206 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d276 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l209 (.split 9 6 l33 (.split 9 7 l215 (.split 9 8 l152 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l210 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d279 : Cert := (.split 5 1 l20 (.split 5 2 l91 (.split 5 3 l21 (.split 5 4 d249 (.split 5 7 (.leaf [2,3,12,5,7] [13,0,10,11,4,6] 0 1) (.split 5 8 l151 (.split 5 9 l22 (.split 5 10 d264 (.split 5 11 d276 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d297 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l92 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 (.leaf [2,3,12,7] [13,0,11,4,5] 0 1) (.split 12 8 l153 (.split 12 9 l53 (.split 12 10 l227 (.split 12 11 l233 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d305 : Cert := (.split 10 0 l37 (.split 10 1 l224 (.split 10 2 l38 (.split 10 4 d297 (.split 10 5 l39 (.split 10 6 l162 (.split 10 7 l40 (.split 10 8 l41 (.split 10 9 l225 (.split 10 12 l42 (.split 10 13 l163 (.dead 10))))))))))))
noncomputable def d321 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l209 (.split 9 6 l33 (.split 9 7 l223 (.split 9 8 l152 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l210 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d324 : Cert := (.split 5 1 l20 (.split 5 2 l91 (.split 5 3 l21 (.split 5 4 d305 (.split 5 7 (.leaf [2,3,12,5,7] [13,0,11,4,6] 0 1) (.split 5 8 l151 (.split 5 9 l22 (.split 5 10 l222 (.split 5 11 d321 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d327 : Cert := (.split 0 2 d140 (.split 0 3 l59 (.split 0 4 l60 (.split 0 5 l61 (.split 0 6 l62 (.split 0 8 d211 (.split 0 9 l63 (.split 0 10 d279 (.split 0 11 d324 (.split 0 12 l64 (.split 0 13 l65 (.dead 0))))))))))))
noncomputable def d350 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l92 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l158 (.split 12 8 l239 (.split 12 9 l53 (.split 12 10 l170 (.split 12 11 l171 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d367 : Cert := (.split 3 0 l160 (.split 3 1 l10 (.split 3 2 l90 (.split 3 5 l172 (.split 3 6 l11 (.split 3 7 l155 (.split 3 8 l236 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l174 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d369 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d350 (.split 9 6 l33 (.split 9 7 l157 (.split 9 8 l238 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d367 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d384 : Cert := (.split 9 0 l182 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l183 (.split 9 6 l33 (.split 9 7 l157 (.split 9 8 l238 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l184 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d396 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l191 (.split 9 6 l33 (.split 9 7 l157 (.split 9 8 l238 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l192 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d399 : Cert := (.split 5 1 l20 (.split 5 2 l91 (.split 5 3 l21 (.split 5 4 d369 (.split 5 7 l156 (.split 5 8 l237 (.split 5 9 l22 (.split 5 10 d384 (.split 5 11 d396 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d421 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l92 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 (.leaf [2,3,12,7,1] [13,0,8,10,11,4,5] 0 1) (.split 12 8 l239 (.split 12 9 l53 (.split 12 10 l170 (.split 12 11 l171 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d438 : Cert := (.split 3 0 l160 (.split 3 1 l10 (.split 3 2 l90 (.split 3 5 (.leaf [2,3,5,0,8] [13,1,9,12,4,6] 0 0) (.split 3 6 l11 (.split 3 7 (.leaf [2,3,7,1] [13,0,8,10,11,4,5] 0 1) (.split 3 8 l236 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l174 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d440 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d421 (.split 9 6 l33 (.split 9 7 l200 (.split 9 8 l238 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d438 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d455 : Cert := (.split 9 0 l182 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 (.leaf [2,3,4,6,0,8] [13,1,9,5,10,11] 0 1) (.split 9 6 l33 (.split 9 7 l200 (.split 9 8 l238 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 (.leaf [2,3,4,6,0,8] [13,1,9,12,5,10,11] 0 1) (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d467 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 (.leaf [2,3,4,6,0,8] [13,1,9,5,11] 0 1) (.split 9 6 l33 (.split 9 7 l200 (.split 9 8 l238 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 (.leaf [2,3,4,6,0,8] [13,1,9,12,5,11] 0 1) (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d470 : Cert := (.split 5 1 l20 (.split 5 2 l91 (.split 5 3 l21 (.split 5 4 d440 (.split 5 7 l241 (.split 5 8 l237 (.split 5 9 l22 (.split 5 10 d455 (.split 5 11 d467 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d489 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l92 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l254 (.split 12 8 l239 (.split 12 9 l53 (.split 12 10 l170 (.split 12 11 l171 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d506 : Cert := (.split 3 0 l160 (.split 3 1 l10 (.split 3 2 l90 (.split 3 5 (.leaf [2,3,5,0,10] [13,1,9,12,4,6] 1 0) (.split 3 6 l11 (.split 3 7 (.leaf [2,3,7,1] [13,0,10,11,4,5] 0 1) (.split 3 8 l236 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l174 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d508 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d489 (.split 9 6 l33 (.split 9 7 l215 (.split 9 8 l238 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d506 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d523 : Cert := (.split 9 0 l182 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 (.leaf [2,3,4,6,0,7,8] [13,1,9,5,10,11] 0 1) (.split 9 6 l33 (.split 9 7 l215 (.split 9 8 l238 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 (.leaf [2,3,4,6,0,7,8] [13,1,9,12,5,10,11] 0 1) (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d535 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 (.leaf [2,3,4,6,0,10] [13,1,9,5,11] 1 1) (.split 9 6 l33 (.split 9 7 l215 (.split 9 8 l238 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 (.leaf [2,3,4,6,0,10] [13,1,9,12,5,11] 1 1) (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d538 : Cert := (.split 5 1 l20 (.split 5 2 l91 (.split 5 3 l21 (.split 5 4 d508 (.split 5 7 l253 (.split 5 8 l237 (.split 5 9 l22 (.split 5 10 d523 (.split 5 11 d535 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d556 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l92 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l266 (.split 12 8 l239 (.split 12 9 l53 (.split 12 10 l227 (.split 12 11 l233 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d564 : Cert := (.split 10 0 l37 (.split 10 1 l224 (.split 10 2 l38 (.split 10 4 d556 (.split 10 5 l39 (.split 10 6 l162 (.split 10 7 l40 (.split 10 8 l41 (.split 10 9 l225 (.split 10 12 l42 (.split 10 13 l163 (.dead 10))))))))))))
noncomputable def d580 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l269 (.split 9 6 l33 (.split 9 7 l223 (.split 9 8 l238 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l270 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d583 : Cert := (.split 5 1 l20 (.split 5 2 l91 (.split 5 3 l21 (.split 5 4 d564 (.split 5 7 l265 (.split 5 8 l237 (.split 5 9 l22 (.split 5 10 l222 (.split 5 11 d580 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d586 : Cert := (.split 0 2 d399 (.split 0 3 l59 (.split 0 4 l60 (.split 0 5 l61 (.split 0 6 l62 (.split 0 8 d470 (.split 0 9 l63 (.split 0 10 d538 (.split 0 11 d583 (.split 0 12 l64 (.split 0 13 l65 (.dead 0))))))))))))
noncomputable def d604 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l92 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l284 (.split 12 8 l279 (.split 12 9 l53 (.split 12 10 (.leaf [2,3,12,10] [13,0,7,11,4,5] 1 1) (.split 12 11 l233 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d612 : Cert := (.split 10 0 l37 (.split 10 1 (.leaf [2,10,1] [13,0,7,11,4,5] 0 1) (.split 10 2 l38 (.split 10 4 d604 (.split 10 5 l39 (.split 10 6 l162 (.split 10 7 l40 (.split 10 8 l41 (.split 10 9 (.leaf [2,10,9] [13,0,7,11,4,5] 0 1) (.split 10 12 l42 (.split 10 13 l163 (.dead 10))))))))))))
noncomputable def d624 : Cert := (.split 0 2 l156 (.split 0 3 l59 (.split 0 4 l60 (.split 0 5 l61 (.split 0 6 l62 (.split 0 8 l241 (.split 0 9 l63 (.split 0 10 l253 (.split 0 11 l265 (.split 0 12 l64 (.split 0 13 l65 (.dead 0))))))))))))
noncomputable def d639 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l269 (.split 9 6 l33 (.split 9 7 l295 (.split 9 8 l276 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l270 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d642 : Cert := (.split 5 1 l20 (.split 5 2 l91 (.split 5 3 l21 (.split 5 4 d612 (.split 5 7 d624 (.split 5 8 l274 (.split 5 9 l22 (.split 5 10 (.leaf [2,3,12,5,10] [13,0,7,11,4,6] 1 1) (.split 5 11 d639 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d645 : Cert := (.split 7 0 l66 (.split 7 2 d327 (.split 7 3 l67 (.split 7 4 l68 (.split 7 5 l69 (.split 7 6 l70 (.split 7 9 l71 (.split 7 10 d586 (.split 7 11 d642 (.split 7 12 l72 (.split 7 13 l73 (.dead 7))))))))))))
noncomputable def d646 : Cert := (.split 2 0 l5 (.split 2 1 l87 (.split 2 4 d54 (.split 2 5 l6 (.split 2 6 d67 (.split 2 7 l7 (.split 2 8 l8 (.split 2 9 (.leaf [2,9] [13,0,7,8,10,3,4,5] 0 1) (.split 2 11 (.leaf [2,11,1] [13,0,7,8,10,3,4,5] 0 1) (.split 2 12 l9 (.split 2 13 d645 (.dead 2))))))))))))
noncomputable def d657 : Cert := (.split 13 2 d646 (.split 13 3 l83 (.split 13 4 l55 (.split 13 5 l84 (.split 13 6 l56 (.split 13 7 (.leaf [2,3,12,5,0,1] [13,7,8,10,11,4,6] 0 0) (.split 13 8 (.leaf [2,3,12,5,0,1] [13,8,10,11,4,6] 0 0) (.split 13 9 l85 (.split 13 10 l57 (.split 13 11 l58 (.split 13 12 l86 (.dead 13))))))))))))
noncomputable def d682 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l171 (.split 9 6 l33 (.split 9 7 l283 (.split 9 8 l152 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l177 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d684 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l305 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l284 (.split 12 8 l153 (.split 12 9 l53 (.split 12 10 l306 (.split 12 11 d682 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d696 : Cert := (.split 0 2 l156 (.split 0 3 l59 (.split 0 4 l60 (.split 0 5 l61 (.split 0 6 l62 (.split 0 8 (.leaf [2,3,12,5,7] [13,0,8,11,4,6] 0 1) (.split 0 9 l63 (.split 0 10 l253 (.split 0 11 l265 (.split 0 12 l64 (.split 0 13 l65 (.dead 0))))))))))))
noncomputable def d711 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l269 (.split 9 6 l33 (.split 9 7 l295 (.split 9 8 l152 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l270 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d714 : Cert := (.split 5 1 l20 (.split 5 2 l301 (.split 5 3 l21 (.split 5 4 d684 (.split 5 7 d696 (.split 5 8 l151 (.split 5 9 l22 (.split 5 10 l302 (.split 5 11 d711 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d736 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l305 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l284 (.split 12 8 l239 (.split 12 9 l53 (.split 12 10 l306 (.split 12 11 (.leaf [2,4,5,0,7,8] [13,1,9,3,12,11] 0 1) (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d748 : Cert := (.split 0 2 l156 (.split 0 3 l59 (.split 0 4 l60 (.split 0 5 l61 (.split 0 6 l62 (.split 0 8 l325 (.split 0 9 l63 (.split 0 10 l253 (.split 0 11 l265 (.split 0 12 l64 (.split 0 13 l65 (.dead 0))))))))))))
noncomputable def d755 : Cert := (.split 5 1 l20 (.split 5 2 l301 (.split 5 3 l21 (.split 5 4 d736 (.split 5 7 d748 (.split 5 8 l237 (.split 5 9 l22 (.split 5 10 l302 (.split 5 11 (.leaf [2,4,6,0,7,8] [13,1,9,3,12,5,11] 0 1) (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d768 : Cert := (.split 4 0 l14 (.split 4 1 l137 (.split 4 2 l15 (.split 4 3 l138 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l139 (.split 4 10 l18 (.split 4 11 l19 (.split 4 12 l140 (.split 4 13 l141 (.dead 4))))))))))))
noncomputable def d791 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l305 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l284 (.split 12 8 l239 (.split 12 9 l53 (.split 12 10 l306 (.split 12 11 (.leaf [2,10,4,5] [13,1,9,3,12,11] 2 1) (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d799 : Cert := (.split 10 0 l37 (.split 10 1 l303 (.split 10 2 l38 (.split 10 4 d791 (.split 10 5 l39 (.split 10 6 (.leaf [2,3,4,5] [13,0,7,10,6] 2 1) (.split 10 7 l40 (.split 10 8 l41 (.split 10 9 (.leaf [2,10,9] [13,0,7,8,11,4,5] 0 1) (.split 10 12 l42 (.split 10 13 (.leaf [2,3,4,5] [13,0,7,10] 2 0) (.dead 10))))))))))))
noncomputable def d811 : Cert := (.split 0 2 l156 (.split 0 3 l59 (.split 0 4 l60 (.split 0 5 l61 (.split 0 6 l62 (.split 0 8 l337 (.split 0 9 l63 (.split 0 10 l253 (.split 0 11 l265 (.split 0 12 l64 (.split 0 13 l65 (.dead 0))))))))))))
noncomputable def d826 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l269 (.split 9 6 l33 (.split 9 7 l295 (.split 9 8 l238 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l270 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d829 : Cert := (.split 5 1 l20 (.split 5 2 l301 (.split 5 3 l21 (.split 5 4 d799 (.split 5 7 d811 (.split 5 8 l237 (.split 5 9 l22 (.split 5 10 l302 (.split 5 11 d826 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d830 : Cert := (.split 2 0 l5 (.split 2 1 l297 (.split 2 4 d755 (.split 2 5 l6 (.split 2 6 d768 (.split 2 7 l7 (.split 2 8 l8 (.split 2 9 (.leaf [2,9] [13,0,7,8,11,4,5] 0 1) (.split 2 11 (.leaf [2,11,1] [13,0,7,10,3,4,5] 0 1) (.split 2 12 l9 (.split 2 13 d829 (.dead 2))))))))))))
noncomputable def d854 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l171 (.split 9 6 l33 (.split 9 7 l283 (.split 9 8 l276 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l177 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d856 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l305 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l284 (.split 12 8 l279 (.split 12 9 l53 (.split 12 10 l306 (.split 12 11 d854 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d868 : Cert := (.split 0 2 l156 (.split 0 3 l59 (.split 0 4 l60 (.split 0 5 l61 (.split 0 6 l62 (.split 0 8 l337 (.split 0 9 l63 (.split 0 10 l253 (.split 0 11 l265 (.split 0 12 l64 (.split 0 13 l65 (.dead 0))))))))))))
noncomputable def d883 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l269 (.split 9 6 l33 (.split 9 7 l295 (.split 9 8 l276 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l270 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d886 : Cert := (.split 5 1 l20 (.split 5 2 l301 (.split 5 3 l21 (.split 5 4 d856 (.split 5 7 d868 (.split 5 8 l274 (.split 5 9 l22 (.split 5 10 l302 (.split 5 11 d883 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d889 : Cert := (.split 7 0 l66 (.split 7 2 d714 (.split 7 3 l67 (.split 7 4 l68 (.split 7 5 l69 (.split 7 6 l70 (.split 7 9 l71 (.split 7 10 d830 (.split 7 11 d886 (.split 7 12 l72 (.split 7 13 l73 (.dead 7))))))))))))
noncomputable def d900 : Cert := (.split 13 2 d889 (.split 13 3 l83 (.split 13 4 l55 (.split 13 5 l84 (.split 13 6 l56 (.split 13 7 (.leaf [2,3,12,5,0,1] [13,7,8,11,4,6] 0 0) (.split 13 8 (.leaf [2,3,12,5,0,1] [13,8,11,4,6] 0 0) (.split 13 9 l85 (.split 13 10 l57 (.split 13 11 l58 (.split 13 12 l86 (.dead 13))))))))))))
noncomputable def d903 : Cert := (.split 8 0 (.leaf [2,10,11,1] [13,0,7,8] 0 1) (.split 8 3 (.leaf [2,10,11,1] [13,0,7,8,3,4,5] 0 1) (.split 8 4 (.leaf [2,10,11,1] [13,0,7,8,4,5] 0 1) (.split 8 5 (.leaf [2,10,11,1] [13,0,7,8,5] 0 1) (.split 8 6 (.leaf [2,10,11,1] [13,0,7,8,6] 0 1) (.split 8 7 (.leaf [2,10,11,1] [13,0,7,8] 0 2) (.split 8 9 (.leaf [2,10,11,1] [13,0,7,8,9,3,4,5] 0 1) (.split 8 10 d657 (.split 8 11 d900 (.split 8 12 (.leaf [2,10,11,1] [13,0,7,8,12,5] 0 1) (.split 8 13 (.leaf [2,10,11,1] [13,0,7,8] 0 0) (.dead 8))))))))))))
noncomputable def d917 : Cert := (.split 4 0 l14 (.split 4 1 (.leaf [2,10,11,6,0,7,8] [13,1,9,3,4] 0 1) (.split 4 2 l15 (.split 4 3 (.leaf [2,10,11,6,0,7,8] [13,1,9,3,4] 0 3) (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 (.leaf [2,10,11,6,0,7,8] [13,1,9,3,4] 0 2) (.split 4 10 l18 (.split 4 11 l19 (.split 4 12 (.leaf [2,10,11,6,0,7,8] [13,1,9,3,4,12] 0 4) (.split 4 13 (.leaf [2,10,11,6,0,7,8] [13,1,9,3,4] 0 0) (.dead 4))))))))))))
noncomputable def d931 : Cert := (.split 1 0 (.leaf [2,10,11,9] [13,0,1] 0 1) (.split 1 3 (.leaf [2,10,11,9] [13,1,3,4,6] 0 0) (.split 1 4 l0 (.split 1 5 (.leaf [2,10,11,9] [13,0,1,5] 0 1) (.split 1 6 l1 (.split 1 7 (.leaf [2,10,11,9] [13,1,7] 0 1) (.split 1 8 (.leaf [2,10,11,9] [13,1,8] 0 1) (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 (.leaf [2,10,11,9] [13,0,1,12,5] 0 1) (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d952 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l424 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l284 (.split 12 8 l153 (.split 12 9 l53 (.split 12 10 l425 (.split 12 11 l426 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d964 : Cert := (.split 0 2 l156 (.split 0 3 l382 (.split 0 4 (.leaf [2,3,12,5,7] [13,0,4,6] 0 1) (.split 0 5 l383 (.split 0 6 l384 (.split 0 8 (.leaf [2,3,12,5,7] [13,0,8,4,6] 0 1) (.split 0 9 l385 (.split 0 10 l386 (.split 0 11 l387 (.split 0 12 l388 (.split 0 13 l389 (.dead 0))))))))))))
noncomputable def d971 : Cert := (.split 5 1 l20 (.split 5 2 l419 (.split 5 3 l21 (.split 5 4 d952 (.split 5 7 d964 (.split 5 8 l151 (.split 5 9 l22 (.split 5 10 l420 (.split 5 11 l421 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d987 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l424 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l284 (.split 12 8 l435 (.split 12 9 l53 (.split 12 10 l425 (.split 12 11 l426 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d999 : Cert := (.split 0 2 l156 (.split 0 3 l382 (.split 0 4 l436 (.split 0 5 l383 (.split 0 6 l384 (.split 0 8 (.leaf [2,3,12,5,7,1] [13,0,8,4,6] 0 1) (.split 0 9 l385 (.split 0 10 l386 (.split 0 11 l387 (.split 0 12 l388 (.split 0 13 l389 (.dead 0))))))))))))
noncomputable def d1006 : Cert := (.split 5 1 l20 (.split 5 2 l419 (.split 5 3 l21 (.split 5 4 d987 (.split 5 7 d999 (.split 5 8 (.leaf [2,3,12,5,8] [13,0,7,4,6] 0 1) (.split 5 9 l22 (.split 5 10 l420 (.split 5 11 l421 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d1014 : Cert := (.split 7 0 (.leaf [2,3,4,1] [13,0,7] 0 1) (.split 7 2 d971 (.split 7 3 (.leaf [2,10,11,4,1] [13,0,7,3,12,5] 0 1) (.split 7 4 d1006 (.split 7 5 (.leaf [2,3,4,1] [13,0,7,5] 0 1) (.split 7 6 (.leaf [2,3,4,1] [13,0,7,6] 0 1) (.split 7 9 (.leaf [2,10,11,4,1] [13,0,7,9,3,12,5] 0 1) (.split 7 10 (.leaf [2,3,4,1] [13,0,7,10,11] 0 0) (.split 7 11 (.leaf [2,3,4,1] [13,0,7,11] 0 0) (.split 7 12 (.leaf [2,3,4,1] [13,0,7,12,5] 0 1) (.split 7 13 (.leaf [2,3,4,1] [13,0,7] 0 0) (.dead 7))))))))))))
noncomputable def d1025 : Cert := (.split 13 2 d1014 (.split 13 3 (.leaf [2,10,11,4,1] [13,3,12,5,6] 0 0) (.split 13 4 l55 (.split 13 5 (.leaf [2,3,4,1] [13,5,6] 0 0) (.split 13 6 l56 (.split 13 7 (.leaf [2,3,12,5,0,1] [13,7,8,4,6] 0 0) (.split 13 8 (.leaf [2,3,12,5,0,1] [13,8,4,6] 0 0) (.split 13 9 (.leaf [2,10,11,4,1] [13,9,3,12,5,6] 0 0) (.split 13 10 l57 (.split 13 11 l58 (.split 13 12 (.leaf [2,3,4,1] [13,12,5,6] 0 0) (.dead 13))))))))))))
noncomputable def d1034 : Cert := (.split 8 0 (.leaf [2,3,4,1] [13,0,7,8] 0 1) (.split 8 3 (.leaf [2,10,11,4,1] [13,0,7,8,3,12,5] 0 1) (.split 8 4 d1025 (.split 8 5 (.leaf [2,3,4,1] [13,0,7,8,5] 0 1) (.split 8 6 (.leaf [2,3,4,1] [13,0,7,8,6] 0 1) (.split 8 7 (.leaf [2,3,4,1] [13,0,7,8] 0 2) (.split 8 9 (.leaf [2,10,11,4,1] [13,0,7,8,9,3,12,5] 0 1) (.split 8 10 (.leaf [2,3,4,1] [13,0,7,8,10,11] 0 0) (.split 8 11 (.leaf [2,3,4,1] [13,0,7,8,11] 0 0) (.split 8 12 (.leaf [2,3,4,1] [13,0,7,8,12,5] 0 1) (.split 8 13 (.leaf [2,3,4,1] [13,0,7,8] 0 0) (.dead 8))))))))))))
noncomputable def d1047 : Cert := (.split 9 0 l110 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l111 (.split 9 6 l33 (.split 9 7 l112 (.split 9 8 l113 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l114 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1061 : Cert := (.split 1 0 (.leaf [2,3,4,9] [13,0,1] 0 1) (.split 1 3 (.leaf [2,10,11,4,9] [13,0,1,3,12,5] 0 1) (.split 1 4 l0 (.split 1 5 (.leaf [2,3,4,9] [13,0,1,5] 0 1) (.split 1 6 l1 (.split 1 7 (.leaf [2,3,4,9] [13,1,7] 0 1) (.split 1 8 (.leaf [2,3,4,9] [13,1,8] 0 1) (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 (.leaf [2,3,4,9] [13,0,1,12,5] 0 1) (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d1084 : Cert := (.split 3 0 (.leaf [2,10,11,4,12] [13,0,1,9,3] 3 1) (.split 3 1 l10 (.split 3 2 (.leaf [2,3] [13,1,9,12,4] 0 3) (.split 3 5 (.leaf [2,10,11,4,12] [13,0,1,9,3,5] 3 1) (.split 3 6 l11 (.split 3 7 (.leaf [2,10,11,4,12] [13,1,9,3,7] 3 1) (.split 3 8 (.leaf [2,10,11,4,12] [13,1,9,3,8] 3 1) (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l174 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1086 : Cert := (.split 9 0 (.leaf [2,3,4,12] [13,0,1,9] 2 1) (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 (.leaf [2,3,4,12] [13,0,1,9,5] 2 1) (.split 9 6 l33 (.split 9 7 (.leaf [2,3,4,12] [13,1,9,7] 2 1) (.split 9 8 (.leaf [2,3,4,12] [13,1,9,8] 2 1) (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1084 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1106 : Cert := (.split 6 1 l562 (.split 6 2 l25 (.split 6 3 l131 (.split 6 4 l26 (.split 6 5 l132 (.split 6 7 l27 (.split 6 8 l28 (.split 6 9 (.leaf [2,3,4,6,9] [13,0,7,8,10,11] 0 0) (.split 6 10 l29 (.split 6 11 l30 (.split 6 12 l133 (.dead 6))))))))))))
noncomputable def d1110 : Cert := (.split 8 0 (.leaf [2,10,1] [13,0,7,8] 0 1) (.split 8 3 (.leaf [2,10,1] [13,0,7,8,3,4] 0 0) (.split 8 4 (.leaf [2,10,1] [13,0,7,8,4,5] 0 1) (.split 8 5 (.leaf [2,10,1] [13,0,7,8,5] 0 1) (.split 8 6 (.leaf [2,10,1] [13,0,7,8,6] 0 1) (.split 8 7 (.leaf [2,10,1] [13,0,7,8] 0 2) (.split 8 9 (.leaf [2,10,1] [13,0,7,8,9,3,4] 0 0) (.split 8 10 d1106 (.split 8 11 l303 (.split 8 12 (.leaf [2,10,1] [13,0,7,8,12,4] 0 0) (.split 8 13 (.leaf [2,10,1] [13,0,7,8] 0 0) (.dead 8))))))))))))
noncomputable def d1124 : Cert := (.split 8 0 l586 (.split 8 3 l587 (.split 8 4 l414 (.split 8 5 l588 (.split 8 6 l589 (.split 8 7 l590 (.split 8 9 l591 (.split 8 10 l87 (.split 8 11 l297 (.split 8 12 l592 (.split 8 13 l593 (.dead 8))))))))))))
noncomputable def d1148 : Cert := (.split 3 0 l606 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 (.leaf [2,3,5] [13,1,9,12,4] 0 0) (.split 3 6 l11 (.split 3 7 (.leaf [2,4,5] [13,1,9,3,7] 0 1) (.split 3 8 (.leaf [2,4,5] [13,1,9,3,8] 0 1) (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1150 : Cert := (.split 9 0 (.leaf [2,4,5] [13,0,1,9] 0 1) (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l629 (.split 9 6 l33 (.split 9 7 (.leaf [2,4,5] [13,1,9,7] 0 1) (.split 9 8 (.leaf [2,4,5] [13,1,9,8] 0 1) (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1148 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1159 : Cert := (.split 12 0 l622 (.split 12 1 l50 (.split 12 2 d1150 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l623 (.split 12 8 l624 (.split 12 9 l53 (.split 12 10 l103 (.split 12 11 l566 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1183 : Cert := (.split 3 0 l160 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 (.leaf [2,10,11,4,5] [13,1,9,3,7] 3 1) (.split 3 8 (.leaf [2,4,5] [13,1,9,3,8] 1 1) (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1185 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l629 (.split 9 6 l33 (.split 9 7 l283 (.split 9 8 (.leaf [2,4,5] [13,1,9,8] 1 1) (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1183 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1194 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 d1185 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l284 (.split 12 8 l650 (.split 12 9 l53 (.split 12 10 l103 (.split 12 11 l566 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1217 : Cert := (.split 3 0 l326 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l670 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1219 : Cert := (.split 9 0 l291 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l629 (.split 9 6 l33 (.split 9 7 l667 (.split 9 8 l668 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1217 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1234 : Cert := (.split 9 0 l291 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l675 (.split 9 6 l33 (.split 9 7 l682 (.split 9 8 l683 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l669 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1250 : Cert := (.split 1 0 l289 (.split 1 3 l684 (.split 1 4 l0 (.split 1 5 l673 (.split 1 6 l1 (.split 1 7 (.leaf [2,4,5,0,9] [13,1,7] 0 1) (.split 1 8 l686 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 (.leaf [2,4,5,0,9] [13,1,12,7] 0 1) (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d1264 : Cert := (.split 3 0 l326 (.split 3 1 l10 (.split 3 2 l691 (.split 3 5 l692 (.split 3 6 l11 (.split 3 7 l693 (.split 3 8 l694 (.split 3 9 l12 (.split 3 10 l95 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1266 : Cert := (.split 0 2 l158 (.split 0 3 d1234 (.split 0 4 l436 (.split 0 5 (.leaf [2,4,5,0] [13,1,9,3,12,7] 2 1) (.split 0 6 l654 (.split 0 8 l325 (.split 0 9 d1250 (.split 0 10 l254 (.split 0 11 l266 (.split 0 12 d1264 (.split 0 13 l655 (.dead 0))))))))))))
noncomputable def d1290 : Cert := (.split 1 0 l289 (.split 1 3 l716 (.split 1 4 l0 (.split 1 5 l701 (.split 1 6 l1 (.split 1 7 (.leaf [2,3,12,8] [13,1,7] 0 1) (.split 1 8 l686 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 (.leaf [2,4,5,0,9] [13,1,12,8] 0 1) (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d1295 : Cert := (.split 0 2 l156 (.split 0 3 l683 (.split 0 4 l436 (.split 0 5 l700 (.split 0 6 l654 (.split 0 8 l325 (.split 0 9 d1290 (.split 0 10 l253 (.split 0 11 l265 (.split 0 12 l699 (.split 0 13 l655 (.dead 0))))))))))))
noncomputable def d1309 : Cert := (.split 3 0 l326 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l670 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1311 : Cert := (.split 9 0 l291 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l708 (.split 9 6 l33 (.split 9 7 l709 (.split 9 8 d1295 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1309 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1316 : Cert := (.split 12 0 l327 (.split 12 1 l50 (.split 12 2 d1219 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 d1266 (.split 12 8 d1311 (.split 12 9 l53 (.split 12 10 l103 (.split 12 11 l566 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1339 : Cert := (.split 3 0 l736 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l737 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1341 : Cert := (.split 9 0 l741 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l629 (.split 9 6 l33 (.split 9 7 l742 (.split 9 8 l668 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1339 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1368 : Cert := (.split 1 0 (.leaf [2,4,5,8] [13,0,1] 0 1) (.split 1 3 l749 (.split 1 4 l0 (.split 1 5 l701 (.split 1 6 l1 (.split 1 7 (.leaf [2,4,5,8] [13,1,7] 0 1) (.split 1 8 (.leaf [2,4,5,0,7,9] [13,1,8] 0 1) (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 (.leaf [2,4,5,0,7,9] [13,1,12,8] 0 1) (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d1373 : Cert := (.split 7 0 (.leaf [2,4,5,8] [13,0,7] 0 1) (.split 7 2 l153 (.split 7 3 l747 (.split 7 4 l435 (.split 7 5 l705 (.split 7 6 (.leaf [2,4,5,8] [13,0,7,6] 0 1) (.split 7 9 d1368 (.split 7 10 l239 (.split 7 11 l279 (.split 7 12 l748 (.split 7 13 (.leaf [2,4,5,8] [13,0,7] 0 0) (.dead 7))))))))))))
noncomputable def d1387 : Cert := (.split 3 0 l736 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l737 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1389 : Cert := (.split 9 0 l741 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l708 (.split 9 6 l33 (.split 9 7 l742 (.split 9 8 d1373 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1387 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1394 : Cert := (.split 12 0 l743 (.split 12 1 l50 (.split 12 2 d1341 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l744 (.split 12 8 d1389 (.split 12 9 l53 (.split 12 10 l103 (.split 12 11 l566 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1400 : Cert := (.split 5 1 l20 (.split 5 2 d1159 (.split 5 3 l21 (.split 5 4 d1194 (.split 5 7 d1316 (.split 5 8 d1394 (.split 5 9 l22 (.split 5 10 l99 (.split 5 11 l565 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d1416 : Cert := (.split 1 0 l761 (.split 1 3 l762 (.split 1 4 l0 (.split 1 5 l763 (.split 1 6 l1 (.split 1 7 l764 (.split 1 8 l765 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 l766 (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d1440 : Cert := (.split 3 0 l796 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l797 (.split 3 8 l798 (.split 3 9 l12 (.split 3 10 l786 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1442 : Cert := (.split 9 0 l808 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l629 (.split 9 6 l33 (.split 9 7 l809 (.split 9 8 l810 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1440 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1451 : Cert := (.split 12 0 l811 (.split 12 1 l50 (.split 12 2 d1442 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l812 (.split 12 8 l813 (.split 12 9 l53 (.split 12 10 l788 (.split 12 11 l566 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1475 : Cert := (.split 3 0 l160 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l670 (.split 3 8 l819 (.split 3 9 l12 (.split 3 10 l786 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1477 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l629 (.split 9 6 l33 (.split 9 7 l667 (.split 9 8 l830 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1475 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1486 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 d1477 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l284 (.split 12 8 l831 (.split 12 9 l53 (.split 12 10 l788 (.split 12 11 l566 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1509 : Cert := (.split 3 0 l835 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l670 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l786 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1511 : Cert := (.split 9 0 l291 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l629 (.split 9 6 l33 (.split 9 7 l667 (.split 9 8 l668 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1509 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1526 : Cert := (.split 9 0 l291 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l675 (.split 9 6 l33 (.split 9 7 l682 (.split 9 8 l683 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l669 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1542 : Cert := (.split 1 0 l289 (.split 1 3 (.leaf [2,10,4,5,0,9] [13,1,3,12,7] 0 1) (.split 1 4 l0 (.split 1 5 l673 (.split 1 6 l1 (.split 1 7 l842 (.split 1 8 l843 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 (.leaf [2,3,4,5,0,9] [13,1,12,7] 0 1) (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d1556 : Cert := (.split 3 0 l835 (.split 3 1 l10 (.split 3 2 l691 (.split 3 5 l692 (.split 3 6 l11 (.split 3 7 l693 (.split 3 8 l694 (.split 3 9 l12 (.split 3 10 l786 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1558 : Cert := (.split 0 2 l158 (.split 0 3 d1526 (.split 0 4 l436 (.split 0 5 l837 (.split 0 6 l832 (.split 0 8 l833 (.split 0 9 d1542 (.split 0 10 l254 (.split 0 11 l266 (.split 0 12 d1556 (.split 0 13 l834 (.dead 0))))))))))))
noncomputable def d1582 : Cert := (.split 1 0 l289 (.split 1 3 (.leaf [2,10,4,5,0,9] [13,1,3,12,8] 0 1) (.split 1 4 l0 (.split 1 5 l701 (.split 1 6 l1 (.split 1 7 l842 (.split 1 8 l843 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 (.leaf [2,3,4,5,0,9] [13,1,12,8] 0 1) (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d1587 : Cert := (.split 0 2 l156 (.split 0 3 l683 (.split 0 4 l436 (.split 0 5 l700 (.split 0 6 l832 (.split 0 8 l833 (.split 0 9 d1582 (.split 0 10 l253 (.split 0 11 l265 (.split 0 12 l699 (.split 0 13 l834 (.dead 0))))))))))))
noncomputable def d1601 : Cert := (.split 3 0 l835 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l670 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l786 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1603 : Cert := (.split 9 0 l291 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l708 (.split 9 6 l33 (.split 9 7 l709 (.split 9 8 d1587 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1601 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1608 : Cert := (.split 12 0 l836 (.split 12 1 l50 (.split 12 2 d1511 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 d1558 (.split 12 8 d1603 (.split 12 9 l53 (.split 12 10 l788 (.split 12 11 l566 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1631 : Cert := (.split 3 0 l868 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l869 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l786 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1633 : Cert := (.split 9 0 l873 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l629 (.split 9 6 l33 (.split 9 7 l874 (.split 9 8 l668 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1631 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1660 : Cert := (.split 1 0 l866 (.split 1 3 (.leaf [2,10,4,5,0,7,9] [13,1,3,12,8] 0 1) (.split 1 4 l0 (.split 1 5 l701 (.split 1 6 l1 (.split 1 7 l867 (.split 1 8 l878 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 (.leaf [2,3,4,5,0,7,9] [13,1,12,8] 0 1) (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d1665 : Cert := (.split 7 0 l870 (.split 7 2 l153 (.split 7 3 l747 (.split 7 4 l435 (.split 7 5 l705 (.split 7 6 l871 (.split 7 9 d1660 (.split 7 10 l239 (.split 7 11 l279 (.split 7 12 l748 (.split 7 13 l872 (.dead 7))))))))))))
noncomputable def d1679 : Cert := (.split 3 0 l868 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l869 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l786 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1681 : Cert := (.split 9 0 l873 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l708 (.split 9 6 l33 (.split 9 7 l874 (.split 9 8 d1665 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1679 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1686 : Cert := (.split 12 0 l875 (.split 12 1 l50 (.split 12 2 d1633 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l876 (.split 12 8 d1681 (.split 12 9 l53 (.split 12 10 l788 (.split 12 11 l566 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1692 : Cert := (.split 5 1 l20 (.split 5 2 d1451 (.split 5 3 l21 (.split 5 4 d1486 (.split 5 7 d1608 (.split 5 8 d1686 (.split 5 9 l22 (.split 5 10 l787 (.split 5 11 l565 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d1709 : Cert := (.split 12 0 l811 (.split 12 1 l50 (.split 12 2 l629 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l812 (.split 12 8 l813 (.split 12 9 l53 (.split 12 10 l170 (.split 12 11 l566 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1726 : Cert := (.split 3 0 l796 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l797 (.split 3 8 l798 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1728 : Cert := (.split 9 0 l808 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d1709 (.split 9 6 l33 (.split 9 7 l809 (.split 9 8 l810 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1726 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1744 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l629 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l675 (.split 12 8 l831 (.split 12 9 l53 (.split 12 10 l170 (.split 12 11 l566 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1761 : Cert := (.split 3 0 l160 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l670 (.split 3 8 l819 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1763 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d1744 (.split 9 6 l33 (.split 9 7 l283 (.split 9 8 l830 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1761 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1776 : Cert := (.split 9 0 l291 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l884 (.split 9 6 l33 (.split 9 7 l682 (.split 9 8 l683 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l669 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1789 : Cert := (.split 12 0 l836 (.split 12 1 l50 (.split 12 2 l625 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l837 (.split 12 8 l700 (.split 12 9 l53 (.split 12 10 l897 (.split 12 11 l566 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1803 : Cert := (.split 1 0 l289 (.split 1 3 (.leaf [2,10,4,6,0,9] [13,1,3,12,5,7] 0 1) (.split 1 4 l0 (.split 1 5 l899 (.split 1 6 l1 (.split 1 7 l842 (.split 1 8 l843 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 l900 (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d1817 : Cert := (.split 3 0 l835 (.split 3 1 l10 (.split 3 2 l691 (.split 3 5 l692 (.split 3 6 l11 (.split 3 7 l693 (.split 3 8 l694 (.split 3 9 l12 (.split 3 10 l902 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1819 : Cert := (.split 0 2 l156 (.split 0 3 d1776 (.split 0 4 l436 (.split 0 5 d1789 (.split 0 6 l832 (.split 0 8 l833 (.split 0 9 d1803 (.split 0 10 l253 (.split 0 11 l265 (.split 0 12 d1817 (.split 0 13 l834 (.dead 0))))))))))))
noncomputable def d1834 : Cert := (.split 12 0 l875 (.split 12 1 l50 (.split 12 2 l629 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l876 (.split 12 8 l708 (.split 12 9 l53 (.split 12 10 l170 (.split 12 11 l566 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1854 : Cert := (.split 1 0 l866 (.split 1 3 (.leaf [2,10,4,6,0,7,9] [13,1,3,12,5,8] 0 1) (.split 1 4 l0 (.split 1 5 l915 (.split 1 6 l1 (.split 1 7 l867 (.split 1 8 l878 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 l916 (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d1859 : Cert := (.split 7 0 l870 (.split 7 2 l152 (.split 7 3 l747 (.split 7 4 l434 (.split 7 5 l912 (.split 7 6 l871 (.split 7 9 d1854 (.split 7 10 l238 (.split 7 11 l276 (.split 7 12 l748 (.split 7 13 l872 (.dead 7))))))))))))
noncomputable def d1873 : Cert := (.split 3 0 l868 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l869 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l564 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1875 : Cert := (.split 9 0 l873 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d1834 (.split 9 6 l33 (.split 9 7 l874 (.split 9 8 d1859 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1873 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1888 : Cert := (.split 9 0 l182 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 (.leaf [2,3,4,6,0,7,8] [13,1,9,5,10,11] 0 0) (.split 9 6 l33 (.split 9 7 (.leaf [2,10,4,5] [13,1,9,7] 1 1) (.split 9 8 (.leaf [2,10,4,5] [13,1,9,8] 1 1) (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 (.leaf [2,3,4,6,0,7,8] [13,1,9,12,5,10,11] 0 0) (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1892 : Cert := (.split 5 1 l20 (.split 5 2 d1728 (.split 5 3 l21 (.split 5 4 d1763 (.split 5 7 d1819 (.split 5 8 d1875 (.split 5 9 l22 (.split 5 10 d1888 (.split 5 11 l565 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d1893 : Cert := (.split 2 0 l5 (.split 2 1 d1124 (.split 2 4 d1400 (.split 2 5 l6 (.split 2 6 l141 (.split 2 7 l7 (.split 2 8 l8 (.split 2 9 d1416 (.split 2 11 d1692 (.split 2 12 l9 (.split 2 13 d1892 (.dead 2))))))))))))
noncomputable def d1909 : Cert := (.split 1 0 (.leaf [2,10,9] [13,0,1] 0 1) (.split 1 3 (.leaf [2,10,9] [13,1,3,4] 0 0) (.split 1 4 l0 (.split 1 5 (.leaf [2,10,9] [13,0,1,5] 0 1) (.split 1 6 l1 (.split 1 7 (.leaf [2,10,9] [13,1,7] 0 1) (.split 1 8 (.leaf [2,10,9] [13,1,8] 0 1) (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 (.leaf [2,10,9] [13,1,12,4] 0 0) (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d1923 : Cert := (.split 8 0 l586 (.split 8 3 l587 (.split 8 4 l414 (.split 8 5 l588 (.split 8 6 l589 (.split 8 7 l590 (.split 8 9 l591 (.split 8 10 l87 (.split 8 11 l297 (.split 8 12 l592 (.split 8 13 l593 (.dead 8))))))))))))
noncomputable def d1947 : Cert := (.split 3 0 l606 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l670 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l972 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1949 : Cert := (.split 9 0 l808 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l629 (.split 9 6 l33 (.split 9 7 l809 (.split 9 8 l810 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1947 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1958 : Cert := (.split 12 0 l622 (.split 12 1 l50 (.split 12 2 d1949 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l623 (.split 12 8 l624 (.split 12 9 l53 (.split 12 10 l103 (.split 12 11 l974 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d1982 : Cert := (.split 3 0 l160 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l670 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l972 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d1984 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l629 (.split 9 6 l33 (.split 9 7 l667 (.split 9 8 l830 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d1982 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d1993 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 d1984 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l284 (.split 12 8 l650 (.split 12 9 l53 (.split 12 10 l103 (.split 12 11 l974 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d2016 : Cert := (.split 3 0 l326 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l670 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l972 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d2018 : Cert := (.split 9 0 l291 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l629 (.split 9 6 l33 (.split 9 7 l667 (.split 9 8 l668 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d2016 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2033 : Cert := (.split 9 0 l291 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l884 (.split 9 6 l33 (.split 9 7 l682 (.split 9 8 l683 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l669 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2049 : Cert := (.split 1 0 l289 (.split 1 3 l684 (.split 1 4 l0 (.split 1 5 l899 (.split 1 6 l1 (.split 1 7 l842 (.split 1 8 l843 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 l900 (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d2063 : Cert := (.split 3 0 l326 (.split 3 1 l10 (.split 3 2 l691 (.split 3 5 l692 (.split 3 6 l11 (.split 3 7 l693 (.split 3 8 l694 (.split 3 9 l12 (.split 3 10 l902 (.split 3 11 l972 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d2065 : Cert := (.split 0 2 l158 (.split 0 3 d2033 (.split 0 4 l436 (.split 0 5 l837 (.split 0 6 l654 (.split 0 8 l325 (.split 0 9 d2049 (.split 0 10 l254 (.split 0 11 l266 (.split 0 12 d2063 (.split 0 13 l834 (.dead 0))))))))))))
noncomputable def d2089 : Cert := (.split 1 0 l289 (.split 1 3 l716 (.split 1 4 l0 (.split 1 5 l899 (.split 1 6 l1 (.split 1 7 l842 (.split 1 8 l843 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 l900 (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d2094 : Cert := (.split 0 2 l156 (.split 0 3 l683 (.split 0 4 l436 (.split 0 5 (.leaf [2,3,4,5,0] [13,1,9,8] 3 1) (.split 0 6 l654 (.split 0 8 l325 (.split 0 9 d2089 (.split 0 10 l253 (.split 0 11 l265 (.split 0 12 l699 (.split 0 13 l834 (.dead 0))))))))))))
noncomputable def d2108 : Cert := (.split 3 0 l326 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l670 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l972 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d2110 : Cert := (.split 9 0 l291 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l708 (.split 9 6 l33 (.split 9 7 l709 (.split 9 8 d2094 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d2108 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2115 : Cert := (.split 12 0 l327 (.split 12 1 l50 (.split 12 2 d2018 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 d2065 (.split 12 8 d2110 (.split 12 9 l53 (.split 12 10 l103 (.split 12 11 l974 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d2138 : Cert := (.split 3 0 l736 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l737 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l972 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d2140 : Cert := (.split 9 0 l873 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l629 (.split 9 6 l33 (.split 9 7 l874 (.split 9 8 l668 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d2138 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2167 : Cert := (.split 1 0 l866 (.split 1 3 l749 (.split 1 4 l0 (.split 1 5 l915 (.split 1 6 l1 (.split 1 7 l867 (.split 1 8 l878 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 l916 (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d2172 : Cert := (.split 7 0 l870 (.split 7 2 l153 (.split 7 3 l747 (.split 7 4 l435 (.split 7 5 l912 (.split 7 6 l871 (.split 7 9 d2167 (.split 7 10 l239 (.split 7 11 l279 (.split 7 12 l748 (.split 7 13 l872 (.dead 7))))))))))))
noncomputable def d2186 : Cert := (.split 3 0 l736 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l737 (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l972 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d2188 : Cert := (.split 9 0 l873 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l708 (.split 9 6 l33 (.split 9 7 l874 (.split 9 8 d2172 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d2186 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2193 : Cert := (.split 12 0 l743 (.split 12 1 l50 (.split 12 2 d2140 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l744 (.split 12 8 d2188 (.split 12 9 l53 (.split 12 10 l103 (.split 12 11 l974 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d2199 : Cert := (.split 5 1 l20 (.split 5 2 d1958 (.split 5 3 l21 (.split 5 4 d1993 (.split 5 7 d2115 (.split 5 8 d2193 (.split 5 9 l22 (.split 5 10 l99 (.split 5 11 (.leaf [2,4,6,0,7,8] [13,1,9,3,12,5,11] 0 3) (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d2215 : Cert := (.split 1 0 l761 (.split 1 3 l762 (.split 1 4 l0 (.split 1 5 l763 (.split 1 6 l1 (.split 1 7 l764 (.split 1 8 l765 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 l766 (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d2231 : Cert := (.split 12 0 (.leaf [2,11,4,5] [13,0,1,9,3,12] 0 1) (.split 12 1 l50 (.split 12 2 l629 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 (.leaf [2,11,4,5] [13,1,9,3,12,7] 0 1) (.split 12 8 (.leaf [2,11,4,5] [13,1,9,3,12,8] 0 1) (.split 12 9 l53 (.split 12 10 l788 (.split 12 11 l171 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d2248 : Cert := (.split 3 0 (.leaf [2,11,4,5] [13,0,1,9,3] 0 1) (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 (.leaf [2,11,4,5] [13,1,9,3,7] 0 1) (.split 3 8 (.leaf [2,11,4,5] [13,1,9,3,8] 0 1) (.split 3 9 l12 (.split 3 10 l786 (.split 3 11 l174 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d2250 : Cert := (.split 9 0 l808 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d2231 (.split 9 6 l33 (.split 9 7 l809 (.split 9 8 l810 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d2248 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2266 : Cert := (.split 12 0 l164 (.split 12 1 l50 (.split 12 2 l629 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l675 (.split 12 8 (.leaf [2,11,4,5] [13,1,9,3,12,8] 2 1) (.split 12 9 l53 (.split 12 10 l788 (.split 12 11 l171 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d2283 : Cert := (.split 3 0 l160 (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 l670 (.split 3 8 (.leaf [2,11,4,5] [13,1,9,3,8] 2 1) (.split 3 9 l12 (.split 3 10 l786 (.split 3 11 l174 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d2285 : Cert := (.split 9 0 l161 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d2266 (.split 9 6 l33 (.split 9 7 l283 (.split 9 8 l830 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d2283 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2298 : Cert := (.split 9 0 l291 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 l884 (.split 9 6 l33 (.split 9 7 l682 (.split 9 8 l683 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 l669 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2311 : Cert := (.split 12 0 (.leaf [2,11,4,5,7,8] [13,0,1,9,3,12] 0 1) (.split 12 1 l50 (.split 12 2 l625 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 l837 (.split 12 8 l700 (.split 12 9 l53 (.split 12 10 l897 (.split 12 11 (.leaf [2,3,12,11] [13,0,5] 1 1) (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d2325 : Cert := (.split 1 0 l289 (.split 1 3 (.leaf [2,11,4,6,0,9] [13,1,3,12,5,7] 0 1) (.split 1 4 l0 (.split 1 5 l899 (.split 1 6 l1 (.split 1 7 l842 (.split 1 8 l843 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 l900 (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d2339 : Cert := (.split 3 0 (.leaf [2,11,4,5,7,8] [13,0,1,9,3] 0 1) (.split 3 1 l10 (.split 3 2 l691 (.split 3 5 l692 (.split 3 6 l11 (.split 3 7 l693 (.split 3 8 l694 (.split 3 9 l12 (.split 3 10 l902 (.split 3 11 (.leaf [2,3,11] [13,0,12,4] 1 0) (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d2341 : Cert := (.split 0 2 l156 (.split 0 3 d2298 (.split 0 4 l436 (.split 0 5 d2311 (.split 0 6 (.leaf [2,11,4,6,0] [13,1,9,3,12,5,7] 3 1) (.split 0 8 (.leaf [2,11,4,6,0,8] [13,1,9,3,12,5,7] 0 1) (.split 0 9 d2325 (.split 0 10 l253 (.split 0 11 l265 (.split 0 12 d2339 (.split 0 13 l834 (.dead 0))))))))))))
noncomputable def d2356 : Cert := (.split 12 0 (.leaf [2,11,4,5,8] [13,0,1,9,3,12] 0 1) (.split 12 1 l50 (.split 12 2 l629 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 (.leaf [2,11,4,5,8] [13,1,9,3,12,7] 0 1) (.split 12 8 l708 (.split 12 9 l53 (.split 12 10 l788 (.split 12 11 l171 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d2376 : Cert := (.split 1 0 l866 (.split 1 3 (.leaf [2,11,4,6,0,7,9] [13,1,3,12,5,8] 0 1) (.split 1 4 l0 (.split 1 5 l915 (.split 1 6 l1 (.split 1 7 l867 (.split 1 8 l878 (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 l916 (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d2381 : Cert := (.split 7 0 l870 (.split 7 2 l152 (.split 7 3 l747 (.split 7 4 l434 (.split 7 5 l912 (.split 7 6 l871 (.split 7 9 d2376 (.split 7 10 l238 (.split 7 11 l276 (.split 7 12 l748 (.split 7 13 l872 (.dead 7))))))))))))
noncomputable def d2395 : Cert := (.split 3 0 (.leaf [2,11,4,5,8] [13,0,1,9,3] 0 1) (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 (.leaf [2,11,4,5,8] [13,1,9,3,7] 0 1) (.split 3 8 l671 (.split 3 9 l12 (.split 3 10 l786 (.split 3 11 l174 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d2397 : Cert := (.split 9 0 l873 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d2356 (.split 9 6 l33 (.split 9 7 l874 (.split 9 8 d2381 (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d2395 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2411 : Cert := (.split 9 0 l190 (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 (.leaf [2,3,4,6,0,7,8] [13,1,9,5,11] 0 0) (.split 9 6 l33 (.split 9 7 l295 (.split 9 8 (.leaf [2,11,4,5] [13,1,9,8] 1 1) (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 (.leaf [2,3,4,6,0,7,8] [13,1,9,12,5,11] 0 0) (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2414 : Cert := (.split 5 1 l20 (.split 5 2 d2250 (.split 5 3 l21 (.split 5 4 d2285 (.split 5 7 d2341 (.split 5 8 d2397 (.split 5 9 l22 (.split 5 10 l787 (.split 5 11 d2411 (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d2435 : Cert := (.split 0 2 l156 (.split 0 3 (.leaf [2,10,11,4,6,1] [13,0,3,12,5] 0 1) (.split 0 4 (.leaf [2,3,12,5,6,1] [13,0,4] 0 0) (.split 0 5 (.leaf [2,3,4,6,1] [13,0,5] 0 1) (.split 0 6 (.leaf [2,3,4,5,7,1] [13,0,6] 0 1) (.split 0 8 (.leaf [2,3,4,5,7,1] [13,0,8,6] 0 1) (.split 0 9 (.leaf [2,10,11,4,6,1] [13,0,9,3,12,5] 0 1) (.split 0 10 (.leaf [2,3,4,6,1] [13,0,10] 0 0) (.split 0 11 (.leaf [2,3,4,6,1] [13,0,11] 0 0) (.split 0 12 (.leaf [2,3,4,6,1] [13,0,12,5] 0 1) (.split 0 13 (.leaf [2,3,4,6,1] [13,0] 0 0) (.dead 0))))))))))))
noncomputable def d2447 : Cert := (.split 7 0 (.leaf [2,3,4,6,1] [13,0,7] 0 1) (.split 7 2 l151 (.split 7 3 (.leaf [2,10,11,4,6,1] [13,0,7,3,12,5] 0 1) (.split 7 4 (.leaf [2,3,12,5,6,1] [13,0,7,4] 0 0) (.split 7 5 (.leaf [2,3,4,6,1] [13,0,7,5] 0 1) (.split 7 6 l871 (.split 7 9 (.leaf [2,10,11,4,6,1] [13,0,7,9,3,12,5] 0 1) (.split 7 10 (.leaf [2,3,4,6,1] [13,0,7,10] 0 0) (.split 7 11 (.leaf [2,3,4,6,1] [13,0,7,11] 0 0) (.split 7 12 (.leaf [2,3,4,6,1] [13,0,7,12,5] 0 1) (.split 7 13 (.leaf [2,3,4,6,1] [13,0,7] 0 0) (.dead 7))))))))))))
noncomputable def d2453 : Cert := (.split 5 1 l20 (.split 5 2 (.leaf [2,3,4,5] [13,0,7,8,6] 0 1) (.split 5 3 l21 (.split 5 4 (.leaf [2,3,4,5] [13,0,7,8,6] 2 1) (.split 5 7 d2435 (.split 5 8 d2447 (.split 5 9 l22 (.split 5 10 (.leaf [2,3,4,5,10] [13,0,7,8,6] 1 1) (.split 5 11 (.leaf [2,3,4,5,11] [13,0,7,8,6] 1 1) (.split 5 12 l23 (.split 5 13 l24 (.dead 5))))))))))))
noncomputable def d2460 : Cert := (.split 8 0 (.leaf [2,3,4,6,1] [13,0,7,8] 0 1) (.split 8 3 (.leaf [2,10,11,4,6,1] [13,0,7,8,3,12,5] 0 1) (.split 8 4 (.leaf [2,3,12,5,6,1] [13,0,7,8,4] 0 0) (.split 8 5 (.leaf [2,3,4,6,1] [13,0,7,8,5] 0 1) (.split 8 6 d2453 (.split 8 7 (.leaf [2,3,4,6,1] [13,0,7,8] 0 2) (.split 8 9 (.leaf [2,10,11,4,6,1] [13,0,7,8,9,3,12,5] 0 1) (.split 8 10 l562 (.split 8 11 (.leaf [2,3,4,6,1] [13,0,7,8,11] 0 0) (.split 8 12 (.leaf [2,3,4,6,1] [13,0,7,8,12,5] 0 1) (.split 8 13 (.leaf [2,3,4,6,1] [13,0,7,8] 0 0) (.dead 8))))))))))))
noncomputable def d2473 : Cert := (.split 9 0 (.leaf [2,3,4,6] [13,0,1,9] 1 1) (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 (.leaf [2,3,4,6] [13,0,1,9,5] 1 1) (.split 9 6 l33 (.split 9 7 (.leaf [2,3,4,6] [13,1,9,7] 1 1) (.split 9 8 (.leaf [2,3,4,6] [13,1,9,8] 1 1) (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 (.leaf [2,3,4,6] [13,0,1,9,12,5] 1 1) (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2489 : Cert := (.split 12 0 (.leaf [2,10,11,4,5,6] [13,0,1,9,3,12] 4 1) (.split 12 1 l50 (.split 12 2 l629 (.split 12 3 l51 (.split 12 6 l52 (.split 12 7 (.leaf [2,10,11,4,5,6] [13,1,9,3,12,7] 4 1) (.split 12 8 (.leaf [2,10,11,4,5,6] [13,1,9,3,12,8] 4 1) (.split 12 9 l53 (.split 12 10 l170 (.split 12 11 l171 (.split 12 13 l54 (.dead 12))))))))))))
noncomputable def d2506 : Cert := (.split 3 0 (.leaf [2,10,11,4,5,6] [13,0,1,9,3] 4 1) (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 l653 (.split 3 6 l11 (.split 3 7 (.leaf [2,10,11,4,5,6] [13,1,9,3,7] 4 1) (.split 3 8 (.leaf [2,10,11,4,5,6] [13,1,9,3,8] 4 1) (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l174 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d2508 : Cert := (.split 9 0 (.leaf [2,3,4,5,6] [13,0,1,9] 3 1) (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 d2489 (.split 9 6 l33 (.split 9 7 (.leaf [2,3,4,5,6] [13,1,9,7] 3 1) (.split 9 8 (.leaf [2,3,4,5,6] [13,1,9,8] 3 1) (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d2506 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2522 : Cert := (.split 1 0 (.leaf [2,3,4,6,9] [13,0,1] 0 1) (.split 1 3 (.leaf [2,10,11,4,6,9] [13,0,1,3,12,5] 0 1) (.split 1 4 l0 (.split 1 5 (.leaf [2,3,4,6,9] [13,0,1,5] 0 1) (.split 1 6 l1 (.split 1 7 (.leaf [2,3,4,6,9] [13,1,7] 0 1) (.split 1 8 (.leaf [2,3,4,6,9] [13,1,8] 0 1) (.split 1 10 l2 (.split 1 11 l3 (.split 1 12 (.leaf [2,3,4,6,9] [13,0,1,12,5] 0 1) (.split 1 13 l4 (.dead 1))))))))))))
noncomputable def d2545 : Cert := (.split 3 0 (.leaf [2,10,11,4,6,12] [13,0,1,9,3] 3 1) (.split 3 1 l10 (.split 3 2 l631 (.split 3 5 (.leaf [2,10,11,4,6,12] [13,0,1,9,3,5] 3 1) (.split 3 6 l11 (.split 3 7 (.leaf [2,10,11,4,6,12] [13,1,9,3,7] 3 1) (.split 3 8 (.leaf [2,10,11,4,6,12] [13,1,9,3,8] 3 1) (.split 3 9 l12 (.split 3 10 l173 (.split 3 11 l174 (.split 3 13 l13 (.dead 3))))))))))))
noncomputable def d2547 : Cert := (.split 9 0 (.leaf [2,3,4,6,12] [13,0,1,9] 2 1) (.split 9 1 l31 (.split 9 4 l32 (.split 9 5 (.leaf [2,3,4,6,12] [13,0,1,9,5] 2 1) (.split 9 6 l33 (.split 9 7 (.leaf [2,3,4,6,12] [13,1,9,7] 2 1) (.split 9 8 (.leaf [2,3,4,6,12] [13,1,9,8] 2 1) (.split 9 10 l34 (.split 9 11 l35 (.split 9 12 d2545 (.split 9 13 l36 (.dead 9))))))))))))
noncomputable def d2548 : Cert := (.split 6 1 d2460 (.split 6 2 l25 (.split 6 3 d2473 (.split 6 4 l26 (.split 6 5 d2508 (.split 6 7 l27 (.split 6 8 l28 (.split 6 9 d2522 (.split 6 10 l29 (.split 6 11 l30 (.split 6 12 d2547 (.dead 6))))))))))))
noncomputable def d2549 : Cert := (.split 2 0 l5 (.split 2 1 d1923 (.split 2 4 d2199 (.split 2 5 l6 (.split 2 6 l141 (.split 2 7 l7 (.split 2 8 l8 (.split 2 9 d2215 (.split 2 11 d2414 (.split 2 12 l9 (.split 2 13 d2548 (.dead 2))))))))))))
noncomputable def d2550 : Cert := (.split 10 0 l37 (.split 10 1 d1110 (.split 10 2 l38 (.split 10 4 d1893 (.split 10 5 l39 (.split 10 6 (.leaf [2,10,6,0,7,8] [13,1,9,3,4] 0 0) (.split 10 7 l40 (.split 10 8 l41 (.split 10 9 d1909 (.split 10 12 l42 (.split 10 13 d2549 (.dead 10))))))))))))
noncomputable def d2551 : Cert := (.split 4 0 l14 (.split 4 1 d1034 (.split 4 2 l15 (.split 4 3 d1047 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 d1061 (.split 4 10 l18 (.split 4 11 l19 (.split 4 12 d1086 (.split 4 13 d2550 (.dead 4))))))))))))
noncomputable def d2552 : Cert := (.split 11 0 (.leaf [2,10,11,0,7,8] [13,1,9,3,4,6] 0 0) (.split 11 1 d903 (.split 11 2 (.leaf [2,10,11] [13,1,9,3,4,6] 0 0) (.split 11 5 (.leaf [2,10,11,5,0,7,8] [13,1,9,3,4,6] 0 0) (.split 11 6 d917 (.split 11 7 (.leaf [2,10,11,7,8] [13,1,9,3,4,6] 0 0) (.split 11 8 (.leaf [2,10,11,8] [13,1,9,3,4,6] 0 0) (.split 11 9 d931 (.split 11 10 (.leaf [2,10,11] [13,1,9,3,4,6] 1 0) (.split 11 12 (.leaf [2,10,11,12,5,0,7,8] [13,1,9,3,4,6] 0 0) (.split 11 13 d2551 (.dead 11))))))))))))
noncomputable def cert : Cert := d2552

set_option maxRecDepth 100000 in
theorem ok : chkTop 14 NN 2 13 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30110_aux

theorem PEqualNP.Outside.L_lib_30110 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 12], [5, 6], [0, 6], [0, 13], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30110_aux.sound 14 PEqualNP.Outside.L_lib_30110_aux.NN 2 13 PEqualNP.Outside.L_lib_30110_aux.arcs PEqualNP.Outside.L_lib_30110_aux.cert (by decide) PEqualNP.Outside.L_lib_30110_aux.ok
