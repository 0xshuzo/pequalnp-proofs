import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29819_aux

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

def NN : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 5], [5, 11], [6, 12], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [5, 6], [0, 6], [0, 1]]

def arcs : List ℕ := [7,8,34,42,67,68,100,101,133,139,166,172,192,205,225,226,232,233,257,258,265,289,290,322,323,357,358,384,390,416,417]

noncomputable def l0 : Cert := (.leaf [1,7] [13,0,8,2,3,5,6] 0 1)
noncomputable def l1 : Cert := (.leaf [1,8] [13,0,7,2,3,5,6] 0 1)
noncomputable def l2 : Cert := (.leaf [1,9] [13,0,7,2,3,5,6] 0 1)
noncomputable def l3 : Cert := (.leaf [1,10,3] [13,0,7,2,4,5,6] 0 1)
noncomputable def l4 : Cert := (.leaf [1,10,3,7] [13,0,8,2,4,5,6] 0 1)
noncomputable def l5 : Cert := (.leaf [1,10,3,8] [13,0,7,2,4,5,6] 0 1)
noncomputable def l6 : Cert := (.leaf [1,10,3,9] [13,0,7,2,4,5,6] 0 1)
noncomputable def l7 : Cert := (.leaf [1,10,3] [13,0,7,2,4,5,6] 1 1)
noncomputable def l8 : Cert := (.leaf [1,10,3,5] [13,0,7,2,4,11,6] 0 1)
noncomputable def l9 : Cert := (.leaf [1,10,3,5] [13,0,7,2,4,11,6] 2 1)
noncomputable def l10 : Cert := (.leaf [1,10,3,5,7] [13,0,8,2,4,11,6] 0 1)
noncomputable def l11 : Cert := (.leaf [1,10,3,5,8] [13,0,7,2,4,11,6] 0 1)
noncomputable def l12 : Cert := (.leaf [1,10,3,5,9] [13,0,7,2,4,11,6] 0 1)
noncomputable def l13 : Cert := (.leaf [1,10,3,5] [13,0,7,2,4,11,6] 1 1)
noncomputable def l14 : Cert := (.leaf [1,10] [13,0,7,2,3,5,6] 0 1)
noncomputable def l15 : Cert := (.leaf [1,10,7] [13,0,8,2,3,5,6] 0 1)
noncomputable def l16 : Cert := (.leaf [1,10,8] [13,0,7,2,3,5,6] 0 1)
noncomputable def l17 : Cert := (.leaf [1,10,9] [13,0,7,2,3,5,6] 0 1)
noncomputable def l25 : Cert := (.leaf [1,10,3,5,12,0,7] [13,2,4,11,6] 0 0)
noncomputable def l26 : Cert := (.leaf [1,2,3,5,12,0,7] [13,4,11,6] 0 0)
noncomputable def l27 : Cert := (.leaf [1,2,3,5,12,0,7] [13,6] 0 0)
noncomputable def l28 : Cert := (.leaf [1,10,3,5,12,0,8] [13,7,2,4,11,6] 0 0)
noncomputable def l29 : Cert := (.leaf [1,10,3,5,12,0,7] [13,8,2,4,11,6] 0 0)
noncomputable def l30 : Cert := (.leaf [1,10,3,5,12,0,7] [13,9,2,4,11,6] 0 0)
noncomputable def l31 : Cert := (.leaf [1,2,3,5,12,0,7] [13,11,6] 0 0)
noncomputable def l43 : Cert := (.leaf [1,2] [13,0,7,9,3,5,6] 0 1)
noncomputable def l44 : Cert := (.leaf [1,2,5,12] [13,0,7,9,3,4,11,6] 1 1)
noncomputable def l45 : Cert := (.leaf [1,2,7] [13,0,8,9,3,5,6] 0 1)
noncomputable def l46 : Cert := (.leaf [1,2,8] [13,0,7,9,3,5,6] 0 1)
noncomputable def l47 : Cert := (.leaf [1,2,10] [13,0,7,9,3,5,6] 1 1)
noncomputable def l48 : Cert := (.leaf [1,2,12] [13,0,7,9,3,5,6] 1 1)
noncomputable def l53 : Cert := (.leaf [1,2,4] [13,0,7,9,3,5,6] 0 1)
noncomputable def l54 : Cert := (.leaf [1,2,4] [13,0,7,9,3,5,6] 1 1)
noncomputable def l55 : Cert := (.leaf [1,2,4,7] [13,0,8,9,3,5,6] 0 1)
noncomputable def l56 : Cert := (.leaf [1,2,4,8] [13,0,7,9,3,5,6] 0 1)
noncomputable def l57 : Cert := (.leaf [1,2,4,10] [13,0,7,9,3,5,6] 1 1)
noncomputable def l58 : Cert := (.leaf [1,2,4,12] [13,0,7,9,3,5,6] 1 1)
noncomputable def l59 : Cert := (.leaf [1,2,4,11,6] [13,0,7,9,3,5,12] 0 1)
noncomputable def l60 : Cert := (.leaf [1,2,4,11,6] [13,0,7,9,3,5,12] 1 1)
noncomputable def l61 : Cert := (.leaf [1,2,4,11,6] [13,0,7,9,3,5,12] 2 1)
noncomputable def l62 : Cert := (.leaf [1,2,4,11,6,7] [13,0,8,9,3,5,12] 0 1)
noncomputable def l63 : Cert := (.leaf [1,2,4,11,6,8] [13,0,7,9,3,5,12] 0 1)
noncomputable def l64 : Cert := (.leaf [1,2,4,11,6,10] [13,0,7,9,3,5,12] 1 1)
noncomputable def l65 : Cert := (.leaf [1,2,4,11,6] [13,0,7,9,3,5,12] 3 1)
noncomputable def l66 : Cert := (.leaf [1,2,4,11] [13,0,7,9,3,5,6] 0 1)
noncomputable def l67 : Cert := (.leaf [1,2,4,11] [13,0,7,9,3,5,6] 1 1)
noncomputable def l68 : Cert := (.leaf [1,2,4,11] [13,0,7,9,3,5,6] 2 1)
noncomputable def l69 : Cert := (.leaf [1,2,4,11,7] [13,0,8,9,3,5,6] 0 1)
noncomputable def l70 : Cert := (.leaf [1,2,4,11,8] [13,0,7,9,3,5,6] 0 1)
noncomputable def l71 : Cert := (.leaf [1,2,4,11,10] [13,0,7,9,3,5,6] 1 1)
noncomputable def l72 : Cert := (.leaf [1,2,4,11,12] [13,0,7,9,3,5,6] 1 1)
noncomputable def l75 : Cert := (.leaf [1,2,3] [13,5,6] 1 0)
noncomputable def l83 : Cert := (.leaf [1,2,0,7] [13,3,5,6] 0 0)
noncomputable def l84 : Cert := (.leaf [1,2,9] [13,3,5,6] 0 0)
noncomputable def l85 : Cert := (.leaf [1,2,4,0,7] [13,3,5,6] 0 0)
noncomputable def l86 : Cert := (.leaf [1,2,4,9] [13,3,5,6] 0 0)
noncomputable def l94 : Cert := (.leaf [1,2,4,11,0,7] [13,3,5,6] 0 0)
noncomputable def l95 : Cert := (.leaf [1,2,4,11,9] [13,3,5,6] 0 0)
noncomputable def l100 : Cert := (.leaf [1,2,11,5,12] [13,3,4,6] 1 0)
noncomputable def l101 : Cert := (.leaf [1,2,11,5,12] [13,3,4] 1 0)
noncomputable def l109 : Cert := (.leaf [1,10,3,4,11] [13,0,7,2] 2 0)
noncomputable def l110 : Cert := (.leaf [1,10,3,4] [13,0,7,2,11,6] 2 1)
noncomputable def l112 : Cert := (.leaf [1,10,3,5,6] [13,0,7,2,4,11] 2 0)
noncomputable def l113 : Cert := (.leaf [1,10,3,5,6] [13,0,7,2,4,11] 3 0)
noncomputable def l114 : Cert := (.leaf [1,10,3,5,6,9] [13,0,7,2,4,11] 0 0)
noncomputable def l115 : Cert := (.leaf [1,10,3,5,6,12] [13,0,7,2,4,11] 4 0)
noncomputable def l127 : Cert := (.leaf [1,2,4,11,6,0,7] [13,10,3,5] 0 0)
noncomputable def l135 : Cert := (.leaf [1,2,4,11,9] [13,10,3,5,6] 0 0)
noncomputable def l145 : Cert := (.leaf [1,2,4,5,6] [13,0,7,9,3,12] 3 1)
noncomputable def l148 : Cert := (.leaf [1,10,3,12,6,9] [13,0,7,2,4,5] 0 1)
noncomputable def l149 : Cert := (.leaf [1,10,3,12,6] [13,0,7,2,4,5] 3 1)
noncomputable def l151 : Cert := (.leaf [1,2,4,5,0,7] [13,10,3,12,6] 0 0)
noncomputable def l154 : Cert := (.leaf [1,10,3,12,6,9] [13,0,7,2,4,5] 0 0)
noncomputable def l155 : Cert := (.leaf [1,10,3,12,6] [13,0,7,2,4,5] 3 0)
noncomputable def l165 : Cert := (.leaf [1,2,3,4] [13,0,7,9,5,6] 2 1)
noncomputable def l171 : Cert := (.leaf [1,2,4,11,6] [13,0,7,9,5,12] 1 1)
noncomputable def l178 : Cert := (.leaf [1,2,4,11] [13,0,7,9,5,6] 0 1)
noncomputable def l179 : Cert := (.leaf [1,2,4,11] [13,0,7,9,5,6] 1 1)
noncomputable def l180 : Cert := (.leaf [1,2,3,4,11] [13,0,7,9,5,6] 2 1)
noncomputable def l181 : Cert := (.leaf [1,2,4,11] [13,0,7,9,5,6] 2 1)
noncomputable def l182 : Cert := (.leaf [1,2,4,11,7] [13,0,8,9,5,6] 0 1)
noncomputable def l183 : Cert := (.leaf [1,2,4,11,8] [13,0,7,9,5,6] 0 1)
noncomputable def l184 : Cert := (.leaf [1,2,4,11,10] [13,0,7,9,5,6] 1 1)
noncomputable def l185 : Cert := (.leaf [1,2,4,11,12] [13,0,7,9,5,6] 1 1)
noncomputable def l212 : Cert := (.leaf [1,10,3,5,6,9] [13,0,7,2,4,11] 0 1)
noncomputable def l214 : Cert := (.leaf [1,2,4,11,9] [13,5,6] 0 0)
noncomputable def l215 : Cert := (.leaf [1,2,4,11,9] [13,12,6] 0 0)
noncomputable def l224 : Cert := (.leaf [1,10,3,5,6,12] [13,0,7,2,4,11] 4 1)
noncomputable def l225 : Cert := (.leaf [1,10,3,5,6,12] [13,0,7,2,4,11,9] 4 3)
noncomputable def l226 : Cert := (.leaf [1,2] [13,0,7,9,10,3,5,6] 0 1)
noncomputable def l240 : Cert := (.leaf [1,2,4,11,6] [13,0,7,9,10,3,5,12] 0 1)
noncomputable def l241 : Cert := (.leaf [1,2,4,11,6] [13,0,7,9,10,3,5,12] 1 1)
noncomputable def l242 : Cert := (.leaf [1,2,4,11,6] [13,0,7,9,10,3,5,12] 2 1)
noncomputable def l243 : Cert := (.leaf [1,2,4,11,6,7] [13,0,8,9,10,3,5,12] 0 1)
noncomputable def l244 : Cert := (.leaf [1,2,4,11,6,8] [13,0,7,9,10,3,5,12] 0 1)
noncomputable def l245 : Cert := (.leaf [1,2,4,11,6] [13,0,7,9,10,3,5,12] 3 1)
noncomputable def l246 : Cert := (.leaf [1,2,3,5,12] [13,0,7,9,10] 1 1)
noncomputable def l247 : Cert := (.leaf [1,2,3,5,12] [13,0,7,9,10,4,11,6] 1 1)
noncomputable def l248 : Cert := (.leaf [1,2,3,5,12] [13,0,7,9,10,6] 1 1)
noncomputable def l249 : Cert := (.leaf [1,2,3,5,12] [13,0,7,9,10,11,6] 1 1)
noncomputable def l250 : Cert := (.leaf [1,2,3,5,12] [13,0,7,9,10] 1 0)
noncomputable def l257 : Cert := (.leaf [1,2,3] [13,0,7,9,10,5,6] 1 1)
noncomputable def l258 : Cert := (.leaf [1,2,3] [13,0,7,9,10,12] 1 1)
noncomputable def l259 : Cert := (.leaf [1,2,4,5] [13,0,7,9,10,3,12] 1 1)
noncomputable def l260 : Cert := (.leaf [1,2,4,5] [13,0,7,9,10,3,12] 2 1)
noncomputable def l261 : Cert := (.leaf [1,2,4,5,11] [13,0,7,9,10,3,12] 3 1)
noncomputable def l262 : Cert := (.leaf [1,2,4,5,6] [13,0,7,9,10,3,12] 3 1)
noncomputable def l265 : Cert := (.leaf [1,2,3,5,6] [13,0,7,9,10,12] 2 1)
noncomputable def l277 : Cert := (.leaf [1,2,3,4] [13,0,7,9,12] 2 1)
noncomputable def l285 : Cert := (.leaf [1,2,3,5,6] [13,0,7,9,12] 1 1)
noncomputable def l293 : Cert := (.leaf [1,2,4,11] [13,0,7,9,12] 0 1)
noncomputable def l294 : Cert := (.leaf [1,2,4,11] [13,0,7,9,12] 1 1)
noncomputable def l295 : Cert := (.leaf [1,2,3,4,11] [13,0,7,9,12] 2 1)
noncomputable def l296 : Cert := (.leaf [1,2,4,11] [13,0,7,9,12] 2 1)
noncomputable def l297 : Cert := (.leaf [1,2,4,11,7] [13,0,8,9,12] 0 1)
noncomputable def l298 : Cert := (.leaf [1,2,4,11,8] [13,0,7,9,12] 0 1)
noncomputable def l299 : Cert := (.leaf [1,2,4,11,10] [13,0,7,9,12] 1 1)
noncomputable def l343 : Cert := (.leaf [1,2,4,11,0,7] [13,12,6] 0 0)
noncomputable def l356 : Cert := (.leaf [1,2,4,5,12] [13,0,7,9] 2 1)
noncomputable def l357 : Cert := (.leaf [1,2,4,5,12] [13,0,7,9,6] 2 1)
noncomputable def l358 : Cert := (.leaf [1,2,4,5,12] [13,0,7,9] 2 2)
noncomputable def l359 : Cert := (.leaf [1,2,4,5,12] [13,0,8,9] 2 2)
noncomputable def l360 : Cert := (.leaf [1,2,4,5,12] [13,0,7,9,11,6] 2 1)
noncomputable def l361 : Cert := (.leaf [1,2,4,5,12] [13,0,7,9] 2 0)
noncomputable def l367 : Cert := (.leaf [1,2] [13,0,7,9,4,5,6] 0 1)
noncomputable def l386 : Cert := (.leaf [1,10,3,4,11] [13,0,7,2,5,6] 0 1)
noncomputable def l387 : Cert := (.leaf [1,10,3,4,11] [13,0,7,2,5,6] 2 1)
noncomputable def l388 : Cert := (.leaf [1,10,3,4,11] [13,0,7,2,5,6] 3 1)
noncomputable def l389 : Cert := (.leaf [1,10,3,4,11,7] [13,0,8,2,5,6] 0 1)
noncomputable def l390 : Cert := (.leaf [1,10,3,4,11,8] [13,0,7,2,5,6] 0 1)
noncomputable def l391 : Cert := (.leaf [1,10,3,4,11,9] [13,0,7,2,5,6] 0 1)
noncomputable def l392 : Cert := (.leaf [1,10,3,4,11] [13,0,7,2,5,6] 1 1)
noncomputable def l393 : Cert := (.leaf [1,10,3,4,11,12] [13,0,7,2,5,6] 3 1)
noncomputable def l395 : Cert := (.leaf [1,2,5,12,0,7] [13,10,3,4,11,6] 0 0)
noncomputable def l418 : Cert := (.leaf [1,2,4,5,12] [13,0,7,9,10,3] 2 0)
noncomputable def l436 : Cert := (.leaf [1,2,4,11] [13,12,6] 1 0)
noncomputable def l447 : Cert := (.leaf [1,2,10] [13,0,7,9,4,5,6] 1 1)
noncomputable def l448 : Cert := (.leaf [1,2,10] [13,3,5,6] 1 0)
noncomputable def l462 : Cert := (.leaf [1,2,3,5,12,0,7] [13,10,4,11,6] 0 0)
noncomputable def l489 : Cert := (.leaf [1,2,12,0,7] [13,10,3,5,6] 0 0)
noncomputable def l497 : Cert := (.leaf [1,10,3,5,12,11] [13,0,7,2] 3 1)
noncomputable def l498 : Cert := (.leaf [1,10,3,5,12,11] [13,0,7,2,6] 3 1)
noncomputable def l499 : Cert := (.leaf [1,10,3,5,12,11] [13,0,7,2] 3 2)
noncomputable def l500 : Cert := (.leaf [1,10,3,5,12,11] [13,0,8,2] 3 2)
noncomputable def l501 : Cert := (.leaf [1,10,3,5,12,11] [13,0,7,2,9] 3 3)
noncomputable def l502 : Cert := (.leaf [1,10,3,5,12,11] [13,0,7,2] 3 0)
noncomputable def l510 : Cert := (.leaf [1,2,3,5,12,11] [13,0,7,9] 3 1)
noncomputable def l511 : Cert := (.leaf [1,2,3,5,12,11] [13,0,7,9,6] 3 1)
noncomputable def l512 : Cert := (.leaf [1,2,3,5,12,11] [13,0,7,9] 3 2)
noncomputable def l513 : Cert := (.leaf [1,2,3,5,12,11] [13,0,8,9] 3 2)
noncomputable def l514 : Cert := (.leaf [1,2,3,5,12,11] [13,0,7,9] 3 0)
noncomputable def l534 : Cert := (.leaf [1,2,3,4] [13,0,7,9,11,6] 2 1)
noncomputable def d38 : Cert := (.split 4 0 l85 (.split 4 1 l53 (.split 4 2 l54 (.split 4 3 (.leaf [1,3,4] [13,0,7,2,11,6] 1 1) (.split 4 6 l100 (.split 4 7 l55 (.split 4 8 l56 (.split 4 9 l86 (.split 4 10 l57 (.split 4 12 l58 (.split 4 13 l101 (.dead 4))))))))))))
noncomputable def d41 : Cert := (.split 2 0 l83 (.split 2 1 l43 (.split 2 5 l44 (.split 2 6 (.leaf [1,3,4,11] [13,0,7,2,6] 1 1) (.split 2 7 l45 (.split 2 8 l46 (.split 2 9 l84 (.split 2 10 l47 (.split 2 11 d38 (.split 2 12 l48 (.split 2 13 (.leaf [1,3,4,11] [13,0,7,2] 1 0) (.dead 2))))))))))))
noncomputable def d59 : Cert := (.split 6 1 l59 (.split 6 2 l60 (.split 6 3 (.leaf [1,3,5,6] [13,0,7,2,4,11] 1 0) (.split 6 4 l61 (.split 6 5 (.leaf [1,3,5,6] [13,0,7,2,4,11] 2 0) (.split 6 7 l62 (.split 6 8 l63 (.split 6 9 (.leaf [1,3,5,6,9] [13,0,7,2,4,11] 0 0) (.split 6 10 l64 (.split 6 11 l65 (.split 6 12 (.leaf [1,3,5,6,12] [13,0,7,2,4,11] 3 0) (.dead 6))))))))))))
noncomputable def d60 : Cert := (.split 11 0 l94 (.split 11 1 l66 (.split 11 2 l67 (.split 11 3 d41 (.split 11 4 l68 (.split 11 7 l69 (.split 11 8 l70 (.split 11 9 l95 (.split 11 10 l71 (.split 11 12 l72 (.split 11 13 d59 (.dead 11))))))))))))
noncomputable def d91 : Cert := (.split 4 0 l85 (.split 4 1 l53 (.split 4 2 l54 (.split 4 3 l110 (.split 4 6 l100 (.split 4 7 l55 (.split 4 8 l56 (.split 4 9 l86 (.split 4 10 l57 (.split 4 12 l58 (.split 4 13 l101 (.dead 4))))))))))))
noncomputable def d94 : Cert := (.split 2 0 l83 (.split 2 1 l43 (.split 2 5 l44 (.split 2 6 (.leaf [1,2,6,0,7] [13,3,4,11] 0 1) (.split 2 7 l45 (.split 2 8 l46 (.split 2 9 l84 (.split 2 10 l47 (.split 2 11 d91 (.split 2 12 l48 (.split 2 13 l109 (.dead 2))))))))))))
noncomputable def d112 : Cert := (.split 6 1 l59 (.split 6 2 l60 (.split 6 3 l112 (.split 6 4 l61 (.split 6 5 l113 (.split 6 7 l62 (.split 6 8 l63 (.split 6 9 l114 (.split 6 10 l64 (.split 6 11 l65 (.split 6 12 l115 (.dead 6))))))))))))
noncomputable def d113 : Cert := (.split 11 0 l94 (.split 11 1 l66 (.split 11 2 l67 (.split 11 3 d94 (.split 11 4 l68 (.split 11 7 l69 (.split 11 8 l70 (.split 11 9 l95 (.split 11 10 l71 (.split 11 12 l72 (.split 11 13 d112 (.dead 11))))))))))))
noncomputable def d114 : Cert := (.split 1 0 (.leaf [1,0,7] [13,3,2] 0 1) (.split 1 3 d60 (.split 1 4 (.leaf [1,4,5,6,0,7] [13,3,2] 0 1) (.split 1 5 (.leaf [1,5,6,0,7] [13,3,2] 0 1) (.split 1 6 (.leaf [1,6,0,7] [13,3,2] 0 1) (.split 1 7 l0 (.split 1 8 l1 (.split 1 9 l2 (.split 1 11 (.leaf [1,11,6,0,7] [13,3,2] 0 1) (.split 1 12 (.leaf [1,12,0,7] [13,3,2] 0 1) (.split 1 13 d113 (.dead 1))))))))))))
noncomputable def d115 : Cert := (.split 10 0 (.leaf [1,10,0,7] [13,3,2] 0 1) (.split 10 1 l14 (.split 10 4 (.leaf [1,10,4,5,6,0,7] [13,3,2] 0 1) (.split 10 5 (.leaf [1,10,5,6,0,7] [13,3,2] 0 1) (.split 10 6 (.leaf [1,10,6,0,7] [13,3,2] 0 1) (.split 10 7 l15 (.split 10 8 l16 (.split 10 9 l17 (.split 10 11 (.leaf [1,10,11,6,0,7] [13,3,2] 0 1) (.split 10 12 (.leaf [1,10,12,0,7] [13,3,2] 0 1) (.split 10 13 d114 (.dead 10))))))))))))
noncomputable def d154 : Cert := (.split 4 0 (.leaf [1,2,4,0,7] [13,10,3,5,6] 0 0) (.split 4 1 l53 (.split 4 2 l54 (.split 4 3 l110 (.split 4 6 (.leaf [1,2,11,5,12] [13,10,3,4,6] 1 0) (.split 4 7 l55 (.split 4 8 l56 (.split 4 9 (.leaf [1,2,4,9] [13,10,3,5,6] 0 0) (.split 4 10 l57 (.split 4 12 l58 (.split 4 13 (.leaf [1,2,11,5,12] [13,10,3,4] 1 0) (.dead 4))))))))))))
noncomputable def d157 : Cert := (.split 2 0 (.leaf [1,2,0,7] [13,10,3,5,6] 0 0) (.split 2 1 l43 (.split 2 5 l44 (.split 2 6 (.leaf [1,2,6,0,7] [13,10,3,4,11] 0 2) (.split 2 7 l45 (.split 2 8 l46 (.split 2 9 (.leaf [1,2,9] [13,10,3,5,6] 0 0) (.split 2 10 l47 (.split 2 11 d154 (.split 2 12 l48 (.split 2 13 l109 (.dead 2))))))))))))
noncomputable def d175 : Cert := (.split 6 1 l59 (.split 6 2 l60 (.split 6 3 l112 (.split 6 4 l61 (.split 6 5 l113 (.split 6 7 l62 (.split 6 8 l63 (.split 6 9 l114 (.split 6 10 l64 (.split 6 11 l65 (.split 6 12 l115 (.dead 6))))))))))))
noncomputable def d176 : Cert := (.split 11 0 (.leaf [1,2,4,11,0,7] [13,10,3,5,6] 0 0) (.split 11 1 l66 (.split 11 2 l67 (.split 11 3 d157 (.split 11 4 l68 (.split 11 7 l69 (.split 11 8 l70 (.split 11 9 l135 (.split 11 10 l71 (.split 11 12 l72 (.split 11 13 d175 (.dead 11))))))))))))
noncomputable def d187 : Cert := (.split 10 0 d176 (.split 10 1 l14 (.split 10 4 (.leaf [1,2,3] [13,10,4,5,6] 1 0) (.split 10 5 (.leaf [1,2,3] [13,10,5,6] 1 0) (.split 10 6 (.leaf [1,2,3] [13,10,6] 1 0) (.split 10 7 l15 (.split 10 8 l16 (.split 10 9 l17 (.split 10 11 (.leaf [1,2,3] [13,10,11,6] 1 0) (.split 10 12 (.leaf [1,2,3] [13,10,12,6] 1 0) (.split 10 13 (.leaf [1,2,3] [13,10] 1 0) (.dead 10))))))))))))
noncomputable def d188 : Cert := (.split 1 0 (.leaf [1,0,7] [13,10,2,3] 0 2) (.split 1 3 (.leaf [1,3,5,12,0,7] [13,10,2,4,11,6] 0 0) (.split 1 4 (.leaf [1,4,5,6,0,7] [13,10,2,3] 0 2) (.split 1 5 (.leaf [1,5,6,0,7] [13,10,2,3] 0 2) (.split 1 6 (.leaf [1,6,0,7] [13,10,2,3] 0 2) (.split 1 7 l0 (.split 1 8 l1 (.split 1 9 l2 (.split 1 11 (.leaf [1,11,6,0,7] [13,10,2,3] 0 2) (.split 1 12 (.leaf [1,12,0,7] [13,10,2,3] 0 2) (.split 1 13 d187 (.dead 1))))))))))))
noncomputable def d191 : Cert := (.split 13 2 l25 (.split 13 3 d115 (.split 13 4 l26 (.split 13 5 l75 (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 d188 (.split 13 11 l31 (.split 13 12 (.leaf [1,2,3] [13,12,6] 1 0) (.dead 13))))))))))))
noncomputable def d209 : Cert := (.split 6 1 l59 (.split 6 2 l60 (.split 6 3 (.leaf [1,10,3,12,6] [13,0,7,2,4,5] 2 1) (.split 6 4 l61 (.split 6 5 l145 (.split 6 7 l62 (.split 6 8 l63 (.split 6 9 l148 (.split 6 10 l64 (.split 6 11 l65 (.split 6 12 l149 (.dead 6))))))))))))
noncomputable def d230 : Cert := (.split 6 1 l59 (.split 6 2 l60 (.split 6 3 (.leaf [1,10,3,12,6] [13,0,7,2,4,5] 2 0) (.split 6 4 l61 (.split 6 5 l145 (.split 6 7 l62 (.split 6 8 l63 (.split 6 9 l154 (.split 6 10 l64 (.split 6 11 l65 (.split 6 12 l155 (.dead 6))))))))))))
noncomputable def d231 : Cert := (.split 5 0 d209 (.split 5 1 l8 (.split 5 2 (.leaf [1,2,4,5] [13,0,7,9,3,12] 1 1) (.split 5 3 l9 (.split 5 4 (.leaf [1,2,4,5] [13,0,7,9,3,12] 2 1) (.split 5 7 l10 (.split 5 8 l11 (.split 5 9 l12 (.split 5 10 l13 (.split 5 11 (.leaf [1,2,4,5,11] [13,0,7,9,3,12] 3 1) (.split 5 13 d230 (.dead 5))))))))))))
noncomputable def d233 : Cert := (.split 3 0 (.leaf [1,2,4,5,12] [13,0,7,9,3] 1 1) (.split 3 1 l3 (.split 3 2 d191 (.split 3 6 (.leaf [1,2,4,5,12] [13,0,7,9,3,6] 1 1) (.split 3 7 l4 (.split 3 8 l5 (.split 3 9 l6 (.split 3 10 l7 (.split 3 11 (.leaf [1,2,4,5,12] [13,0,7,9,3,11,6] 1 1) (.split 3 12 d231 (.split 3 13 (.leaf [1,2,4,5,12] [13,0,7,9,3] 1 0) (.dead 3))))))))))))
noncomputable def d250 : Cert := (.split 11 0 (.leaf [1,10,3,5,6] [13,0,7,2,4,11] 3 1) (.split 11 1 l178 (.split 11 2 l179 (.split 11 3 l180 (.split 11 4 l181 (.split 11 7 l182 (.split 11 8 l183 (.split 11 9 (.leaf [1,10,3,5,6] [13,0,7,2,4,11,9] 3 3) (.split 11 10 l184 (.split 11 12 l185 (.split 11 13 l113 (.dead 11))))))))))))
noncomputable def d271 : Cert := (.split 13 2 l25 (.split 13 3 l95 (.split 13 4 l26 (.split 13 5 l214 (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 l135 (.split 13 11 l31 (.split 13 12 l215 (.dead 13))))))))))))
noncomputable def d275 : Cert := (.split 11 0 l212 (.split 11 1 l178 (.split 11 2 l179 (.split 11 3 l180 (.split 11 4 l181 (.split 11 7 l182 (.split 11 8 l183 (.split 11 9 d271 (.split 11 10 l184 (.split 11 12 l185 (.split 11 13 l114 (.dead 11))))))))))))
noncomputable def d289 : Cert := (.split 11 0 l224 (.split 11 1 l178 (.split 11 2 l179 (.split 11 3 l180 (.split 11 4 l181 (.split 11 7 l182 (.split 11 8 l183 (.split 11 9 l225 (.split 11 10 l184 (.split 11 12 l185 (.split 11 13 l115 (.dead 11))))))))))))
noncomputable def d290 : Cert := (.split 6 1 (.leaf [1,2,4,11,6] [13,0,7,9,5,12] 0 1) (.split 6 2 l171 (.split 6 3 (.leaf [1,2,3,4,11,6] [13,0,7,9,5,12] 2 1) (.split 6 4 (.leaf [1,2,4,11,6] [13,0,7,9,5,12] 2 1) (.split 6 5 d250 (.split 6 7 (.leaf [1,2,4,11,6,7] [13,0,8,9,5,12] 0 1) (.split 6 8 (.leaf [1,2,4,11,6,8] [13,0,7,9,5,12] 0 1) (.split 6 9 d275 (.split 6 10 (.leaf [1,2,4,11,6,10] [13,0,7,9,5,12] 1 1) (.split 6 11 (.leaf [1,2,4,11,6] [13,0,7,9,5,12] 3 1) (.split 6 12 d289 (.dead 6))))))))))))
noncomputable def d307 : Cert := (.split 10 0 l246 (.split 10 1 l14 (.split 10 4 l247 (.split 10 5 l257 (.split 10 6 l248 (.split 10 7 l15 (.split 10 8 l16 (.split 10 9 l17 (.split 10 11 l249 (.split 10 12 l258 (.split 10 13 l250 (.dead 10))))))))))))
noncomputable def d334 : Cert := (.split 6 1 l240 (.split 6 2 l241 (.split 6 3 l265 (.split 6 4 l242 (.split 6 5 l262 (.split 6 7 l243 (.split 6 8 l244 (.split 6 9 l148 (.split 6 10 (.leaf [1,10,12,6] [13,0,7,2,3,5] 1 1) (.split 6 11 l245 (.split 6 12 l149 (.dead 6))))))))))))
noncomputable def d355 : Cert := (.split 6 1 l240 (.split 6 2 l241 (.split 6 3 l265 (.split 6 4 l242 (.split 6 5 l262 (.split 6 7 l243 (.split 6 8 l244 (.split 6 9 l154 (.split 6 10 (.leaf [1,10,12,6] [13,0,7,2,3,5] 1 0) (.split 6 11 l245 (.split 6 12 l155 (.dead 6))))))))))))
noncomputable def d356 : Cert := (.split 5 0 d334 (.split 5 1 l8 (.split 5 2 l259 (.split 5 3 l9 (.split 5 4 l260 (.split 5 7 l10 (.split 5 8 l11 (.split 5 9 l12 (.split 5 10 l13 (.split 5 11 l261 (.split 5 13 d355 (.dead 5))))))))))))
noncomputable def d358 : Cert := (.split 10 0 l246 (.split 10 1 l14 (.split 10 4 l247 (.split 10 5 (.leaf [1,2,3,12] [13,0,7,9,10,5,6] 1 1) (.split 10 6 l248 (.split 10 7 l15 (.split 10 8 l16 (.split 10 9 l17 (.split 10 11 l249 (.split 10 12 d356 (.split 10 13 l250 (.dead 10))))))))))))
noncomputable def d360 : Cert := (.split 3 0 (.leaf [1,2,4,5,12] [13,0,7,9,10,3] 1 1) (.split 3 1 l3 (.split 3 2 d307 (.split 3 6 (.leaf [1,2,4,5,12] [13,0,7,9,10,3,6] 1 1) (.split 3 7 l4 (.split 3 8 l5 (.split 3 9 l6 (.split 3 10 l7 (.split 3 11 (.leaf [1,2,4,5,12] [13,0,7,9,10,3,11,6] 1 1) (.split 3 12 d358 (.split 3 13 (.leaf [1,2,4,5,12] [13,0,7,9,10,3] 1 0) (.dead 3))))))))))))
noncomputable def d387 : Cert := (.split 13 2 l25 (.split 13 3 l95 (.split 13 4 l26 (.split 13 5 l214 (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 l135 (.split 13 11 l31 (.split 13 12 l215 (.dead 13))))))))))))
noncomputable def d391 : Cert := (.split 11 0 l212 (.split 11 1 l293 (.split 11 2 l294 (.split 11 3 l295 (.split 11 4 l296 (.split 11 7 l297 (.split 11 8 l298 (.split 11 9 d387 (.split 11 10 l299 (.split 11 12 (.leaf [1,10,3,5,6,9] [13,0,7,2,4,11,12] 0 1) (.split 11 13 l114 (.dead 11))))))))))))
noncomputable def d414 : Cert := (.split 13 2 l25 (.split 13 3 (.leaf [1,2,4,11,12] [13,3,5,6] 1 0) (.split 13 4 l26 (.split 13 5 (.leaf [1,2,4,11,12] [13,5,6] 1 0) (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 (.leaf [1,2,4,11,12] [13,10,3,5,6] 1 0) (.split 13 11 l31 (.split 13 12 (.leaf [1,2,3,5,0,7] [13,12,6] 0 0) (.dead 13))))))))))))
noncomputable def d416 : Cert := (.split 11 0 l224 (.split 11 1 l293 (.split 11 2 l294 (.split 11 3 l295 (.split 11 4 l296 (.split 11 7 l297 (.split 11 8 l298 (.split 11 9 l225 (.split 11 10 l299 (.split 11 12 d414 (.split 11 13 l115 (.dead 11))))))))))))
noncomputable def d417 : Cert := (.split 6 1 (.leaf [1,2,3,5,6] [13,0,7,9,12] 0 1) (.split 6 2 l285 (.split 6 3 (.leaf [1,2,3,5,6] [13,0,7,9,12] 2 1) (.split 6 4 (.leaf [1,2,4,5,6] [13,0,7,9,12] 2 1) (.split 6 5 (.leaf [1,2,3,5,6] [13,0,7,9,12] 3 1) (.split 6 7 (.leaf [1,2,3,5,6,7] [13,0,8,9,12] 0 1) (.split 6 8 (.leaf [1,2,3,5,6,8] [13,0,7,9,12] 0 1) (.split 6 9 d391 (.split 6 10 (.leaf [1,10,3,5,6] [13,0,7,9,12] 1 1) (.split 6 11 (.leaf [1,2,4,11,6] [13,0,7,9,12] 3 1) (.split 6 12 d416 (.dead 6))))))))))))
noncomputable def d448 : Cert := (.split 11 0 l343 (.split 11 1 l293 (.split 11 2 l294 (.split 11 3 l295 (.split 11 4 l296 (.split 11 7 l297 (.split 11 8 l298 (.split 11 9 l215 (.split 11 10 l299 (.split 11 12 (.leaf [1,10,3,5,6,0,7] [13,12,2,4,11] 0 1) (.split 11 13 (.leaf [1,10,3,5,6,0,7] [13,12,2,4,11] 0 0) (.dead 11))))))))))))
noncomputable def d449 : Cert := (.split 13 2 l25 (.split 13 3 (.leaf [1,2,4,11,6,0,7] [13,3,5] 0 0) (.split 13 4 l26 (.split 13 5 (.leaf [1,2,4,11,6,0,7] [13,5] 0 0) (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 l127 (.split 13 11 l31 (.split 13 12 d448 (.dead 13))))))))))))
noncomputable def d450 : Cert := (.split 5 0 d417 (.split 5 1 l8 (.split 5 2 (.leaf [1,2,3,5] [13,0,7,9,12] 1 1) (.split 5 3 l9 (.split 5 4 (.leaf [1,2,4,5] [13,0,7,9,12] 2 1) (.split 5 7 l10 (.split 5 8 l11 (.split 5 9 l12 (.split 5 10 l13 (.split 5 11 (.leaf [1,2,3,5,11] [13,0,7,9,12] 3 1) (.split 5 13 d449 (.dead 5))))))))))))
noncomputable def d452 : Cert := (.split 9 0 (.leaf [1,2,3,5,12] [13,0,7,9] 1 1) (.split 9 3 d233 (.split 9 4 (.leaf [1,2,3,5,12] [13,0,7,9,4,11,6] 1 1) (.split 9 5 d290 (.split 9 6 (.leaf [1,2,3,5,12] [13,0,7,9,6] 1 1) (.split 9 7 (.leaf [1,2,3,5,12] [13,0,7,9] 1 2) (.split 9 8 (.leaf [1,2,3,5,12] [13,0,8,9] 1 2) (.split 9 10 d360 (.split 9 11 (.leaf [1,2,3,5,12] [13,0,7,9,11,6] 1 1) (.split 9 12 d450 (.split 9 13 (.leaf [1,2,3,5,12] [13,0,7,9] 1 0) (.dead 9))))))))))))
noncomputable def d466 : Cert := (.split 9 0 l356 (.split 9 3 l43 (.split 9 4 l367 (.split 9 5 (.leaf [1,2] [13,0,7,9,5,6] 0 1) (.split 9 6 l357 (.split 9 7 l358 (.split 9 8 l359 (.split 9 10 l226 (.split 9 11 l360 (.split 9 12 (.leaf [1,2] [13,0,7,9,12] 0 1) (.split 9 13 l361 (.dead 9))))))))))))
noncomputable def d512 : Cert := (.split 9 0 l356 (.split 9 3 (.leaf [1,2,4,5,12] [13,0,7,9,3] 2 0) (.split 9 4 (.leaf [1,2,5,6] [13,0,7,9,4,11] 1 0) (.split 9 5 l171 (.split 9 6 l357 (.split 9 7 l358 (.split 9 8 l359 (.split 9 10 l418 (.split 9 11 l360 (.split 9 12 l285 (.split 9 13 l361 (.dead 9))))))))))))
noncomputable def d522 : Cert := (.split 6 1 (.leaf [1,10,3,4,11,6] [13,0,7,2,5,12] 0 1) (.split 6 2 d512 (.split 6 3 (.leaf [1,10,3,4,11,6] [13,0,7,2,5,12] 2 1) (.split 6 4 (.leaf [1,10,3,4,11,6] [13,0,7,2,5,12] 3 1) (.split 6 5 l113 (.split 6 7 (.leaf [1,10,3,4,11,6,7] [13,0,8,2,5,12] 0 1) (.split 6 8 (.leaf [1,10,3,4,11,6,8] [13,0,7,2,5,12] 0 1) (.split 6 9 (.leaf [1,10,3,4,11,6,9] [13,0,7,2,5,12] 0 1) (.split 6 10 (.leaf [1,10,3,4,11,6] [13,0,7,2,5,12] 1 1) (.split 6 11 (.leaf [1,10,3,4,11,6] [13,0,7,2,5,12] 4 1) (.split 6 12 l115 (.dead 6))))))))))))
noncomputable def d523 : Cert := (.split 11 0 (.leaf [1,2,4,11,0,7] [13,5,6] 0 0) (.split 11 1 l386 (.split 11 2 (.leaf [1,2,4,11] [13,5,6] 1 0) (.split 11 3 l387 (.split 11 4 l388 (.split 11 7 l389 (.split 11 8 l390 (.split 11 9 l391 (.split 11 10 l392 (.split 11 12 l393 (.split 11 13 d522 (.dead 11))))))))))))
noncomputable def d524 : Cert := (.split 10 0 (.leaf [1,10,0,7] [13,5,6] 0 0) (.split 10 1 l14 (.split 10 4 (.leaf [1,10,4,5,12] [13,0,7,2,3] 2 0) (.split 10 5 (.leaf [1,10,5,12,4] [13,0,7,2,3] 2 0) (.split 10 6 (.leaf [1,10,6,0,7] [13,5,12,4] 0 1) (.split 10 7 l15 (.split 10 8 l16 (.split 10 9 l17 (.split 10 11 (.leaf [1,10,11,6,0,7] [13,5,12,4] 0 1) (.split 10 12 (.leaf [1,10,12,0,7] [13,5,6] 0 0) (.split 10 13 d523 (.dead 10))))))))))))
noncomputable def d525 : Cert := (.split 3 0 (.leaf [1,2,3,0,7] [13,5,6] 0 0) (.split 3 1 l3 (.split 3 2 l75 (.split 3 6 (.leaf [1,2,3,6,0,7] [13,5,12,4] 0 1) (.split 3 7 l4 (.split 3 8 l5 (.split 3 9 l6 (.split 3 10 l7 (.split 3 11 (.leaf [1,2,3,11,6,0,7] [13,5,12,4] 0 1) (.split 3 12 (.leaf [1,2,3,12,0,7] [13,5,6] 0 0) (.split 3 13 d524 (.dead 3))))))))))))
noncomputable def d543 : Cert := (.split 11 0 l343 (.split 11 1 l386 (.split 11 2 l436 (.split 11 3 l387 (.split 11 4 l388 (.split 11 7 l389 (.split 11 8 l390 (.split 11 9 l391 (.split 11 10 l392 (.split 11 12 l393 (.split 11 13 (.leaf [1,2,5,6,0,7] [13,12,4,11] 0 0) (.dead 11))))))))))))
noncomputable def d544 : Cert := (.split 13 2 l25 (.split 13 3 (.leaf [1,2,5,12,0,7] [13,3,4,11,6] 0 0) (.split 13 4 l26 (.split 13 5 d525 (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 l395 (.split 13 11 l31 (.split 13 12 d543 (.dead 13))))))))))))
noncomputable def d587 : Cert := (.split 10 0 (.leaf [1,2,4,5,12] [13,0,7,9,10] 2 1) (.split 10 1 l14 (.split 10 4 l462 (.split 10 5 l257 (.split 10 6 (.leaf [1,2,4,5,12] [13,0,7,9,10,6] 2 1) (.split 10 7 l15 (.split 10 8 l16 (.split 10 9 l17 (.split 10 11 (.leaf [1,2,4,5,12] [13,0,7,9,10,11,6] 2 1) (.split 10 12 l258 (.split 10 13 (.leaf [1,2,4,5,12] [13,0,7,9,10] 2 0) (.dead 10))))))))))))
noncomputable def d605 : Cert := (.split 5 0 l151 (.split 5 1 l8 (.split 5 2 l259 (.split 5 3 l9 (.split 5 4 l260 (.split 5 7 l10 (.split 5 8 l11 (.split 5 9 l12 (.split 5 10 l13 (.split 5 11 l261 (.split 5 13 l127 (.dead 5))))))))))))
noncomputable def d607 : Cert := (.split 3 0 (.leaf [1,2,4,5,12] [13,0,7,9,10,3] 2 1) (.split 3 1 l3 (.split 3 2 d587 (.split 3 6 (.leaf [1,2,4,5,12] [13,0,7,9,10,3,6] 2 1) (.split 3 7 l4 (.split 3 8 l5 (.split 3 9 l6 (.split 3 10 l7 (.split 3 11 (.leaf [1,2,4,5,12] [13,0,7,9,10,3,11,6] 2 1) (.split 3 12 d605 (.split 3 13 l418 (.dead 3))))))))))))
noncomputable def d608 : Cert := (.split 1 0 (.leaf [1,0,7] [13,10,2] 0 1) (.split 1 3 (.leaf [1,3,4,5,12] [13,0,7,2,10] 2 3) (.split 1 4 (.leaf [1,4,5,12] [13,0,7,2,10] 1 3) (.split 1 5 (.leaf [1,5,12,4] [13,0,7,2,10] 1 3) (.split 1 6 (.leaf [1,6,0,7] [13,10,2] 0 1) (.split 1 7 l0 (.split 1 8 l1 (.split 1 9 l2 (.split 1 11 (.leaf [1,11,5,12,4] [13,0,7,2,10] 2 3) (.split 1 12 (.leaf [1,12,4,5] [13,0,7,2,10] 1 3) (.split 1 13 d607 (.dead 1))))))))))))
noncomputable def d611 : Cert := (.split 13 2 l25 (.split 13 3 l448 (.split 13 4 l26 (.split 13 5 (.leaf [1,2,10] [13,5,6] 1 0) (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 d608 (.split 13 11 l31 (.split 13 12 (.leaf [1,2,10] [13,12,6] 1 0) (.dead 13))))))))))))
noncomputable def d615 : Cert := (.split 9 0 l356 (.split 9 3 l47 (.split 9 4 l447 (.split 9 5 (.leaf [1,2,10] [13,0,7,9,5,6] 1 1) (.split 9 6 l357 (.split 9 7 l358 (.split 9 8 l359 (.split 9 10 d611 (.split 9 11 l360 (.split 9 12 (.leaf [1,2,10] [13,0,7,9,12] 1 1) (.split 9 13 l361 (.dead 9))))))))))))
noncomputable def d638 : Cert := (.split 11 0 l343 (.split 11 1 (.leaf [1,10,3,4,11] [13,0,7,2,12] 0 1) (.split 11 2 l436 (.split 11 3 (.leaf [1,10,3,4,11] [13,0,7,2,12] 2 1) (.split 11 4 (.leaf [1,10,3,4,11] [13,0,7,2,12] 3 1) (.split 11 7 (.leaf [1,10,3,4,11,7] [13,0,8,2,12] 0 1) (.split 11 8 (.leaf [1,10,3,4,11,8] [13,0,7,2,12] 0 1) (.split 11 9 (.leaf [1,10,3,4,11,9] [13,0,7,2,12] 0 1) (.split 11 10 (.leaf [1,10,3,4,11] [13,0,7,2,12] 1 1) (.split 11 12 (.leaf [1,2,3,5,6,0,7] [13,12,4,11] 0 1) (.split 11 13 (.leaf [1,2,3,5,6,0,7] [13,12,4,11] 0 0) (.dead 11))))))))))))
noncomputable def d639 : Cert := (.split 13 2 l25 (.split 13 3 (.leaf [1,2,12,0,7] [13,3,5,6] 0 0) (.split 13 4 l26 (.split 13 5 (.leaf [1,2,12,0,7] [13,5,6] 0 0) (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 l489 (.split 13 11 l31 (.split 13 12 d638 (.dead 13))))))))))))
noncomputable def d641 : Cert := (.split 2 0 (.leaf [1,10,3,4,5,12] [13,0,7,2] 3 1) (.split 2 1 d466 (.split 2 5 d544 (.split 2 6 (.leaf [1,10,3,4,5,12] [13,0,7,2,6] 3 1) (.split 2 7 (.leaf [1,10,3,4,5,12] [13,0,7,2] 3 2) (.split 2 8 (.leaf [1,10,3,4,5,12] [13,0,8,2] 3 2) (.split 2 9 (.leaf [1,10,3,4,5,12] [13,0,7,2,9] 3 3) (.split 2 10 d615 (.split 2 11 (.leaf [1,10,3,4,5,12] [13,0,7,2,11,6] 3 1) (.split 2 12 d639 (.split 2 13 (.leaf [1,10,3,4,5,12] [13,0,7,2] 3 0) (.dead 2))))))))))))
noncomputable def d659 : Cert := (.split 13 2 l25 (.split 13 3 (.leaf [1,2,4] [13,3,5,6] 0 0) (.split 13 4 l26 (.split 13 5 (.leaf [1,2,4] [13,5,6] 0 0) (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 (.leaf [1,2,4] [13,10,3,5,6] 0 0) (.split 13 11 l31 (.split 13 12 (.leaf [1,2,4] [13,12,6] 0 0) (.dead 13))))))))))))
noncomputable def d673 : Cert := (.split 9 0 l510 (.split 9 3 l43 (.split 9 4 l367 (.split 9 5 l165 (.split 9 6 l511 (.split 9 7 l512 (.split 9 8 l513 (.split 9 10 l226 (.split 9 11 l534 (.split 9 12 l277 (.split 9 13 l514 (.dead 9))))))))))))
noncomputable def d699 : Cert := (.split 13 2 l25 (.split 13 3 l448 (.split 13 4 l26 (.split 13 5 (.leaf [1,2,3,4] [13,5,6] 2 0) (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 l462 (.split 13 11 l31 (.split 13 12 (.leaf [1,2,3,4] [13,12,6] 2 0) (.dead 13))))))))))))
noncomputable def d708 : Cert := (.split 10 0 (.leaf [1,2,3,4] [13,0,7,9,10] 2 1) (.split 10 1 l14 (.split 10 4 d699 (.split 10 5 (.leaf [1,10,5,12,11] [13,0,7,2,3,4] 2 4) (.split 10 6 (.leaf [1,2,3,4] [13,0,7,9,10,6] 2 1) (.split 10 7 l15 (.split 10 8 l16 (.split 10 9 l17 (.split 10 11 (.leaf [1,10,11,5,12] [13,0,7,2,3,4] 2 4) (.split 10 12 (.leaf [1,10,12,11,5] [13,0,7,2,3,4] 2 4) (.split 10 13 (.leaf [1,2,3,4] [13,0,7,9,10] 2 0) (.dead 10))))))))))))
noncomputable def d712 : Cert := (.split 9 0 l510 (.split 9 3 l47 (.split 9 4 l447 (.split 9 5 l165 (.split 9 6 l511 (.split 9 7 l512 (.split 9 8 l513 (.split 9 10 d708 (.split 9 11 l534 (.split 9 12 l277 (.split 9 13 l514 (.dead 9))))))))))))
noncomputable def d716 : Cert := (.split 2 0 l497 (.split 2 1 d673 (.split 2 5 (.leaf [1,10,3,4] [13,0,7,2,5,6] 2 1) (.split 2 6 l498 (.split 2 7 l499 (.split 2 8 l500 (.split 2 9 l501 (.split 2 10 d712 (.split 2 11 l110 (.split 2 12 (.leaf [1,10,3,4] [13,0,7,2,12] 2 1) (.split 2 13 l502 (.dead 2))))))))))))
noncomputable def d766 : Cert := (.split 10 0 (.leaf [1,2,3,5,12,11] [13,0,7,9,10] 3 1) (.split 10 1 l14 (.split 10 4 (.leaf [1,10,4] [13,0,7,2,3,5,6] 1 1) (.split 10 5 l257 (.split 10 6 (.leaf [1,2,3,5,12,11] [13,10,6] 3 0) (.split 10 7 l15 (.split 10 8 l16 (.split 10 9 l17 (.split 10 11 (.leaf [1,2,3,5,12,0,7] [13,10,11,6] 0 0) (.split 10 12 l258 (.split 10 13 (.leaf [1,2,3,5,12,11] [13,10] 3 0) (.dead 10))))))))))))
noncomputable def d784 : Cert := (.split 5 0 l151 (.split 5 1 l8 (.split 5 2 l259 (.split 5 3 l9 (.split 5 4 l260 (.split 5 7 l10 (.split 5 8 l11 (.split 5 9 l12 (.split 5 10 l13 (.split 5 11 l261 (.split 5 13 l127 (.dead 5))))))))))))
noncomputable def d786 : Cert := (.split 3 0 (.leaf [1,2,4,5,12,11] [13,0,7,9,10,3] 3 1) (.split 3 1 l3 (.split 3 2 d766 (.split 3 6 (.leaf [1,2,4,5,12,11] [13,10,3,6] 3 0) (.split 3 7 l4 (.split 3 8 l5 (.split 3 9 l6 (.split 3 10 l7 (.split 3 11 (.leaf [1,2,4,5,12,0,7] [13,10,3,11,6] 0 0) (.split 3 12 d784 (.split 3 13 (.leaf [1,2,4,5,12,11] [13,10,3] 3 0) (.dead 3))))))))))))
noncomputable def d790 : Cert := (.split 9 0 l510 (.split 9 3 l57 (.split 9 4 l447 (.split 9 5 (.leaf [1,2,4,10] [13,0,7,9,5,6] 1 1) (.split 9 6 l511 (.split 9 7 l512 (.split 9 8 l513 (.split 9 10 d786 (.split 9 11 (.leaf [1,2,4,10] [13,0,7,9,11,6] 1 1) (.split 9 12 (.leaf [1,2,4,10] [13,0,7,9,12] 1 1) (.split 9 13 l514 (.dead 9))))))))))))
noncomputable def d791 : Cert := (.split 1 0 (.leaf [1,0,7] [13,10,2,4] 0 1) (.split 1 3 (.leaf [1,3,5,12,11] [13,0,7,2,4,10] 2 3) (.split 1 4 (.leaf [1,4,5,12,11] [13,10,2] 2 1) (.split 1 5 (.leaf [1,5,12,11] [13,0,7,2,4,10] 1 3) (.split 1 6 (.leaf [1,6,0,7] [13,10,2,4] 0 1) (.split 1 7 l0 (.split 1 8 l1 (.split 1 9 l2 (.split 1 11 (.leaf [1,11,5,12] [13,0,7,2,4,10] 1 3) (.split 1 12 (.leaf [1,12,11,5] [13,0,7,2,4,10] 1 3) (.split 1 13 d790 (.dead 1))))))))))))
noncomputable def d795 : Cert := (.split 2 0 l497 (.split 2 1 (.leaf [1,2] [13,10,3,5,6] 0 0) (.split 2 5 l395 (.split 2 6 l498 (.split 2 7 l499 (.split 2 8 l500 (.split 2 9 l501 (.split 2 10 d791 (.split 2 11 (.leaf [1,10,3,4] [13,0,7,2,11,6] 1 1) (.split 2 12 l489 (.split 2 13 l502 (.dead 2))))))))))))
noncomputable def d798 : Cert := (.split 13 2 l25 (.split 13 3 (.leaf [1,2,4,10] [13,3,5,6] 1 0) (.split 13 4 l26 (.split 13 5 (.leaf [1,2,4,10] [13,5,6] 1 0) (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 d795 (.split 13 11 l31 (.split 13 12 (.leaf [1,2,4,10] [13,12,6] 1 0) (.dead 13))))))))))))
noncomputable def d820 : Cert := (.split 11 0 l343 (.split 11 1 (.leaf [1,2,4,11] [13,12,6] 0 0) (.split 11 2 l436 (.split 11 3 (.leaf [1,2,3,4,11] [13,12,6] 2 0) (.split 11 4 (.leaf [1,2,4,11] [13,12,6] 2 0) (.split 11 7 (.leaf [1,2,4,11,7] [13,12,6] 0 0) (.split 11 8 (.leaf [1,2,4,11,8] [13,12,6] 0 0) (.split 11 9 l215 (.split 11 10 (.leaf [1,2,4,11,10] [13,12,6] 1 0) (.split 11 12 (.leaf [1,2,3,5,6,0,7] [13,12,11] 0 1) (.split 11 13 (.leaf [1,2,3,5,6,0,7] [13,12,11] 0 0) (.dead 11))))))))))))
noncomputable def d821 : Cert := (.split 13 2 l25 (.split 13 3 (.leaf [1,2,4,12,0,7] [13,3,5,6] 0 0) (.split 13 4 l26 (.split 13 5 (.leaf [1,2,4,12,0,7] [13,5,6] 0 0) (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 (.leaf [1,2,4,12,0,7] [13,10,3,5,6] 0 0) (.split 13 11 l31 (.split 13 12 d820 (.dead 13))))))))))))
noncomputable def d823 : Cert := (.split 4 0 (.leaf [1,10,3,5,12,11] [13,0,7,2,4] 3 1) (.split 4 1 d659 (.split 4 2 (.leaf [1,10,3,5,12,11] [13,0,7,2,4] 3 3) (.split 4 3 d716 (.split 4 6 (.leaf [1,10,3,5,12,11] [13,0,7,2,4,6] 3 1) (.split 4 7 (.leaf [1,10,3,5,12,11] [13,0,7,2,4] 3 2) (.split 4 8 (.leaf [1,10,3,5,12,11] [13,0,8,2,4] 3 2) (.split 4 9 (.leaf [1,10,3,5,12,11] [13,0,7,2,4,9] 3 3) (.split 4 10 d798 (.split 4 12 d821 (.split 4 13 (.leaf [1,10,3,5,12,11] [13,0,7,2,4] 3 0) (.dead 4))))))))))))
noncomputable def d835 : Cert := (.split 13 2 l25 (.split 13 3 (.leaf [1,2,4,11,6,0,7] [13,3,5,12] 0 0) (.split 13 4 l26 (.split 13 5 (.leaf [1,2,4,11,6,0,7] [13,5,12] 0 0) (.split 13 6 l27 (.split 13 7 l28 (.split 13 8 l29 (.split 13 9 l30 (.split 13 10 (.leaf [1,2,4,11,6,0,7] [13,10,3,5,12] 0 0) (.split 13 11 l31 (.split 13 12 (.leaf [1,2,3,5,6,0,7] [13,12] 0 0) (.dead 13))))))))))))
noncomputable def d836 : Cert := (.split 12 1 (.leaf [1,10,3,5,12] [13,0,7,2,4,11,6] 0 1) (.split 12 2 d452 (.split 12 3 (.leaf [1,10,3,5,12] [13,0,7,2,4,11,6] 2 1) (.split 12 4 d641 (.split 12 5 (.leaf [1,10,3,5,12] [13,0,7,2,4,11,6] 3 1) (.split 12 7 (.leaf [1,10,3,5,12,7] [13,0,8,2,4,11,6] 0 1) (.split 12 8 (.leaf [1,10,3,5,12,8] [13,0,7,2,4,11,6] 0 1) (.split 12 9 (.leaf [1,10,3,5,12,9] [13,0,7,2,4,11,6] 0 1) (.split 12 10 (.leaf [1,10,3,5,12] [13,0,7,2,4,11,6] 1 1) (.split 12 11 d823 (.split 12 13 d835 (.dead 12))))))))))))
noncomputable def cert : Cert := d836

set_option maxRecDepth 100000 in
theorem ok : chkTop 14 NN 1 13 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29819_aux

theorem PEqualNP.Outside.L_lib_29819 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 5], [5, 11], [6, 12], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29819_aux.sound 14 PEqualNP.Outside.L_lib_29819_aux.NN 1 13 PEqualNP.Outside.L_lib_29819_aux.arcs PEqualNP.Outside.L_lib_29819_aux.cert (by decide) PEqualNP.Outside.L_lib_29819_aux.ok
