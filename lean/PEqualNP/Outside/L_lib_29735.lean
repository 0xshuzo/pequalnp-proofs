import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29735_aux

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

def NN : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [11, 12], [5, 13], [14, 15], [0, 1], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6, 15], [0, 6]]

def arcs : List ℕ := [7,8,34,35,67,74,107,108,133,141,174,175,192,193,225,232,233,257,258,265,289,290,323,324,356,357,364,388,389,421,422,448,454,463,480,486]

noncomputable def l2 : Cert := (.leaf [0,8,2] [5,14,6,1,3,11] 0 0)
noncomputable def l3 : Cert := (.leaf [0,7,8,2] [5,14,6,1,3,11] 1 0)
noncomputable def l4 : Cert := (.leaf [0,8,2] [5,14,6,1,3,11] 1 0)
noncomputable def l5 : Cert := (.leaf [0,7,9,2] [5,14,6,1,3,11] 2 0)
noncomputable def l6 : Cert := (.leaf [0,8,2,14] [5,15,6,1,3,11] 0 0)
noncomputable def l7 : Cert := (.leaf [0,8,2,15] [5,14,6,1,3,11] 0 0)
noncomputable def l8 : Cert := (.leaf [0,8,2,10,4] [5,14,6,1,3,11] 0 0)
noncomputable def l9 : Cert := (.leaf [0,8,2,10,4] [5,14,6,1,3,11] 2 0)
noncomputable def l10 : Cert := (.leaf [0,7,8,2,10,4] [5,14,6,1,3,11] 1 0)
noncomputable def l11 : Cert := (.leaf [0,8,2,10,4] [5,14,6,1,3,11] 1 0)
noncomputable def l12 : Cert := (.leaf [0,7,9,2,10,4] [5,14,6,1,3,11] 2 0)
noncomputable def l13 : Cert := (.leaf [0,8,2,10,4] [5,14,6,1,3,11] 3 0)
noncomputable def l14 : Cert := (.leaf [0,8,2,10,4,11] [5,14,6,1,3,12] 4 0)
noncomputable def l15 : Cert := (.leaf [0,8,2,10,4,12] [5,14,6,1,3,11] 4 0)
noncomputable def l16 : Cert := (.leaf [0,8,2,10,4,14] [5,15,6,1,3,11] 0 0)
noncomputable def l17 : Cert := (.leaf [0,8,2,10,4,15] [5,14,6,1,3,11] 0 0)
noncomputable def l30 : Cert := (.leaf [0,8,2,10] [5,14,6,1,3,11] 0 0)
noncomputable def l31 : Cert := (.leaf [0,8,2,10] [5,14,6,1,3,11] 2 0)
noncomputable def l32 : Cert := (.leaf [0,7,8,2,10] [5,14,6,1,3,11] 1 0)
noncomputable def l33 : Cert := (.leaf [0,8,2,10] [5,14,6,1,3,11] 1 0)
noncomputable def l34 : Cert := (.leaf [0,7,9,2,10] [5,14,6,1,3,11] 2 0)
noncomputable def l35 : Cert := (.leaf [0,8,2,10,14] [5,15,6,1,3,11] 0 0)
noncomputable def l36 : Cert := (.leaf [0,8,2,10,15] [5,14,6,1,3,11] 0 0)
noncomputable def l48 : Cert := (.leaf [0,8,2,10,4,13,6] [5,15,1,3,11] 0 0)
noncomputable def l49 : Cert := (.leaf [0,8,2,10,4,13,6] [5,15,3,11] 0 0)
noncomputable def l50 : Cert := (.leaf [0,8,2,10,4,13,6] [5,15] 0 0)
noncomputable def l51 : Cert := (.leaf [0,8,2,10,4,13,6] [5,15,7,1,3,11] 0 0)
noncomputable def l52 : Cert := (.leaf [0,7,9,2,10,4,13,6] [5,15,8,1,3,11] 0 0)
noncomputable def l53 : Cert := (.leaf [0,8,2,10,4,13,6] [5,15,9,1,3,11] 0 0)
noncomputable def l54 : Cert := (.leaf [0,8,2,10,4,13,6] [5,15,11] 0 0)
noncomputable def l55 : Cert := (.leaf [0,8,2,10,4,13,6] [5,15,12] 0 0)
noncomputable def l56 : Cert := (.leaf [0,8,2,10,4,13,6] [5,14,15] 0 1)
noncomputable def l57 : Cert := (.leaf [0,7,1,2,10,4,13] [5,14,6,3,11] 2 0)
noncomputable def l58 : Cert := (.leaf [0,7,1,2,10,4,13] [5,14,6] 2 0)
noncomputable def l59 : Cert := (.leaf [0,7,1,2,10,4,13] [5,14,6,11] 2 0)
noncomputable def l60 : Cert := (.leaf [0,7,1,2,10,4,13] [5,14,6,12] 2 0)
noncomputable def l61 : Cert := (.leaf [0,7,1,2,10,4,13] [5,14,6] 2 1)
noncomputable def l62 : Cert := (.leaf [0,7,1,2,10,4,13] [5,15,6] 2 1)
noncomputable def l64 : Cert := (.leaf [0,7,1,2,10,4] [5,14,6,13] 2 0)
noncomputable def l65 : Cert := (.leaf [0,7,1,2,10,4] [5,15,13] 2 0)
noncomputable def l72 : Cert := (.leaf [0,7,1] [5,15,2,3,11] 0 0)
noncomputable def l73 : Cert := (.leaf [0,7,1,4] [5,15,2,3,11] 2 0)
noncomputable def l74 : Cert := (.leaf [0,7,1,6] [5,15,2,3,11] 0 0)
noncomputable def l75 : Cert := (.leaf [0,7,1] [5,15,2,3,11] 1 0)
noncomputable def l76 : Cert := (.leaf [0,8,1] [5,15,2,3,11] 1 0)
noncomputable def l77 : Cert := (.leaf [0,7,1,9] [5,15,2,3,11] 2 0)
noncomputable def l78 : Cert := (.leaf [0,7,1,10,4] [5,15,2,3,11] 2 0)
noncomputable def l81 : Cert := (.leaf [0,7,1,13] [5,15,2,3,11] 2 0)
noncomputable def l82 : Cert := (.leaf [0,7,1,14] [5,15,2,3,11] 0 0)
noncomputable def l105 : Cert := (.leaf [0,7,1,3,12] [5,15,2,10,4] 0 0)
noncomputable def l106 : Cert := (.leaf [0,7,1,3,12] [5,15,2,10,4] 2 0)
noncomputable def l107 : Cert := (.leaf [0,7,1,3,12] [5,15,2,10,4] 3 0)
noncomputable def l108 : Cert := (.leaf [0,7,1,3,12,6] [5,15,2,10,4] 0 0)
noncomputable def l109 : Cert := (.leaf [0,7,1,3,12] [5,15,2,10,4] 1 0)
noncomputable def l110 : Cert := (.leaf [0,8,1,3,12] [5,15,2,10,4] 1 0)
noncomputable def l111 : Cert := (.leaf [0,7,1,3,12,9] [5,15,2,10,4] 2 0)
noncomputable def l112 : Cert := (.leaf [0,7,1,3,11,12] [5,15,2,10,4] 4 0)
noncomputable def l113 : Cert := (.leaf [0,7,1,3,12,13] [5,15,2,10,4] 2 0)
noncomputable def l114 : Cert := (.leaf [0,7,1,3,12,14] [5,15,2,10,4] 0 0)
noncomputable def l118 : Cert := (.leaf [0,8,2,3,12] [5,14,6,1] 2 0)
noncomputable def l119 : Cert := (.leaf [0,8,2,3,12,10] [5,14,6,1] 3 0)
noncomputable def l120 : Cert := (.leaf [0,8,2,3,12,15] [5,14,6,1] 0 0)
noncomputable def l126 : Cert := (.leaf [0,7,1,15] [5,14,6,2,3,11] 0 0)
noncomputable def l127 : Cert := (.leaf [0,7,1,15] [5,14,6,4] 0 0)
noncomputable def l128 : Cert := (.leaf [0,8,1,15] [5,14,6,7,9,2,3,11] 0 0)
noncomputable def l129 : Cert := (.leaf [0,7,1,15] [5,14,6,8,2,3,11] 0 0)
noncomputable def l130 : Cert := (.leaf [0,7,1,15] [5,14,6,9,2,3,11] 0 0)
noncomputable def l131 : Cert := (.leaf [0,7,1,15] [5,14,6,10,4] 0 0)
noncomputable def l136 : Cert := (.leaf [0,7,1] [5,15,4] 0 0)
noncomputable def l161 : Cert := (.leaf [0,7,1,3,12] [5,15,4] 0 0)
noncomputable def l162 : Cert := (.leaf [0,7,1,3,12] [5,15,4] 2 0)
noncomputable def l163 : Cert := (.leaf [0,8,2,3,12] [5,15,4] 2 0)
noncomputable def l164 : Cert := (.leaf [0,7,1,3,12] [5,15,4] 3 0)
noncomputable def l165 : Cert := (.leaf [0,7,1,3,12,6] [5,15,4] 0 0)
noncomputable def l166 : Cert := (.leaf [0,7,1,3,12] [5,15,4] 1 0)
noncomputable def l167 : Cert := (.leaf [0,8,1,3,12] [5,15,4] 1 0)
noncomputable def l168 : Cert := (.leaf [0,7,1,3,12,9] [5,15,4] 2 0)
noncomputable def l169 : Cert := (.leaf [0,7,1,3,12,10] [5,15,4] 3 0)
noncomputable def l170 : Cert := (.leaf [0,7,1,3,11,12] [5,15,4] 4 0)
noncomputable def l171 : Cert := (.leaf [0,7,1,3,12,13] [5,15,4] 2 0)
noncomputable def l172 : Cert := (.leaf [0,7,1,3,12,14] [5,15,4] 0 0)
noncomputable def l183 : Cert := (.leaf [0,7,1,3,12,15] [5,14,6,2,10,4] 0 0)
noncomputable def l184 : Cert := (.leaf [0,7,1,3,12,15] [5,14,6,4] 0 0)
noncomputable def l185 : Cert := (.leaf [0,8,1,3,12,15] [5,14,6,7,9,2,10,4] 0 0)
noncomputable def l186 : Cert := (.leaf [0,7,1,3,12,15] [5,14,6,8,2,10,4] 0 0)
noncomputable def l187 : Cert := (.leaf [0,7,1,3,12,15] [5,14,6,9,2,10,4] 0 0)
noncomputable def l188 : Cert := (.leaf [0,7,1,3,12,15] [5,14,6,10,4] 0 0)
noncomputable def l198 : Cert := (.leaf [0,7,1] [5,15,10,4] 0 0)
noncomputable def l199 : Cert := (.leaf [0,7,1,4] [5,15,10,3,11] 2 0)
noncomputable def l200 : Cert := (.leaf [0,7,1,6] [5,15,10,4] 0 0)
noncomputable def l201 : Cert := (.leaf [0,7,1] [5,15,10,4] 1 0)
noncomputable def l202 : Cert := (.leaf [0,8,1] [5,15,10,4] 1 0)
noncomputable def l203 : Cert := (.leaf [0,7,1,9] [5,15,10,4] 2 0)
noncomputable def l206 : Cert := (.leaf [0,7,1,13] [5,15,10,4] 2 0)
noncomputable def l207 : Cert := (.leaf [0,7,1,14] [5,15,10,4] 0 0)
noncomputable def l208 : Cert := (.leaf [0,7,1,2] [5,15,10,4] 2 0)
noncomputable def l210 : Cert := (.leaf [0,8,2,6] [5,15,10,4] 0 0)
noncomputable def l213 : Cert := (.leaf [0,7,1,2,13] [5,15,10,4] 2 0)
noncomputable def l228 : Cert := (.leaf [0,7,1,3,11,4] [5,15,10] 2 0)
noncomputable def l229 : Cert := (.leaf [0,7,1,3,12,4] [5,15,10,11] 2 0)
noncomputable def l230 : Cert := (.leaf [0,7,1,3,11,4] [5,15,10,12] 2 0)
noncomputable def l231 : Cert := (.leaf [0,7,1,3,11,4] [5,15,10,13] 2 0)
noncomputable def l232 : Cert := (.leaf [0,7,1,3,12] [5,15,10,4] 0 0)
noncomputable def l233 : Cert := (.leaf [0,7,1,3,12] [5,15,10,4] 2 0)
noncomputable def l234 : Cert := (.leaf [0,8,2,3,12] [5,15,10,4] 2 0)
noncomputable def l235 : Cert := (.leaf [0,7,1,3,12] [5,15,10,4] 3 0)
noncomputable def l236 : Cert := (.leaf [0,7,1,3,12,6] [5,15,10,4] 0 0)
noncomputable def l237 : Cert := (.leaf [0,7,1,3,12] [5,15,10,4] 1 0)
noncomputable def l238 : Cert := (.leaf [0,8,1,3,12] [5,15,10,4] 1 0)
noncomputable def l239 : Cert := (.leaf [0,7,1,3,12,9] [5,15,10,4] 2 0)
noncomputable def l240 : Cert := (.leaf [0,7,1,3,11,12] [5,15,10,4] 4 0)
noncomputable def l241 : Cert := (.leaf [0,7,1,3,12,13] [5,15,10,4] 2 0)
noncomputable def l242 : Cert := (.leaf [0,7,1,3,12,14] [5,15,10,4] 0 0)
noncomputable def l251 : Cert := (.leaf [0,7,1,3,12,10] [5,14,6,4] 3 0)
noncomputable def l255 : Cert := (.leaf [0,8,2,3,11,4,13,6] [5,15,10,1] 0 0)
noncomputable def l256 : Cert := (.leaf [0,8,2,3,11,4,13,6] [5,15,10,1] 0 2)
noncomputable def l270 : Cert := (.leaf [0,7,1,3,11,4] [5,14,6,13] 3 0)
noncomputable def l271 : Cert := (.leaf [0,7,1,3,11,4] [5,15,13] 3 0)
noncomputable def l275 : Cert := (.leaf [0,7,1] [5,14,6,2,3,11] 0 0)
noncomputable def l276 : Cert := (.leaf [0,7,1] [5,14,6,4] 0 0)
noncomputable def l277 : Cert := (.leaf [0,8,1] [5,14,6,7,9,2,3,11] 0 0)
noncomputable def l278 : Cert := (.leaf [0,7,1] [5,14,6,8,2,3,11] 0 0)
noncomputable def l279 : Cert := (.leaf [0,7,1] [5,14,6,9,2,3,11] 0 0)
noncomputable def l280 : Cert := (.leaf [0,7,1] [5,14,6,10,4] 0 0)
noncomputable def l296 : Cert := (.leaf [0,8,2,3,12] [5,14,6,1,4] 0 0)
noncomputable def l297 : Cert := (.leaf [0,8,2,3,12] [5,14,6,1,4] 2 0)
noncomputable def l298 : Cert := (.leaf [0,8,2,3,12] [5,14,6,1,4] 3 0)
noncomputable def l299 : Cert := (.leaf [0,7,8,2,3,12] [5,14,6,1,4] 1 0)
noncomputable def l300 : Cert := (.leaf [0,8,2,3,12] [5,14,6,1,4] 1 0)
noncomputable def l301 : Cert := (.leaf [0,7,9,2,3,12] [5,14,6,1,4] 2 0)
noncomputable def l302 : Cert := (.leaf [0,8,2,3,12,10] [5,14,6,1,4] 3 0)
noncomputable def l303 : Cert := (.leaf [0,8,2,3,11,12] [5,14,6,1,4] 4 0)
noncomputable def l304 : Cert := (.leaf [0,8,2,3,12,14] [5,15,6,1,4] 0 0)
noncomputable def l305 : Cert := (.leaf [0,8,2,3,12,15] [5,14,6,1,4] 0 0)
noncomputable def l306 : Cert := (.leaf [0,7,1,4,13] [5,15,2,3,11] 2 0)
noncomputable def l307 : Cert := (.leaf [0,7,1,4,13] [5,15,10,3,11] 2 0)
noncomputable def l313 : Cert := (.leaf [0,7,1,3,12] [5,14,6,4] 2 0)
noncomputable def l314 : Cert := (.leaf [0,7,1,3,12,13] [5,14,6,4] 2 0)
noncomputable def l328 : Cert := (.leaf [0,8,2,3,11,4] [5,14,6,1,10] 3 3)
noncomputable def l329 : Cert := (.leaf [0,8,2,3,11,4] [5,14,6,1,10] 3 0)
noncomputable def l331 : Cert := (.leaf [0,8,2,3,12,4] [5,14,6,1,10,11] 3 0)
noncomputable def l332 : Cert := (.leaf [0,8,2,3,11,4] [5,14,6,1,10,12] 3 0)
noncomputable def l342 : Cert := (.leaf [0,8,2,3,12,15] [5,14,6,1,10,4] 0 0)
noncomputable def l345 : Cert := (.leaf [0,8,2,10,4,6] [5,15,13] 0 0)
noncomputable def l359 : Cert := (.leaf [0,7,1,3,12,15] [5,14,6,13] 0 0)
noncomputable def l367 : Cert := (.leaf [0,7,1,3,11,4,6] [5,15,10] 0 0)
noncomputable def l368 : Cert := (.leaf [0,7,1,3,12,4,6] [5,15,10,11] 0 0)
noncomputable def l369 : Cert := (.leaf [0,7,1,3,11,4,6] [5,15,10,12] 0 0)
noncomputable def l370 : Cert := (.leaf [0,7,1,3,11,4,6] [5,15,10,13] 0 0)
noncomputable def l383 : Cert := (.leaf [0,8,2,3,11,4,13] [5,14,6,1] 3 0)
noncomputable def l384 : Cert := (.leaf [0,8,2,3,11,4,13] [5,14,6,1] 3 2)
noncomputable def l385 : Cert := (.leaf [0,8,2,3,11,4,13] [5,14,6,1,7] 3 3)
noncomputable def l386 : Cert := (.leaf [0,7,9,2,3,11,4,13] [5,14,6,1,8] 4 3)
noncomputable def l387 : Cert := (.leaf [0,8,2,3,11,4,13] [5,14,6,1,9] 3 3)
noncomputable def l388 : Cert := (.leaf [0,8,2,3,12,4,13] [5,14,6,1,11] 3 0)
noncomputable def l389 : Cert := (.leaf [0,8,2,3,11,4,13] [5,14,6,1,12] 3 0)
noncomputable def l390 : Cert := (.leaf [0,8,2,3,11,4,13] [5,14,6,1] 3 1)
noncomputable def l391 : Cert := (.leaf [0,8,2,3,11,4,13] [5,15,6,1] 3 1)
noncomputable def l398 : Cert := (.leaf [0,7,1,13,6] [5,15,2,3,11] 0 0)
noncomputable def l401 : Cert := (.leaf [0,7,1,13,6] [5,15,4] 0 0)
noncomputable def l405 : Cert := (.leaf [0,7,1,3,12,13] [5,15,4] 3 0)
noncomputable def l406 : Cert := (.leaf [0,7,1,13,6] [5,15,10,4] 0 0)
noncomputable def l415 : Cert := (.leaf [0,8,2,3,11,4,13] [5,14,6,1,10] 3 2)
noncomputable def l422 : Cert := (.leaf [0,7,1,4,13,6] [5,15,2,3,11] 0 0)
noncomputable def l423 : Cert := (.leaf [0,7,1,4,13,6] [5,15,10,3,11] 0 0)
noncomputable def d18 : Cert := (.split 12 0 l105 (.split 12 1 l106 (.split 12 2 l118 (.split 12 3 l107 (.split 12 6 l108 (.split 12 7 l109 (.split 12 8 l110 (.split 12 9 l111 (.split 12 10 l119 (.split 12 11 l112 (.split 12 13 l113 (.split 12 14 l114 (.split 12 15 l120 (.dead 12))))))))))))))
noncomputable def d41 : Cert := (.split 6 2 l126 (.split 6 3 l57 (.split 6 4 l127 (.split 6 5 l58 (.split 6 7 l128 (.split 6 8 l129 (.split 6 9 l130 (.split 6 10 l131 (.split 6 11 l59 (.split 6 12 l60 (.split 6 13 l64 (.split 6 14 l61 (.split 6 15 l62 (.dead 6))))))))))))))
noncomputable def d42 : Cert := (.split 1 0 l72 (.split 1 4 l73 (.split 1 5 d18 (.split 1 6 l74 (.split 1 7 l75 (.split 1 8 l76 (.split 1 9 l77 (.split 1 10 l78 (.split 1 11 (.leaf [0,7,1,11,4] [5,15,2,3,12] 2 0) (.split 1 12 (.leaf [0,7,1,12,4] [5,15,2,3,11] 2 0) (.split 1 13 l81 (.split 1 14 l82 (.split 1 15 d41 (.dead 1))))))))))))))
noncomputable def d69 : Cert := (.split 6 2 l183 (.split 6 3 l57 (.split 6 4 l184 (.split 6 5 l58 (.split 6 7 l185 (.split 6 8 l186 (.split 6 9 l187 (.split 6 10 l188 (.split 6 11 l59 (.split 6 12 l60 (.split 6 13 l64 (.split 6 14 l61 (.split 6 15 l62 (.dead 6))))))))))))))
noncomputable def d70 : Cert := (.split 12 0 l161 (.split 12 1 l162 (.split 12 2 l163 (.split 12 3 l164 (.split 12 6 l165 (.split 12 7 l166 (.split 12 8 l167 (.split 12 9 l168 (.split 12 10 l169 (.split 12 11 l170 (.split 12 13 l171 (.split 12 14 l172 (.split 12 15 d69 (.dead 12))))))))))))))
noncomputable def d93 : Cert := (.split 12 0 l232 (.split 12 1 l233 (.split 12 2 l234 (.split 12 3 l235 (.split 12 6 l236 (.split 12 7 l237 (.split 12 8 l238 (.split 12 9 l239 (.split 12 10 l251 (.split 12 11 l240 (.split 12 13 l241 (.split 12 14 l242 (.split 12 15 l184 (.dead 12))))))))))))))
noncomputable def d112 : Cert := (.split 1 0 l198 (.split 1 4 l199 (.split 1 5 l255 (.split 1 6 l200 (.split 1 7 l201 (.split 1 8 l202 (.split 1 9 l203 (.split 1 10 l256 (.split 1 11 (.leaf [0,7,1,11,4] [5,15,10,3,12] 2 0) (.split 1 12 (.leaf [0,7,1,12,4] [5,15,10,3,11] 2 0) (.split 1 13 l206 (.split 1 14 l207 (.split 1 15 l131 (.dead 1))))))))))))))
noncomputable def d124 : Cert := (.split 10 0 l30 (.split 10 1 d112 (.split 10 2 l31 (.split 10 5 l228 (.split 10 6 (.leaf [0,7,1,3,11,4] [5,14,6,10] 2 2) (.split 10 7 l32 (.split 10 8 l33 (.split 10 9 l34 (.split 10 11 l229 (.split 10 12 l230 (.split 10 13 l231 (.split 10 14 l35 (.split 10 15 l36 (.dead 10))))))))))))))
noncomputable def d130 : Cert := (.split 6 2 (.leaf [0,7,1,3,11,4] [5,14,6,2] 2 0) (.split 6 3 l57 (.split 6 4 d93 (.split 6 5 l58 (.split 6 7 (.leaf [0,8,1,3,11,4] [5,14,6,7,9,2] 2 0) (.split 6 8 (.leaf [0,7,1,3,11,4] [5,14,6,8,2] 2 0) (.split 6 9 (.leaf [0,7,1,3,11,4] [5,14,6,9,2] 2 0) (.split 6 10 d124 (.split 6 11 l59 (.split 6 12 l60 (.split 6 13 l64 (.split 6 14 l61 (.split 6 15 l62 (.dead 6))))))))))))))
noncomputable def d140 : Cert := (.split 2 0 l2 (.split 2 1 l208 (.split 2 4 (.leaf [0,7,1,2,4] [5,15,10,3,11] 2 0) (.split 2 5 d130 (.split 2 6 l210 (.split 2 7 l3 (.split 2 8 l4 (.split 2 9 l5 (.split 2 11 (.leaf [0,7,1,2,11,4] [5,15,10,3,12] 2 0) (.split 2 12 (.leaf [0,7,1,2,12,4] [5,15,10,3,11] 2 0) (.split 2 13 l213 (.split 2 14 l6 (.split 2 15 l7 (.dead 2))))))))))))))
noncomputable def d145 : Cert := (.split 15 1 l48 (.split 15 2 d42 (.split 15 3 l49 (.split 15 4 d70 (.split 15 5 l50 (.split 15 7 l51 (.split 15 8 l52 (.split 15 9 l53 (.split 15 10 d140 (.split 15 11 l54 (.split 15 12 l55 (.split 15 13 l65 (.split 15 14 l56 (.dead 15))))))))))))))
noncomputable def d160 : Cert := (.split 6 2 l275 (.split 6 3 l57 (.split 6 4 l276 (.split 6 5 l58 (.split 6 7 l277 (.split 6 8 l278 (.split 6 9 l279 (.split 6 10 l280 (.split 6 11 l59 (.split 6 12 l60 (.split 6 13 l270 (.split 6 14 l61 (.split 6 15 l62 (.dead 6))))))))))))))
noncomputable def d180 : Cert := (.split 15 1 l48 (.split 15 2 l306 (.split 15 3 l49 (.split 15 4 l165 (.split 15 5 l50 (.split 15 7 l51 (.split 15 8 l52 (.split 15 9 l53 (.split 15 10 l307 (.split 15 11 l54 (.split 15 12 l55 (.split 15 13 l271 (.split 15 14 l56 (.dead 15))))))))))))))
noncomputable def d189 : Cert := (.split 12 0 l296 (.split 12 1 l313 (.split 12 2 l297 (.split 12 3 l298 (.split 12 6 d180 (.split 12 7 l299 (.split 12 8 l300 (.split 12 9 l301 (.split 12 10 l302 (.split 12 11 l303 (.split 12 13 l314 (.split 12 14 l304 (.split 12 15 l305 (.dead 12))))))))))))))
noncomputable def d200 : Cert := (.split 6 2 (.leaf [0,7,1,4,13] [5,14,6,2,3,11] 2 0) (.split 6 3 l57 (.split 6 4 d189 (.split 6 5 l58 (.split 6 7 (.leaf [0,8,1,4,13] [5,14,6,7,9,2,3,11] 2 0) (.split 6 8 (.leaf [0,7,1,4,13] [5,14,6,8,2,3,11] 2 0) (.split 6 9 (.leaf [0,7,1,4,13] [5,14,6,9,2,3,11] 2 0) (.split 6 10 (.leaf [0,7,1,4,13] [5,14,6,10,3,11] 2 0) (.split 6 11 l59 (.split 6 12 l60 (.split 6 13 l270 (.split 6 14 l61 (.split 6 15 l62 (.dead 6))))))))))))))
noncomputable def d219 : Cert := (.split 10 0 l30 (.split 10 1 l328 (.split 10 2 l31 (.split 10 5 l329 (.split 10 6 (.leaf [0,8,2,3,11,4] [5,14,6,1,10] 3 2) (.split 10 7 l32 (.split 10 8 l33 (.split 10 9 l34 (.split 10 11 l331 (.split 10 12 l332 (.split 10 13 (.leaf [0,8,2,3,11,4] [5,14,6,1,10,13] 3 3) (.split 10 14 l35 (.split 10 15 l36 (.dead 10))))))))))))))
noncomputable def d225 : Cert := (.split 1 0 d160 (.split 1 4 d200 (.split 1 5 (.leaf [0,8,2,3,11,4] [5,14,6,1] 3 0) (.split 1 6 (.leaf [0,8,2,3,11,4] [5,14,6,1] 3 2) (.split 1 7 (.leaf [0,8,2,3,11,4] [5,14,6,1,7] 3 3) (.split 1 8 (.leaf [0,7,9,2,3,11,4] [5,14,6,1,8] 4 3) (.split 1 9 (.leaf [0,8,2,3,11,4] [5,14,6,1,9] 3 3) (.split 1 10 d219 (.split 1 11 (.leaf [0,8,2,3,12,4] [5,14,6,1,11] 3 0) (.split 1 12 (.leaf [0,8,2,3,11,4] [5,14,6,1,12] 3 0) (.split 1 13 (.leaf [0,8,2,3,11,4] [5,14,6,1,13] 3 3) (.split 1 14 (.leaf [0,8,2,3,11,4] [5,14,6,1] 3 1) (.split 1 15 (.leaf [0,8,2,3,11,4] [5,15,6,1] 3 1) (.dead 1))))))))))))))
noncomputable def d242 : Cert := (.split 12 0 l105 (.split 12 1 l106 (.split 12 2 l118 (.split 12 3 l107 (.split 12 6 l108 (.split 12 7 l109 (.split 12 8 l110 (.split 12 9 l111 (.split 12 10 l119 (.split 12 11 l112 (.split 12 13 l113 (.split 12 14 l114 (.split 12 15 l120 (.dead 12))))))))))))))
noncomputable def d265 : Cert := (.split 6 2 l126 (.split 6 3 l57 (.split 6 4 l127 (.split 6 5 l58 (.split 6 7 l128 (.split 6 8 l129 (.split 6 9 l130 (.split 6 10 l131 (.split 6 11 l59 (.split 6 12 l60 (.split 6 13 (.leaf [0,7,1,15] [5,14,6,13] 0 0) (.split 6 14 l61 (.split 6 15 l62 (.dead 6))))))))))))))
noncomputable def d266 : Cert := (.split 1 0 l72 (.split 1 4 l306 (.split 1 5 d242 (.split 1 6 l74 (.split 1 7 l75 (.split 1 8 l76 (.split 1 9 l77 (.split 1 10 (.leaf [0,7,1,10,4,13] [5,15,2,3,11] 2 0) (.split 1 11 (.leaf [0,7,1,11,4,6] [5,15,2,3,12] 0 0) (.split 1 12 (.leaf [0,7,1,12,4,6] [5,15,2,3,11] 0 0) (.split 1 13 l81 (.split 1 14 l82 (.split 1 15 d265 (.dead 1))))))))))))))
noncomputable def d293 : Cert := (.split 6 2 l183 (.split 6 3 l57 (.split 6 4 l184 (.split 6 5 l58 (.split 6 7 l185 (.split 6 8 l186 (.split 6 9 l187 (.split 6 10 l188 (.split 6 11 l59 (.split 6 12 l60 (.split 6 13 l359 (.split 6 14 l61 (.split 6 15 l62 (.dead 6))))))))))))))
noncomputable def d294 : Cert := (.split 12 0 l161 (.split 12 1 l162 (.split 12 2 l163 (.split 12 3 l164 (.split 12 6 l165 (.split 12 7 l166 (.split 12 8 l167 (.split 12 9 l168 (.split 12 10 l169 (.split 12 11 l170 (.split 12 13 l171 (.split 12 14 l172 (.split 12 15 d293 (.dead 12))))))))))))))
noncomputable def d316 : Cert := (.split 1 0 l198 (.split 1 4 l307 (.split 1 5 l255 (.split 1 6 l200 (.split 1 7 l201 (.split 1 8 l202 (.split 1 9 l203 (.split 1 10 l256 (.split 1 11 (.leaf [0,7,1,11,4,6] [5,15,10,3,12] 0 0) (.split 1 12 (.leaf [0,7,1,12,4,6] [5,15,10,3,11] 0 0) (.split 1 13 l206 (.split 1 14 l207 (.split 1 15 (.leaf [0,8,2,3,11,4,6] [5,15,10,1] 0 1) (.dead 1))))))))))))))
noncomputable def d334 : Cert := (.split 12 0 l232 (.split 12 1 l313 (.split 12 2 l234 (.split 12 3 l235 (.split 12 6 l236 (.split 12 7 l237 (.split 12 8 l238 (.split 12 9 l239 (.split 12 10 l251 (.split 12 11 l240 (.split 12 13 l314 (.split 12 14 l242 (.split 12 15 l184 (.dead 12))))))))))))))
noncomputable def d355 : Cert := (.split 12 0 l232 (.split 12 1 l233 (.split 12 2 l234 (.split 12 3 l235 (.split 12 6 l236 (.split 12 7 l237 (.split 12 8 l238 (.split 12 9 l239 (.split 12 10 (.leaf [0,7,1,3,12,10] [5,14,6,13] 3 0) (.split 12 11 l240 (.split 12 13 l241 (.split 12 14 l242 (.split 12 15 l359 (.dead 12))))))))))))))
noncomputable def d358 : Cert := (.split 6 2 (.leaf [0,7,1,3,11,4,13] [5,14,6,2] 2 0) (.split 6 3 l57 (.split 6 4 d334 (.split 6 5 l58 (.split 6 7 (.leaf [0,8,1,3,11,4,13] [5,14,6,7,9,2] 2 0) (.split 6 8 (.leaf [0,7,1,3,11,4,13] [5,14,6,8,2] 2 0) (.split 6 9 (.leaf [0,7,1,3,11,4,13] [5,14,6,9,2] 2 0) (.split 6 10 (.leaf [0,7,1,3,11,4,13] [5,14,6,10] 2 2) (.split 6 11 l59 (.split 6 12 l60 (.split 6 13 d355 (.split 6 14 l61 (.split 6 15 l62 (.dead 6))))))))))))))
noncomputable def d367 : Cert := (.split 10 0 l30 (.split 10 1 d316 (.split 10 2 l31 (.split 10 5 l367 (.split 10 6 d358 (.split 10 7 l32 (.split 10 8 l33 (.split 10 9 l34 (.split 10 11 l368 (.split 10 12 l369 (.split 10 13 l370 (.split 10 14 l35 (.split 10 15 l36 (.dead 10))))))))))))))
noncomputable def d377 : Cert := (.split 2 0 l2 (.split 2 1 l208 (.split 2 4 (.leaf [0,8,2,4,6] [5,15,10,3,11] 0 0) (.split 2 5 d367 (.split 2 6 l210 (.split 2 7 l3 (.split 2 8 l4 (.split 2 9 l5 (.split 2 11 (.leaf [0,8,2,11,4,6] [5,15,10,3,12] 0 0) (.split 2 12 (.leaf [0,8,2,12,4,6] [5,15,10,3,11] 0 0) (.split 2 13 l213 (.split 2 14 l6 (.split 2 15 l7 (.dead 2))))))))))))))
noncomputable def d382 : Cert := (.split 15 1 l48 (.split 15 2 d266 (.split 15 3 l49 (.split 15 4 d294 (.split 15 5 l50 (.split 15 7 l51 (.split 15 8 l52 (.split 15 9 l53 (.split 15 10 d377 (.split 15 11 l54 (.split 15 12 l55 (.split 15 13 l345 (.split 15 14 l56 (.dead 15))))))))))))))
noncomputable def d391 : Cert := (.split 4 0 l8 (.split 4 1 d145 (.split 4 2 l9 (.split 4 3 d225 (.split 4 6 d382 (.split 4 7 l10 (.split 4 8 l11 (.split 4 9 l12 (.split 4 10 l13 (.split 4 11 l14 (.split 4 12 l15 (.split 4 14 l16 (.split 4 15 l17 (.dead 4))))))))))))))
noncomputable def d408 : Cert := (.split 1 0 l72 (.split 1 4 l73 (.split 1 5 l383 (.split 1 6 l384 (.split 1 7 l385 (.split 1 8 l386 (.split 1 9 l387 (.split 1 10 l78 (.split 1 11 l388 (.split 1 12 l389 (.split 1 13 l398 (.split 1 14 l390 (.split 1 15 l391 (.dead 1))))))))))))))
noncomputable def d435 : Cert := (.split 1 0 l136 (.split 1 4 l305 (.split 1 5 l383 (.split 1 6 l384 (.split 1 7 l385 (.split 1 8 l386 (.split 1 9 l387 (.split 1 10 l342 (.split 1 11 l388 (.split 1 12 l389 (.split 1 13 l401 (.split 1 14 l390 (.split 1 15 l391 (.dead 1))))))))))))))
noncomputable def d436 : Cert := (.split 12 0 l161 (.split 12 1 l162 (.split 12 2 l163 (.split 12 3 l164 (.split 12 6 l165 (.split 12 7 l166 (.split 12 8 l167 (.split 12 9 l168 (.split 12 10 l169 (.split 12 11 l170 (.split 12 13 l405 (.split 12 14 l172 (.split 12 15 d435 (.dead 12))))))))))))))
noncomputable def d461 : Cert := (.split 10 0 l30 (.split 10 1 l256 (.split 10 2 l31 (.split 10 5 l228 (.split 10 6 l415 (.split 10 7 l32 (.split 10 8 l33 (.split 10 9 l34 (.split 10 11 l229 (.split 10 12 l230 (.split 10 13 l231 (.split 10 14 l35 (.split 10 15 l36 (.dead 10))))))))))))))
noncomputable def d467 : Cert := (.split 1 0 l198 (.split 1 4 l199 (.split 1 5 l383 (.split 1 6 l384 (.split 1 7 l385 (.split 1 8 l386 (.split 1 9 l387 (.split 1 10 d461 (.split 1 11 l388 (.split 1 12 l389 (.split 1 13 l406 (.split 1 14 l390 (.split 1 15 l391 (.dead 1))))))))))))))
noncomputable def d472 : Cert := (.split 15 1 l48 (.split 15 2 d408 (.split 15 3 l49 (.split 15 4 d436 (.split 15 5 l50 (.split 15 7 l51 (.split 15 8 l52 (.split 15 9 l53 (.split 15 10 d467 (.split 15 11 l54 (.split 15 12 l55 (.split 15 13 l65 (.split 15 14 l56 (.dead 15))))))))))))))
noncomputable def d487 : Cert := (.split 6 2 l275 (.split 6 3 (.leaf [0,7,1] [5,14,6,3,11] 0 0) (.split 6 4 l276 (.split 6 5 (.leaf [0,7,1,3,11,4,13] [5,14,6] 3 0) (.split 6 7 l277 (.split 6 8 l278 (.split 6 9 l279 (.split 6 10 l280 (.split 6 11 (.leaf [0,7,1,3,12,4,13] [5,14,6,11] 3 0) (.split 6 12 (.leaf [0,7,1,3,11,4,13] [5,14,6,12] 3 0) (.split 6 13 l270 (.split 6 14 (.leaf [0,7,1,3,11,4,13] [5,14,6] 3 1) (.split 6 15 (.leaf [0,7,1,3,11,4,13] [5,15,6] 3 1) (.dead 6))))))))))))))
noncomputable def d504 : Cert := (.split 12 0 l296 (.split 12 1 l162 (.split 12 2 l297 (.split 12 3 l298 (.split 12 6 l165 (.split 12 7 l299 (.split 12 8 l300 (.split 12 9 l301 (.split 12 10 l302 (.split 12 11 l303 (.split 12 13 (.leaf [0,8,2,3,12,13] [5,14,6,1,4] 3 0) (.split 12 14 l304 (.split 12 15 l305 (.dead 12))))))))))))))
noncomputable def d514 : Cert := (.split 15 1 l48 (.split 15 2 l422 (.split 15 3 l49 (.split 15 4 d504 (.split 15 5 l50 (.split 15 7 l51 (.split 15 8 l52 (.split 15 9 l53 (.split 15 10 l423 (.split 15 11 l54 (.split 15 12 l55 (.split 15 13 l271 (.split 15 14 l56 (.dead 15))))))))))))))
noncomputable def d533 : Cert := (.split 10 0 l30 (.split 10 1 l328 (.split 10 2 l31 (.split 10 5 l329 (.split 10 6 l415 (.split 10 7 l32 (.split 10 8 l33 (.split 10 9 l34 (.split 10 11 l331 (.split 10 12 l332 (.split 10 13 (.leaf [0,8,2,3,11,4] [5,14,6,1,10,13] 3 0) (.split 10 14 l35 (.split 10 15 l36 (.dead 10))))))))))))))
noncomputable def d539 : Cert := (.split 1 0 d487 (.split 1 4 d514 (.split 1 5 l383 (.split 1 6 l384 (.split 1 7 l385 (.split 1 8 l386 (.split 1 9 l387 (.split 1 10 d533 (.split 1 11 l388 (.split 1 12 l389 (.split 1 13 (.leaf [0,8,2,3,11,4] [5,14,6,1,13] 3 0) (.split 1 14 l390 (.split 1 15 l391 (.dead 1))))))))))))))
noncomputable def d554 : Cert := (.split 1 0 l72 (.split 1 4 l422 (.split 1 5 l383 (.split 1 6 l384 (.split 1 7 l385 (.split 1 8 l386 (.split 1 9 l387 (.split 1 10 (.leaf [0,7,1,10,4,13,6] [5,15,2,3,11] 0 0) (.split 1 11 l388 (.split 1 12 l389 (.split 1 13 l398 (.split 1 14 l390 (.split 1 15 l391 (.dead 1))))))))))))))
noncomputable def d581 : Cert := (.split 1 0 l136 (.split 1 4 l305 (.split 1 5 l383 (.split 1 6 l384 (.split 1 7 l385 (.split 1 8 l386 (.split 1 9 l387 (.split 1 10 l342 (.split 1 11 l388 (.split 1 12 l389 (.split 1 13 l401 (.split 1 14 l390 (.split 1 15 l391 (.dead 1))))))))))))))
noncomputable def d582 : Cert := (.split 12 0 l161 (.split 12 1 l162 (.split 12 2 l163 (.split 12 3 l164 (.split 12 6 l165 (.split 12 7 l166 (.split 12 8 l167 (.split 12 9 l168 (.split 12 10 l169 (.split 12 11 l170 (.split 12 13 l405 (.split 12 14 l172 (.split 12 15 d581 (.dead 12))))))))))))))
noncomputable def d607 : Cert := (.split 10 0 l30 (.split 10 1 l256 (.split 10 2 l31 (.split 10 5 l367 (.split 10 6 l415 (.split 10 7 l32 (.split 10 8 l33 (.split 10 9 l34 (.split 10 11 l368 (.split 10 12 l369 (.split 10 13 l370 (.split 10 14 l35 (.split 10 15 l36 (.dead 10))))))))))))))
noncomputable def d613 : Cert := (.split 1 0 l198 (.split 1 4 l423 (.split 1 5 l383 (.split 1 6 l384 (.split 1 7 l385 (.split 1 8 l386 (.split 1 9 l387 (.split 1 10 d607 (.split 1 11 l388 (.split 1 12 l389 (.split 1 13 l406 (.split 1 14 l390 (.split 1 15 l391 (.dead 1))))))))))))))
noncomputable def d618 : Cert := (.split 15 1 l48 (.split 15 2 d554 (.split 15 3 l49 (.split 15 4 d582 (.split 15 5 l50 (.split 15 7 l51 (.split 15 8 l52 (.split 15 9 l53 (.split 15 10 d613 (.split 15 11 l54 (.split 15 12 l55 (.split 15 13 l345 (.split 15 14 l56 (.dead 15))))))))))))))
noncomputable def d627 : Cert := (.split 4 0 l8 (.split 4 1 d472 (.split 4 2 l9 (.split 4 3 d539 (.split 4 6 d618 (.split 4 7 l10 (.split 4 8 l11 (.split 4 9 l12 (.split 4 10 l13 (.split 4 11 l14 (.split 4 12 l15 (.split 4 14 l16 (.split 4 15 l17 (.dead 4))))))))))))))
noncomputable def d637 : Cert := (.split 13 0 (.leaf [0,8,2,10,4,13] [5,14,6,1,3,11] 0 0) (.split 13 1 d391 (.split 13 2 (.leaf [0,8,2,10,4,13] [5,14,6,1,3,11] 2 0) (.split 13 3 d627 (.split 13 4 (.leaf [0,8,2,10,4,13] [5,14,6,1,3,11] 4 0) (.split 13 7 (.leaf [0,7,8,2,10,4,13] [5,14,6,1,3,11] 1 0) (.split 13 8 (.leaf [0,8,2,10,4,13] [5,14,6,1,3,11] 1 0) (.split 13 9 (.leaf [0,7,9,2,10,4,13] [5,14,6,1,3,11] 2 0) (.split 13 10 (.leaf [0,8,2,10,4,13] [5,14,6,1,3,11] 3 0) (.split 13 11 (.leaf [0,8,2,10,4,13,11] [5,14,6,1,3,12] 4 0) (.split 13 12 (.leaf [0,8,2,10,4,13,12] [5,14,6,1,3,11] 4 0) (.split 13 14 (.leaf [0,8,2,10,4,13,14] [5,15,6,1,3,11] 0 0) (.split 13 15 (.leaf [0,8,2,10,4,13,15] [5,14,6,1,3,11] 0 0) (.dead 13))))))))))))))
noncomputable def cert : Cert := d637

set_option maxRecDepth 100000 in
theorem ok : chkTop 16 NN 0 5 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29735_aux

theorem PEqualNP.Outside.L_lib_29735 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [11, 12], [5, 13], [14, 15], [0, 1], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6, 15], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29735_aux.sound 16 PEqualNP.Outside.L_lib_29735_aux.NN 0 5 PEqualNP.Outside.L_lib_29735_aux.arcs PEqualNP.Outside.L_lib_29735_aux.cert (by decide) PEqualNP.Outside.L_lib_29735_aux.ok
