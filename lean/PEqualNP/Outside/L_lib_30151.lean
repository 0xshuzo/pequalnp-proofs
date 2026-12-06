import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30151_aux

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

def NN : List (List ℕ) := [[1, 3], [2, 10], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [0, 2], [0, 14], [0, 1]]

def arcs : List ℕ := [1,3,34,42,64,77,97,100,130,133,161,166,194,199,225,232,258,265,289,290,322,331,352,364,384,386,416,430,448,449]

noncomputable def l0 : Cert := (.leaf [1,2,13,14] [10,11,0] 0 0)
noncomputable def l1 : Cert := (.leaf [1,2,13,14] [10,11,0] 0 1)
noncomputable def l2 : Cert := (.leaf [1,2,13,14] [10,11,0,12] 0 2)
noncomputable def l3 : Cert := (.leaf [1,5] [10,2,0,3,4] 0 1)
noncomputable def l4 : Cert := (.leaf [1,6,7] [10,2,0,3,4] 0 1)
noncomputable def l5 : Cert := (.leaf [1,7] [10,2,0,3,4] 0 1)
noncomputable def l6 : Cert := (.leaf [1,8,9] [10,2,0,3,4] 0 1)
noncomputable def l7 : Cert := (.leaf [1,9] [10,2,0,3,4] 0 1)
noncomputable def l8 : Cert := (.leaf [1,13,14] [10,2,0,3,4] 0 1)
noncomputable def l9 : Cert := (.leaf [1,14] [10,2,0,3,4] 0 1)
noncomputable def l10 : Cert := (.leaf [1,2,13,14] [10,11,0,3] 0 2)
noncomputable def l11 : Cert := (.leaf [1,2,13,14] [10,11,0,3] 0 0)
noncomputable def l12 : Cert := (.leaf [1,2,13,14] [10,11,0,3] 0 1)
noncomputable def l13 : Cert := (.leaf [1,2,13,14] [10,11,0,3,12] 0 2)
noncomputable def l14 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4] 0 2)
noncomputable def l15 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4] 0 3)
noncomputable def l16 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4] 0 0)
noncomputable def l17 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4] 0 1)
noncomputable def l18 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,12] 0 2)
noncomputable def l19 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5] 0 2)
noncomputable def l20 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5] 0 3)
noncomputable def l21 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5] 0 4)
noncomputable def l22 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5] 0 0)
noncomputable def l23 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5] 0 1)
noncomputable def l24 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,12] 0 2)
noncomputable def l25 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6] 0 2)
noncomputable def l26 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6] 0 3)
noncomputable def l27 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6] 0 4)
noncomputable def l28 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6] 0 5)
noncomputable def l29 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6] 0 0)
noncomputable def l30 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6] 0 1)
noncomputable def l31 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,12] 0 2)
noncomputable def l32 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7] 0 2)
noncomputable def l33 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7] 0 3)
noncomputable def l34 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7] 0 4)
noncomputable def l35 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7] 0 5)
noncomputable def l36 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7] 0 6)
noncomputable def l37 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7] 0 0)
noncomputable def l38 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7] 0 1)
noncomputable def l39 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,12] 0 2)
noncomputable def l40 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8] 0 2)
noncomputable def l41 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8] 0 3)
noncomputable def l42 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8] 0 4)
noncomputable def l43 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8] 0 5)
noncomputable def l44 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8] 0 6)
noncomputable def l45 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8] 0 7)
noncomputable def l46 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8] 0 0)
noncomputable def l47 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8] 0 1)
noncomputable def l48 : Cert := (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8,12] 0 2)
noncomputable def l59 : Cert := (.leaf [1,2,0] [10,11] 0 0)
noncomputable def l60 : Cert := (.leaf [1,2,0] [10,11,12] 0 0)
noncomputable def l61 : Cert := (.leaf [1,2,0] [10,11,12] 0 1)
noncomputable def l62 : Cert := (.leaf [1,2] [10,11,0,3,4,5,6,7,8,9,13] 0 2)
noncomputable def l63 : Cert := (.leaf [1,2,12] [10,11,0,3,4,5,6,7,8,9,13] 1 2)
noncomputable def l64 : Cert := (.leaf [1,2,14] [10,11,0,3,4,5,6,7,8,9,13] 0 2)
noncomputable def l65 : Cert := (.leaf [1,0] [10,2,3,4] 0 1)
noncomputable def l66 : Cert := (.leaf [1,0] [10,2,4] 0 1)
noncomputable def l67 : Cert := (.leaf [1,0] [10,2,5,6] 0 1)
noncomputable def l68 : Cert := (.leaf [1,0] [10,2,6] 0 1)
noncomputable def l70 : Cert := (.leaf [1,0] [10,2,8] 0 1)
noncomputable def l71 : Cert := (.leaf [1,0] [10,2,9] 0 1)
noncomputable def l72 : Cert := (.leaf [1,0] [10,2] 0 0)
noncomputable def l73 : Cert := (.leaf [1,0] [10,2,11,12] 0 1)
noncomputable def l75 : Cert := (.leaf [1,0] [10,2,13,3,4] 0 1)
noncomputable def l76 : Cert := (.leaf [1,0] [10,2,13,4] 0 1)
noncomputable def l77 : Cert := (.leaf [1,0] [10,2,13,5,6] 0 1)
noncomputable def l78 : Cert := (.leaf [1,0] [10,2,13,6] 0 1)
noncomputable def l80 : Cert := (.leaf [1,0] [10,2,13,8] 0 1)
noncomputable def l81 : Cert := (.leaf [1,0] [10,2,13,9] 0 1)
noncomputable def l82 : Cert := (.leaf [1,0] [10,2,13] 0 0)
noncomputable def l83 : Cert := (.leaf [1,0] [10,2,13,11,12] 0 1)
noncomputable def l97 : Cert := (.leaf [1,3] [10,2,0] 0 1)
noncomputable def l98 : Cert := (.leaf [1,3] [10,2,0,4] 0 1)
noncomputable def l99 : Cert := (.leaf [1,3] [10,2,0,5,6] 0 1)
noncomputable def l100 : Cert := (.leaf [1,3] [10,2,0,6] 0 1)
noncomputable def l102 : Cert := (.leaf [1,3] [10,2,0,8] 0 1)
noncomputable def l103 : Cert := (.leaf [1,3] [10,2,0,9] 0 1)
noncomputable def l104 : Cert := (.leaf [1,3] [10,2,0,13] 0 2)
noncomputable def l105 : Cert := (.leaf [1,3] [10,2,0,14] 0 2)
noncomputable def l135 : Cert := (.leaf [1,4,5] [10,2,0] 0 1)
noncomputable def l136 : Cert := (.leaf [1,4,5] [10,2,0,6] 0 1)
noncomputable def l138 : Cert := (.leaf [1,4,5] [10,2,0,8] 0 1)
noncomputable def l139 : Cert := (.leaf [1,4,5] [10,2,0,9] 0 1)
noncomputable def l140 : Cert := (.leaf [1,4,5] [10,2,0,13] 0 2)
noncomputable def l141 : Cert := (.leaf [1,4,5] [10,2,0,14] 0 2)
noncomputable def l142 : Cert := (.leaf [1,4,5] [10,2,6] 0 1)
noncomputable def l144 : Cert := (.leaf [1,4,5] [10,2,8] 0 1)
noncomputable def l145 : Cert := (.leaf [1,4,5] [10,2,9] 0 1)
noncomputable def l146 : Cert := (.leaf [1,4,5] [10,2] 0 0)
noncomputable def l147 : Cert := (.leaf [1,4,5] [10,2,11,12] 0 1)
noncomputable def l148 : Cert := (.leaf [1,4,5] [10,2,0,3] 0 1)
noncomputable def l149 : Cert := (.leaf [1,4,5] [10,2,0,3,6] 0 1)
noncomputable def l151 : Cert := (.leaf [1,4,5] [10,2,0,3,8] 0 1)
noncomputable def l152 : Cert := (.leaf [1,4,5] [10,2,0,3,9] 0 1)
noncomputable def l153 : Cert := (.leaf [1,4,5] [10,2,0,3,13] 0 2)
noncomputable def l154 : Cert := (.leaf [1,4,5] [10,2,0,3,14] 0 2)
noncomputable def l172 : Cert := (.leaf [1,2,4] [10,11,0,3,5,6,7,8,9,13] 1 2)
noncomputable def l173 : Cert := (.leaf [1,4] [10,2,0,3,5,6] 0 1)
noncomputable def l174 : Cert := (.leaf [1,4,7] [10,2,0,3,5,6] 0 1)
noncomputable def l175 : Cert := (.leaf [1,4,8] [10,2,0,3,5,6] 0 1)
noncomputable def l176 : Cert := (.leaf [1,4,9] [10,2,0,3,5,6] 0 1)
noncomputable def l177 : Cert := (.leaf [1,4,13,14] [10,2,0,3,5,6] 0 1)
noncomputable def l178 : Cert := (.leaf [1,4,14] [10,2,0,3,5,6] 0 1)
noncomputable def l179 : Cert := (.leaf [1,2,5] [10,11,0,3,4,6,7,8,9,13] 0 2)
noncomputable def l180 : Cert := (.leaf [1,4,6,7] [10,2,0,3,5] 0 1)
noncomputable def l181 : Cert := (.leaf [1,4,6,7] [10,2,0,3,5,8] 0 1)
noncomputable def l182 : Cert := (.leaf [1,4,6,7] [10,2,0,3,5,9] 0 1)
noncomputable def l183 : Cert := (.leaf [1,4,6,7] [10,2,0,3,5,13] 0 2)
noncomputable def l184 : Cert := (.leaf [1,4,6,7] [10,2,0,3,5,14] 0 2)
noncomputable def l185 : Cert := (.leaf [1,2,3] [10,11,0,4,6,7,8,9,13] 0 2)
noncomputable def l186 : Cert := (.leaf [1,2,3] [10,11,0,5,6,7,8,9,13] 0 2)
noncomputable def l187 : Cert := (.leaf [1,11,0] [10,2,3,4] 0 1)
noncomputable def l188 : Cert := (.leaf [1,11,0] [10,2,4] 0 1)
noncomputable def l189 : Cert := (.leaf [1,11,0] [10,2,5,6] 0 1)
noncomputable def l190 : Cert := (.leaf [1,11,0] [10,2,6] 0 1)
noncomputable def l192 : Cert := (.leaf [1,11,0] [10,2,8] 0 1)
noncomputable def l193 : Cert := (.leaf [1,11,0] [10,2,9] 0 1)
noncomputable def l194 : Cert := (.leaf [1,11,0] [10,2] 0 0)
noncomputable def l203 : Cert := (.leaf [1,11,12] [10,2,0,3,4] 0 1)
noncomputable def l204 : Cert := (.leaf [1,11,12,5] [10,2,0,3,4] 0 1)
noncomputable def l205 : Cert := (.leaf [1,11,12,6,7] [10,2,0,3,4] 0 1)
noncomputable def l206 : Cert := (.leaf [1,11,12,7] [10,2,0,3,4] 0 1)
noncomputable def l207 : Cert := (.leaf [1,11,12,8] [10,2,0,3,4] 0 1)
noncomputable def l208 : Cert := (.leaf [1,11,12,9] [10,2,0,3,4] 0 1)
noncomputable def l209 : Cert := (.leaf [1,11,12,13,14] [10,2,0,3,4] 0 1)
noncomputable def l210 : Cert := (.leaf [1,11,12,14] [10,2,0,3,4] 0 1)
noncomputable def l212 : Cert := (.leaf [1,11,0] [10,2,13,3,4] 0 1)
noncomputable def l213 : Cert := (.leaf [1,11,0] [10,2,13,4] 0 1)
noncomputable def l214 : Cert := (.leaf [1,11,0] [10,2,13,5,6] 0 1)
noncomputable def l215 : Cert := (.leaf [1,11,0] [10,2,13,6] 0 1)
noncomputable def l217 : Cert := (.leaf [1,11,0] [10,2,13,8] 0 1)
noncomputable def l218 : Cert := (.leaf [1,11,0] [10,2,13,9] 0 1)
noncomputable def l219 : Cert := (.leaf [1,11,0] [10,2,13] 0 0)
noncomputable def l221 : Cert := (.leaf [1,11,0] [10,2,13,14] 0 1)
noncomputable def l222 : Cert := (.leaf [1,11,0] [10,2,13,14,3,4] 0 1)
noncomputable def l223 : Cert := (.leaf [1,11,0] [10,2,13,14,4] 0 1)
noncomputable def l224 : Cert := (.leaf [1,11,0] [10,2,13,14,5,6] 0 1)
noncomputable def l225 : Cert := (.leaf [1,11,0] [10,2,13,14,6] 0 1)
noncomputable def l227 : Cert := (.leaf [1,11,0] [10,2,13,14,8] 0 1)
noncomputable def l228 : Cert := (.leaf [1,11,0] [10,2,13,14,9] 0 1)
noncomputable def l229 : Cert := (.leaf [1,11,0] [10,2,13,14] 0 0)
noncomputable def l230 : Cert := (.leaf [1,11,0] [10,2,13,14,12] 0 1)
noncomputable def l231 : Cert := (.leaf [1,11,0] [10,2,13,14] 0 2)
noncomputable def l232 : Cert := (.leaf [1,2,11,12] [10,0,3,4,5,6,7,8,9,13] 1 1)
noncomputable def l233 : Cert := (.leaf [1,2,11,12] [10,3,4,5,6,7,8,9,13,0] 1 1)
noncomputable def l234 : Cert := (.leaf [1,2,11,12] [10,4,5,6,7,8,9,13,0,3] 1 1)
noncomputable def l235 : Cert := (.leaf [1,2,11,12] [10,5,6,7,8,9,13,0,3,4] 1 1)
noncomputable def l236 : Cert := (.leaf [1,2,11,12] [10,6,7,8,9,13,0,3,4,5] 1 1)
noncomputable def l237 : Cert := (.leaf [1,2,11,12] [10,7,8,9,13,0,3,4,5,6] 1 1)
noncomputable def l238 : Cert := (.leaf [1,2,11,12] [10,8,9,13,0,3,4,5,6,7] 1 1)
noncomputable def l239 : Cert := (.leaf [1,2,11,12] [10,9,13,0,3,4,5,6,7,8] 1 1)
noncomputable def l240 : Cert := (.leaf [1,2,11,12] [10,13,0,3,4,5,6,7,8,9] 1 1)
noncomputable def l241 : Cert := (.leaf [1,2,11,12] [10,14,0,3,4,5,6,7,8,9,13] 1 2)
noncomputable def l244 : Cert := (.leaf [1,2,0] [10,11,12,3,4,5,6,7,8,9,13,14] 0 1)
noncomputable def l245 : Cert := (.leaf [1,2,0] [10,11,12,4,5,6,7,8,9,13,14] 0 1)
noncomputable def l246 : Cert := (.leaf [1,12,0] [10,2,3,4] 0 1)
noncomputable def l247 : Cert := (.leaf [1,12,0] [10,2,4] 0 1)
noncomputable def l248 : Cert := (.leaf [1,12,0] [10,2,5,6] 0 1)
noncomputable def l249 : Cert := (.leaf [1,12,0] [10,2,6] 0 1)
noncomputable def l251 : Cert := (.leaf [1,12,0] [10,2,8] 0 1)
noncomputable def l252 : Cert := (.leaf [1,12,0] [10,2,9] 0 1)
noncomputable def l253 : Cert := (.leaf [1,12,0] [10,2] 0 0)
noncomputable def l254 : Cert := (.leaf [1,12] [10,2,0,3,4] 0 1)
noncomputable def l255 : Cert := (.leaf [1,12,5] [10,2,0,3,4] 0 1)
noncomputable def l256 : Cert := (.leaf [1,12,6,7] [10,2,0,3,4] 0 1)
noncomputable def l257 : Cert := (.leaf [1,12,7] [10,2,0,3,4] 0 1)
noncomputable def l258 : Cert := (.leaf [1,12,8] [10,2,0,3,4] 0 1)
noncomputable def l259 : Cert := (.leaf [1,12,9] [10,2,0,3,4] 0 1)
noncomputable def l260 : Cert := (.leaf [1,12,13,14] [10,2,0,3,4] 0 1)
noncomputable def l261 : Cert := (.leaf [1,12,14] [10,2,0,3,4] 0 1)
noncomputable def l263 : Cert := (.leaf [1,12,0] [10,2,13,3,4] 0 1)
noncomputable def l264 : Cert := (.leaf [1,12,0] [10,2,13,4] 0 1)
noncomputable def l265 : Cert := (.leaf [1,12,0] [10,2,13,5,6] 0 1)
noncomputable def l266 : Cert := (.leaf [1,12,0] [10,2,13,6] 0 1)
noncomputable def l268 : Cert := (.leaf [1,12,0] [10,2,13,8] 0 1)
noncomputable def l269 : Cert := (.leaf [1,12,0] [10,2,13,9] 0 1)
noncomputable def l270 : Cert := (.leaf [1,12,0] [10,2,13] 0 0)
noncomputable def l271 : Cert := (.leaf [1,12,0] [10,2,13,14] 0 1)
noncomputable def l272 : Cert := (.leaf [1,12,0] [10,2,13,14,3,4] 0 1)
noncomputable def l273 : Cert := (.leaf [1,12,0] [10,2,13,14,4] 0 1)
noncomputable def l274 : Cert := (.leaf [1,12,0] [10,2,13,14,5,6] 0 1)
noncomputable def l275 : Cert := (.leaf [1,12,0] [10,2,13,14,6] 0 1)
noncomputable def l276 : Cert := (.leaf [1,12,0] [10,2,13,14,7] 0 1)
noncomputable def l277 : Cert := (.leaf [1,12,0] [10,2,13,14,8] 0 1)
noncomputable def l278 : Cert := (.leaf [1,12,0] [10,2,13,14,9] 0 1)
noncomputable def l279 : Cert := (.leaf [1,12,0] [10,2,13,14] 0 0)
noncomputable def l280 : Cert := (.leaf [1,12,0] [10,2,13,14] 0 2)
noncomputable def l281 : Cert := (.leaf [1,12,0] [10,2,11] 0 1)
noncomputable def l282 : Cert := (.leaf [1,12,0] [10,2,11,3,4] 0 1)
noncomputable def l283 : Cert := (.leaf [1,12,0] [10,2,11,4] 0 1)
noncomputable def l284 : Cert := (.leaf [1,12,0] [10,2,11,5,6] 0 1)
noncomputable def l285 : Cert := (.leaf [1,12,0] [10,2,11,6] 0 1)
noncomputable def l287 : Cert := (.leaf [1,12,0] [10,2,11,8] 0 1)
noncomputable def l288 : Cert := (.leaf [1,12,0] [10,2,11,9] 0 1)
noncomputable def l289 : Cert := (.leaf [1,12,3] [10,2,0] 0 1)
noncomputable def l290 : Cert := (.leaf [1,12,3] [10,2,0,4] 0 1)
noncomputable def l291 : Cert := (.leaf [1,12,3] [10,2,0,5,6] 0 1)
noncomputable def l292 : Cert := (.leaf [1,12,3] [10,2,0,6] 0 1)
noncomputable def l294 : Cert := (.leaf [1,12,3] [10,2,0,8] 0 1)
noncomputable def l295 : Cert := (.leaf [1,12,3] [10,2,0,9] 0 1)
noncomputable def l296 : Cert := (.leaf [1,12,3] [10,2,0,13] 0 2)
noncomputable def l297 : Cert := (.leaf [1,12,3] [10,2,0,14] 0 2)
noncomputable def l298 : Cert := (.leaf [1,2,0] [10,11,12,3,4,5,6,7,8,9,13] 0 1)
noncomputable def l300 : Cert := (.leaf [1,2,0] [10,11,12,3,4,5,6,7,8,9,13,14] 0 2)
noncomputable def l315 : Cert := (.leaf [1,2,0] [10,11,12,4,5,6,7,8,9,13] 0 1)
noncomputable def l317 : Cert := (.leaf [1,2,0] [10,11,12,4,5,6,7,8,9,13,14] 0 2)
noncomputable def l318 : Cert := (.leaf [1,2,11] [10,12,0,3,4,5,6,7,8,9,13] 0 2)
noncomputable def l319 : Cert := (.leaf [1,2,11,14] [10,12,0,3,4,5,6,7,8,9,13] 0 2)
noncomputable def l320 : Cert := (.leaf [1,2,0] [10,11,13] 0 1)
noncomputable def l321 : Cert := (.leaf [1,2,0] [10,11,13,14] 0 1)
noncomputable def l322 : Cert := (.leaf [1,2,8] [10,11,0,3,4,5,6,7,9,13] 0 2)
noncomputable def l323 : Cert := (.leaf [1,0] [10,2,7,8] 0 1)
noncomputable def l324 : Cert := (.leaf [1,0] [10,2,13,7,8] 0 1)
noncomputable def l326 : Cert := (.leaf [1,3] [10,2,0,7,8] 0 1)
noncomputable def l330 : Cert := (.leaf [1,4,5] [10,2,0,7,8] 0 1)
noncomputable def l331 : Cert := (.leaf [1,4,5] [10,2,7,8] 0 1)
noncomputable def l332 : Cert := (.leaf [1,4,5] [10,2,0,3,7,8] 0 1)
noncomputable def l335 : Cert := (.leaf [1,11,0] [10,2,7,8] 0 1)
noncomputable def l336 : Cert := (.leaf [1,11,0] [10,2,13,7,8] 0 1)
noncomputable def l337 : Cert := (.leaf [1,11,0] [10,2,13,14,7,8] 0 1)
noncomputable def l338 : Cert := (.leaf [1,12,0] [10,2,7,8] 0 1)
noncomputable def l339 : Cert := (.leaf [1,12,0] [10,2,13,7,8] 0 1)
noncomputable def l340 : Cert := (.leaf [1,12,0] [10,2,13,14,7,8] 0 1)
noncomputable def l341 : Cert := (.leaf [1,12,0] [10,2,11,7,8] 0 1)
noncomputable def l342 : Cert := (.leaf [1,12,3] [10,2,0,7,8] 0 1)
noncomputable def l345 : Cert := (.leaf [1,2,8] [10,11,0,3,4,5,6,7,13] 0 2)
noncomputable def l346 : Cert := (.leaf [1,2,9] [10,11,0,3,4,5,6,7,13] 0 2)
noncomputable def l347 : Cert := (.leaf [1,2,8] [10,11,0,3,4,5,6,7,14] 0 2)
noncomputable def l348 : Cert := (.leaf [1,2,9] [10,11,0,3,4,5,6,7,14] 0 2)
noncomputable def l349 : Cert := (.leaf [1,2,13] [10,11,0,3,4,5,6,7,14] 0 2)
noncomputable def l350 : Cert := (.leaf [1,2,13] [10,11,0,3,4,5,6,7,14] 1 2)
noncomputable def l351 : Cert := (.leaf [1,2,13,8] [10,11,0,3,4,5,6,7,14] 0 2)
noncomputable def l352 : Cert := (.leaf [1,2,13,9] [10,11,0,3,4,5,6,7,14] 0 2)
noncomputable def l353 : Cert := (.leaf [1,2,13,12] [10,11,0,3,4,5,6,7,14] 1 2)
noncomputable def l358 : Cert := (.leaf [1,2,9] [10,11,0,3,4,5,6,7,8,13] 0 2)
noncomputable def l359 : Cert := (.leaf [1,4,8,9] [10,2,0,3,5,6] 0 1)
noncomputable def l361 : Cert := (.leaf [1,11,12,8,9] [10,2,0,3,4] 0 1)
noncomputable def l362 : Cert := (.leaf [1,12,8,9] [10,2,0,3,4] 0 1)
noncomputable def l363 : Cert := (.leaf [1,2,8] [10,11,0,3,4,5,6,7,9,13] 1 2)
noncomputable def l364 : Cert := (.leaf [1,2,8] [10,11,0,3,4,5,6,7,13] 1 2)
noncomputable def l365 : Cert := (.leaf [1,2,8] [10,11,0,3,4,5,6,7,14] 1 2)
noncomputable def l366 : Cert := (.leaf [1,2,13,8] [10,11,0,3,4,5,6,7,14] 1 2)
noncomputable def l367 : Cert := (.leaf [1,2,9] [10,11,0,3,4,5,6,7,8,14] 0 2)
noncomputable def l368 : Cert := (.leaf [1,2,13] [10,11,0,3,4,5,6,7,8,14] 0 2)
noncomputable def l369 : Cert := (.leaf [1,2,13] [10,11,0,3,4,5,6,7,8,14] 1 2)
noncomputable def l370 : Cert := (.leaf [1,2,13,9] [10,11,0,3,4,5,6,7,8,14] 0 2)
noncomputable def l371 : Cert := (.leaf [1,2,13,12] [10,11,0,3,4,5,6,7,8,14] 1 2)
noncomputable def l374 : Cert := (.leaf [1,2] [10,11,0,3,4,5,6,7,8,9,14] 0 2)
noncomputable def l375 : Cert := (.leaf [1,2,12] [10,11,0,3,4,5,6,7,8,9,14] 1 2)
noncomputable def l376 : Cert := (.leaf [1,2,13] [10,11,0,3,4,5,6,7,8,9,14] 0 2)
noncomputable def l377 : Cert := (.leaf [1,2,13] [10,11,0,3,4,5,6,7,8,9,14] 1 2)
noncomputable def l378 : Cert := (.leaf [1,2,13,12] [10,11,0,3,4,5,6,7,8,9,14] 1 2)
noncomputable def l379 : Cert := (.leaf [1,2,4] [10,11,0,3,5,6,7,8,9,14] 1 2)
noncomputable def l381 : Cert := (.leaf [1,2,5] [10,11,0,3,4,6,7,8,9,14] 0 2)
noncomputable def l388 : Cert := (.leaf [1,2,13,11,12] [10,0,3,4,5,6,7,8,9,14] 1 1)
noncomputable def l389 : Cert := (.leaf [1,2,13,11,12] [10,3,4,5,6,7,8,9,14,0] 1 1)
noncomputable def l390 : Cert := (.leaf [1,2,13,11,12] [10,4,5,6,7,8,9,14,0,3] 1 1)
noncomputable def l391 : Cert := (.leaf [1,2,13,11,12] [10,5,6,7,8,9,14,0,3,4] 1 1)
noncomputable def l392 : Cert := (.leaf [1,2,13,11,12] [10,6,7,8,9,14,0,3,4,5] 1 1)
noncomputable def l393 : Cert := (.leaf [1,2,13,11,12] [10,7,8,9,14,0,3,4,5,6] 1 1)
noncomputable def l394 : Cert := (.leaf [1,2,13,11,12] [10,8,9,14,0,3,4,5,6,7] 1 1)
noncomputable def l395 : Cert := (.leaf [1,2,13,11,12] [10,9,14,0,3,4,5,6,7,8] 1 1)
noncomputable def l396 : Cert := (.leaf [1,2,13,11,12] [10,14,0,3,4,5,6,7,8,9] 1 1)
noncomputable def l399 : Cert := (.leaf [1,2,0] [10,11,12,3,4,5,6,7,8,9,14] 0 1)
noncomputable def l400 : Cert := (.leaf [1,2,0] [10,11,12,4,5,6,7,8,9,14] 0 1)
noncomputable def l401 : Cert := (.leaf [1,12,0] [10,2,13,11] 0 1)
noncomputable def l402 : Cert := (.leaf [1,12,0] [10,2,13,11,3,4] 0 1)
noncomputable def l403 : Cert := (.leaf [1,12,0] [10,2,13,11,4] 0 1)
noncomputable def l404 : Cert := (.leaf [1,12,0] [10,2,13,11,5,6] 0 1)
noncomputable def l405 : Cert := (.leaf [1,12,0] [10,2,13,11,6] 0 1)
noncomputable def l406 : Cert := (.leaf [1,12,0] [10,2,13,11,7] 0 1)
noncomputable def l407 : Cert := (.leaf [1,12,0] [10,2,13,11,8] 0 1)
noncomputable def l408 : Cert := (.leaf [1,12,0] [10,2,13,11,9] 0 1)
noncomputable def l409 : Cert := (.leaf [1,2,11,12] [10,13,0,3,4,5,6,7,8,9,14] 1 2)
noncomputable def l414 : Cert := (.leaf [1,2,0] [10,11,12,3,4,5,6,7,8,9,14] 0 2)
noncomputable def l418 : Cert := (.leaf [1,2,0] [10,11,12,4,5,6,7,8,9,14] 0 2)
noncomputable def l419 : Cert := (.leaf [1,2,0] [10,11,14] 0 1)
noncomputable def l426 : Cert := (.leaf [1,2,14] [10,11,0,13] 0 2)
noncomputable def l431 : Cert := (.leaf [1,2,13,11] [10,12,0,3,4,5,6,7,8,9,14] 0 2)
noncomputable def l433 : Cert := (.leaf [1,2,13,8] [10,11,0,3,4,5,6,7,9,14] 0 2)
noncomputable def l434 : Cert := (.leaf [1,4,6] [10,2,0,3,5,7,8] 0 1)
noncomputable def l436 : Cert := (.leaf [1,4,6,9] [10,2,0,3,5,7,8] 0 1)
noncomputable def l437 : Cert := (.leaf [1,4,6,13,14] [10,2,0,3,5,7,8] 0 1)
noncomputable def l438 : Cert := (.leaf [1,4,6,14] [10,2,0,3,5,7,8] 0 1)
noncomputable def l439 : Cert := (.leaf [1,12,0] [10,2,13,11,7,8] 0 1)
noncomputable def l440 : Cert := (.leaf [1,2,14] [10,11,0,3,4,5,6,7,13] 0 2)
noncomputable def l441 : Cert := (.leaf [1,2,3] [10,11,0,4,6,7,13] 0 2)
noncomputable def l442 : Cert := (.leaf [1,2,3] [10,11,0,5,6,7,13] 0 2)
noncomputable def l449 : Cert := (.leaf [1,2,11,12] [10,8,9,14,0,3,4,5,6,7] 1 1)
noncomputable def l450 : Cert := (.leaf [1,2,11,12] [10,9,14,0,3,4,5,6,7,8] 1 1)
noncomputable def l454 : Cert := (.leaf [1,2,0] [10,11,12,3,4,5,6,7,13] 0 1)
noncomputable def l455 : Cert := (.leaf [1,2,0] [10,11,12,4,5,6,7,13] 0 1)
noncomputable def l457 : Cert := (.leaf [1,2,14] [10,11,0,3,4,5,6,7,8,13] 0 2)
noncomputable def l458 : Cert := (.leaf [1,2,3] [10,11,0,4,6,7,8,13] 0 2)
noncomputable def l459 : Cert := (.leaf [1,2,3] [10,11,0,5,6,7,8,13] 0 2)
noncomputable def l466 : Cert := (.leaf [1,2,11,12] [10,14,0,3,4,5,6,7,8,9] 1 1)
noncomputable def l469 : Cert := (.leaf [1,2,0] [10,11,12,3,4,5,6,7,8,13] 0 1)
noncomputable def l470 : Cert := (.leaf [1,2,0] [10,11,12,4,5,6,7,8,13] 0 1)
noncomputable def l471 : Cert := (.leaf [1,2,8] [10,11,0,3,4,5,6,7,9,14] 1 2)
noncomputable def l472 : Cert := (.leaf [1,2,13,8] [10,11,0,3,4,5,6,7,9,14] 1 2)
noncomputable def d24 : Cert := (.split 2 1 l62 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 (.leaf [1,0] [10,2,7] 0 1) (.split 2 8 l70 (.split 2 9 l71 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d37 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 (.leaf [1,3] [10,2,0,7] 0 1) (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d56 : Cert := (.split 0 2 l135 (.split 0 4 l185 (.split 0 5 l186 (.split 0 6 l136 (.split 0 7 (.leaf [1,4,5] [10,2,0,7] 0 1) (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d67 : Cert := (.split 2 1 l62 (.split 2 3 d56 (.split 2 4 l172 (.split 2 5 l179 (.split 2 6 l142 (.split 2 7 (.leaf [1,4,5] [10,2,7] 0 1) (.split 2 8 l144 (.split 2 9 l145 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d76 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d67 (.split 4 7 l174 (.split 4 8 l175 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d86 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d76 (.split 3 6 l149 (.split 3 7 (.leaf [1,4,5] [10,2,0,3,7] 0 1) (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d122 : Cert := (.split 12 1 l203 (.split 12 3 l244 (.split 12 4 l245 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l207 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d125 : Cert := (.split 14 2 l221 (.split 14 3 l222 (.split 14 4 l223 (.split 14 5 l224 (.split 14 6 l225 (.split 14 7 (.leaf [1,11,0] [10,2,13,14,7] 0 1) (.split 14 8 l227 (.split 14 9 l228 (.split 14 10 l229 (.split 14 11 d122 (.split 14 12 l230 (.split 14 13 l231 (.dead 14)))))))))))))
noncomputable def d128 : Cert := (.split 2 1 l62 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 (.leaf [1,11,0] [10,2,7] 0 1) (.split 2 8 l192 (.split 2 9 l193 (.split 2 10 l194 (.split 2 11 d125 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d152 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 (.leaf [1,12,3] [10,2,0,7] 0 1) (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l296 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d165 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l276 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l245 (.split 14 12 l317 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d175 : Cert := (.split 12 1 l254 (.split 12 3 d152 (.split 12 4 d165 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l258 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d215 : Cert := (.split 12 1 l254 (.split 12 3 l300 (.split 12 4 l317 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l258 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d217 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l276 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l321 (.split 14 12 d215 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d219 : Cert := (.split 11 1 l318 (.split 11 2 l281 (.split 11 3 l282 (.split 11 4 l283 (.split 11 5 l284 (.split 11 6 l285 (.split 11 7 (.leaf [1,12,0] [10,2,11,7] 0 1) (.split 11 8 l287 (.split 11 9 l288 (.split 11 10 l59 (.split 11 13 d217 (.split 11 14 l319 (.dead 11)))))))))))))
noncomputable def d222 : Cert := (.split 10 0 l232 (.split 10 1 d175 (.split 10 3 l233 (.split 10 4 l234 (.split 10 5 l235 (.split 10 6 l236 (.split 10 7 l237 (.split 10 8 l238 (.split 10 9 l239 (.split 10 12 d219 (.split 10 13 l240 (.split 10 14 l241 (.dead 10)))))))))))))
noncomputable def d225 : Cert := (.split 2 1 l62 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 (.leaf [1,12,0] [10,2,7] 0 1) (.split 2 8 l251 (.split 2 9 l252 (.split 2 10 l253 (.split 2 11 d222 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d228 : Cert := (.split 1 0 d24 (.split 1 3 d37 (.split 1 4 d86 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d128 (.split 1 12 d225 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d245 : Cert := (.split 2 1 l62 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l322 (.split 2 9 l71 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d258 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d277 : Cert := (.split 0 2 l135 (.split 0 4 l185 (.split 0 5 l186 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d288 : Cert := (.split 2 1 l62 (.split 2 3 d277 (.split 2 4 l172 (.split 2 5 l179 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l322 (.split 2 9 l145 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d297 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d288 (.split 4 7 l174 (.split 4 8 l175 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d307 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d297 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d343 : Cert := (.split 12 1 l203 (.split 12 3 l244 (.split 12 4 l245 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l207 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d346 : Cert := (.split 14 2 l221 (.split 14 3 l222 (.split 14 4 l223 (.split 14 5 l224 (.split 14 6 l225 (.split 14 7 l337 (.split 14 8 l227 (.split 14 9 l228 (.split 14 10 l229 (.split 14 11 d343 (.split 14 12 l230 (.split 14 13 l231 (.dead 14)))))))))))))
noncomputable def d349 : Cert := (.split 2 1 l62 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l322 (.split 2 9 l193 (.split 2 10 l194 (.split 2 11 d346 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d373 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l296 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d386 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l245 (.split 14 12 l317 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d396 : Cert := (.split 12 1 l254 (.split 12 3 d373 (.split 12 4 d386 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l258 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d436 : Cert := (.split 12 1 l254 (.split 12 3 l300 (.split 12 4 l317 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l258 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d438 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l321 (.split 14 12 d436 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d440 : Cert := (.split 11 1 l318 (.split 11 2 l281 (.split 11 3 l282 (.split 11 4 l283 (.split 11 5 l284 (.split 11 6 l285 (.split 11 7 l341 (.split 11 8 l287 (.split 11 9 l288 (.split 11 10 l59 (.split 11 13 d438 (.split 11 14 l319 (.dead 11)))))))))))))
noncomputable def d443 : Cert := (.split 10 0 l232 (.split 10 1 d396 (.split 10 3 l233 (.split 10 4 l234 (.split 10 5 l235 (.split 10 6 l236 (.split 10 7 l237 (.split 10 8 l238 (.split 10 9 l239 (.split 10 12 d440 (.split 10 13 l240 (.split 10 14 l241 (.dead 10)))))))))))))
noncomputable def d446 : Cert := (.split 2 1 l62 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l322 (.split 2 9 l252 (.split 2 10 l253 (.split 2 11 d443 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d449 : Cert := (.split 1 0 d245 (.split 1 3 d258 (.split 1 4 d307 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d349 (.split 1 12 d446 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d465 : Cert := (.split 2 1 l62 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l345 (.split 2 9 l346 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d478 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d497 : Cert := (.split 0 2 l135 (.split 0 4 l185 (.split 0 5 l186 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d508 : Cert := (.split 2 1 l62 (.split 2 3 d497 (.split 2 4 l172 (.split 2 5 l179 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l345 (.split 2 9 l346 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d517 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d508 (.split 4 7 l174 (.split 4 8 l175 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d527 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d517 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d563 : Cert := (.split 12 1 l203 (.split 12 3 l244 (.split 12 4 l245 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l207 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d566 : Cert := (.split 14 2 l221 (.split 14 3 l222 (.split 14 4 l223 (.split 14 5 l224 (.split 14 6 l225 (.split 14 7 l337 (.split 14 8 l227 (.split 14 9 l228 (.split 14 10 l229 (.split 14 11 d563 (.split 14 12 l230 (.split 14 13 l231 (.dead 14)))))))))))))
noncomputable def d569 : Cert := (.split 2 1 l62 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l345 (.split 2 9 l346 (.split 2 10 l194 (.split 2 11 d566 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d593 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l296 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d606 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l245 (.split 14 12 l317 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d616 : Cert := (.split 12 1 l254 (.split 12 3 d593 (.split 12 4 d606 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l258 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d656 : Cert := (.split 12 1 l254 (.split 12 3 l300 (.split 12 4 l317 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l258 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d658 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l321 (.split 14 12 d656 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d660 : Cert := (.split 11 1 l318 (.split 11 2 l281 (.split 11 3 l282 (.split 11 4 l283 (.split 11 5 l284 (.split 11 6 l285 (.split 11 7 l341 (.split 11 8 l287 (.split 11 9 l288 (.split 11 10 l59 (.split 11 13 d658 (.split 11 14 l319 (.dead 11)))))))))))))
noncomputable def d663 : Cert := (.split 10 0 l232 (.split 10 1 d616 (.split 10 3 l233 (.split 10 4 l234 (.split 10 5 l235 (.split 10 6 l236 (.split 10 7 l237 (.split 10 8 l238 (.split 10 9 l239 (.split 10 12 d660 (.split 10 13 l240 (.split 10 14 l241 (.dead 10)))))))))))))
noncomputable def d666 : Cert := (.split 2 1 l62 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l345 (.split 2 9 l346 (.split 2 10 l253 (.split 2 11 d663 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d669 : Cert := (.split 1 0 d465 (.split 1 3 d478 (.split 1 4 d527 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d569 (.split 1 12 d666 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d682 : Cert := (.split 2 1 l62 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l347 (.split 2 9 l348 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d695 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d714 : Cert := (.split 0 2 l135 (.split 0 4 l185 (.split 0 5 l186 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d725 : Cert := (.split 2 1 l62 (.split 2 3 d714 (.split 2 4 l172 (.split 2 5 l179 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l347 (.split 2 9 l348 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d734 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d725 (.split 4 7 l174 (.split 4 8 l175 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d744 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d734 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d781 : Cert := (.split 12 1 l203 (.split 12 3 l298 (.split 12 4 l315 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l207 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d783 : Cert := (.split 13 1 l349 (.split 13 2 l350 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l351 (.split 13 9 l352 (.split 13 10 l219 (.split 13 11 d781 (.split 13 12 l353 (.dead 13)))))))))))))
noncomputable def d786 : Cert := (.split 2 1 l62 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l347 (.split 2 9 l348 (.split 2 10 l194 (.split 2 11 d783 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d818 : Cert := (.split 12 1 l254 (.split 12 3 l298 (.split 12 4 l315 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l258 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d820 : Cert := (.split 13 1 l349 (.split 13 2 l350 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l351 (.split 13 9 l352 (.split 13 10 l270 (.split 13 11 d818 (.split 13 12 l353 (.dead 13)))))))))))))
noncomputable def d823 : Cert := (.split 2 1 l62 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l347 (.split 2 9 l348 (.split 2 10 l253 (.split 2 11 d820 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d826 : Cert := (.split 1 0 d682 (.split 1 3 d695 (.split 1 4 d744 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d786 (.split 1 12 d823 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d827 : Cert := (.split 7 0 l32 (.split 7 2 d228 (.split 7 3 l33 (.split 7 4 l34 (.split 7 5 l35 (.split 7 6 l36 (.split 7 9 d449 (.split 7 10 l37 (.split 7 11 l38 (.split 7 12 l39 (.split 7 13 d669 (.split 7 14 d826 (.dead 7)))))))))))))
noncomputable def d849 : Cert := (.split 2 1 l62 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l70 (.split 2 9 l358 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d862 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d881 : Cert := (.split 0 2 l135 (.split 0 4 l185 (.split 0 5 l186 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d892 : Cert := (.split 2 1 l62 (.split 2 3 d881 (.split 2 4 l172 (.split 2 5 l179 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l144 (.split 2 9 l358 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d901 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d892 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d911 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d901 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d947 : Cert := (.split 12 1 l203 (.split 12 3 l244 (.split 12 4 l245 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d950 : Cert := (.split 14 2 l221 (.split 14 3 l222 (.split 14 4 l223 (.split 14 5 l224 (.split 14 6 l225 (.split 14 7 l337 (.split 14 8 l227 (.split 14 9 l228 (.split 14 10 l229 (.split 14 11 d947 (.split 14 12 l230 (.split 14 13 l231 (.dead 14)))))))))))))
noncomputable def d953 : Cert := (.split 2 1 l62 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l192 (.split 2 9 l358 (.split 2 10 l194 (.split 2 11 d950 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d977 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l296 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d990 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l245 (.split 14 12 l317 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d1000 : Cert := (.split 12 1 l254 (.split 12 3 d977 (.split 12 4 d990 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d1040 : Cert := (.split 12 1 l254 (.split 12 3 l300 (.split 12 4 l317 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d1042 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l321 (.split 14 12 d1040 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d1044 : Cert := (.split 11 1 l318 (.split 11 2 l281 (.split 11 3 l282 (.split 11 4 l283 (.split 11 5 l284 (.split 11 6 l285 (.split 11 7 l341 (.split 11 8 l287 (.split 11 9 l288 (.split 11 10 l59 (.split 11 13 d1042 (.split 11 14 l319 (.dead 11)))))))))))))
noncomputable def d1047 : Cert := (.split 10 0 l232 (.split 10 1 d1000 (.split 10 3 l233 (.split 10 4 l234 (.split 10 5 l235 (.split 10 6 l236 (.split 10 7 l237 (.split 10 8 l238 (.split 10 9 l239 (.split 10 12 d1044 (.split 10 13 l240 (.split 10 14 l241 (.dead 10)))))))))))))
noncomputable def d1050 : Cert := (.split 2 1 l62 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l251 (.split 2 9 l358 (.split 2 10 l253 (.split 2 11 d1047 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1053 : Cert := (.split 1 0 d849 (.split 1 3 d862 (.split 1 4 d911 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d953 (.split 1 12 d1050 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1070 : Cert := (.split 2 1 l62 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l363 (.split 2 9 l358 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1083 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d1102 : Cert := (.split 0 2 l135 (.split 0 4 l185 (.split 0 5 l186 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d1113 : Cert := (.split 2 1 l62 (.split 2 3 d1102 (.split 2 4 l172 (.split 2 5 l179 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l363 (.split 2 9 l358 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1122 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d1113 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d1132 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d1122 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d1168 : Cert := (.split 12 1 l203 (.split 12 3 l244 (.split 12 4 l245 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d1171 : Cert := (.split 14 2 l221 (.split 14 3 l222 (.split 14 4 l223 (.split 14 5 l224 (.split 14 6 l225 (.split 14 7 l337 (.split 14 8 l227 (.split 14 9 l228 (.split 14 10 l229 (.split 14 11 d1168 (.split 14 12 l230 (.split 14 13 l231 (.dead 14)))))))))))))
noncomputable def d1174 : Cert := (.split 2 1 l62 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l363 (.split 2 9 l358 (.split 2 10 l194 (.split 2 11 d1171 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1198 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l296 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d1211 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l245 (.split 14 12 l317 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d1221 : Cert := (.split 12 1 l254 (.split 12 3 d1198 (.split 12 4 d1211 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d1261 : Cert := (.split 12 1 l254 (.split 12 3 l300 (.split 12 4 l317 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d1263 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l321 (.split 14 12 d1261 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d1265 : Cert := (.split 11 1 l318 (.split 11 2 l281 (.split 11 3 l282 (.split 11 4 l283 (.split 11 5 l284 (.split 11 6 l285 (.split 11 7 l341 (.split 11 8 l287 (.split 11 9 l288 (.split 11 10 l59 (.split 11 13 d1263 (.split 11 14 l319 (.dead 11)))))))))))))
noncomputable def d1268 : Cert := (.split 10 0 l232 (.split 10 1 d1221 (.split 10 3 l233 (.split 10 4 l234 (.split 10 5 l235 (.split 10 6 l236 (.split 10 7 l237 (.split 10 8 l238 (.split 10 9 l239 (.split 10 12 d1265 (.split 10 13 l240 (.split 10 14 l241 (.dead 10)))))))))))))
noncomputable def d1271 : Cert := (.split 2 1 l62 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l363 (.split 2 9 l358 (.split 2 10 l253 (.split 2 11 d1268 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1274 : Cert := (.split 1 0 d1070 (.split 1 3 d1083 (.split 1 4 d1132 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d1174 (.split 1 12 d1271 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1290 : Cert := (.split 2 1 l62 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l364 (.split 2 9 l358 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1303 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d1322 : Cert := (.split 0 2 l135 (.split 0 4 l185 (.split 0 5 l186 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d1333 : Cert := (.split 2 1 l62 (.split 2 3 d1322 (.split 2 4 l172 (.split 2 5 l179 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l364 (.split 2 9 l358 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1342 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d1333 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d1352 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d1342 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d1388 : Cert := (.split 12 1 l203 (.split 12 3 l244 (.split 12 4 l245 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d1391 : Cert := (.split 14 2 l221 (.split 14 3 l222 (.split 14 4 l223 (.split 14 5 l224 (.split 14 6 l225 (.split 14 7 l337 (.split 14 8 l227 (.split 14 9 l228 (.split 14 10 l229 (.split 14 11 d1388 (.split 14 12 l230 (.split 14 13 l231 (.dead 14)))))))))))))
noncomputable def d1394 : Cert := (.split 2 1 l62 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l364 (.split 2 9 l358 (.split 2 10 l194 (.split 2 11 d1391 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1418 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l296 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d1431 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l245 (.split 14 12 l317 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d1441 : Cert := (.split 12 1 l254 (.split 12 3 d1418 (.split 12 4 d1431 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d1481 : Cert := (.split 12 1 l254 (.split 12 3 l300 (.split 12 4 l317 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d1483 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l321 (.split 14 12 d1481 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d1485 : Cert := (.split 11 1 l318 (.split 11 2 l281 (.split 11 3 l282 (.split 11 4 l283 (.split 11 5 l284 (.split 11 6 l285 (.split 11 7 l341 (.split 11 8 l287 (.split 11 9 l288 (.split 11 10 l59 (.split 11 13 d1483 (.split 11 14 l319 (.dead 11)))))))))))))
noncomputable def d1488 : Cert := (.split 10 0 l232 (.split 10 1 d1441 (.split 10 3 l233 (.split 10 4 l234 (.split 10 5 l235 (.split 10 6 l236 (.split 10 7 l237 (.split 10 8 l238 (.split 10 9 l239 (.split 10 12 d1485 (.split 10 13 l240 (.split 10 14 l241 (.dead 10)))))))))))))
noncomputable def d1491 : Cert := (.split 2 1 l62 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l364 (.split 2 9 l358 (.split 2 10 l253 (.split 2 11 d1488 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1494 : Cert := (.split 1 0 d1290 (.split 1 3 d1303 (.split 1 4 d1352 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d1394 (.split 1 12 d1491 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1507 : Cert := (.split 2 1 l62 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l365 (.split 2 9 l358 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1520 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d1539 : Cert := (.split 0 2 l135 (.split 0 4 l185 (.split 0 5 l186 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d1550 : Cert := (.split 2 1 l62 (.split 2 3 d1539 (.split 2 4 l172 (.split 2 5 l179 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l365 (.split 2 9 l358 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1559 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d1550 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d1569 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d1559 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d1606 : Cert := (.split 12 1 l203 (.split 12 3 l298 (.split 12 4 l315 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d1608 : Cert := (.split 13 1 l349 (.split 13 2 l350 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l366 (.split 13 9 l352 (.split 13 10 l219 (.split 13 11 d1606 (.split 13 12 l353 (.dead 13)))))))))))))
noncomputable def d1611 : Cert := (.split 2 1 l62 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l365 (.split 2 9 l358 (.split 2 10 l194 (.split 2 11 d1608 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1643 : Cert := (.split 12 1 l254 (.split 12 3 l298 (.split 12 4 l315 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d1645 : Cert := (.split 13 1 l349 (.split 13 2 l350 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l366 (.split 13 9 l352 (.split 13 10 l270 (.split 13 11 d1643 (.split 13 12 l353 (.dead 13)))))))))))))
noncomputable def d1648 : Cert := (.split 2 1 l62 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l365 (.split 2 9 l358 (.split 2 10 l253 (.split 2 11 d1645 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1651 : Cert := (.split 1 0 d1507 (.split 1 3 d1520 (.split 1 4 d1569 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d1611 (.split 1 12 d1648 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1652 : Cert := (.split 7 0 l32 (.split 7 2 d1053 (.split 7 3 l33 (.split 7 4 l34 (.split 7 5 l35 (.split 7 6 l36 (.split 7 9 d1274 (.split 7 10 l37 (.split 7 11 l38 (.split 7 12 l39 (.split 7 13 d1494 (.split 7 14 d1651 (.dead 7)))))))))))))
noncomputable def d1666 : Cert := (.split 2 1 l62 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l70 (.split 2 9 l367 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1679 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d1698 : Cert := (.split 0 2 l135 (.split 0 4 l185 (.split 0 5 l186 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d1709 : Cert := (.split 2 1 l62 (.split 2 3 d1698 (.split 2 4 l172 (.split 2 5 l179 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l144 (.split 2 9 l367 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1718 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d1709 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d1728 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d1718 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d1765 : Cert := (.split 12 1 l203 (.split 12 3 l298 (.split 12 4 l315 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d1767 : Cert := (.split 13 1 l368 (.split 13 2 l369 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l217 (.split 13 9 l370 (.split 13 10 l219 (.split 13 11 d1765 (.split 13 12 l371 (.dead 13)))))))))))))
noncomputable def d1770 : Cert := (.split 2 1 l62 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l192 (.split 2 9 l367 (.split 2 10 l194 (.split 2 11 d1767 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1802 : Cert := (.split 12 1 l254 (.split 12 3 l298 (.split 12 4 l315 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d1804 : Cert := (.split 13 1 l368 (.split 13 2 l369 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l268 (.split 13 9 l370 (.split 13 10 l270 (.split 13 11 d1802 (.split 13 12 l371 (.dead 13)))))))))))))
noncomputable def d1807 : Cert := (.split 2 1 l62 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l251 (.split 2 9 l367 (.split 2 10 l253 (.split 2 11 d1804 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1810 : Cert := (.split 1 0 d1666 (.split 1 3 d1679 (.split 1 4 d1728 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d1770 (.split 1 12 d1807 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1827 : Cert := (.split 2 1 l62 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l363 (.split 2 9 l367 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1840 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d1859 : Cert := (.split 0 2 l135 (.split 0 4 l185 (.split 0 5 l186 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d1870 : Cert := (.split 2 1 l62 (.split 2 3 d1859 (.split 2 4 l172 (.split 2 5 l179 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l363 (.split 2 9 l367 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1879 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d1870 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d1889 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d1879 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d1926 : Cert := (.split 12 1 l203 (.split 12 3 l298 (.split 12 4 l315 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d1928 : Cert := (.split 13 1 l368 (.split 13 2 l369 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l217 (.split 13 9 l370 (.split 13 10 l219 (.split 13 11 d1926 (.split 13 12 l371 (.dead 13)))))))))))))
noncomputable def d1931 : Cert := (.split 2 1 l62 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l363 (.split 2 9 l367 (.split 2 10 l194 (.split 2 11 d1928 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1963 : Cert := (.split 12 1 l254 (.split 12 3 l298 (.split 12 4 l315 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d1965 : Cert := (.split 13 1 l368 (.split 13 2 l369 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l268 (.split 13 9 l370 (.split 13 10 l270 (.split 13 11 d1963 (.split 13 12 l371 (.dead 13)))))))))))))
noncomputable def d1968 : Cert := (.split 2 1 l62 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l363 (.split 2 9 l367 (.split 2 10 l253 (.split 2 11 d1965 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d1971 : Cert := (.split 1 0 d1827 (.split 1 3 d1840 (.split 1 4 d1889 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d1931 (.split 1 12 d1968 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d1987 : Cert := (.split 2 1 l62 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l364 (.split 2 9 l367 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d2000 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d2019 : Cert := (.split 0 2 l135 (.split 0 4 l185 (.split 0 5 l186 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d2030 : Cert := (.split 2 1 l62 (.split 2 3 d2019 (.split 2 4 l172 (.split 2 5 l179 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l364 (.split 2 9 l367 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d2039 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d2030 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d2049 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d2039 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d2086 : Cert := (.split 12 1 l203 (.split 12 3 l298 (.split 12 4 l315 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d2088 : Cert := (.split 13 1 l368 (.split 13 2 l369 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l217 (.split 13 9 l370 (.split 13 10 l219 (.split 13 11 d2086 (.split 13 12 l371 (.dead 13)))))))))))))
noncomputable def d2091 : Cert := (.split 2 1 l62 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l364 (.split 2 9 l367 (.split 2 10 l194 (.split 2 11 d2088 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d2123 : Cert := (.split 12 1 l254 (.split 12 3 l298 (.split 12 4 l315 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d2125 : Cert := (.split 13 1 l368 (.split 13 2 l369 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l268 (.split 13 9 l370 (.split 13 10 l270 (.split 13 11 d2123 (.split 13 12 l371 (.dead 13)))))))))))))
noncomputable def d2128 : Cert := (.split 2 1 l62 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l364 (.split 2 9 l367 (.split 2 10 l253 (.split 2 11 d2125 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d2131 : Cert := (.split 1 0 d1987 (.split 1 3 d2000 (.split 1 4 d2049 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d2091 (.split 1 12 d2128 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d2144 : Cert := (.split 2 1 l62 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l365 (.split 2 9 l367 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d2157 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d2176 : Cert := (.split 0 2 l135 (.split 0 4 l185 (.split 0 5 l186 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d2187 : Cert := (.split 2 1 l62 (.split 2 3 d2176 (.split 2 4 l172 (.split 2 5 l179 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l365 (.split 2 9 l367 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d2196 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d2187 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d2206 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d2196 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d2243 : Cert := (.split 12 1 l203 (.split 12 3 l298 (.split 12 4 l315 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d2245 : Cert := (.split 13 1 l368 (.split 13 2 l369 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l366 (.split 13 9 l370 (.split 13 10 l219 (.split 13 11 d2243 (.split 13 12 l371 (.dead 13)))))))))))))
noncomputable def d2248 : Cert := (.split 2 1 l62 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l365 (.split 2 9 l367 (.split 2 10 l194 (.split 2 11 d2245 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d2280 : Cert := (.split 12 1 l254 (.split 12 3 l298 (.split 12 4 l315 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d2282 : Cert := (.split 13 1 l368 (.split 13 2 l369 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l366 (.split 13 9 l370 (.split 13 10 l270 (.split 13 11 d2280 (.split 13 12 l371 (.dead 13)))))))))))))
noncomputable def d2285 : Cert := (.split 2 1 l62 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l365 (.split 2 9 l367 (.split 2 10 l253 (.split 2 11 d2282 (.split 2 12 l63 (.split 2 14 l64 (.dead 2)))))))))))))
noncomputable def d2288 : Cert := (.split 1 0 d2144 (.split 1 3 d2157 (.split 1 4 d2206 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d2248 (.split 1 12 d2285 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d2289 : Cert := (.split 7 0 l32 (.split 7 2 d1810 (.split 7 3 l33 (.split 7 4 l34 (.split 7 5 l35 (.split 7 6 l36 (.split 7 9 d1971 (.split 7 10 l37 (.split 7 11 l38 (.split 7 12 l39 (.split 7 13 d2131 (.split 7 14 d2288 (.dead 7)))))))))))))
noncomputable def d2290 : Cert := (.split 8 0 l40 (.split 8 1 d827 (.split 8 3 l41 (.split 8 4 l42 (.split 8 5 l43 (.split 8 6 l44 (.split 8 7 l45 (.split 8 10 l46 (.split 8 11 l47 (.split 8 12 l48 (.split 8 13 d1652 (.split 8 14 d2289 (.dead 8)))))))))))))
noncomputable def d2305 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l75 (.split 13 4 l76 (.split 13 5 l77 (.split 13 6 l78 (.split 13 7 l324 (.split 13 8 l80 (.split 13 9 l81 (.split 13 10 l82 (.split 13 11 l83 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d2318 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d2340 : Cert := (.split 6 0 l25 (.split 6 1 (.leaf [1,4,6] [10,2,0,3,5,7] 0 1) (.split 6 3 l26 (.split 6 4 l27 (.split 6 5 l28 (.split 6 8 (.leaf [1,4,6,8] [10,2,0,3,5,7] 0 1) (.split 6 9 (.leaf [1,4,6,9] [10,2,0,3,5,7] 0 1) (.split 6 10 l29 (.split 6 11 l30 (.split 6 12 l31 (.split 6 13 (.leaf [1,4,6,13,14] [10,2,0,3,5,7] 0 1) (.split 6 14 (.leaf [1,4,6,14] [10,2,0,3,5,7] 0 1) (.dead 6)))))))))))))
noncomputable def d2348 : Cert := (.split 5 0 l19 (.split 5 2 l180 (.split 5 3 l20 (.split 5 4 l21 (.split 5 7 d2340 (.split 5 8 l181 (.split 5 9 l182 (.split 5 10 l22 (.split 5 11 l23 (.split 5 12 l24 (.split 5 13 l183 (.split 5 14 l184 (.dead 5)))))))))))))
noncomputable def d2357 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d2348 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d2367 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d2357 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d2404 : Cert := (.split 12 1 l203 (.split 12 3 l399 (.split 12 4 l400 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d2407 : Cert := (.split 14 2 l221 (.split 14 3 l222 (.split 14 4 l223 (.split 14 5 l224 (.split 14 6 l225 (.split 14 7 l337 (.split 14 8 l227 (.split 14 9 l228 (.split 14 10 l229 (.split 14 11 d2404 (.split 14 12 l230 (.split 14 13 l231 (.dead 14)))))))))))))
noncomputable def d2409 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l217 (.split 13 9 l218 (.split 13 10 l219 (.split 13 11 d2407 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d2443 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l296 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d2456 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d2466 : Cert := (.split 12 1 l254 (.split 12 3 d2443 (.split 12 4 d2456 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d2499 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d2501 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d2499 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d2502 : Cert := (.split 11 1 d2466 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l406 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d2501 (.dead 11)))))))))))))
noncomputable def d2543 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d2545 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d2543 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d2546 : Cert := (.split 11 1 (.leaf [1,2,11] [10,12,0,3,4,5,6,7,8,9,14] 0 2) (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l406 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d2545 (.dead 11)))))))))))))
noncomputable def d2549 : Cert := (.split 10 0 l388 (.split 10 1 d2502 (.split 10 3 l389 (.split 10 4 l390 (.split 10 5 l391 (.split 10 6 l392 (.split 10 7 l393 (.split 10 8 l394 (.split 10 9 l395 (.split 10 12 d2546 (.split 10 13 l409 (.split 10 14 l396 (.dead 10)))))))))))))
noncomputable def d2565 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l426 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d2578 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d2588 : Cert := (.split 12 1 l254 (.split 12 3 d2565 (.split 12 4 d2578 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d2610 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l426 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d2623 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d2633 : Cert := (.split 12 1 l254 (.split 12 3 d2610 (.split 12 4 d2623 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d2635 : Cert := (.split 10 0 l388 (.split 10 1 d2588 (.split 10 3 l389 (.split 10 4 l390 (.split 10 5 l391 (.split 10 6 l392 (.split 10 7 l393 (.split 10 8 l394 (.split 10 9 l395 (.split 10 12 l431 (.split 10 13 d2633 (.split 10 14 l396 (.dead 10)))))))))))))
noncomputable def d2668 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d2670 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d2668 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d2671 : Cert := (.split 11 1 d2635 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l406 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d2670 (.dead 11)))))))))))))
noncomputable def d2672 : Cert := (.split 2 1 l374 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l251 (.split 2 9 l252 (.split 2 10 l253 (.split 2 11 d2549 (.split 2 12 l375 (.split 2 14 d2671 (.dead 2)))))))))))))
noncomputable def d2674 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l268 (.split 13 9 l269 (.split 13 10 l270 (.split 13 11 d2672 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d2677 : Cert := (.split 1 0 d2305 (.split 1 3 d2318 (.split 1 4 d2367 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d2409 (.split 1 12 d2674 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d2694 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l75 (.split 13 4 l76 (.split 13 5 l77 (.split 13 6 l78 (.split 13 7 l324 (.split 13 8 l433 (.split 13 9 l81 (.split 13 10 l82 (.split 13 11 l83 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d2707 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d2729 : Cert := (.split 6 0 l25 (.split 6 1 l434 (.split 6 3 l26 (.split 6 4 l27 (.split 6 5 l28 (.split 6 8 (.leaf [1,4,6,8] [10,2,0,3,5,7,9] 0 1) (.split 6 9 l436 (.split 6 10 l29 (.split 6 11 l30 (.split 6 12 l31 (.split 6 13 l437 (.split 6 14 l438 (.dead 6)))))))))))))
noncomputable def d2737 : Cert := (.split 5 0 l19 (.split 5 2 l180 (.split 5 3 l20 (.split 5 4 l21 (.split 5 7 d2729 (.split 5 8 l181 (.split 5 9 l182 (.split 5 10 l22 (.split 5 11 l23 (.split 5 12 l24 (.split 5 13 l183 (.split 5 14 l184 (.dead 5)))))))))))))
noncomputable def d2746 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d2737 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d2756 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d2746 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d2793 : Cert := (.split 12 1 l203 (.split 12 3 l399 (.split 12 4 l400 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d2796 : Cert := (.split 14 2 l221 (.split 14 3 l222 (.split 14 4 l223 (.split 14 5 l224 (.split 14 6 l225 (.split 14 7 l337 (.split 14 8 l227 (.split 14 9 l228 (.split 14 10 l229 (.split 14 11 d2793 (.split 14 12 l230 (.split 14 13 l231 (.dead 14)))))))))))))
noncomputable def d2798 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l433 (.split 13 9 l218 (.split 13 10 l219 (.split 13 11 d2796 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d2832 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l296 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d2845 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d2855 : Cert := (.split 12 1 l254 (.split 12 3 d2832 (.split 12 4 d2845 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d2888 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d2890 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d2888 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d2891 : Cert := (.split 11 1 d2855 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d2890 (.dead 11)))))))))))))
noncomputable def d2932 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d2934 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d2932 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d2935 : Cert := (.split 11 1 l431 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d2934 (.dead 11)))))))))))))
noncomputable def d2938 : Cert := (.split 10 0 l388 (.split 10 1 d2891 (.split 10 3 l389 (.split 10 4 l390 (.split 10 5 l391 (.split 10 6 l392 (.split 10 7 l393 (.split 10 8 l394 (.split 10 9 l395 (.split 10 12 d2935 (.split 10 13 l409 (.split 10 14 l396 (.dead 10)))))))))))))
noncomputable def d2954 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l426 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d2967 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d2977 : Cert := (.split 12 1 l254 (.split 12 3 d2954 (.split 12 4 d2967 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d2999 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l426 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d3012 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d3022 : Cert := (.split 12 1 l254 (.split 12 3 d2999 (.split 12 4 d3012 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d3024 : Cert := (.split 10 0 l388 (.split 10 1 d2977 (.split 10 3 l389 (.split 10 4 l390 (.split 10 5 l391 (.split 10 6 l392 (.split 10 7 l393 (.split 10 8 l394 (.split 10 9 l395 (.split 10 12 l431 (.split 10 13 d3022 (.split 10 14 l396 (.dead 10)))))))))))))
noncomputable def d3057 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d3059 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d3057 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d3060 : Cert := (.split 11 1 d3024 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d3059 (.dead 11)))))))))))))
noncomputable def d3061 : Cert := (.split 2 1 l374 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 (.leaf [1,2,8] [10,11,0,3,4,5,6,7,9,14] 0 2) (.split 2 9 l252 (.split 2 10 l253 (.split 2 11 d2938 (.split 2 12 l375 (.split 2 14 d3060 (.dead 2)))))))))))))
noncomputable def d3063 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l433 (.split 13 9 l269 (.split 13 10 l270 (.split 13 11 d3061 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d3066 : Cert := (.split 1 0 d2694 (.split 1 3 d2707 (.split 1 4 d2756 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d2798 (.split 1 12 d3063 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d3082 : Cert := (.split 2 1 l374 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l364 (.split 2 9 l346 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l375 (.split 2 14 l440 (.dead 2)))))))))))))
noncomputable def d3095 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d3114 : Cert := (.split 0 2 l135 (.split 0 4 l441 (.split 0 5 l442 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d3125 : Cert := (.split 2 1 l374 (.split 2 3 d3114 (.split 2 4 l379 (.split 2 5 l381 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l364 (.split 2 9 l346 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l375 (.split 2 14 l440 (.dead 2)))))))))))))
noncomputable def d3134 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d3125 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d3144 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d3134 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d3181 : Cert := (.split 12 1 l203 (.split 12 3 l454 (.split 12 4 l455 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d3183 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l217 (.split 13 9 l218 (.split 13 10 l219 (.split 13 11 d3181 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d3186 : Cert := (.split 2 1 l374 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l364 (.split 2 9 l346 (.split 2 10 l194 (.split 2 11 d3183 (.split 2 12 l375 (.split 2 14 l440 (.dead 2)))))))))))))
noncomputable def d3218 : Cert := (.split 12 1 l254 (.split 12 3 l454 (.split 12 4 l455 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d3220 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l268 (.split 13 9 l269 (.split 13 10 l270 (.split 13 11 d3218 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d3223 : Cert := (.split 2 1 l374 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l364 (.split 2 9 l346 (.split 2 10 l253 (.split 2 11 d3220 (.split 2 12 l375 (.split 2 14 l440 (.dead 2)))))))))))))
noncomputable def d3226 : Cert := (.split 1 0 d3082 (.split 1 3 d3095 (.split 1 4 d3144 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d3186 (.split 1 12 d3223 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d3239 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l75 (.split 13 4 l76 (.split 13 5 l77 (.split 13 6 l78 (.split 13 7 l324 (.split 13 8 l366 (.split 13 9 l352 (.split 13 10 l82 (.split 13 11 l83 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d3252 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d3274 : Cert := (.split 6 0 l25 (.split 6 1 l434 (.split 6 3 l26 (.split 6 4 l27 (.split 6 5 l28 (.split 6 8 (.leaf [1,4,6,8] [10,2,0,3,5,7,14] 0 2) (.split 6 9 l436 (.split 6 10 l29 (.split 6 11 l30 (.split 6 12 l31 (.split 6 13 l437 (.split 6 14 l438 (.dead 6)))))))))))))
noncomputable def d3282 : Cert := (.split 5 0 l19 (.split 5 2 l180 (.split 5 3 l20 (.split 5 4 l21 (.split 5 7 d3274 (.split 5 8 l181 (.split 5 9 l182 (.split 5 10 l22 (.split 5 11 l23 (.split 5 12 l24 (.split 5 13 l183 (.split 5 14 l184 (.dead 5)))))))))))))
noncomputable def d3291 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d3282 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d3301 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d3291 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d3338 : Cert := (.split 12 1 l203 (.split 12 3 l399 (.split 12 4 l400 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d3341 : Cert := (.split 14 2 l221 (.split 14 3 l222 (.split 14 4 l223 (.split 14 5 l224 (.split 14 6 l225 (.split 14 7 l337 (.split 14 8 l227 (.split 14 9 l228 (.split 14 10 l229 (.split 14 11 d3338 (.split 14 12 l230 (.split 14 13 l231 (.dead 14)))))))))))))
noncomputable def d3343 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l366 (.split 13 9 l352 (.split 13 10 l219 (.split 13 11 d3341 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d3377 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l296 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d3390 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d3400 : Cert := (.split 12 1 l254 (.split 12 3 d3377 (.split 12 4 d3390 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d3433 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d3435 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d3433 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d3436 : Cert := (.split 11 1 d3400 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d3435 (.dead 11)))))))))))))
noncomputable def d3477 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d3479 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d3477 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d3480 : Cert := (.split 11 1 l431 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d3479 (.dead 11)))))))))))))
noncomputable def d3483 : Cert := (.split 10 0 l388 (.split 10 1 d3436 (.split 10 3 l389 (.split 10 4 l390 (.split 10 5 l391 (.split 10 6 l392 (.split 10 7 l393 (.split 10 8 l449 (.split 10 9 l450 (.split 10 12 d3480 (.split 10 13 l409 (.split 10 14 l396 (.dead 10)))))))))))))
noncomputable def d3499 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l426 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d3512 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d3522 : Cert := (.split 12 1 l254 (.split 12 3 d3499 (.split 12 4 d3512 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d3544 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l426 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d3557 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d3567 : Cert := (.split 12 1 l254 (.split 12 3 d3544 (.split 12 4 d3557 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d3569 : Cert := (.split 10 0 l388 (.split 10 1 d3522 (.split 10 3 l389 (.split 10 4 l390 (.split 10 5 l391 (.split 10 6 l392 (.split 10 7 l393 (.split 10 8 l394 (.split 10 9 l395 (.split 10 12 l431 (.split 10 13 d3567 (.split 10 14 l396 (.dead 10)))))))))))))
noncomputable def d3602 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d3604 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d3602 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d3605 : Cert := (.split 11 1 d3569 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d3604 (.dead 11)))))))))))))
noncomputable def d3606 : Cert := (.split 2 1 l374 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l365 (.split 2 9 l348 (.split 2 10 l253 (.split 2 11 d3483 (.split 2 12 l375 (.split 2 14 d3605 (.dead 2)))))))))))))
noncomputable def d3608 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l366 (.split 13 9 l352 (.split 13 10 l270 (.split 13 11 d3606 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d3611 : Cert := (.split 1 0 d3239 (.split 1 3 d3252 (.split 1 4 d3301 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d3343 (.split 1 12 d3608 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d3612 : Cert := (.split 7 0 l32 (.split 7 2 d2677 (.split 7 3 l33 (.split 7 4 l34 (.split 7 5 l35 (.split 7 6 l36 (.split 7 9 d3066 (.split 7 10 l37 (.split 7 11 l38 (.split 7 12 l39 (.split 7 13 d3226 (.split 7 14 d3611 (.dead 7)))))))))))))
noncomputable def d3634 : Cert := (.split 2 1 l374 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l70 (.split 2 9 l358 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d3647 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d3666 : Cert := (.split 0 2 l135 (.split 0 4 l458 (.split 0 5 l459 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d3677 : Cert := (.split 2 1 l374 (.split 2 3 d3666 (.split 2 4 l379 (.split 2 5 l381 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l144 (.split 2 9 l358 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d3686 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d3677 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d3696 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d3686 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d3733 : Cert := (.split 12 1 l203 (.split 12 3 l469 (.split 12 4 l470 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d3735 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l217 (.split 13 9 l218 (.split 13 10 l219 (.split 13 11 d3733 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d3738 : Cert := (.split 2 1 l374 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l192 (.split 2 9 l358 (.split 2 10 l194 (.split 2 11 d3735 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d3770 : Cert := (.split 12 1 l254 (.split 12 3 l469 (.split 12 4 l470 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d3772 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l268 (.split 13 9 l269 (.split 13 10 l270 (.split 13 11 d3770 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d3775 : Cert := (.split 2 1 l374 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l251 (.split 2 9 l358 (.split 2 10 l253 (.split 2 11 d3772 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d3778 : Cert := (.split 1 0 d3634 (.split 1 3 d3647 (.split 1 4 d3696 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d3738 (.split 1 12 d3775 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d3795 : Cert := (.split 2 1 l374 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l471 (.split 2 9 l358 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d3808 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d3827 : Cert := (.split 0 2 l135 (.split 0 4 l458 (.split 0 5 l459 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d3838 : Cert := (.split 2 1 l374 (.split 2 3 d3827 (.split 2 4 l379 (.split 2 5 l381 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l471 (.split 2 9 l358 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d3847 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d3838 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d3857 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d3847 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d3894 : Cert := (.split 12 1 l203 (.split 12 3 l469 (.split 12 4 l470 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d3896 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l472 (.split 13 9 l218 (.split 13 10 l219 (.split 13 11 d3894 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d3899 : Cert := (.split 2 1 l374 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l471 (.split 2 9 l358 (.split 2 10 l194 (.split 2 11 d3896 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d3931 : Cert := (.split 12 1 l254 (.split 12 3 l469 (.split 12 4 l470 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d3933 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l472 (.split 13 9 l269 (.split 13 10 l270 (.split 13 11 d3931 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d3936 : Cert := (.split 2 1 l374 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l471 (.split 2 9 l358 (.split 2 10 l253 (.split 2 11 d3933 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d3939 : Cert := (.split 1 0 d3795 (.split 1 3 d3808 (.split 1 4 d3857 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d3899 (.split 1 12 d3936 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d3955 : Cert := (.split 2 1 l374 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l364 (.split 2 9 l358 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d3968 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d3987 : Cert := (.split 0 2 l135 (.split 0 4 l458 (.split 0 5 l459 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d3998 : Cert := (.split 2 1 l374 (.split 2 3 d3987 (.split 2 4 l379 (.split 2 5 l381 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l364 (.split 2 9 l358 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d4007 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d3998 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d4017 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d4007 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d4054 : Cert := (.split 12 1 l203 (.split 12 3 l469 (.split 12 4 l470 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d4056 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l217 (.split 13 9 l218 (.split 13 10 l219 (.split 13 11 d4054 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d4059 : Cert := (.split 2 1 l374 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l364 (.split 2 9 l358 (.split 2 10 l194 (.split 2 11 d4056 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d4091 : Cert := (.split 12 1 l254 (.split 12 3 l469 (.split 12 4 l470 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4093 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l268 (.split 13 9 l269 (.split 13 10 l270 (.split 13 11 d4091 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d4096 : Cert := (.split 2 1 l374 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l364 (.split 2 9 l358 (.split 2 10 l253 (.split 2 11 d4093 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d4099 : Cert := (.split 1 0 d3955 (.split 1 3 d3968 (.split 1 4 d4017 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d4059 (.split 1 12 d4096 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d4112 : Cert := (.split 2 1 l374 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l365 (.split 2 9 l358 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d4125 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d4144 : Cert := (.split 0 2 l135 (.split 0 4 l458 (.split 0 5 l459 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d4155 : Cert := (.split 2 1 l374 (.split 2 3 d4144 (.split 2 4 l379 (.split 2 5 l381 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l365 (.split 2 9 l358 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d4164 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d4155 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d4174 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d4164 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d4211 : Cert := (.split 12 1 l203 (.split 12 3 l469 (.split 12 4 l470 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d4213 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l366 (.split 13 9 l352 (.split 13 10 l219 (.split 13 11 d4211 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d4216 : Cert := (.split 2 1 l374 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l365 (.split 2 9 l358 (.split 2 10 l194 (.split 2 11 d4213 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d4248 : Cert := (.split 12 1 l254 (.split 12 3 l469 (.split 12 4 l470 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4250 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l366 (.split 13 9 l352 (.split 13 10 l270 (.split 13 11 d4248 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d4253 : Cert := (.split 2 1 l374 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l365 (.split 2 9 l358 (.split 2 10 l253 (.split 2 11 d4250 (.split 2 12 l375 (.split 2 14 l457 (.dead 2)))))))))))))
noncomputable def d4256 : Cert := (.split 1 0 d4112 (.split 1 3 d4125 (.split 1 4 d4174 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d4216 (.split 1 12 d4253 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d4257 : Cert := (.split 7 0 l32 (.split 7 2 d3778 (.split 7 3 l33 (.split 7 4 l34 (.split 7 5 l35 (.split 7 6 l36 (.split 7 9 d3939 (.split 7 10 l37 (.split 7 11 l38 (.split 7 12 l39 (.split 7 13 d4099 (.split 7 14 d4256 (.dead 7)))))))))))))
noncomputable def d4271 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l75 (.split 13 4 l76 (.split 13 5 l77 (.split 13 6 l78 (.split 13 7 l324 (.split 13 8 l80 (.split 13 9 l370 (.split 13 10 l82 (.split 13 11 l83 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d4284 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d4306 : Cert := (.split 6 0 l25 (.split 6 1 l434 (.split 6 3 l26 (.split 6 4 l27 (.split 6 5 l28 (.split 6 8 (.leaf [1,4,6,8,9] [10,2,0,3,5,7] 0 1) (.split 6 9 l436 (.split 6 10 l29 (.split 6 11 l30 (.split 6 12 l31 (.split 6 13 l437 (.split 6 14 l438 (.dead 6)))))))))))))
noncomputable def d4314 : Cert := (.split 5 0 l19 (.split 5 2 l180 (.split 5 3 l20 (.split 5 4 l21 (.split 5 7 d4306 (.split 5 8 l181 (.split 5 9 l182 (.split 5 10 l22 (.split 5 11 l23 (.split 5 12 l24 (.split 5 13 l183 (.split 5 14 l184 (.dead 5)))))))))))))
noncomputable def d4323 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d4314 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d4333 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d4323 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d4370 : Cert := (.split 12 1 l203 (.split 12 3 l399 (.split 12 4 l400 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d4373 : Cert := (.split 14 2 l221 (.split 14 3 l222 (.split 14 4 l223 (.split 14 5 l224 (.split 14 6 l225 (.split 14 7 l337 (.split 14 8 l227 (.split 14 9 l228 (.split 14 10 l229 (.split 14 11 d4370 (.split 14 12 l230 (.split 14 13 l231 (.dead 14)))))))))))))
noncomputable def d4375 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l217 (.split 13 9 l370 (.split 13 10 l219 (.split 13 11 d4373 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d4409 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l296 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d4422 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d4432 : Cert := (.split 12 1 l254 (.split 12 3 d4409 (.split 12 4 d4422 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4465 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4467 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d4465 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d4468 : Cert := (.split 11 1 d4432 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d4467 (.dead 11)))))))))))))
noncomputable def d4509 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4511 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d4509 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d4512 : Cert := (.split 11 1 l431 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d4511 (.dead 11)))))))))))))
noncomputable def d4515 : Cert := (.split 10 0 l388 (.split 10 1 d4468 (.split 10 3 l389 (.split 10 4 l390 (.split 10 5 l391 (.split 10 6 l392 (.split 10 7 l393 (.split 10 8 l449 (.split 10 9 l450 (.split 10 12 d4512 (.split 10 13 l409 (.split 10 14 l466 (.dead 10)))))))))))))
noncomputable def d4531 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l426 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d4544 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d4554 : Cert := (.split 12 1 l254 (.split 12 3 d4531 (.split 12 4 d4544 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4576 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l426 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d4589 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d4599 : Cert := (.split 12 1 l254 (.split 12 3 d4576 (.split 12 4 d4589 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4601 : Cert := (.split 10 0 l388 (.split 10 1 d4554 (.split 10 3 l389 (.split 10 4 l390 (.split 10 5 l391 (.split 10 6 l392 (.split 10 7 l393 (.split 10 8 l394 (.split 10 9 l395 (.split 10 12 l431 (.split 10 13 d4599 (.split 10 14 l396 (.dead 10)))))))))))))
noncomputable def d4634 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4636 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d4634 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d4637 : Cert := (.split 11 1 d4601 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d4636 (.dead 11)))))))))))))
noncomputable def d4638 : Cert := (.split 2 1 l374 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l251 (.split 2 9 l367 (.split 2 10 l253 (.split 2 11 d4515 (.split 2 12 l375 (.split 2 14 d4637 (.dead 2)))))))))))))
noncomputable def d4640 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l268 (.split 13 9 l370 (.split 13 10 l270 (.split 13 11 d4638 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d4643 : Cert := (.split 1 0 d4271 (.split 1 3 d4284 (.split 1 4 d4333 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d4375 (.split 1 12 d4640 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d4660 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l75 (.split 13 4 l76 (.split 13 5 l77 (.split 13 6 l78 (.split 13 7 l324 (.split 13 8 l472 (.split 13 9 l370 (.split 13 10 l82 (.split 13 11 l83 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d4673 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d4695 : Cert := (.split 6 0 l25 (.split 6 1 l434 (.split 6 3 l26 (.split 6 4 l27 (.split 6 5 l28 (.split 6 8 (.leaf [1,4,6,8,14] [10,2,0,3,5,7,9] 0 1) (.split 6 9 l436 (.split 6 10 l29 (.split 6 11 l30 (.split 6 12 l31 (.split 6 13 l437 (.split 6 14 l438 (.dead 6)))))))))))))
noncomputable def d4703 : Cert := (.split 5 0 l19 (.split 5 2 l180 (.split 5 3 l20 (.split 5 4 l21 (.split 5 7 d4695 (.split 5 8 l181 (.split 5 9 l182 (.split 5 10 l22 (.split 5 11 l23 (.split 5 12 l24 (.split 5 13 l183 (.split 5 14 l184 (.dead 5)))))))))))))
noncomputable def d4712 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d4703 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d4722 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d4712 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d4759 : Cert := (.split 12 1 l203 (.split 12 3 l399 (.split 12 4 l400 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d4762 : Cert := (.split 14 2 l221 (.split 14 3 l222 (.split 14 4 l223 (.split 14 5 l224 (.split 14 6 l225 (.split 14 7 l337 (.split 14 8 l227 (.split 14 9 l228 (.split 14 10 l229 (.split 14 11 d4759 (.split 14 12 l230 (.split 14 13 l231 (.dead 14)))))))))))))
noncomputable def d4764 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l472 (.split 13 9 l370 (.split 13 10 l219 (.split 13 11 d4762 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d4798 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l296 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d4811 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d4821 : Cert := (.split 12 1 l254 (.split 12 3 d4798 (.split 12 4 d4811 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4854 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4856 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d4854 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d4857 : Cert := (.split 11 1 d4821 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d4856 (.dead 11)))))))))))))
noncomputable def d4898 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4900 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d4898 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d4901 : Cert := (.split 11 1 l431 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d4900 (.dead 11)))))))))))))
noncomputable def d4904 : Cert := (.split 10 0 l388 (.split 10 1 d4857 (.split 10 3 l389 (.split 10 4 l390 (.split 10 5 l391 (.split 10 6 l392 (.split 10 7 l393 (.split 10 8 l449 (.split 10 9 l450 (.split 10 12 d4901 (.split 10 13 l409 (.split 10 14 l466 (.dead 10)))))))))))))
noncomputable def d4920 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l426 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d4933 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d4943 : Cert := (.split 12 1 l254 (.split 12 3 d4920 (.split 12 4 d4933 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4965 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l426 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d4978 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d4988 : Cert := (.split 12 1 l254 (.split 12 3 d4965 (.split 12 4 d4978 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d4990 : Cert := (.split 10 0 l388 (.split 10 1 d4943 (.split 10 3 l389 (.split 10 4 l390 (.split 10 5 l391 (.split 10 6 l392 (.split 10 7 l393 (.split 10 8 l394 (.split 10 9 l395 (.split 10 12 l431 (.split 10 13 d4988 (.split 10 14 l396 (.dead 10)))))))))))))
noncomputable def d5023 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d5025 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d5023 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d5026 : Cert := (.split 11 1 d4990 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d5025 (.dead 11)))))))))))))
noncomputable def d5027 : Cert := (.split 2 1 l374 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l471 (.split 2 9 l367 (.split 2 10 l253 (.split 2 11 d4904 (.split 2 12 l375 (.split 2 14 d5026 (.dead 2)))))))))))))
noncomputable def d5029 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l472 (.split 13 9 l370 (.split 13 10 l270 (.split 13 11 d5027 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d5032 : Cert := (.split 1 0 d4660 (.split 1 3 d4673 (.split 1 4 d4722 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d4764 (.split 1 12 d5029 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d5048 : Cert := (.split 2 1 l374 (.split 2 3 l65 (.split 2 4 l66 (.split 2 5 l67 (.split 2 6 l68 (.split 2 7 l323 (.split 2 8 l364 (.split 2 9 l367 (.split 2 10 l72 (.split 2 11 l73 (.split 2 12 l375 (.split 2 14 l440 (.dead 2)))))))))))))
noncomputable def d5061 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d5080 : Cert := (.split 0 2 l135 (.split 0 4 l441 (.split 0 5 l442 (.split 0 6 l136 (.split 0 7 l330 (.split 0 8 l138 (.split 0 9 l139 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l140 (.split 0 14 l141 (.dead 0)))))))))))))
noncomputable def d5091 : Cert := (.split 2 1 l374 (.split 2 3 d5080 (.split 2 4 l379 (.split 2 5 l381 (.split 2 6 l142 (.split 2 7 l331 (.split 2 8 l364 (.split 2 9 l367 (.split 2 10 l146 (.split 2 11 l147 (.split 2 12 l375 (.split 2 14 l440 (.dead 2)))))))))))))
noncomputable def d5100 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d5091 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d5110 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d5100 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d5147 : Cert := (.split 12 1 l203 (.split 12 3 l454 (.split 12 4 l455 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d5149 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l217 (.split 13 9 l370 (.split 13 10 l219 (.split 13 11 d5147 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d5152 : Cert := (.split 2 1 l374 (.split 2 3 l187 (.split 2 4 l188 (.split 2 5 l189 (.split 2 6 l190 (.split 2 7 l335 (.split 2 8 l364 (.split 2 9 l367 (.split 2 10 l194 (.split 2 11 d5149 (.split 2 12 l375 (.split 2 14 l440 (.dead 2)))))))))))))
noncomputable def d5184 : Cert := (.split 12 1 l254 (.split 12 3 l454 (.split 12 4 l455 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d5186 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l268 (.split 13 9 l370 (.split 13 10 l270 (.split 13 11 d5184 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d5189 : Cert := (.split 2 1 l374 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l364 (.split 2 9 l367 (.split 2 10 l253 (.split 2 11 d5186 (.split 2 12 l375 (.split 2 14 l440 (.dead 2)))))))))))))
noncomputable def d5192 : Cert := (.split 1 0 d5048 (.split 1 3 d5061 (.split 1 4 d5110 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d5152 (.split 1 12 d5189 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d5205 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l75 (.split 13 4 l76 (.split 13 5 l77 (.split 13 6 l78 (.split 13 7 l324 (.split 13 8 l366 (.split 13 9 l370 (.split 13 10 l82 (.split 13 11 l83 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d5218 : Cert := (.split 0 2 l97 (.split 0 4 l98 (.split 0 5 l99 (.split 0 6 l100 (.split 0 7 l326 (.split 0 8 l102 (.split 0 9 l103 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d5240 : Cert := (.split 6 0 l25 (.split 6 1 l434 (.split 6 3 l26 (.split 6 4 l27 (.split 6 5 l28 (.split 6 8 (.leaf [1,4,6,8,9] [10,2,0,3,5,7,14] 0 2) (.split 6 9 l436 (.split 6 10 l29 (.split 6 11 l30 (.split 6 12 l31 (.split 6 13 l437 (.split 6 14 l438 (.dead 6)))))))))))))
noncomputable def d5248 : Cert := (.split 5 0 l19 (.split 5 2 l180 (.split 5 3 l20 (.split 5 4 l21 (.split 5 7 d5240 (.split 5 8 l181 (.split 5 9 l182 (.split 5 10 l22 (.split 5 11 l23 (.split 5 12 l24 (.split 5 13 l183 (.split 5 14 l184 (.dead 5)))))))))))))
noncomputable def d5257 : Cert := (.split 4 0 l14 (.split 4 1 l173 (.split 4 3 l15 (.split 4 6 d5248 (.split 4 7 l174 (.split 4 8 l359 (.split 4 9 l176 (.split 4 10 l16 (.split 4 11 l17 (.split 4 12 l18 (.split 4 13 l177 (.split 4 14 l178 (.dead 4)))))))))))))
noncomputable def d5267 : Cert := (.split 3 0 l10 (.split 3 2 l148 (.split 3 5 d5257 (.split 3 6 l149 (.split 3 7 l332 (.split 3 8 l151 (.split 3 9 l152 (.split 3 10 l11 (.split 3 11 l12 (.split 3 12 l13 (.split 3 13 l153 (.split 3 14 l154 (.dead 3)))))))))))))
noncomputable def d5304 : Cert := (.split 12 1 l203 (.split 12 3 l399 (.split 12 4 l400 (.split 12 5 l204 (.split 12 6 l205 (.split 12 7 l206 (.split 12 8 l361 (.split 12 9 l208 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l209 (.split 12 14 l210 (.dead 12)))))))))))))
noncomputable def d5307 : Cert := (.split 14 2 l221 (.split 14 3 l222 (.split 14 4 l223 (.split 14 5 l224 (.split 14 6 l225 (.split 14 7 l337 (.split 14 8 l227 (.split 14 9 l228 (.split 14 10 l229 (.split 14 11 d5304 (.split 14 12 l230 (.split 14 13 l231 (.dead 14)))))))))))))
noncomputable def d5309 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l212 (.split 13 4 l213 (.split 13 5 l214 (.split 13 6 l215 (.split 13 7 l336 (.split 13 8 l366 (.split 13 9 l370 (.split 13 10 l219 (.split 13 11 d5307 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d5343 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l296 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d5356 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d5366 : Cert := (.split 12 1 l254 (.split 12 3 d5343 (.split 12 4 d5356 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d5399 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d5401 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d5399 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d5402 : Cert := (.split 11 1 d5366 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d5401 (.dead 11)))))))))))))
noncomputable def d5443 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d5445 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d5443 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d5446 : Cert := (.split 11 1 l431 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d5445 (.dead 11)))))))))))))
noncomputable def d5449 : Cert := (.split 10 0 l388 (.split 10 1 d5402 (.split 10 3 l389 (.split 10 4 l390 (.split 10 5 l391 (.split 10 6 l392 (.split 10 7 l393 (.split 10 8 l449 (.split 10 9 l450 (.split 10 12 d5446 (.split 10 13 l409 (.split 10 14 l466 (.dead 10)))))))))))))
noncomputable def d5465 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l426 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d5478 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d5488 : Cert := (.split 12 1 l254 (.split 12 3 d5465 (.split 12 4 d5478 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d5510 : Cert := (.split 0 2 l289 (.split 0 4 l290 (.split 0 5 l291 (.split 0 6 l292 (.split 0 7 l342 (.split 0 8 l294 (.split 0 9 l295 (.split 0 10 l0 (.split 0 11 l1 (.split 0 12 l2 (.split 0 13 l426 (.split 0 14 l297 (.dead 0)))))))))))))
noncomputable def d5523 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l400 (.split 14 12 l418 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d5533 : Cert := (.split 12 1 l254 (.split 12 3 d5510 (.split 12 4 d5523 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d5535 : Cert := (.split 10 0 l388 (.split 10 1 d5488 (.split 10 3 l389 (.split 10 4 l390 (.split 10 5 l391 (.split 10 6 l392 (.split 10 7 l393 (.split 10 8 l394 (.split 10 9 l395 (.split 10 12 l431 (.split 10 13 d5533 (.split 10 14 l396 (.dead 10)))))))))))))
noncomputable def d5568 : Cert := (.split 12 1 l254 (.split 12 3 l414 (.split 12 4 l418 (.split 12 5 l255 (.split 12 6 l256 (.split 12 7 l257 (.split 12 8 l362 (.split 12 9 l259 (.split 12 10 l60 (.split 12 11 l61 (.split 12 13 l260 (.split 12 14 l261 (.dead 12)))))))))))))
noncomputable def d5570 : Cert := (.split 14 2 l271 (.split 14 3 l272 (.split 14 4 l273 (.split 14 5 l274 (.split 14 6 l275 (.split 14 7 l340 (.split 14 8 l277 (.split 14 9 l278 (.split 14 10 l279 (.split 14 11 l419 (.split 14 12 d5568 (.split 14 13 l280 (.dead 14)))))))))))))
noncomputable def d5571 : Cert := (.split 11 1 d5535 (.split 11 2 l401 (.split 11 3 l402 (.split 11 4 l403 (.split 11 5 l404 (.split 11 6 l405 (.split 11 7 l439 (.split 11 8 l407 (.split 11 9 l408 (.split 11 10 l59 (.split 11 13 l320 (.split 11 14 d5570 (.dead 11)))))))))))))
noncomputable def d5572 : Cert := (.split 2 1 l374 (.split 2 3 l246 (.split 2 4 l247 (.split 2 5 l248 (.split 2 6 l249 (.split 2 7 l338 (.split 2 8 l365 (.split 2 9 l367 (.split 2 10 l253 (.split 2 11 d5449 (.split 2 12 l375 (.split 2 14 d5571 (.dead 2)))))))))))))
noncomputable def d5574 : Cert := (.split 13 1 l376 (.split 13 2 l377 (.split 13 3 l263 (.split 13 4 l264 (.split 13 5 l265 (.split 13 6 l266 (.split 13 7 l339 (.split 13 8 l366 (.split 13 9 l370 (.split 13 10 l270 (.split 13 11 d5572 (.split 13 12 l378 (.dead 13)))))))))))))
noncomputable def d5577 : Cert := (.split 1 0 d5205 (.split 1 3 d5218 (.split 1 4 d5267 (.split 1 5 l3 (.split 1 6 l4 (.split 1 7 l5 (.split 1 8 l6 (.split 1 9 l7 (.split 1 11 d5309 (.split 1 12 d5574 (.split 1 13 l8 (.split 1 14 l9 (.dead 1)))))))))))))
noncomputable def d5578 : Cert := (.split 7 0 l32 (.split 7 2 d4643 (.split 7 3 l33 (.split 7 4 l34 (.split 7 5 l35 (.split 7 6 l36 (.split 7 9 d5032 (.split 7 10 l37 (.split 7 11 l38 (.split 7 12 l39 (.split 7 13 d5192 (.split 7 14 d5577 (.dead 7)))))))))))))
noncomputable def d5579 : Cert := (.split 8 0 l40 (.split 8 1 d3612 (.split 8 3 l41 (.split 8 4 l42 (.split 8 5 l43 (.split 8 6 l44 (.split 8 7 l45 (.split 8 10 l46 (.split 8 11 l47 (.split 8 12 l48 (.split 8 13 d4257 (.split 8 14 d5578 (.dead 8)))))))))))))
noncomputable def d5580 : Cert := (.split 9 0 (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8,9] 0 2) (.split 9 3 (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8,9] 0 3) (.split 9 4 (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8,9] 0 4) (.split 9 5 (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8,9] 0 5) (.split 9 6 (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8,9] 0 6) (.split 9 7 (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8,9] 0 7) (.split 9 8 (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8,9] 0 8) (.split 9 10 (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8,9] 0 0) (.split 9 11 (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8,9] 0 1) (.split 9 12 (.leaf [1,2,13,14] [10,11,0,3,4,5,6,7,8,9,12] 0 2) (.split 9 13 d2290 (.split 9 14 d5579 (.dead 9)))))))))))))
noncomputable def cert : Cert := d5580

set_option maxRecDepth 100000 in
theorem ok : chkTop 15 NN 1 10 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30151_aux

theorem PEqualNP.Outside.L_lib_30151 : let N : List (List ℕ) := [[1, 3], [2, 10], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [0, 2], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30151_aux.sound 15 PEqualNP.Outside.L_lib_30151_aux.NN 1 10 PEqualNP.Outside.L_lib_30151_aux.arcs PEqualNP.Outside.L_lib_30151_aux.cert (by decide) PEqualNP.Outside.L_lib_30151_aux.ok
