import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29782_aux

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

def NN : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6], [0, 1]]

def arcs : List ℕ := [7,8,34,42,67,75,100,101,133,140,166,173,192,206,225,232,233,257,258,265,289,290,322,323,355,356,389,390,416,422,448,449]

noncomputable def l0 : Cert := (.leaf [6,14,1,4,12] [11,3,5,13,0,8,2] 0 1)
noncomputable def l1 : Cert := (.leaf [6,14,1] [11,3,5,13,0,8,2] 0 1)
noncomputable def l2 : Cert := (.leaf [6,14,1,7] [11,3,5,13,0,8,2] 2 1)
noncomputable def l3 : Cert := (.leaf [6,14,1,8] [11,3,5,13,0,7,9,2] 2 1)
noncomputable def l4 : Cert := (.leaf [6,14,1,9] [11,3,5,13,0,8,2] 2 1)
noncomputable def l5 : Cert := (.leaf [6,14,1,12] [11,3,5,13,0,8,2] 0 1)
noncomputable def l6 : Cert := (.leaf [6,14,1] [11,3,5,13,0,8,2] 1 1)
noncomputable def l15 : Cert := (.leaf [6,14,1,10,3,5] [11,4,0,8,2] 0 0)
noncomputable def l16 : Cert := (.leaf [6,14,1,10,3,5] [11,4,2] 0 0)
noncomputable def l17 : Cert := (.leaf [6,14,1,10,3,5] [11,4,7,8,2] 0 0)
noncomputable def l18 : Cert := (.leaf [6,14,1,10,3,5] [11,4,8,2] 0 0)
noncomputable def l19 : Cert := (.leaf [6,14,1,10,3,5] [11,4,9,2] 0 0)
noncomputable def l20 : Cert := (.leaf [6,0,8,2,3,5] [11,4] 0 0)
noncomputable def l21 : Cert := (.leaf [6,14,1,10,3,5] [11,4,13,0,8,2] 0 0)
noncomputable def l22 : Cert := (.leaf [6,4,12] [11,3,5,13,0,8,2] 0 1)
noncomputable def l23 : Cert := (.leaf [6,12] [11,3,5,13,0,8,2] 0 1)
noncomputable def l24 : Cert := (.leaf [6,14,1,10] [11,3,5,13,0,8,2] 2 1)
noncomputable def l25 : Cert := (.leaf [6,14,1,10,4,12] [11,3,5,13,0,8,2] 0 1)
noncomputable def l26 : Cert := (.leaf [6,14,1,10] [11,3,5,13,0,8,2] 0 1)
noncomputable def l27 : Cert := (.leaf [6,14,1,10,7] [11,3,5,13,0,8,2] 2 1)
noncomputable def l28 : Cert := (.leaf [6,14,1,10,8] [11,3,5,13,0,7,9,2] 2 1)
noncomputable def l29 : Cert := (.leaf [6,14,1,10,9] [11,3,5,13,0,8,2] 2 1)
noncomputable def l30 : Cert := (.leaf [6,14,1,10,12] [11,3,5,13,0,8,2] 0 1)
noncomputable def l31 : Cert := (.leaf [6,14,1,10] [11,3,5,13,0,8,2] 1 1)
noncomputable def l39 : Cert := (.leaf [6,14,1,10,3,5] [11,4,12,0,8,2] 0 0)
noncomputable def l40 : Cert := (.leaf [6,14,1,10,3,5] [11,4,12,2] 0 0)
noncomputable def l41 : Cert := (.leaf [6,0,8,2,3,5] [11,4,12] 0 1)
noncomputable def l42 : Cert := (.leaf [6,14,1,10,3,5] [11,4,12,7,8,2] 0 0)
noncomputable def l43 : Cert := (.leaf [6,14,1,10,3,5] [11,4,12,8,2] 0 0)
noncomputable def l44 : Cert := (.leaf [6,14,1,10,3,5] [11,4,12,9,2] 0 0)
noncomputable def l45 : Cert := (.leaf [6,0,8,2,3,5] [11,4,12] 0 0)
noncomputable def l46 : Cert := (.leaf [6,14,1,10,3,5] [11,4,12,13,0,8,2] 0 0)
noncomputable def l47 : Cert := (.leaf [6,14,4,12] [11,3,5,13,0,8,2] 0 1)
noncomputable def l48 : Cert := (.leaf [6,14] [11,3,5,13,0,8,2] 0 1)
noncomputable def l49 : Cert := (.leaf [6,14,12] [11,3,5,13,0,8,2] 0 1)
noncomputable def l63 : Cert := (.leaf [6,0,7,1,10,3] [11,4,5,13,2] 1 0)
noncomputable def l64 : Cert := (.leaf [6,0,8,2,3] [11,4,5,13] 1 1)
noncomputable def l65 : Cert := (.leaf [6,0,8,2,3] [11,4,5,13] 1 2)
noncomputable def l66 : Cert := (.leaf [6,0,8,1,10,3] [11,4,5,13,7,9,2] 1 0)
noncomputable def l67 : Cert := (.leaf [6,0,7,1,10,3] [11,4,5,13,8,2] 1 0)
noncomputable def l68 : Cert := (.leaf [6,0,7,1,10,3] [11,4,5,13,9,2] 1 0)
noncomputable def l69 : Cert := (.leaf [6,0,8,2,3] [11,4,5,13] 1 0)
noncomputable def l70 : Cert := (.leaf [6,0,8,2,3] [11,4,5,13,12] 1 2)
noncomputable def l71 : Cert := (.leaf [6,14,5] [11,3,0,8,2] 0 1)
noncomputable def l72 : Cert := (.leaf [6,14,13] [11,3,0,8,2] 0 1)
noncomputable def l75 : Cert := (.leaf [6,0,7,1,10] [11,3,4,12] 1 1)
noncomputable def l76 : Cert := (.leaf [6,0,7,1,10] [11,3,5,13] 1 1)
noncomputable def l88 : Cert := (.leaf [6,0,8,2] [11,3,4,12,1,10] 1 1)
noncomputable def l89 : Cert := (.leaf [6,0,8,2,5] [11,3,4,12,1,10] 0 1)
noncomputable def l90 : Cert := (.leaf [6,0,8,2] [11,3,4,12,1,10] 0 1)
noncomputable def l91 : Cert := (.leaf [6,0,7,8,2] [11,3,4,12,1,10] 2 1)
noncomputable def l92 : Cert := (.leaf [6,0,8,2] [11,3,4,12,1,10] 2 1)
noncomputable def l93 : Cert := (.leaf [6,0,7,9,2] [11,3,4,12,1,10] 3 1)
noncomputable def l94 : Cert := (.leaf [6,0,8,2,13] [11,3,4,12,1,10] 1 1)
noncomputable def l95 : Cert := (.leaf [6,0,8,2,14] [11,3,4,12,1,10] 1 1)
noncomputable def l102 : Cert := (.leaf [6,0,7,9] [11,4,12,1,2] 1 0)
noncomputable def l103 : Cert := (.leaf [6,0,7,9,3] [11,4,12,1,2] 1 0)
noncomputable def l104 : Cert := (.leaf [6,0,7,9,5] [11,4,12,1,2] 0 0)
noncomputable def l105 : Cert := (.leaf [6,0,7,9] [11,4,12,1,2] 0 0)
noncomputable def l106 : Cert := (.leaf [6,0,7,9] [11,4,12,1,2] 2 0)
noncomputable def l107 : Cert := (.leaf [6,0,8,9] [11,4,12,1,2] 2 0)
noncomputable def l108 : Cert := (.leaf [6,0,7,9,10] [11,4,12,1,2] 1 0)
noncomputable def l109 : Cert := (.leaf [6,0,7,9,13] [11,4,12,1,2] 1 0)
noncomputable def l110 : Cert := (.leaf [6,0,7,9,14] [11,4,12,1,2] 1 0)
noncomputable def l112 : Cert := (.leaf [6,14,3,5] [11,4,12,1,2] 0 0)
noncomputable def l116 : Cert := (.leaf [6,14,10,3,5] [11,4,12,1,2] 0 0)
noncomputable def l123 : Cert := (.leaf [6,0,8,2,4,12] [11,3,5,13,1,10] 0 1)
noncomputable def l124 : Cert := (.leaf [6,0,8,2,12] [11,3,5,13,1,10] 0 1)
noncomputable def l125 : Cert := (.leaf [6,0,7,9,4,12] [11,3,5,13,1,2] 0 1)
noncomputable def l126 : Cert := (.leaf [6,0,7,9,12] [11,3,5,13,1,2] 0 1)
noncomputable def l127 : Cert := (.leaf [6,14,1,2] [11,3,0,7,9] 2 0)
noncomputable def l135 : Cert := (.leaf [6,0,8,2,5] [11,3,4,12,14,1,10] 0 1)
noncomputable def l150 : Cert := (.leaf [6,0,7,9,5] [11,4,12,14,1,2] 0 0)
noncomputable def l229 : Cert := (.leaf [6,0,7,9,5] [11,3,4,12,10] 0 1)
noncomputable def l263 : Cert := (.leaf [6,0,8,2] [11,3,4,12] 1 1)
noncomputable def l265 : Cert := (.leaf [6,0,8,2,5] [11,3,4,12] 0 1)
noncomputable def l269 : Cert := (.leaf [6,0,7,9,2] [11,3,4,12] 3 1)
noncomputable def l271 : Cert := (.leaf [6,0,8,2,13] [11,3,4,12] 1 1)
noncomputable def l274 : Cert := (.leaf [6,0,7,9,5] [11,3,4,12] 0 1)
noncomputable def l398 : Cert := (.leaf [6,14,1,5] [11,3,13,0,8,2] 0 1)
noncomputable def l399 : Cert := (.leaf [6,14,1,10,3,13] [11,4,5,0,8,2] 0 0)
noncomputable def l400 : Cert := (.leaf [6,14,1,10,3,13] [11,4,5,2] 0 0)
noncomputable def l401 : Cert := (.leaf [6,0,8,2,3,13] [11,4,5] 1 1)
noncomputable def l402 : Cert := (.leaf [6,14,1,10,3,13] [11,4,5,7,8,2] 0 0)
noncomputable def l403 : Cert := (.leaf [6,14,1,10,3,13] [11,4,5,8,2] 0 0)
noncomputable def l404 : Cert := (.leaf [6,14,1,10,3,13] [11,4,5,9,2] 0 0)
noncomputable def l405 : Cert := (.leaf [6,0,8,2,3,13] [11,4,5] 1 0)
noncomputable def l406 : Cert := (.leaf [6,0,8,2,3,13] [11,4,5,12] 1 2)
noncomputable def l407 : Cert := (.leaf [6,5] [11,3,13,0,8,2] 0 1)
noncomputable def l409 : Cert := (.leaf [6,14,5] [11,3,13,0,8,2] 0 1)
noncomputable def l410 : Cert := (.leaf [6,0,7,1,10] [11,3,13,2] 1 1)
noncomputable def l411 : Cert := (.leaf [6,0,7,1,10] [11,4,5,13] 1 1)
noncomputable def l412 : Cert := (.leaf [6,0,7,1,10] [11,3,5,13] 1 2)
noncomputable def l413 : Cert := (.leaf [6,0,8,1,10] [11,3,13,7,9,2] 1 1)
noncomputable def l414 : Cert := (.leaf [6,0,7,1,10] [11,3,13,8,2] 1 1)
noncomputable def l415 : Cert := (.leaf [6,0,7,1,10] [11,3,13,9,2] 1 1)
noncomputable def l416 : Cert := (.leaf [6,0,7,1,10] [11,3,13] 1 0)
noncomputable def l417 : Cert := (.leaf [6,0,7,1,10] [11,3,5,13,12] 1 2)
noncomputable def l426 : Cert := (.leaf [6,0,8,2] [11,3,5,1,10] 1 1)
noncomputable def l427 : Cert := (.leaf [6,0,8,2,4,12] [11,3,5,1,10] 0 1)
noncomputable def l428 : Cert := (.leaf [6,0,8,2] [11,3,5,1,10] 0 1)
noncomputable def l429 : Cert := (.leaf [6,0,7,8,2] [11,3,5,1,10] 2 1)
noncomputable def l430 : Cert := (.leaf [6,0,8,2] [11,3,5,1,10] 2 1)
noncomputable def l431 : Cert := (.leaf [6,0,7,9,2] [11,3,5,1,10] 3 1)
noncomputable def l432 : Cert := (.leaf [6,0,8,2,12] [11,3,5,1,10] 0 1)
noncomputable def l433 : Cert := (.leaf [6,0,8,2,13] [11,3,5,1,10] 1 1)
noncomputable def l434 : Cert := (.leaf [6,0,8,2,14] [11,3,5,1,10] 1 1)
noncomputable def l442 : Cert := (.leaf [6,0,7,9] [11,3,5,1,2] 1 1)
noncomputable def l443 : Cert := (.leaf [6,0,7,9,3,13] [11,4,5,1,2] 1 0)
noncomputable def l444 : Cert := (.leaf [6,0,7,9,4,12] [11,3,5,1,2] 0 1)
noncomputable def l445 : Cert := (.leaf [6,0,7,9] [11,3,5,1,2] 0 1)
noncomputable def l446 : Cert := (.leaf [6,0,7,9] [11,3,5,1,2] 2 1)
noncomputable def l447 : Cert := (.leaf [6,0,8,9] [11,3,5,1,2] 2 1)
noncomputable def l448 : Cert := (.leaf [6,0,7,9,10] [11,3,5,1,2] 1 1)
noncomputable def l449 : Cert := (.leaf [6,0,7,9,12] [11,3,5,1,2] 0 1)
noncomputable def l450 : Cert := (.leaf [6,0,7,9,13] [11,3,5,1,2] 1 1)
noncomputable def l451 : Cert := (.leaf [6,0,7,9,14] [11,3,5,1,2] 1 1)
noncomputable def l461 : Cert := (.leaf [6,0,7,1,10] [11,4,12,14] 1 0)
noncomputable def l478 : Cert := (.leaf [6,14,1,2] [11,3,13,0,7,9] 2 0)
noncomputable def l480 : Cert := (.leaf [6,14,1,2,10] [11,3,13,0,7,9] 3 0)
noncomputable def l510 : Cert := (.leaf [6,0,7,9] [11,3,5,10] 1 1)
noncomputable def l511 : Cert := (.leaf [6,0,7,9,3,13] [11,4,5,10,2] 1 0)
noncomputable def l512 : Cert := (.leaf [6,0,7,9,4,12] [11,3,5,10] 0 1)
noncomputable def l514 : Cert := (.leaf [6,0,7,9] [11,3,5,10] 0 1)
noncomputable def l515 : Cert := (.leaf [6,0,7,9] [11,3,5,10] 2 1)
noncomputable def l516 : Cert := (.leaf [6,0,8,9] [11,3,5,10] 2 1)
noncomputable def l519 : Cert := (.leaf [6,0,7,9,12] [11,3,5,10] 0 1)
noncomputable def l520 : Cert := (.leaf [6,0,7,9,13] [11,3,5,10] 1 1)
noncomputable def l521 : Cert := (.leaf [6,0,7,9,14] [11,3,5,10] 1 1)
noncomputable def l534 : Cert := (.leaf [6,0,8,2,3,13] [11,4,5,14,1] 1 0)
noncomputable def l535 : Cert := (.leaf [6,0,8,2] [11,3,5,14,1,10] 1 1)
noncomputable def l536 : Cert := (.leaf [6,0,8,2,4,12] [11,3,5,14,1,10] 0 1)
noncomputable def l537 : Cert := (.leaf [6,0,8,2] [11,3,5,14,1,10] 0 1)
noncomputable def l538 : Cert := (.leaf [6,0,7,8,2] [11,3,5,14,1,10] 2 1)
noncomputable def l539 : Cert := (.leaf [6,0,8,2] [11,3,5,14,1,10] 2 1)
noncomputable def l540 : Cert := (.leaf [6,0,7,9,2] [11,3,5,14,1,10] 3 1)
noncomputable def l541 : Cert := (.leaf [6,0,8,2,12] [11,3,5,14,1,10] 0 1)
noncomputable def l542 : Cert := (.leaf [6,0,8,2,13] [11,3,5,14,1,10] 1 1)
noncomputable def l543 : Cert := (.leaf [6,1,10,3,13] [11,4,5,14,0,8,2] 0 0)
noncomputable def l545 : Cert := (.leaf [6,3,13] [11,4,5,14,1,2] 0 0)
noncomputable def l546 : Cert := (.leaf [6,7,1,10,3,13] [11,4,5,14,0,8,2] 0 0)
noncomputable def l549 : Cert := (.leaf [6,10,3,13] [11,4,5,14,1,2] 0 0)
noncomputable def l550 : Cert := (.leaf [6,13] [11,3,5,14,1,2] 0 1)
noncomputable def l551 : Cert := (.leaf [6,0,7,9] [11,3,5,14,1,2] 1 1)
noncomputable def l552 : Cert := (.leaf [6,0,7,9,3,13] [11,4,5,14,1,2] 1 0)
noncomputable def l553 : Cert := (.leaf [6,0,7,9,4,12] [11,3,5,14,1,2] 0 1)
noncomputable def l554 : Cert := (.leaf [6,0,7,9] [11,3,5,14,1,2] 0 1)
noncomputable def l555 : Cert := (.leaf [6,0,7,9] [11,3,5,14,1,2] 2 1)
noncomputable def l556 : Cert := (.leaf [6,0,8,9] [11,3,5,14,1,2] 2 1)
noncomputable def l557 : Cert := (.leaf [6,0,7,9,10] [11,3,5,14,1,2] 1 1)
noncomputable def l558 : Cert := (.leaf [6,0,7,9,12] [11,3,5,14,1,2] 0 1)
noncomputable def l559 : Cert := (.leaf [6,0,7,9,13] [11,3,5,14,1,2] 1 1)
noncomputable def l566 : Cert := (.leaf [6,0,7,1] [11,3,5,14,10] 1 1)
noncomputable def l567 : Cert := (.leaf [6,0,7,1,3,13] [11,4,5,14,10,2] 1 0)
noncomputable def l568 : Cert := (.leaf [6,0,7,1,13] [11,3,5,14,10] 1 1)
noncomputable def l572 : Cert := (.leaf [6,14,13] [11,4,1,2] 0 0)
noncomputable def l573 : Cert := (.leaf [6,14,13] [11,3,4,10] 0 1)
noncomputable def l576 : Cert := (.leaf [6,14,13] [11,4,12,1,2] 0 0)
noncomputable def l577 : Cert := (.leaf [6,14,13] [11,3,4,12,10] 0 1)
noncomputable def l578 : Cert := (.leaf [6,0,7,1,10] [11,3,13,14] 1 2)
noncomputable def l580 : Cert := (.leaf [6,14,1,2] [11,3,13,0,7,9] 1 0)
noncomputable def l581 : Cert := (.leaf [6,0,7,9,14] [11,3,13,1,2] 1 1)
noncomputable def l582 : Cert := (.leaf [6,0,7,9,14] [11,3,13,10] 1 1)
noncomputable def l634 : Cert := (.leaf [6,14,1,2,5] [11,3,13,0,7,9] 0 0)
noncomputable def l649 : Cert := (.leaf [6,14,1,10,13] [11,3,4,12] 0 1)
noncomputable def l699 : Cert := (.leaf [6,0,7,9,10,13] [11,3,5,14,1,2] 1 1)
noncomputable def l721 : Cert := (.leaf [6,0,8,2,3,5] [11,4,12,14,1,10,13] 0 4)
noncomputable def l722 : Cert := (.leaf [6,0,7,1,10,3,5] [11,4,12,14,13,2] 0 0)
noncomputable def l723 : Cert := (.leaf [6,0,8,2,3,5] [11,4,12,14,13] 0 1)
noncomputable def l724 : Cert := (.leaf [6,0,8,2,3,5] [11,4,12,14,1,10,13,7] 0 4)
noncomputable def l725 : Cert := (.leaf [6,0,7,1,10,3,5] [11,4,12,14,13,8,2] 0 0)
noncomputable def l726 : Cert := (.leaf [6,0,8,2,3,5] [11,4,12,14,1,10,13,9] 0 4)
noncomputable def l727 : Cert := (.leaf [6,0,8,2,3,5] [11,4,12,14,13,10] 0 4)
noncomputable def l728 : Cert := (.leaf [6,0,8,2,3,5] [11,4,12,14,13] 0 0)
noncomputable def l729 : Cert := (.leaf [6,0,8,2,3,5] [11,4,12,14,13] 0 2)
noncomputable def l730 : Cert := (.leaf [6,0,8,2,3,5] [11,4,12,14,13] 0 3)
noncomputable def l731 : Cert := (.leaf [6,0,7,9,14] [11,3,13] 1 1)
noncomputable def l732 : Cert := (.leaf [6,0,7,9,14] [11,3,5,13] 1 2)
noncomputable def d30 : Cert := (.split 2 0 l88 (.split 2 1 l127 (.split 2 4 l123 (.split 2 5 l89 (.split 2 6 l90 (.split 2 7 l91 (.split 2 8 l92 (.split 2 9 l93 (.split 2 10 (.leaf [6,14,1,2,10] [11,3,0,7,9] 3 0) (.split 2 12 l124 (.split 2 13 l94 (.split 2 14 l95 (.dead 2)))))))))))))
noncomputable def d34 : Cert := (.split 9 0 l102 (.split 9 3 l103 (.split 9 4 l125 (.split 9 5 l104 (.split 9 6 l105 (.split 9 7 l106 (.split 9 8 l107 (.split 9 10 l108 (.split 9 11 d30 (.split 9 12 l126 (.split 9 13 l109 (.split 9 14 l110 (.dead 9)))))))))))))
noncomputable def d46 : Cert := (.split 13 1 d34 (.split 13 2 l63 (.split 13 3 l76 (.split 13 4 l64 (.split 13 5 l65 (.split 13 7 l66 (.split 13 8 l67 (.split 13 9 l68 (.split 13 10 (.leaf [6,0,7,1] [11,3,5,13,10] 1 1) (.split 13 11 l69 (.split 13 12 l70 (.split 13 14 (.leaf [6,0,7,1] [11,3,5,13,14] 1 0) (.dead 13)))))))))))))
noncomputable def d49 : Cert := (.split 14 2 (.leaf [6,14,2,3,5] [11,4,12,1,0,7] 0 3) (.split 14 3 l112 (.split 14 4 l47 (.split 14 5 l71 (.split 14 6 l48 (.split 14 7 (.leaf [6,14,7,9,2,3,5] [11,4,12,1,0,8] 0 3) (.split 14 8 (.leaf [6,14,8,2,3,5] [11,4,12,1,0,7] 0 3) (.split 14 9 (.leaf [6,14,9,2,3,5] [11,4,12,1,0,7] 0 3) (.split 14 10 l116 (.split 14 11 d46 (.split 14 12 l49 (.split 14 13 l72 (.dead 14)))))))))))))
noncomputable def d71 : Cert := (.split 14 2 (.leaf [6,0,7,1] [11,4,12,14,2] 1 0) (.split 14 3 (.leaf [6,0,7,1] [11,3,4,12,14] 1 1) (.split 14 4 l47 (.split 14 5 l71 (.split 14 6 l48 (.split 14 7 (.leaf [6,0,8,1] [11,4,12,14,7,9,2] 1 0) (.split 14 8 (.leaf [6,0,7,1] [11,4,12,14,8,2] 1 0) (.split 14 9 (.leaf [6,0,7,1] [11,4,12,14,9,2] 1 0) (.split 14 10 (.leaf [6,0,7,1] [11,3,4,12,14,10] 1 1) (.split 14 11 (.leaf [6,0,7,1] [11,4,12,14] 1 0) (.split 14 12 l49 (.split 14 13 l72 (.dead 14)))))))))))))
noncomputable def d72 : Cert := (.split 12 0 l39 (.split 12 1 d49 (.split 12 2 l40 (.split 12 3 l75 (.split 12 4 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 (.leaf [6,0,7,1] [11,3,4,12,10] 1 1) (.split 12 11 l45 (.split 12 13 l46 (.split 12 14 d71 (.dead 12)))))))))))))
noncomputable def d96 : Cert := (.split 9 0 l102 (.split 9 3 l103 (.split 9 4 l125 (.split 9 5 l104 (.split 9 6 l105 (.split 9 7 l106 (.split 9 8 l107 (.split 9 10 l108 (.split 9 11 l127 (.split 9 12 l126 (.split 9 13 l109 (.split 9 14 l110 (.dead 9)))))))))))))
noncomputable def d107 : Cert := (.split 2 0 l88 (.split 2 1 d96 (.split 2 4 l123 (.split 2 5 l89 (.split 2 6 l90 (.split 2 7 l91 (.split 2 8 l92 (.split 2 9 l93 (.split 2 10 (.leaf [6,0,8,2,10] [11,3,4,12,1] 1 1) (.split 2 12 l124 (.split 2 13 l94 (.split 2 14 l95 (.dead 2)))))))))))))
noncomputable def d119 : Cert := (.split 13 1 d107 (.split 13 2 l63 (.split 13 3 l76 (.split 13 4 l64 (.split 13 5 l65 (.split 13 7 l66 (.split 13 8 l67 (.split 13 9 l68 (.split 13 10 (.leaf [6,0,7,1,3] [11,4,5,13,10,2] 1 0) (.split 13 11 l69 (.split 13 12 l70 (.split 13 14 (.leaf [6,0,7,1,3] [11,4,5,13,14] 1 0) (.dead 13)))))))))))))
noncomputable def d122 : Cert := (.split 14 2 (.leaf [6,14,2,3,5] [11,4,12,1,10,0,7] 0 3) (.split 14 3 l112 (.split 14 4 l47 (.split 14 5 l71 (.split 14 6 l48 (.split 14 7 (.leaf [6,14,7,9,2,3,5] [11,4,12,1,10,0,8] 0 3) (.split 14 8 (.leaf [6,14,8,2,3,5] [11,4,12,1,10,0,7] 0 3) (.split 14 9 (.leaf [6,14,9,2,3,5] [11,4,12,1,10,0,7] 0 3) (.split 14 10 l116 (.split 14 11 d119 (.split 14 12 l49 (.split 14 13 l72 (.dead 14)))))))))))))
noncomputable def d144 : Cert := (.split 14 2 (.leaf [6,0,7,1,3] [11,4,12,14,2] 1 0) (.split 14 3 (.leaf [6,0,7,1,10] [11,3,4,12,14] 1 1) (.split 14 4 l47 (.split 14 5 l71 (.split 14 6 l48 (.split 14 7 (.leaf [6,0,8,1,3] [11,4,12,14,7,9,2] 1 0) (.split 14 8 (.leaf [6,0,7,1,3] [11,4,12,14,8,2] 1 0) (.split 14 9 (.leaf [6,0,7,1,3] [11,4,12,14,9,2] 1 0) (.split 14 10 (.leaf [6,0,7,1,3] [11,4,12,14,10,2] 1 0) (.split 14 11 (.leaf [6,0,7,1,3] [11,4,12,14] 1 0) (.split 14 12 l49 (.split 14 13 l72 (.dead 14)))))))))))))
noncomputable def d145 : Cert := (.split 12 0 l39 (.split 12 1 d122 (.split 12 2 l40 (.split 12 3 l75 (.split 12 4 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 (.leaf [6,0,7,1,3] [11,4,12,10,2] 1 0) (.split 12 11 l45 (.split 12 13 l46 (.split 12 14 d144 (.dead 12)))))))))))))
noncomputable def d172 : Cert := (.split 9 0 (.leaf [6,0,7,9] [11,3,4,12,10] 1 1) (.split 9 3 (.leaf [6,0,7,9,3] [11,4,12,10,2] 1 0) (.split 9 4 (.leaf [6,14,1,2,3,5] [11,4,12,10,0,7,9] 0 1) (.split 9 5 l229 (.split 9 6 (.leaf [6,0,7,9] [11,3,4,12,10] 0 1) (.split 9 7 (.leaf [6,0,7,9] [11,3,4,12,10] 2 1) (.split 9 8 (.leaf [6,0,8,9] [11,3,4,12,10] 2 1) (.split 9 10 (.leaf [6,14,1,2,3,5] [11,4,12,10,0,7,9] 0 3) (.split 9 11 (.leaf [6,14,1,2,3,5] [11,4,12,10,0,7,9] 0 0) (.split 9 12 (.leaf [6,14,1,2,3,5] [11,4,12,10,0,7,9] 0 2) (.split 9 13 (.leaf [6,0,7,9,13] [11,3,4,12,10] 1 1) (.split 9 14 (.leaf [6,0,7,9,14] [11,3,4,12,10] 1 1) (.dead 9)))))))))))))
noncomputable def d176 : Cert := (.split 12 0 l39 (.split 12 1 (.leaf [6,0,8,2,3] [11,4,12,1] 1 0) (.split 12 2 l40 (.split 12 3 l75 (.split 12 4 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 d172 (.split 12 11 l45 (.split 12 13 l46 (.split 12 14 (.leaf [6,0,8,2,3] [11,4,12,14,1] 1 0) (.dead 12)))))))))))))
noncomputable def d180 : Cert := (.split 1 0 d72 (.split 1 3 d145 (.split 1 4 l0 (.split 1 5 (.leaf [6,14,1,5] [11,3,0,8,2] 0 1) (.split 1 6 l1 (.split 1 7 l2 (.split 1 8 l3 (.split 1 9 l4 (.split 1 11 d176 (.split 1 12 l5 (.split 1 13 (.leaf [6,14,1,13] [11,3,0,8,2] 0 1) (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d205 : Cert := (.split 2 0 l263 (.split 2 1 (.leaf [6,14,1,2] [11,3,4,12] 2 1) (.split 2 4 (.leaf [6,0,8,2,4,12] [11,3,5,13] 0 1) (.split 2 5 l265 (.split 2 6 (.leaf [6,0,8,2] [11,3,4,12] 0 1) (.split 2 7 (.leaf [6,0,7,1,2] [11,3,4,12] 2 1) (.split 2 8 (.leaf [6,0,8,2] [11,3,4,12] 2 1) (.split 2 9 l269 (.split 2 10 (.leaf [6,0,8,2,10] [11,3,4,12] 3 1) (.split 2 12 (.leaf [6,0,8,2,12] [11,3,5,13] 0 1) (.split 2 13 l271 (.split 2 14 (.leaf [6,14,1,2] [11,3,4,12] 1 1) (.dead 2)))))))))))))
noncomputable def d215 : Cert := (.split 13 1 (.leaf [6,0,8,2,3] [11,4,5,13,1,10] 1 0) (.split 13 2 l63 (.split 13 3 d205 (.split 13 4 l64 (.split 13 5 l65 (.split 13 7 l66 (.split 13 8 l67 (.split 13 9 l68 (.split 13 10 (.leaf [6,0,8,2,3] [11,4,5,13,10] 1 0) (.split 13 11 l69 (.split 13 12 l70 (.split 13 14 (.leaf [6,0,8,2,3] [11,4,5,13,14,1,10] 1 0) (.dead 13)))))))))))))
noncomputable def d224 : Cert := (.split 12 0 l39 (.split 12 1 (.leaf [6,0,8,2,3] [11,4,12,1,10] 1 0) (.split 12 2 l40 (.split 12 3 d215 (.split 12 4 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 (.leaf [6,0,8,2,3] [11,4,12,10] 1 0) (.split 12 11 l45 (.split 12 13 l46 (.split 12 14 (.leaf [6,0,8,2,3] [11,4,12,14,1,10] 1 0) (.dead 12)))))))))))))
noncomputable def d228 : Cert := (.split 10 0 d180 (.split 10 1 l24 (.split 10 4 l25 (.split 10 5 (.leaf [6,14,1,10,5] [11,3,0,8,2] 0 1) (.split 10 6 l26 (.split 10 7 l27 (.split 10 8 l28 (.split 10 9 l29 (.split 10 11 d224 (.split 10 12 l30 (.split 10 13 (.leaf [6,14,1,10,13] [11,3,0,8,2] 0 1) (.split 10 14 l31 (.dead 10)))))))))))))
noncomputable def d254 : Cert := (.split 2 0 l263 (.split 2 1 (.leaf [6,14,1,2] [11,3,5,13,0,7,9] 2 1) (.split 2 4 (.leaf [6,14,1,2,4,12] [11,3,5,13,0,7,9] 0 1) (.split 2 5 l265 (.split 2 6 (.leaf [6,14,1,2] [11,3,5,13,0,7,9] 0 1) (.split 2 7 (.leaf [6,14,1,2,7] [11,3,5,13,0,8,9] 2 1) (.split 2 8 (.leaf [6,14,1,2,8] [11,3,5,13,0,7,9] 2 1) (.split 2 9 l269 (.split 2 10 (.leaf [6,14,1,2,10] [11,3,5,13,0,7,9] 3 1) (.split 2 12 (.leaf [6,14,1,2,12] [11,3,5,13,0,7,9] 0 1) (.split 2 13 l271 (.split 2 14 (.leaf [6,14,1,2] [11,3,5,13,0,7,9] 1 1) (.dead 2)))))))))))))
noncomputable def d263 : Cert := (.split 12 0 l39 (.split 12 1 (.leaf [6,0,8,2,3] [11,4,12,1,10] 3 0) (.split 12 2 l40 (.split 12 3 d254 (.split 12 4 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 (.leaf [6,0,8,2,3] [11,4,12,10] 3 0) (.split 12 11 l45 (.split 12 13 l46 (.split 12 14 (.leaf [6,0,8,2,3] [11,4,12,14,1,10] 3 0) (.dead 12)))))))))))))
noncomputable def d274 : Cert := (.split 9 0 (.leaf [6,0,7,9] [11,3,2] 1 1) (.split 9 3 d263 (.split 9 4 (.leaf [6,14,1,2,3] [11,4,5,13,0,7,9] 3 1) (.split 9 5 (.leaf [6,0,7,9,5] [11,3,2] 0 1) (.split 9 6 (.leaf [6,0,7,9] [11,3,2] 0 1) (.split 9 7 (.leaf [6,0,7,9] [11,3,2] 2 1) (.split 9 8 (.leaf [6,0,8,9] [11,3,2] 2 1) (.split 9 10 (.leaf [6,14,1,2,3] [11,4,5,13,0,7,9,10] 3 0) (.split 9 11 (.leaf [6,14,1,2,3] [11,4,5,13,0,7,9] 3 0) (.split 9 12 (.leaf [6,0,7,9,12] [11,3,2] 0 1) (.split 9 13 (.leaf [6,0,7,9,13] [11,3,2] 1 1) (.split 9 14 (.leaf [6,0,7,9,14] [11,3,2] 1 1) (.dead 9)))))))))))))
noncomputable def d278 : Cert := (.split 10 0 (.leaf [6,0,7,1,10] [11,3,2] 1 1) (.split 10 1 l24 (.split 10 4 l25 (.split 10 5 (.leaf [6,14,1,10,5] [11,3,2] 0 1) (.split 10 6 l26 (.split 10 7 l27 (.split 10 8 l28 (.split 10 9 l29 (.split 10 11 d274 (.split 10 12 l30 (.split 10 13 (.leaf [6,14,1,10,13] [11,3,2] 0 1) (.split 10 14 l31 (.dead 10)))))))))))))
noncomputable def d296 : Cert := (.split 2 0 (.leaf [6,0,8,2] [11,3] 1 0) (.split 2 1 (.leaf [6,14,1,2] [11,3] 2 0) (.split 2 4 (.leaf [6,0,8,2,4,5] [11,3] 0 0) (.split 2 5 (.leaf [6,0,8,2,5] [11,3] 0 0) (.split 2 6 (.leaf [6,0,8,2] [11,3] 0 0) (.split 2 7 (.leaf [6,0,7,1,2] [11,3] 2 0) (.split 2 8 (.leaf [6,0,8,2] [11,3] 2 0) (.split 2 9 (.leaf [6,0,7,9,2] [11,3] 3 0) (.split 2 10 (.leaf [6,0,8,2,10] [11,3] 3 0) (.split 2 12 (.leaf [6,0,8,2,12] [11,3] 0 0) (.split 2 13 (.leaf [6,0,8,2,13] [11,3] 1 0) (.split 2 14 (.leaf [6,14,1,2] [11,3] 1 0) (.dead 2)))))))))))))
noncomputable def d323 : Cert := (.split 12 0 l39 (.split 12 1 l104 (.split 12 2 l40 (.split 12 3 l274 (.split 12 4 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 l229 (.split 12 11 l45 (.split 12 13 l46 (.split 12 14 l461 (.dead 12)))))))))))))
noncomputable def d340 : Cert := (.split 2 0 l426 (.split 2 1 (.leaf [6,1,2] [11,3,13,0,7,9] 1 0) (.split 2 4 l427 (.split 2 5 (.leaf [6,1,2,5] [11,3,13,0,7,9] 1 0) (.split 2 6 l428 (.split 2 7 l429 (.split 2 8 l430 (.split 2 9 l431 (.split 2 10 (.leaf [6,1,2,10] [11,3,13,0,7,9] 2 0) (.split 2 12 l432 (.split 2 13 l433 (.split 2 14 l434 (.dead 2)))))))))))))
noncomputable def d344 : Cert := (.split 9 0 l442 (.split 9 3 l443 (.split 9 4 l444 (.split 9 5 d323 (.split 9 6 l445 (.split 9 7 l446 (.split 9 8 l447 (.split 9 10 l448 (.split 9 11 d340 (.split 9 12 l449 (.split 9 13 l450 (.split 9 14 l451 (.dead 9)))))))))))))
noncomputable def d368 : Cert := (.split 12 0 l39 (.split 12 1 l104 (.split 12 2 l40 (.split 12 3 l274 (.split 12 4 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 l229 (.split 12 11 l45 (.split 12 13 l46 (.split 12 14 l461 (.dead 12)))))))))))))
noncomputable def d385 : Cert := (.split 2 0 l426 (.split 2 1 l478 (.split 2 4 l427 (.split 2 5 (.leaf [6,14,1,2,5] [11,3,13,0,7,9] 2 0) (.split 2 6 l428 (.split 2 7 l429 (.split 2 8 l430 (.split 2 9 l431 (.split 2 10 l480 (.split 2 12 l432 (.split 2 13 l433 (.split 2 14 l434 (.dead 2)))))))))))))
noncomputable def d389 : Cert := (.split 9 0 l442 (.split 9 3 l443 (.split 9 4 l444 (.split 9 5 d368 (.split 9 6 l445 (.split 9 7 l446 (.split 9 8 l447 (.split 9 10 l448 (.split 9 11 d385 (.split 9 12 l449 (.split 9 13 l450 (.split 9 14 l451 (.dead 9)))))))))))))
noncomputable def d392 : Cert := (.split 6 1 d344 (.split 6 2 (.leaf [6,2,3,13] [11,4,5,1,10,0,7] 0 3) (.split 6 3 (.leaf [6,3,13] [11,4,5,1,2] 0 0) (.split 6 4 l22 (.split 6 5 l407 (.split 6 7 (.leaf [6,7,9,2,3,13] [11,4,5,1,10,0,8] 0 3) (.split 6 8 (.leaf [6,8,2,3,13] [11,4,5,1,10,0,7] 0 3) (.split 6 9 (.leaf [6,9,2,3,13] [11,4,5,1,10,0,7] 0 3) (.split 6 10 (.leaf [6,10,3,13] [11,4,5,1,2] 0 0) (.split 6 11 d389 (.split 6 12 l23 (.split 6 13 (.leaf [6,13] [11,3,5,1,2] 0 1) (.dead 6)))))))))))))
noncomputable def d395 : Cert := (.split 14 2 (.leaf [6,14,2,3,13] [11,4,5,1,10,0,7] 0 3) (.split 14 3 (.leaf [6,14,3,13] [11,4,5,1,2] 0 0) (.split 14 4 l47 (.split 14 5 l409 (.split 14 6 l48 (.split 14 7 (.leaf [6,14,7,9,2,3,13] [11,4,5,1,10,0,8] 0 3) (.split 14 8 (.leaf [6,14,8,2,3,13] [11,4,5,1,10,0,7] 0 3) (.split 14 9 (.leaf [6,14,9,2,3,13] [11,4,5,1,10,0,7] 0 3) (.split 14 10 (.leaf [6,14,10,3,13] [11,4,5,1,2] 0 0) (.split 14 11 d392 (.split 14 12 l49 (.split 14 13 (.leaf [6,14,13] [11,3,5,1,2] 0 1) (.dead 14)))))))))))))
noncomputable def d414 : Cert := (.split 9 0 l510 (.split 9 3 l511 (.split 9 4 l512 (.split 9 5 (.leaf [6,14,1,2,3,13] [11,4,5,10,0,7,9] 0 2) (.split 9 6 l514 (.split 9 7 l515 (.split 9 8 l516 (.split 9 10 (.leaf [6,14,1,2,3,13] [11,4,5,10,0,7,9] 0 3) (.split 9 11 (.leaf [6,14,1,2,3,13] [11,4,5,10,0,7,9] 0 0) (.split 9 12 l519 (.split 9 13 l520 (.split 9 14 l521 (.dead 9)))))))))))))
noncomputable def d446 : Cert := (.split 1 0 l566 (.split 1 3 l567 (.split 1 4 l0 (.split 1 5 l398 (.split 1 6 l1 (.split 1 7 l2 (.split 1 8 l3 (.split 1 9 l4 (.split 1 11 l534 (.split 1 12 l5 (.split 1 13 l568 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d484 : Cert := (.split 2 0 l535 (.split 2 1 l478 (.split 2 4 l536 (.split 2 5 l135 (.split 2 6 l537 (.split 2 7 l538 (.split 2 8 l539 (.split 2 9 l540 (.split 2 10 l480 (.split 2 12 l541 (.split 2 13 l542 (.split 2 14 l580 (.dead 2)))))))))))))
noncomputable def d499 : Cert := (.split 13 1 l581 (.split 13 2 l410 (.split 13 3 l76 (.split 13 4 l411 (.split 13 5 l412 (.split 13 7 l413 (.split 13 8 l414 (.split 13 9 l415 (.split 13 10 l582 (.split 13 11 l416 (.split 13 12 l417 (.split 13 14 l578 (.dead 13)))))))))))))
noncomputable def d500 : Cert := (.split 9 0 l551 (.split 9 3 l552 (.split 9 4 l553 (.split 9 5 l150 (.split 9 6 l554 (.split 9 7 l555 (.split 9 8 l556 (.split 9 10 l557 (.split 9 11 d484 (.split 9 12 l558 (.split 9 13 l559 (.split 9 14 d499 (.dead 9)))))))))))))
noncomputable def d527 : Cert := (.split 2 0 l535 (.split 2 1 l478 (.split 2 4 l536 (.split 2 5 l135 (.split 2 6 l537 (.split 2 7 l538 (.split 2 8 l539 (.split 2 9 l540 (.split 2 10 l480 (.split 2 12 l541 (.split 2 13 l542 (.split 2 14 l580 (.dead 2)))))))))))))
noncomputable def d542 : Cert := (.split 13 1 l581 (.split 13 2 l410 (.split 13 3 l76 (.split 13 4 l411 (.split 13 5 l412 (.split 13 7 l413 (.split 13 8 l414 (.split 13 9 l415 (.split 13 10 l582 (.split 13 11 l416 (.split 13 12 l417 (.split 13 14 l578 (.dead 13)))))))))))))
noncomputable def d543 : Cert := (.split 9 0 l551 (.split 9 3 l552 (.split 9 4 l553 (.split 9 5 l150 (.split 9 6 l554 (.split 9 7 l555 (.split 9 8 l556 (.split 9 10 l557 (.split 9 11 d527 (.split 9 12 l558 (.split 9 13 l559 (.split 9 14 d542 (.dead 9)))))))))))))
noncomputable def d544 : Cert := (.split 4 0 l15 (.split 4 1 l572 (.split 4 2 l16 (.split 4 3 (.leaf [6,0,7,1,10] [11,3,4] 1 1) (.split 4 6 d500 (.split 4 7 l17 (.split 4 8 l18 (.split 4 9 l19 (.split 4 10 l573 (.split 4 11 l20 (.split 4 13 l21 (.split 4 14 d543 (.dead 4)))))))))))))
noncomputable def d545 : Cert := (.split 12 0 l39 (.split 12 1 l576 (.split 12 2 l40 (.split 12 3 l75 (.split 12 4 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 l577 (.split 12 11 l45 (.split 12 13 l46 (.split 12 14 d544 (.dead 12)))))))))))))
noncomputable def d546 : Cert := (.split 14 2 (.leaf [6,0,7,1,10] [11,3,5,14,2] 1 1) (.split 14 3 (.leaf [6,0,7,1,10] [11,3,5,14] 1 1) (.split 14 4 l47 (.split 14 5 l409 (.split 14 6 l48 (.split 14 7 (.leaf [6,0,8,1,10] [11,3,5,14,7,9,2] 1 1) (.split 14 8 (.leaf [6,0,7,1,10] [11,3,5,14,8,2] 1 1) (.split 14 9 (.leaf [6,0,7,1,10] [11,3,5,14,9,2] 1 1) (.split 14 10 d446 (.split 14 11 (.leaf [6,0,7,1,10] [11,3,5,14] 1 0) (.split 14 12 l49 (.split 14 13 d545 (.dead 14)))))))))))))
noncomputable def d549 : Cert := (.split 6 1 l543 (.split 6 2 (.leaf [6,2,3,13] [11,4,5,14,0,7,1,10] 0 4) (.split 6 3 l545 (.split 6 4 l22 (.split 6 5 l407 (.split 6 7 l546 (.split 6 8 (.leaf [6,8,2,3,13] [11,4,5,14,0,7,1,10] 0 4) (.split 6 9 (.leaf [6,9,2,3,13] [11,4,5,14,0,7,1,10] 0 4) (.split 6 10 l549 (.split 6 11 d546 (.split 6 12 l23 (.split 6 13 l550 (.dead 6)))))))))))))
noncomputable def d550 : Cert := (.split 5 0 l399 (.split 5 1 d395 (.split 5 2 l400 (.split 5 3 (.leaf [6,0,7,1,10] [11,3,5] 1 1) (.split 5 4 l401 (.split 5 7 l402 (.split 5 8 l403 (.split 5 9 l404 (.split 5 10 d414 (.split 5 11 l405 (.split 5 12 l406 (.split 5 14 d549 (.dead 5)))))))))))))
noncomputable def d576 : Cert := (.split 12 0 l39 (.split 12 1 (.leaf [6,0,8,2,3,5] [11,4,12,1,10] 0 0) (.split 12 2 l40 (.split 12 3 l265 (.split 12 4 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 (.leaf [6,0,8,2,3,5] [11,4,12,10] 0 0) (.split 12 11 l45 (.split 12 13 l46 (.split 12 14 (.leaf [6,0,8,2,3,5] [11,4,12,14,1,10] 0 0) (.dead 12)))))))))))))
noncomputable def d585 : Cert := (.split 2 0 (.leaf [6,0,8,2] [11,3,5] 1 1) (.split 2 1 (.leaf [6,14,1,2] [11,3,5] 2 1) (.split 2 4 (.leaf [6,0,8,2,4,12] [11,3,5] 0 1) (.split 2 5 d576 (.split 2 6 (.leaf [6,0,8,2] [11,3,5] 0 1) (.split 2 7 (.leaf [6,0,7,1,2] [11,3,5] 2 1) (.split 2 8 (.leaf [6,0,8,2] [11,3,5] 2 1) (.split 2 9 (.leaf [6,0,7,9,2] [11,3,5] 3 1) (.split 2 10 (.leaf [6,0,8,2,10] [11,3,5] 3 1) (.split 2 12 (.leaf [6,0,8,2,12] [11,3,5] 0 1) (.split 2 13 (.leaf [6,0,8,2,13] [11,3,5] 1 1) (.split 2 14 (.leaf [6,14,1,2] [11,3,5] 1 1) (.dead 2)))))))))))))
noncomputable def d594 : Cert := (.split 5 0 l399 (.split 5 1 (.leaf [6,0,8,2,3,13] [11,4,5,1,10] 1 0) (.split 5 2 l400 (.split 5 3 d585 (.split 5 4 l401 (.split 5 7 l402 (.split 5 8 l403 (.split 5 9 l404 (.split 5 10 (.leaf [6,0,8,2,3,13] [11,4,5,10] 1 0) (.split 5 11 l405 (.split 5 12 l406 (.split 5 14 (.leaf [6,0,8,2,3,13] [11,4,5,14,1,10] 1 0) (.dead 5)))))))))))))
noncomputable def d612 : Cert := (.split 12 0 l39 (.split 12 1 l104 (.split 12 2 l40 (.split 12 3 l649 (.split 12 4 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 l229 (.split 12 11 l45 (.split 12 13 l46 (.split 12 14 l150 (.dead 12)))))))))))))
noncomputable def d629 : Cert := (.split 2 0 l426 (.split 2 1 l478 (.split 2 4 l427 (.split 2 5 l634 (.split 2 6 l428 (.split 2 7 l429 (.split 2 8 l430 (.split 2 9 l431 (.split 2 10 l480 (.split 2 12 l432 (.split 2 13 l433 (.split 2 14 l580 (.dead 2)))))))))))))
noncomputable def d633 : Cert := (.split 9 0 l442 (.split 9 3 l443 (.split 9 4 l444 (.split 9 5 d612 (.split 9 6 l445 (.split 9 7 l446 (.split 9 8 l447 (.split 9 10 (.leaf [6,0,7,9,10,13] [11,3,5,1,2] 1 1) (.split 9 11 d629 (.split 9 12 l449 (.split 9 13 l450 (.split 9 14 l451 (.dead 9)))))))))))))
noncomputable def d668 : Cert := (.split 9 0 l510 (.split 9 3 l511 (.split 9 4 l512 (.split 9 5 l229 (.split 9 6 l514 (.split 9 7 l515 (.split 9 8 l516 (.split 9 10 (.leaf [6,14,1,2,3,5] [11,4,12,10,13,0,7,9] 0 3) (.split 9 11 (.leaf [6,14,1,2,3,5] [11,4,12,10,13,0,7,9] 0 0) (.split 9 12 l519 (.split 9 13 l520 (.split 9 14 l521 (.dead 9)))))))))))))
noncomputable def d672 : Cert := (.split 12 0 l39 (.split 12 1 (.leaf [6,0,8,2,3,5] [11,4,12,1] 0 0) (.split 12 2 l40 (.split 12 3 l649 (.split 12 4 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 d668 (.split 12 11 l45 (.split 12 13 l46 (.split 12 14 (.leaf [6,0,8,2,3,5] [11,4,12,14,1] 0 0) (.dead 12)))))))))))))
noncomputable def d676 : Cert := (.split 1 0 (.leaf [6,0,7,1] [11,3,5,10] 1 1) (.split 1 3 (.leaf [6,14,1,3,13] [11,4,5,10,2] 0 0) (.split 1 4 l0 (.split 1 5 l398 (.split 1 6 l1 (.split 1 7 l2 (.split 1 8 l3 (.split 1 9 l4 (.split 1 11 d672 (.split 1 12 l5 (.split 1 13 (.leaf [6,14,1,13] [11,3,5,10] 0 1) (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d692 : Cert := (.split 9 0 l551 (.split 9 3 l552 (.split 9 4 l553 (.split 9 5 (.leaf [6,2,3,13] [11,4,5,14,0,7,9] 0 2) (.split 9 6 l554 (.split 9 7 l555 (.split 9 8 l556 (.split 9 10 l699 (.split 9 11 (.leaf [6,2,3,13] [11,4,5,14,0,7,9] 0 0) (.split 9 12 l558 (.split 9 13 l559 (.split 9 14 (.leaf [6,2,3,13] [11,4,5,14,0,7,9] 0 3) (.dead 9)))))))))))))
noncomputable def d720 : Cert := (.split 1 0 l566 (.split 1 3 l567 (.split 1 4 l0 (.split 1 5 l398 (.split 1 6 l1 (.split 1 7 l2 (.split 1 8 l3 (.split 1 9 l4 (.split 1 11 l534 (.split 1 12 l5 (.split 1 13 l568 (.split 1 14 l6 (.dead 1)))))))))))))
noncomputable def d758 : Cert := (.split 2 0 l535 (.split 2 1 l478 (.split 2 4 l536 (.split 2 5 l634 (.split 2 6 l537 (.split 2 7 l538 (.split 2 8 l539 (.split 2 9 l540 (.split 2 10 l480 (.split 2 12 l541 (.split 2 13 l542 (.split 2 14 l580 (.dead 2)))))))))))))
noncomputable def d773 : Cert := (.split 13 1 l721 (.split 13 2 l722 (.split 13 3 l731 (.split 13 4 l723 (.split 13 5 l732 (.split 13 7 l724 (.split 13 8 l725 (.split 13 9 l726 (.split 13 10 l727 (.split 13 11 l728 (.split 13 12 l729 (.split 13 14 l730 (.dead 13)))))))))))))
noncomputable def d774 : Cert := (.split 9 0 l551 (.split 9 3 l552 (.split 9 4 l553 (.split 9 5 l150 (.split 9 6 l554 (.split 9 7 l555 (.split 9 8 l556 (.split 9 10 l699 (.split 9 11 d758 (.split 9 12 l558 (.split 9 13 l559 (.split 9 14 d773 (.dead 9)))))))))))))
noncomputable def d801 : Cert := (.split 2 0 l535 (.split 2 1 l478 (.split 2 4 l536 (.split 2 5 l634 (.split 2 6 l537 (.split 2 7 l538 (.split 2 8 l539 (.split 2 9 l540 (.split 2 10 l480 (.split 2 12 l541 (.split 2 13 l542 (.split 2 14 l580 (.dead 2)))))))))))))
noncomputable def d816 : Cert := (.split 13 1 l721 (.split 13 2 l722 (.split 13 3 l731 (.split 13 4 l723 (.split 13 5 l732 (.split 13 7 l724 (.split 13 8 l725 (.split 13 9 l726 (.split 13 10 l727 (.split 13 11 l728 (.split 13 12 l729 (.split 13 14 l730 (.dead 13)))))))))))))
noncomputable def d817 : Cert := (.split 9 0 l551 (.split 9 3 l552 (.split 9 4 l553 (.split 9 5 (.leaf [6,0,7,9,5] [11,4,14,1,2] 0 0) (.split 9 6 l554 (.split 9 7 l555 (.split 9 8 l556 (.split 9 10 l699 (.split 9 11 d801 (.split 9 12 l558 (.split 9 13 l559 (.split 9 14 d816 (.dead 9)))))))))))))
noncomputable def d818 : Cert := (.split 4 0 l15 (.split 4 1 l572 (.split 4 2 l16 (.split 4 3 (.leaf [6,14,1,10,13] [11,3,4] 0 1) (.split 4 6 d774 (.split 4 7 l17 (.split 4 8 l18 (.split 4 9 l19 (.split 4 10 l573 (.split 4 11 l20 (.split 4 13 l21 (.split 4 14 d817 (.dead 4)))))))))))))
noncomputable def d819 : Cert := (.split 12 0 l39 (.split 12 1 l576 (.split 12 2 l40 (.split 12 3 l649 (.split 12 4 l41 (.split 12 7 l42 (.split 12 8 l43 (.split 12 9 l44 (.split 12 10 l577 (.split 12 11 l45 (.split 12 13 l46 (.split 12 14 d818 (.dead 12)))))))))))))
noncomputable def d820 : Cert := (.split 14 2 (.leaf [6,0,7,1,10,13] [11,3,5,14,2] 1 1) (.split 14 3 (.leaf [6,0,7,1,10,13] [11,3,5,14] 1 1) (.split 14 4 l47 (.split 14 5 l409 (.split 14 6 l48 (.split 14 7 (.leaf [6,0,8,1,10,13] [11,3,5,14,7,9,2] 1 1) (.split 14 8 (.leaf [6,0,7,1,10,13] [11,3,5,14,8,2] 1 1) (.split 14 9 (.leaf [6,0,7,1,10,13] [11,3,5,14,9,2] 1 1) (.split 14 10 d720 (.split 14 11 (.leaf [6,0,7,1,10,13] [11,3,5,14] 1 0) (.split 14 12 l49 (.split 14 13 d819 (.dead 14)))))))))))))
noncomputable def d823 : Cert := (.split 6 1 l543 (.split 6 2 d692 (.split 6 3 l545 (.split 6 4 l22 (.split 6 5 l407 (.split 6 7 l546 (.split 6 8 (.leaf [6,8,1,10,13] [11,3,5,14,0,7,9,2] 0 1) (.split 6 9 (.leaf [6,9,1,10,13] [11,3,5,14,0,8,2] 0 1) (.split 6 10 l549 (.split 6 11 d820 (.split 6 12 l23 (.split 6 13 l550 (.dead 6)))))))))))))
noncomputable def d824 : Cert := (.split 5 0 l399 (.split 5 1 d633 (.split 5 2 l400 (.split 5 3 (.leaf [6,14,1,10,13] [11,3,5] 0 1) (.split 5 4 l401 (.split 5 7 l402 (.split 5 8 l403 (.split 5 9 l404 (.split 5 10 d676 (.split 5 11 l405 (.split 5 12 l406 (.split 5 14 d823 (.dead 5)))))))))))))
noncomputable def d826 : Cert := (.split 10 0 d550 (.split 10 1 l24 (.split 10 4 l25 (.split 10 5 (.leaf [6,14,1,10,5] [11,3,13,0,8,2] 0 1) (.split 10 6 l26 (.split 10 7 l27 (.split 10 8 l28 (.split 10 9 l29 (.split 10 11 d594 (.split 10 12 l30 (.split 10 13 d824 (.split 10 14 l31 (.dead 10)))))))))))))
noncomputable def d828 : Cert := (.split 3 0 d228 (.split 3 1 (.leaf [6,14,1,10,3] [11,4,5,13,0,8,2] 2 0) (.split 3 2 d278 (.split 3 6 (.leaf [6,14,1,10,3] [11,4,5,13,0,8,2] 0 0) (.split 3 7 (.leaf [6,14,1,10,3,7] [11,4,5,13,0,8,2] 2 0) (.split 3 8 (.leaf [6,14,1,10,3,8] [11,4,5,13,0,7,9,2] 2 0) (.split 3 9 (.leaf [6,14,1,10,3,9] [11,4,5,13,0,8,2] 2 0) (.split 3 10 (.leaf [6,14,1,10,3] [11,4,5,13,0,8,2] 3 0) (.split 3 11 d296 (.split 3 12 (.leaf [6,14,1,10,3,12] [11,4,5,13,0,8,2] 0 0) (.split 3 13 d826 (.split 3 14 (.leaf [6,14,1,10,3] [11,4,5,13,0,8,2] 1 0) (.dead 3)))))))))))))
noncomputable def cert : Cert := d828

set_option maxRecDepth 100000 in
theorem ok : chkTop 15 NN 6 11 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29782_aux

theorem PEqualNP.Outside.L_lib_29782 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29782_aux.sound 15 PEqualNP.Outside.L_lib_29782_aux.NN 6 11 PEqualNP.Outside.L_lib_29782_aux.arcs PEqualNP.Outside.L_lib_29782_aux.cert (by decide) PEqualNP.Outside.L_lib_29782_aux.ok
