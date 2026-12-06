import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29803_aux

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

def NN : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 6], [0, 6]]

def arcs : List ℕ := [1,7,34,41,67,75,100,101,133,140,166,173,192,193,225,232,257,258,290,298,322,323,355,356,389,390,416,422]

noncomputable def l0 : Cert := (.leaf [11,3,5,13,0,7,8,2] [12,6,1,4] 1 0)
noncomputable def l1 : Cert := (.leaf [11,3,5,13,0,7,8,2] [12,6,1] 1 1)
noncomputable def l2 : Cert := (.leaf [11,3,5,13,0,7,8,2] [12,6,1] 1 0)
noncomputable def l3 : Cert := (.leaf [11,4,5,13,0,7,8,2] [12,6,1,9,10,3] 0 2)
noncomputable def l4 : Cert := (.leaf [11,4,5,13,0,7,8,2] [12,6,1,9,10,3] 0 1)
noncomputable def l5 : Cert := (.leaf [11,4,5,13,0,7,8,2] [12,6,1,9,10,3] 0 3)
noncomputable def l6 : Cert := (.leaf [11,4,5,13,0,7,8,2] [12,6,1,9,10,3] 0 4)
noncomputable def l7 : Cert := (.leaf [11,4,5,13,0,7,8,2] [12,6,1,9,10,3] 0 0)
noncomputable def l14 : Cert := (.leaf [11,3,5,13,0,1,2] [12,6,4] 1 0)
noncomputable def l15 : Cert := (.leaf [11,3,5,13,0,1,2] [12,6] 1 0)
noncomputable def l16 : Cert := (.leaf [11,3,5,13,0,7,8,2] [12,6,1,9] 1 2)
noncomputable def l17 : Cert := (.leaf [11,3,5,13,0,7,8,2] [12,6,1,9,4] 1 0)
noncomputable def l18 : Cert := (.leaf [11,3,5,13,0,7,8,2] [12,6,1,9] 1 1)
noncomputable def l19 : Cert := (.leaf [11,3,5,13,0,7,8,2] [12,6,1,9] 1 0)
noncomputable def l20 : Cert := (.leaf [11,3,5,13,0,7,8,2] [12,6,1,9,10] 1 2)
noncomputable def l21 : Cert := (.leaf [11,3,5,13,0,7,8,2] [12,6,1,9,10,4] 1 0)
noncomputable def l22 : Cert := (.leaf [11,3,5,13,0,7,8,2] [12,6,1,9,10] 1 1)
noncomputable def l23 : Cert := (.leaf [11,3,5,13,0,7,8,2] [12,6,1,9,10] 1 3)
noncomputable def l24 : Cert := (.leaf [11,3,5,13,0,7,8,2] [12,6,1,9,10] 1 0)
noncomputable def l25 : Cert := (.leaf [11,0,7,8,2] [12,5,6,1,9,10,3] 0 1)
noncomputable def l26 : Cert := (.leaf [11,2] [12,5,6,1,9,10,3] 0 1)
noncomputable def l27 : Cert := (.leaf [11,5,13,0,7,8,2] [12,6,1,9,10,3,4] 0 0)
noncomputable def l28 : Cert := (.leaf [11,7,8,2] [12,5,6,1,9,10,3] 0 1)
noncomputable def l29 : Cert := (.leaf [11,8,2] [12,5,6,1,9,10,3] 0 1)
noncomputable def l30 : Cert := (.leaf [11,13,0,7,8,2] [12,5,6,1,9,10,3] 0 1)
noncomputable def l31 : Cert := (.leaf [11,3,5,6,1,2] [12,4] 1 0)
noncomputable def l32 : Cert := (.leaf [11,4,1,2] [12,5,6,0,3] 0 1)
noncomputable def l33 : Cert := (.leaf [11,4,1,2] [12,5,6,0] 0 1)
noncomputable def l34 : Cert := (.leaf [11,4,1,2] [12,6,0] 0 1)
noncomputable def l35 : Cert := (.leaf [11,4,1,2] [12,5,6,0,9,10,3] 0 1)
noncomputable def l36 : Cert := (.leaf [11,4,1,2] [12,5,6,0,10,3] 0 1)
noncomputable def l37 : Cert := (.leaf [11,4,1,2] [12,6,0] 0 0)
noncomputable def l38 : Cert := (.leaf [11,4,1,2] [12,5,13,0] 0 2)
noncomputable def l40 : Cert := (.leaf [11,3,4,1,9,10] [12,6,0,7,8,2] 1 2)
noncomputable def l41 : Cert := (.leaf [11,3,4,1,9,10] [12,5,6,0,7,8,2] 1 1)
noncomputable def l42 : Cert := (.leaf [11,3,4,1,9,10] [12,6,0,7,8,2] 1 1)
noncomputable def l43 : Cert := (.leaf [11,3,4,1,9,10] [12,6,0,7,8,2] 1 3)
noncomputable def l44 : Cert := (.leaf [11,3,4,1,9,10] [12,6,0,7,8,2] 1 4)
noncomputable def l45 : Cert := (.leaf [11,3,4,1,9,10] [12,6,0,7,8,2] 1 0)
noncomputable def l46 : Cert := (.leaf [11,3,4,1,9,10] [12,5,13,0,7,8,2] 1 2)
noncomputable def l47 : Cert := (.leaf [11,4,1,2] [12,5,3] 0 1)
noncomputable def l48 : Cert := (.leaf [11,4,1,2] [12,5,9,10,3] 0 1)
noncomputable def l49 : Cert := (.leaf [11,4,1,2] [12,5,10,3] 0 1)
noncomputable def l50 : Cert := (.leaf [11,4,1,2] [12,5] 0 0)
noncomputable def l75 : Cert := (.leaf [11,4,1,2] [12,5,13,3] 0 1)
noncomputable def l76 : Cert := (.leaf [11,4,1,2] [12,5,13] 0 1)
noncomputable def l77 : Cert := (.leaf [11,4,1,2] [12,5,13,9,10,3] 0 1)
noncomputable def l78 : Cert := (.leaf [11,4,1,2] [12,5,13,10,3] 0 1)
noncomputable def l79 : Cert := (.leaf [11,4,1,2] [12,5,13] 0 0)
noncomputable def l80 : Cert := (.leaf [11,4,5,13,0,7,8] [12,6,1,2] 1 2)
noncomputable def l81 : Cert := (.leaf [11,4,5,13,0,7,8] [12,6,1,2,9] 1 3)
noncomputable def l82 : Cert := (.leaf [11,4,5,13,0,7,8] [12,6,1,2,10] 1 3)
noncomputable def l83 : Cert := (.leaf [11,3,2] [12,6,0,7,8,4] 1 0)
noncomputable def l84 : Cert := (.leaf [11,3] [12,6,0,7,8,4] 0 0)
noncomputable def l85 : Cert := (.leaf [11,3,5,1,2] [12,6,0,7,8,4] 1 0)
noncomputable def l86 : Cert := (.leaf [11,3,5,2] [12,6,0,7,8,4] 1 0)
noncomputable def l87 : Cert := (.leaf [11,3,5] [12,6,0,7,8,4] 0 0)
noncomputable def l90 : Cert := (.leaf [11,1,2] [12,6,0,7,8,4] 0 0)
noncomputable def l91 : Cert := (.leaf [11,6,1,2] [12,5,13,0,7,8,4] 0 1)
noncomputable def l92 : Cert := (.leaf [11,9,2] [12,6,0,7,8,4] 0 0)
noncomputable def l93 : Cert := (.leaf [11,10,2] [12,6,0,7,8,4] 0 0)
noncomputable def l94 : Cert := (.leaf [11,3,5,6,1,2] [12,0,7,8,4] 1 0)
noncomputable def l95 : Cert := (.leaf [11,3,5,6,1,2] [12,7,8,4] 1 0)
noncomputable def l96 : Cert := (.leaf [11,3,5,6,1,2] [12,8,4] 1 0)
noncomputable def l97 : Cert := (.leaf [11,3,5,6,1,2] [12,13,0,7,8,4] 1 0)
noncomputable def l98 : Cert := (.leaf [11,3,5,13,1,2] [12,6,0,7,8,4] 1 0)
noncomputable def l99 : Cert := (.leaf [11,3,5,13,2] [12,6,0,7,8,4] 1 0)
noncomputable def l100 : Cert := (.leaf [11,3,5,13] [12,6,0,7,8,4] 0 0)
noncomputable def l101 : Cert := (.leaf [11,3,5,13,0] [12,6,1,2,4] 0 2)
noncomputable def l102 : Cert := (.leaf [11,3,5,13,0,1,9,10] [12,6,2,4] 1 0)
noncomputable def l104 : Cert := (.leaf [11,3,5,6,1,9,10] [12,2,4] 1 0)
noncomputable def l105 : Cert := (.leaf [11,3,5,6] [12,1,2,4] 0 1)
noncomputable def l106 : Cert := (.leaf [11,3,5,6] [12,9,2,4] 0 0)
noncomputable def l107 : Cert := (.leaf [11,3,5,6] [12,10,2,4] 0 0)
noncomputable def l109 : Cert := (.leaf [11,3,8,1,9,10] [12,6,0,7,2,4] 1 0)
noncomputable def l110 : Cert := (.leaf [11,3,5,8,1,9,10] [12,6,0,7,2,4] 1 0)
noncomputable def l113 : Cert := (.leaf [11,3,5,13,8,1,9,10] [12,6,0,7,2,4] 1 0)
noncomputable def l114 : Cert := (.leaf [11,4,5,6] [12,3,0,1,2] 0 1)
noncomputable def l116 : Cert := (.leaf [11,4,5,6] [12,3,13,0,1,2] 0 1)
noncomputable def l120 : Cert := (.leaf [11,4,5,13] [12,6,0,1,2,3] 1 2)
noncomputable def l129 : Cert := (.leaf [11,3,13,6] [12,5,0,1,2,4] 0 3)
noncomputable def l130 : Cert := (.leaf [11,4,5] [12,6,1,2,3,13] 1 1)
noncomputable def l134 : Cert := (.leaf [11,3,5,13,7,1,9,10] [12,6,0,2,4] 1 0)
noncomputable def l142 : Cert := (.leaf [11,3,8,2] [12,6,0,7,4] 1 0)
noncomputable def l143 : Cert := (.leaf [11,3,5,8,2] [12,6,0,7,4] 1 0)
noncomputable def l146 : Cert := (.leaf [11,3,5,13,8,2] [12,6,0,7,4] 1 0)
noncomputable def l149 : Cert := (.leaf [11,4,5,13] [12,6,1,2,3,7] 1 2)
noncomputable def l155 : Cert := (.leaf [11,3,13,0,7,8,2] [12,5,6,1,9,10] 1 1)
noncomputable def l156 : Cert := (.leaf [11,3,5,13,7,1,2] [12,6,0,4] 1 0)
noncomputable def l157 : Cert := (.leaf [11,3,5,13,7,1,2] [12,6,0,8,4] 1 0)
noncomputable def l161 : Cert := (.leaf [11,3,5,13,0,7,8] [12,6,1,2] 0 2)
noncomputable def l163 : Cert := (.leaf [11,3,5,13,0,7,8] [12,6,1,2,9] 0 3)
noncomputable def l164 : Cert := (.leaf [11,3,5,13,0,7,8] [12,6,1,2,10] 0 3)
noncomputable def l166 : Cert := (.leaf [11,3,4] [12,5,6,0] 1 1)
noncomputable def l167 : Cert := (.leaf [11,3,4] [12,6,0] 1 1)
noncomputable def l168 : Cert := (.leaf [11,3,4] [12,6,0] 1 0)
noncomputable def l169 : Cert := (.leaf [11,3,4] [12,5,13,0] 1 2)
noncomputable def l185 : Cert := (.leaf [11,3,4] [12,5] 1 0)
noncomputable def l199 : Cert := (.leaf [11,3,4] [12,6,0,1,9] 1 2)
noncomputable def l200 : Cert := (.leaf [11,3,4] [12,5,6,1,9] 1 1)
noncomputable def l201 : Cert := (.leaf [11,3,4] [12,6,1,9,7] 1 2)
noncomputable def l202 : Cert := (.leaf [11,3,4] [12,6,1,9,8] 1 2)
noncomputable def l203 : Cert := (.leaf [11,3,4] [12,6,1,9,13] 1 1)
noncomputable def l209 : Cert := (.leaf [11,3,4] [12,5,13] 1 1)
noncomputable def l210 : Cert := (.leaf [11,3,4] [12,5,13] 1 0)
noncomputable def l211 : Cert := (.leaf [11,3,5,13,0] [12,6,1,2,4] 1 0)
noncomputable def l212 : Cert := (.leaf [11,3,5,13,0,9,10] [12,6,1,2,4] 1 0)
noncomputable def l213 : Cert := (.leaf [11,3,5,13,0,10] [12,6,1,2,4] 1 0)
noncomputable def l214 : Cert := (.leaf [11,3,5,13,0] [12,6,1,2,4] 0 0)
noncomputable def l215 : Cert := (.leaf [11,3] [12,6,1,2,4] 0 0)
noncomputable def l216 : Cert := (.leaf [11,3,5,1,9,10] [12,6,0,7,8,2,4] 1 0)
noncomputable def l217 : Cert := (.leaf [11,3,5] [12,6,1,2,4] 1 0)
noncomputable def l218 : Cert := (.leaf [11,3,5,9,10] [12,6,1,2,4] 1 0)
noncomputable def l219 : Cert := (.leaf [11,3,5,10] [12,6,1,2,4] 1 0)
noncomputable def l220 : Cert := (.leaf [11,3,5] [12,6,1,2,4] 0 0)
noncomputable def l221 : Cert := (.leaf [11,3,5,13,0,1,9,10] [12,6,7,8,2,4] 1 0)
noncomputable def l222 : Cert := (.leaf [11,3,5,13,0,1,9,10] [12,6,8,2,4] 1 0)
noncomputable def l226 : Cert := (.leaf [11,3,5,13,0,7] [12,6,1,2,4] 0 0)
noncomputable def l228 : Cert := (.leaf [11,3,5,13,0,7,8,9,10] [12,6,1,2,4] 1 0)
noncomputable def l229 : Cert := (.leaf [11,3,5,13,0,7,8,10] [12,6,1,2,4] 1 0)
noncomputable def l230 : Cert := (.leaf [11,3,5,13,0,7,8] [12,6,1,2,4] 0 0)
noncomputable def l235 : Cert := (.leaf [11,3,5,13,1,9,10] [12,6,0,7,8,2,4] 1 0)
noncomputable def l236 : Cert := (.leaf [11,3,5,13] [12,6,1,2,4] 1 0)
noncomputable def l237 : Cert := (.leaf [11,3,5,13,9,10] [12,6,1,2,4] 1 0)
noncomputable def l238 : Cert := (.leaf [11,3,5,13,10] [12,6,1,2,4] 1 0)
noncomputable def l239 : Cert := (.leaf [11,3,5,13] [12,6,1,2,4] 0 0)
noncomputable def l242 : Cert := (.leaf [11,3,13,6,1,2] [12,5,0,7,8,4] 1 1)
noncomputable def l245 : Cert := (.leaf [11,3,5,13,0,1,9] [12,6,10,2,4] 0 0)
noncomputable def l247 : Cert := (.leaf [11,4,5,7,2] [12,6,1,9,10,3,13] 1 1)
noncomputable def l248 : Cert := (.leaf [11,4,5,7] [12,6,1,2,3,13] 1 1)
noncomputable def l250 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0,3] 0 1)
noncomputable def l251 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0] 0 1)
noncomputable def l252 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0,9,10,3] 0 1)
noncomputable def l253 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0,10,3] 0 1)
noncomputable def l254 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0] 0 0)
noncomputable def l255 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0] 0 2)
noncomputable def l257 : Cert := (.leaf [11,3,4,6,1,9,10] [12,5,13,0,7,8,2] 1 3)
noncomputable def l258 : Cert := (.leaf [11,3,4,6,1,9,10] [12,5,13,0,7,8,2] 1 1)
noncomputable def l259 : Cert := (.leaf [11,3,4,6,1,9,10] [12,5,13,0,7,8,2] 1 4)
noncomputable def l260 : Cert := (.leaf [11,3,4,6,1,9,10] [12,5,13,0,7,8,2] 1 5)
noncomputable def l261 : Cert := (.leaf [11,3,4,6,1,9,10] [12,5,13,0,7,8,2] 1 0)
noncomputable def l262 : Cert := (.leaf [11,3,4,6,1,9,10] [12,5,13,0,7,8,2] 1 2)
noncomputable def l263 : Cert := (.leaf [11,4,6,0,7,8,2] [12,5,1,9,10,3] 0 1)
noncomputable def l264 : Cert := (.leaf [11,4,6,1,2] [12,5,3] 0 1)
noncomputable def l265 : Cert := (.leaf [11,4,6,1,2] [12,5,9,10,3] 0 1)
noncomputable def l266 : Cert := (.leaf [11,4,6,1,2] [12,5,10,3] 0 1)
noncomputable def l267 : Cert := (.leaf [11,4,6,1,2] [12,5] 0 0)
noncomputable def l272 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0,7] 0 3)
noncomputable def l273 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0,7,3] 0 1)
noncomputable def l274 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0,7] 0 1)
noncomputable def l275 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0,7,9,10,3] 0 1)
noncomputable def l276 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0,7,10,3] 0 1)
noncomputable def l277 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0,7] 0 0)
noncomputable def l278 : Cert := (.leaf [11,4,6,1,2] [12,5,13,0,7] 0 2)
noncomputable def l289 : Cert := (.leaf [11,4,6,0,7,8,2] [12,5,13,1,9,10,3] 0 1)
noncomputable def l290 : Cert := (.leaf [11,4,6,1,2] [12,5,13,3] 0 1)
noncomputable def l291 : Cert := (.leaf [11,4,6,1,2] [12,5,13] 0 1)
noncomputable def l292 : Cert := (.leaf [11,4,6,1,2] [12,5,13,9,10,3] 0 1)
noncomputable def l293 : Cert := (.leaf [11,4,6,1,2] [12,5,13,10,3] 0 1)
noncomputable def l294 : Cert := (.leaf [11,4,6,1,2] [12,5,13] 0 0)
noncomputable def l304 : Cert := (.leaf [11,4,6,0] [12,5,13,7,1,2,3] 2 1)
noncomputable def l326 : Cert := (.leaf [11,3,5,13,2] [12,6,0,7,8] 1 1)
noncomputable def l327 : Cert := (.leaf [11,4,5,13] [12,6,0,7,8] 1 1)
noncomputable def l328 : Cert := (.leaf [11,3,5,13] [12,6,0,7,8] 0 1)
noncomputable def l399 : Cert := (.leaf [11,4,9,2] [12,5,6,3] 0 1)
noncomputable def l400 : Cert := (.leaf [11,4,9,2] [12,5,6] 0 1)
noncomputable def l401 : Cert := (.leaf [11,4,9,2] [12,5,6,10,3] 0 1)
noncomputable def l402 : Cert := (.leaf [11,4,9,2] [12,6,13] 0 1)
noncomputable def l410 : Cert := (.leaf [11,4,9,2] [12,6,0,7,8] 0 2)
noncomputable def l411 : Cert := (.leaf [11,4,9,2] [12,5,6,0,7,8,3] 0 1)
noncomputable def l412 : Cert := (.leaf [11,4,9,2] [12,5,6,0,7,8] 0 1)
noncomputable def l413 : Cert := (.leaf [11,4,9,2] [12,6,0,7,8] 0 1)
noncomputable def l414 : Cert := (.leaf [11,4,9,2] [12,6,0,7,8] 0 3)
noncomputable def l415 : Cert := (.leaf [11,4,9,2] [12,5,6,0,7,8,10,3] 0 1)
noncomputable def l416 : Cert := (.leaf [11,4,9,2] [12,6,0,7,8] 0 0)
noncomputable def l417 : Cert := (.leaf [11,4,9,2] [12,5,13,0,7,8] 0 2)
noncomputable def l419 : Cert := (.leaf [11,4,9,10] [12,5,6,1,2,3] 0 1)
noncomputable def l438 : Cert := (.leaf [11,3,0,7,8,2] [12,5,6,1,9,10] 1 1)
noncomputable def l439 : Cert := (.leaf [11,3,7,8,2] [12,5,6,1,9,10] 1 1)
noncomputable def l440 : Cert := (.leaf [11,3,8,2] [12,5,6,1,9,10] 1 1)
noncomputable def l472 : Cert := (.leaf [11,3,2] [12,5,6,1,9,10] 1 1)
noncomputable def l477 : Cert := (.leaf [11,3] [12,6,1,2,10] 0 3)
noncomputable def l484 : Cert := (.leaf [11,3,5,13,0,1] [12,6,9,2,10] 0 3)
noncomputable def l511 : Cert := (.leaf [11,3,4,10] [12,6,0,1,2] 1 2)
noncomputable def l512 : Cert := (.leaf [11,3,4,10] [12,6,1,2] 1 2)
noncomputable def l513 : Cert := (.leaf [11,3,4,10] [12,5,6,1,2] 1 1)
noncomputable def l514 : Cert := (.leaf [11,3,4,10] [12,6,1,2] 1 1)
noncomputable def l515 : Cert := (.leaf [11,3,4,10] [12,6,1,2,7] 1 2)
noncomputable def l516 : Cert := (.leaf [11,3,4,10] [12,6,1,2,8] 1 2)
noncomputable def l517 : Cert := (.leaf [11,3,4,10] [12,6,1,2,9] 1 3)
noncomputable def l518 : Cert := (.leaf [11,3,4,10] [12,6,1,2] 1 0)
noncomputable def l519 : Cert := (.leaf [11,3,4,10] [12,6,1,2,13] 1 1)
noncomputable def l522 : Cert := (.leaf [11,4,10,2] [12,5,6,3] 0 1)
noncomputable def l523 : Cert := (.leaf [11,3,4,10] [12,5,6] 1 1)
noncomputable def l524 : Cert := (.leaf [11,3,4,10] [12,6,13] 1 1)
noncomputable def l531 : Cert := (.leaf [11,3,4,10] [12,6,0,7,8] 1 2)
noncomputable def l532 : Cert := (.leaf [11,4,10,2] [12,5,6,0,7,8,3] 0 1)
noncomputable def l533 : Cert := (.leaf [11,3,4,10] [12,5,6,0,7,8] 1 1)
noncomputable def l534 : Cert := (.leaf [11,3,4,10] [12,6,0,7,8] 1 1)
noncomputable def l535 : Cert := (.leaf [11,3,4,10] [12,6,0,7,8] 1 3)
noncomputable def l536 : Cert := (.leaf [11,3,4,10] [12,6,0,7,8] 1 0)
noncomputable def l537 : Cert := (.leaf [11,3,4,10] [12,5,13,0,7,8] 1 2)
noncomputable def l544 : Cert := (.leaf [11,4,10] [12,5,6,1,2,3] 0 1)
noncomputable def l553 : Cert := (.leaf [11,4,10,0,7,8] [12,5,6,1,2,3] 1 1)
noncomputable def l554 : Cert := (.leaf [11,4,10,7,8] [12,5,6,1,2,3] 1 1)
noncomputable def l555 : Cert := (.leaf [11,4,10,8] [12,5,6,1,2,3] 1 1)
noncomputable def l556 : Cert := (.leaf [11,4,10,13,0,7,8] [12,5,6,1,2,3] 1 1)
noncomputable def l565 : Cert := (.leaf [11,3,5,13,0,7,8,9] [12,6,1,2,10] 0 3)
noncomputable def l574 : Cert := (.leaf [11,4,10,0,7,8] [12,5,6,1,2,3] 2 1)
noncomputable def l575 : Cert := (.leaf [11,4,10,7,8] [12,5,6,1,2,3] 2 1)
noncomputable def l576 : Cert := (.leaf [11,4,10,8] [12,5,6,1,2,3] 2 1)
noncomputable def l577 : Cert := (.leaf [11,4,10,13,0,7,8] [12,5,6,1,2,3] 2 1)
noncomputable def d37 : Cert := (.split 3 0 l114 (.split 3 1 l3 (.split 3 2 l83 (.split 3 6 l4 (.split 3 7 (.leaf [11,4,5,6] [12,3,7,2] 0 1) (.split 3 8 l109 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l84 (.split 3 12 l7 (.split 3 13 l116 (.dead 3))))))))))))
noncomputable def d67 : Cert := (.split 5 0 l129 (.split 5 1 l85 (.split 5 2 l86 (.split 5 3 l47 (.split 5 4 l130 (.split 5 7 (.leaf [11,3,13,6] [12,5,7,2,4] 0 1) (.split 5 8 l110 (.split 5 9 l48 (.split 5 10 l49 (.split 5 11 l87 (.split 5 12 l50 (.dead 5))))))))))))
noncomputable def d68 : Cert := (.split 3 0 l120 (.split 3 1 l3 (.split 3 2 l83 (.split 3 6 l4 (.split 3 7 (.leaf [11,3,7,2] [12,5,13,4] 1 1) (.split 3 8 l109 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l84 (.split 3 12 l7 (.split 3 13 d67 (.dead 3))))))))))))
noncomputable def d81 : Cert := (.split 0 2 l134 (.split 0 3 l32 (.split 0 4 (.leaf [11,3,5,13,7,2] [12,6,0,4] 1 0) (.split 0 5 l33 (.split 0 6 l34 (.split 0 8 (.leaf [11,3,5,13,7,2] [12,6,0,8,4] 1 0) (.split 0 9 l35 (.split 0 10 l36 (.split 0 11 l101 (.split 0 12 l37 (.split 0 13 l38 (.dead 0))))))))))))
noncomputable def d87 : Cert := (.split 13 1 l98 (.split 13 2 l99 (.split 13 3 l75 (.split 13 4 d68 (.split 13 5 l76 (.split 13 7 d81 (.split 13 8 l113 (.split 13 9 l77 (.split 13 10 l78 (.split 13 11 l100 (.split 13 12 l79 (.dead 13))))))))))))
noncomputable def d89 : Cert := (.split 12 0 l94 (.split 12 1 l105 (.split 12 2 l104 (.split 12 3 d37 (.split 12 4 l31 (.split 12 7 l95 (.split 12 8 l96 (.split 12 9 l106 (.split 12 10 l107 (.split 12 11 d87 (.split 12 13 l97 (.dead 12))))))))))))
noncomputable def d105 : Cert := (.split 3 0 l114 (.split 3 1 l3 (.split 3 2 l83 (.split 3 6 l4 (.split 3 7 (.leaf [11,4,5,6] [12,3,7,1,2] 0 1) (.split 3 8 l142 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l84 (.split 3 12 l7 (.split 3 13 l116 (.dead 3))))))))))))
noncomputable def d135 : Cert := (.split 5 0 l129 (.split 5 1 l85 (.split 5 2 l86 (.split 5 3 l47 (.split 5 4 l130 (.split 5 7 (.leaf [11,3,13,6] [12,5,7,4] 0 1) (.split 5 8 l143 (.split 5 9 l48 (.split 5 10 l49 (.split 5 11 l87 (.split 5 12 l50 (.dead 5))))))))))))
noncomputable def d136 : Cert := (.split 3 0 l120 (.split 3 1 l3 (.split 3 2 l83 (.split 3 6 l4 (.split 3 7 l149 (.split 3 8 l142 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l84 (.split 3 12 l7 (.split 3 13 d135 (.dead 3))))))))))))
noncomputable def d149 : Cert := (.split 0 2 l134 (.split 0 3 l32 (.split 0 4 l156 (.split 0 5 l33 (.split 0 6 l34 (.split 0 8 l157 (.split 0 9 l35 (.split 0 10 l36 (.split 0 11 l101 (.split 0 12 l37 (.split 0 13 l38 (.dead 0))))))))))))
noncomputable def d155 : Cert := (.split 13 1 l98 (.split 13 2 l99 (.split 13 3 l75 (.split 13 4 d136 (.split 13 5 l76 (.split 13 7 d149 (.split 13 8 l146 (.split 13 9 l77 (.split 13 10 l78 (.split 13 11 l100 (.split 13 12 l79 (.dead 13))))))))))))
noncomputable def d157 : Cert := (.split 12 0 l94 (.split 12 1 l105 (.split 12 2 l104 (.split 12 3 d105 (.split 12 4 l31 (.split 12 7 l95 (.split 12 8 l96 (.split 12 9 l106 (.split 12 10 l107 (.split 12 11 d155 (.split 12 13 l97 (.dead 12))))))))))))
noncomputable def d165 : Cert := (.split 7 0 (.leaf [11,4,1,2] [12,6,0,7] 0 2) (.split 7 2 d89 (.split 7 3 (.leaf [11,4,1,2] [12,5,6,0,7,3] 0 1) (.split 7 4 d157 (.split 7 5 (.leaf [11,4,1,2] [12,5,6,0,7] 0 1) (.split 7 6 (.leaf [11,4,1,2] [12,6,0,7] 0 1) (.split 7 9 (.leaf [11,4,1,2] [12,5,6,0,7,9,10,3] 0 1) (.split 7 10 (.leaf [11,4,1,2] [12,5,6,0,7,10,3] 0 1) (.split 7 11 (.leaf [11,3,5,13,0,7] [12,6,1,2,4] 0 2) (.split 7 12 (.leaf [11,4,1,2] [12,6,0,7] 0 0) (.split 7 13 (.leaf [11,4,1,2] [12,5,13,0,7] 0 2) (.dead 7))))))))))))
noncomputable def d167 : Cert := (.split 11 0 l25 (.split 11 1 l90 (.split 11 2 l26 (.split 11 5 l27 (.split 11 6 l91 (.split 11 7 l28 (.split 11 8 l29 (.split 11 9 l92 (.split 11 10 l93 (.split 11 12 d165 (.split 11 13 l30 (.dead 11))))))))))))
noncomputable def d170 : Cert := (.split 6 2 l102 (.split 6 3 (.leaf [11,4,1,2] [12,5,6,3] 0 1) (.split 6 4 l14 (.split 6 5 (.leaf [11,4,1,2] [12,5,6] 0 1) (.split 6 7 (.leaf [11,3,5,13,0,1,2] [12,6,7,8,4] 1 0) (.split 6 8 (.leaf [11,3,5,13,0,1,2] [12,6,8,4] 1 0) (.split 6 9 (.leaf [11,4,1,2] [12,5,6,9,10,3] 0 1) (.split 6 10 (.leaf [11,4,1,2] [12,5,6,10,3] 0 1) (.split 6 11 d167 (.split 6 12 l15 (.split 6 13 (.leaf [11,4,1,2] [12,6,13] 0 1) (.dead 6))))))))))))
noncomputable def d179 : Cert := (.split 2 0 l40 (.split 2 1 l80 (.split 2 4 d170 (.split 2 5 l41 (.split 2 6 l42 (.split 2 7 l43 (.split 2 8 l44 (.split 2 9 l81 (.split 2 10 l82 (.split 2 12 l45 (.split 2 13 l46 (.dead 2))))))))))))
noncomputable def d196 : Cert := (.split 2 0 l40 (.split 2 1 l161 (.split 2 4 (.leaf [11,3,5,13,0,7,8] [12,6,1,2,4] 0 2) (.split 2 5 l41 (.split 2 6 l42 (.split 2 7 l43 (.split 2 8 l44 (.split 2 9 l163 (.split 2 10 l164 (.split 2 12 l45 (.split 2 13 l46 (.dead 2))))))))))))
noncomputable def d199 : Cert := (.split 8 0 (.leaf [11,4,1,2] [12,6,0,7,8] 0 2) (.split 8 3 (.leaf [11,4,1,2] [12,5,6,0,7,8,3] 0 1) (.split 8 4 d179 (.split 8 5 (.leaf [11,4,1,2] [12,5,6,0,7,8] 0 1) (.split 8 6 (.leaf [11,4,1,2] [12,6,0,7,8] 0 1) (.split 8 7 (.leaf [11,4,1,2] [12,6,0,7,8] 0 3) (.split 8 9 (.leaf [11,4,1,2] [12,5,6,0,7,8,9,10,3] 0 1) (.split 8 10 (.leaf [11,4,1,2] [12,5,6,0,7,8,10,3] 0 1) (.split 8 11 d196 (.split 8 12 (.leaf [11,4,1,2] [12,6,0,7,8] 0 0) (.split 8 13 (.leaf [11,4,1,2] [12,5,13,0,7,8] 0 2) (.dead 8))))))))))))
noncomputable def d249 : Cert := (.split 5 0 l242 (.split 5 1 l216 (.split 5 2 l86 (.split 5 3 l217 (.split 5 4 l130 (.split 5 7 (.leaf [11,4,5,7,2] [12,6,1,9,3,13] 1 1) (.split 5 8 l110 (.split 5 9 l218 (.split 5 10 l219 (.split 5 11 l220 (.split 5 12 l185 (.dead 5))))))))))))
noncomputable def d250 : Cert := (.split 3 0 l120 (.split 3 1 l3 (.split 3 2 l83 (.split 3 6 l4 (.split 3 7 l149 (.split 3 8 l109 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l215 (.split 3 12 l7 (.split 3 13 d249 (.dead 3))))))))))))
noncomputable def d263 : Cert := (.split 0 2 l134 (.split 0 3 l211 (.split 0 4 l156 (.split 0 5 l166 (.split 0 6 l167 (.split 0 8 l157 (.split 0 9 l212 (.split 0 10 l213 (.split 0 11 l214 (.split 0 12 l168 (.split 0 13 l169 (.dead 0))))))))))))
noncomputable def d269 : Cert := (.split 13 1 l235 (.split 13 2 l99 (.split 13 3 l236 (.split 13 4 d250 (.split 13 5 l209 (.split 13 7 d263 (.split 13 8 l113 (.split 13 9 l237 (.split 13 10 l238 (.split 13 11 l239 (.split 13 12 l210 (.dead 13))))))))))))
noncomputable def d299 : Cert := (.split 5 0 l242 (.split 5 1 l216 (.split 5 2 l86 (.split 5 3 l217 (.split 5 4 l130 (.split 5 7 l247 (.split 5 8 l110 (.split 5 9 l218 (.split 5 10 l219 (.split 5 11 l220 (.split 5 12 l185 (.dead 5))))))))))))
noncomputable def d300 : Cert := (.split 3 0 l120 (.split 3 1 l3 (.split 3 2 l83 (.split 3 6 l4 (.split 3 7 l149 (.split 3 8 l109 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l215 (.split 3 12 l7 (.split 3 13 d299 (.dead 3))))))))))))
noncomputable def d313 : Cert := (.split 0 2 l134 (.split 0 3 l211 (.split 0 4 l156 (.split 0 5 l166 (.split 0 6 l167 (.split 0 8 l157 (.split 0 9 l212 (.split 0 10 l213 (.split 0 11 l214 (.split 0 12 l168 (.split 0 13 l169 (.dead 0))))))))))))
noncomputable def d319 : Cert := (.split 13 1 l235 (.split 13 2 l99 (.split 13 3 l236 (.split 13 4 d300 (.split 13 5 l209 (.split 13 7 d313 (.split 13 8 l113 (.split 13 9 l237 (.split 13 10 l238 (.split 13 11 l239 (.split 13 12 l210 (.dead 13))))))))))))
noncomputable def d322 : Cert := (.split 9 0 l199 (.split 9 1 l16 (.split 9 3 d269 (.split 9 4 l17 (.split 9 5 l200 (.split 9 6 l18 (.split 9 7 l201 (.split 9 8 l202 (.split 9 11 d319 (.split 9 12 l19 (.split 9 13 l203 (.dead 9))))))))))))
noncomputable def d350 : Cert := (.split 5 0 l242 (.split 5 1 l216 (.split 5 2 l86 (.split 5 3 l217 (.split 5 4 l130 (.split 5 7 l248 (.split 5 8 l143 (.split 5 9 l218 (.split 5 10 l219 (.split 5 11 l220 (.split 5 12 l185 (.dead 5))))))))))))
noncomputable def d351 : Cert := (.split 3 0 l120 (.split 3 1 l3 (.split 3 2 l83 (.split 3 6 l4 (.split 3 7 l149 (.split 3 8 l142 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l215 (.split 3 12 l7 (.split 3 13 d350 (.dead 3))))))))))))
noncomputable def d364 : Cert := (.split 0 2 l134 (.split 0 3 l211 (.split 0 4 l156 (.split 0 5 l166 (.split 0 6 l167 (.split 0 8 l157 (.split 0 9 l212 (.split 0 10 l213 (.split 0 11 l214 (.split 0 12 l168 (.split 0 13 l169 (.dead 0))))))))))))
noncomputable def d370 : Cert := (.split 13 1 l235 (.split 13 2 l99 (.split 13 3 l236 (.split 13 4 d351 (.split 13 5 l209 (.split 13 7 d364 (.split 13 8 l146 (.split 13 9 l237 (.split 13 10 l238 (.split 13 11 l239 (.split 13 12 l210 (.dead 13))))))))))))
noncomputable def d400 : Cert := (.split 5 0 l242 (.split 5 1 l216 (.split 5 2 l86 (.split 5 3 l217 (.split 5 4 l130 (.split 5 7 l248 (.split 5 8 l143 (.split 5 9 l218 (.split 5 10 l219 (.split 5 11 l220 (.split 5 12 l185 (.dead 5))))))))))))
noncomputable def d401 : Cert := (.split 3 0 l120 (.split 3 1 l3 (.split 3 2 l83 (.split 3 6 l4 (.split 3 7 l149 (.split 3 8 l142 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l215 (.split 3 12 l7 (.split 3 13 d400 (.dead 3))))))))))))
noncomputable def d414 : Cert := (.split 0 2 l134 (.split 0 3 l211 (.split 0 4 l156 (.split 0 5 l166 (.split 0 6 l167 (.split 0 8 l157 (.split 0 9 l212 (.split 0 10 l213 (.split 0 11 l214 (.split 0 12 l168 (.split 0 13 l169 (.dead 0))))))))))))
noncomputable def d420 : Cert := (.split 13 1 l235 (.split 13 2 l99 (.split 13 3 l236 (.split 13 4 d401 (.split 13 5 l209 (.split 13 7 d414 (.split 13 8 l146 (.split 13 9 l237 (.split 13 10 l238 (.split 13 11 l239 (.split 13 12 l210 (.dead 13))))))))))))
noncomputable def d423 : Cert := (.split 9 0 l199 (.split 9 1 l16 (.split 9 3 d370 (.split 9 4 l17 (.split 9 5 l200 (.split 9 6 l18 (.split 9 7 l201 (.split 9 8 l202 (.split 9 11 d420 (.split 9 12 l19 (.split 9 13 l203 (.dead 9))))))))))))
noncomputable def d431 : Cert := (.split 7 0 (.leaf [11,3,4] [12,6,0,7] 1 2) (.split 7 2 d322 (.split 7 3 (.leaf [11,3,5,13,0,7] [12,6,1,2,4] 1 0) (.split 7 4 d423 (.split 7 5 (.leaf [11,3,4] [12,5,6,0,7] 1 1) (.split 7 6 (.leaf [11,3,4] [12,6,0,7] 1 1) (.split 7 9 (.leaf [11,3,5,13,0,7,9,10] [12,6,1,2,4] 1 0) (.split 7 10 (.leaf [11,3,5,13,0,7,10] [12,6,1,2,4] 1 0) (.split 7 11 l226 (.split 7 12 (.leaf [11,3,4] [12,6,0,7] 1 0) (.split 7 13 (.leaf [11,3,4] [12,5,13,0,7] 1 2) (.dead 7))))))))))))
noncomputable def d433 : Cert := (.split 11 0 l25 (.split 11 1 l90 (.split 11 2 l26 (.split 11 5 l27 (.split 11 6 l91 (.split 11 7 l28 (.split 11 8 l29 (.split 11 9 l92 (.split 11 10 l93 (.split 11 12 d431 (.split 11 13 l30 (.dead 11))))))))))))
noncomputable def d436 : Cert := (.split 10 0 (.leaf [11,3,4] [12,6,0,1,9,10] 1 2) (.split 10 1 l20 (.split 10 4 l21 (.split 10 5 (.leaf [11,3,4] [12,5,6,1,9,10] 1 1) (.split 10 6 l22 (.split 10 7 (.leaf [11,3,4] [12,6,1,9,10,7] 1 2) (.split 10 8 (.leaf [11,3,4] [12,6,1,9,10,8] 1 2) (.split 10 9 l23 (.split 10 11 d433 (.split 10 12 l24 (.split 10 13 (.leaf [11,3,4] [12,6,1,9,10,13] 1 1) (.dead 10))))))))))))
noncomputable def d445 : Cert := (.split 8 0 (.leaf [11,3,4] [12,6,0,7,8] 1 2) (.split 8 3 (.leaf [11,3,5,13,0,7,8] [12,6,1,2,4] 1 0) (.split 8 4 d436 (.split 8 5 (.leaf [11,3,4] [12,5,6,0,7,8] 1 1) (.split 8 6 (.leaf [11,3,4] [12,6,0,7,8] 1 1) (.split 8 7 (.leaf [11,3,4] [12,6,0,7,8] 1 3) (.split 8 9 l228 (.split 8 10 l229 (.split 8 11 l230 (.split 8 12 (.leaf [11,3,4] [12,6,0,7,8] 1 0) (.split 8 13 (.leaf [11,3,4] [12,5,13,0,7,8] 1 2) (.dead 8))))))))))))
noncomputable def d454 : Cert := (.split 2 0 (.leaf [11,3,4] [12,6,0,1,2] 1 2) (.split 2 1 (.leaf [11,3,4] [12,6,1,2] 1 2) (.split 2 4 d445 (.split 2 5 (.leaf [11,3,4] [12,5,6,1,2] 1 1) (.split 2 6 (.leaf [11,3,4] [12,6,1,2] 1 1) (.split 2 7 (.leaf [11,3,4] [12,6,1,2,7] 1 2) (.split 2 8 (.leaf [11,3,4] [12,6,1,2,8] 1 2) (.split 2 9 (.leaf [11,3,4] [12,6,1,2,9] 1 3) (.split 2 10 (.leaf [11,3,4] [12,6,1,2,10] 1 3) (.split 2 12 (.leaf [11,3,4] [12,6,1,2] 1 0) (.split 2 13 (.leaf [11,3,4] [12,6,1,2,13] 1 1) (.dead 2))))))))))))
noncomputable def d493 : Cert := (.split 5 0 l242 (.split 5 1 l263 (.split 5 2 l86 (.split 5 3 l264 (.split 5 4 l130 (.split 5 7 l247 (.split 5 8 l110 (.split 5 9 l265 (.split 5 10 l266 (.split 5 11 l220 (.split 5 12 l267 (.dead 5))))))))))))
noncomputable def d494 : Cert := (.split 3 0 l120 (.split 3 1 l3 (.split 3 2 l83 (.split 3 6 l4 (.split 3 7 l149 (.split 3 8 l109 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l215 (.split 3 12 l7 (.split 3 13 d493 (.dead 3))))))))))))
noncomputable def d507 : Cert := (.split 0 2 l134 (.split 0 3 l250 (.split 0 4 l156 (.split 0 5 l251 (.split 0 6 (.leaf [11,4,6,0] [12,5,13,7,2,3] 2 1) (.split 0 8 l157 (.split 0 9 l252 (.split 0 10 l253 (.split 0 11 l214 (.split 0 12 l254 (.split 0 13 l255 (.dead 0))))))))))))
noncomputable def d513 : Cert := (.split 13 1 l289 (.split 13 2 l99 (.split 13 3 l290 (.split 13 4 d494 (.split 13 5 l291 (.split 13 7 d507 (.split 13 8 l113 (.split 13 9 l292 (.split 13 10 l293 (.split 13 11 l239 (.split 13 12 l294 (.dead 13))))))))))))
noncomputable def d539 : Cert := (.split 5 0 l242 (.split 5 1 l263 (.split 5 2 l86 (.split 5 3 l264 (.split 5 4 l130 (.split 5 7 l248 (.split 5 8 l143 (.split 5 9 l265 (.split 5 10 l266 (.split 5 11 l220 (.split 5 12 l267 (.dead 5))))))))))))
noncomputable def d540 : Cert := (.split 3 0 l120 (.split 3 1 l3 (.split 3 2 l83 (.split 3 6 l4 (.split 3 7 l149 (.split 3 8 l142 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l215 (.split 3 12 l7 (.split 3 13 d539 (.dead 3))))))))))))
noncomputable def d553 : Cert := (.split 0 2 l134 (.split 0 3 l250 (.split 0 4 l156 (.split 0 5 l251 (.split 0 6 l304 (.split 0 8 l157 (.split 0 9 l252 (.split 0 10 l253 (.split 0 11 l214 (.split 0 12 l254 (.split 0 13 l255 (.dead 0))))))))))))
noncomputable def d559 : Cert := (.split 13 1 l289 (.split 13 2 l99 (.split 13 3 l290 (.split 13 4 d540 (.split 13 5 l291 (.split 13 7 d553 (.split 13 8 l146 (.split 13 9 l292 (.split 13 10 l293 (.split 13 11 l239 (.split 13 12 l294 (.dead 13))))))))))))
noncomputable def d577 : Cert := (.split 0 2 l134 (.split 0 3 l250 (.split 0 4 l156 (.split 0 5 l251 (.split 0 6 l304 (.split 0 8 l157 (.split 0 9 l252 (.split 0 10 l253 (.split 0 11 l214 (.split 0 12 l254 (.split 0 13 l255 (.dead 0))))))))))))
noncomputable def d583 : Cert := (.split 13 1 l289 (.split 13 2 l99 (.split 13 3 l290 (.split 13 4 (.leaf [11,4,5,13] [12,6,0,7] 1 1) (.split 13 5 l291 (.split 13 7 d577 (.split 13 8 (.leaf [11,4,5,13,8] [12,6,0,7] 1 1) (.split 13 9 l292 (.split 13 10 l293 (.split 13 11 l239 (.split 13 12 l294 (.dead 13))))))))))))
noncomputable def d589 : Cert := (.split 7 0 l272 (.split 7 2 d513 (.split 7 3 l273 (.split 7 4 d559 (.split 7 5 l274 (.split 7 6 d583 (.split 7 9 l275 (.split 7 10 l276 (.split 7 11 l226 (.split 7 12 l277 (.split 7 13 l278 (.dead 7))))))))))))
noncomputable def d591 : Cert := (.split 11 0 l25 (.split 11 1 l90 (.split 11 2 l26 (.split 11 5 l27 (.split 11 6 l91 (.split 11 7 l28 (.split 11 8 l29 (.split 11 9 l92 (.split 11 10 l93 (.split 11 12 d589 (.split 11 13 l30 (.dead 11))))))))))))
noncomputable def d600 : Cert := (.split 2 0 l257 (.split 2 1 l80 (.split 2 4 d591 (.split 2 5 l258 (.split 2 6 (.leaf [11,4,5,13,0,7,8] [12,6,1,2] 1 1) (.split 2 7 l259 (.split 2 8 l260 (.split 2 9 l81 (.split 2 10 l82 (.split 2 12 l261 (.split 2 13 l262 (.dead 2))))))))))))
noncomputable def d622 : Cert := (.split 0 2 (.leaf [11,6,0,2] [12,5,13,7,1,9,10,3] 0 1) (.split 0 3 l250 (.split 0 4 (.leaf [11,6,1,2] [12,5,13,0,4] 0 1) (.split 0 5 l251 (.split 0 6 l304 (.split 0 8 (.leaf [11,6,0,8] [12,5,13,7,1,2,3] 1 1) (.split 0 9 l252 (.split 0 10 l253 (.split 0 11 (.leaf [11,6,0] [12,5,13,7,1,2,3] 0 1) (.split 0 12 l254 (.split 0 13 l255 (.dead 0))))))))))))
noncomputable def d634 : Cert := (.split 7 0 l272 (.split 7 2 (.leaf [11,6,0,7,2] [12,5,13,8,1,9,10,3] 0 1) (.split 7 3 l273 (.split 7 4 (.leaf [11,6,1,2] [12,5,13,0,7,4] 0 1) (.split 7 5 l274 (.split 7 6 (.leaf [11,6,0,7] [12,5,13,8,2,3] 1 1) (.split 7 9 l275 (.split 7 10 l276 (.split 7 11 (.leaf [11,6,0,7] [12,5,13,8,2,3] 0 1) (.split 7 12 l277 (.split 7 13 l278 (.dead 7))))))))))))
noncomputable def d639 : Cert := (.split 13 1 l289 (.split 13 2 l326 (.split 13 3 l290 (.split 13 4 l327 (.split 13 5 l291 (.split 13 7 d622 (.split 13 8 d634 (.split 13 9 l292 (.split 13 10 l293 (.split 13 11 l328 (.split 13 12 l294 (.dead 13))))))))))))
noncomputable def d660 : Cert := (.split 0 2 (.leaf [11,4,6,0,2] [12,5,13,7,1,9,10,3] 0 1) (.split 0 3 l250 (.split 0 4 l156 (.split 0 5 l251 (.split 0 6 l304 (.split 0 8 (.leaf [11,4,6,0,8] [12,5,13,7,1,2,3] 2 1) (.split 0 9 l252 (.split 0 10 l253 (.split 0 11 (.leaf [11,4,6,0] [12,5,13,7,1,2,3] 0 1) (.split 0 12 l254 (.split 0 13 l255 (.dead 0))))))))))))
noncomputable def d672 : Cert := (.split 7 0 l272 (.split 7 2 (.leaf [11,4,6,0,7,2] [12,5,13,8,1,9,10,3] 0 1) (.split 7 3 l273 (.split 7 4 l146 (.split 7 5 l274 (.split 7 6 (.leaf [11,4,6,0,7] [12,5,13,8,2,3] 2 1) (.split 7 9 l275 (.split 7 10 l276 (.split 7 11 (.leaf [11,4,6,0,7] [12,5,13,8,2,3] 0 1) (.split 7 12 l277 (.split 7 13 l278 (.dead 7))))))))))))
noncomputable def d677 : Cert := (.split 13 1 l289 (.split 13 2 l326 (.split 13 3 l290 (.split 13 4 l327 (.split 13 5 l291 (.split 13 7 d660 (.split 13 8 d672 (.split 13 9 l292 (.split 13 10 l293 (.split 13 11 l328 (.split 13 12 l294 (.dead 13))))))))))))
noncomputable def d679 : Cert := (.split 11 0 l25 (.split 11 1 (.leaf [11,1,2] [12,6,0,7,8] 0 1) (.split 11 2 l26 (.split 11 5 l27 (.split 11 6 d639 (.split 11 7 l28 (.split 11 8 l29 (.split 11 9 (.leaf [11,9,2] [12,6,0,7,8] 0 1) (.split 11 10 (.leaf [11,10,2] [12,6,0,7,8] 0 1) (.split 11 12 d677 (.split 11 13 l30 (.dead 11))))))))))))
noncomputable def d694 : Cert := (.split 2 0 l257 (.split 2 1 l161 (.split 2 4 l230 (.split 2 5 l258 (.split 2 6 (.leaf [11,3,5,13,0,7,8] [12,6,1,2] 0 1) (.split 2 7 l259 (.split 2 8 l260 (.split 2 9 l163 (.split 2 10 l164 (.split 2 12 l261 (.split 2 13 l262 (.dead 2))))))))))))
noncomputable def d697 : Cert := (.split 8 0 (.leaf [11,4,6,1,2] [12,5,13,0,7,8] 0 3) (.split 8 3 (.leaf [11,4,6,1,2] [12,5,13,0,7,8,3] 0 1) (.split 8 4 d600 (.split 8 5 (.leaf [11,4,6,1,2] [12,5,13,0,7,8] 0 1) (.split 8 6 d679 (.split 8 7 (.leaf [11,4,6,1,2] [12,5,13,0,7,8] 0 4) (.split 8 9 (.leaf [11,4,6,1,2] [12,5,13,0,7,8,9,10,3] 0 1) (.split 8 10 (.leaf [11,4,6,1,2] [12,5,13,0,7,8,10,3] 0 1) (.split 8 11 d694 (.split 8 12 (.leaf [11,4,6,1,2] [12,5,13,0,7,8] 0 0) (.split 8 13 (.leaf [11,4,6,1,2] [12,5,13,0,7,8] 0 2) (.dead 8))))))))))))
noncomputable def d734 : Cert := (.split 3 0 l438 (.split 3 1 l3 (.split 3 2 l83 (.split 3 6 l4 (.split 3 7 l439 (.split 3 8 l440 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l215 (.split 3 12 l7 (.split 3 13 l155 (.dead 3))))))))))))
noncomputable def d742 : Cert := (.split 10 0 (.leaf [11,4,9,10,0,7,8] [12,5,6,1,2,3] 1 1) (.split 10 1 l20 (.split 10 4 l21 (.split 10 5 d734 (.split 10 6 l22 (.split 10 7 (.leaf [11,4,9,10,7,8] [12,5,6,1,2,3] 1 1) (.split 10 8 (.leaf [11,4,9,10,8] [12,5,6,1,2,3] 1 1) (.split 10 9 l23 (.split 10 11 l419 (.split 10 12 l24 (.split 10 13 (.leaf [11,4,9,10,13,0,7,8] [12,5,6,1,2,3] 1 1) (.dead 10))))))))))))
noncomputable def d751 : Cert := (.split 8 0 l410 (.split 8 3 l411 (.split 8 4 d742 (.split 8 5 l412 (.split 8 6 l413 (.split 8 7 l414 (.split 8 9 l228 (.split 8 10 l415 (.split 8 11 l230 (.split 8 12 l416 (.split 8 13 l417 (.dead 8))))))))))))
noncomputable def d754 : Cert := (.split 6 2 l102 (.split 6 3 l399 (.split 6 4 l14 (.split 6 5 l400 (.split 6 7 l221 (.split 6 8 l222 (.split 6 9 (.leaf [11,3,5,13,0,1] [12,6,9,2,4] 0 2) (.split 6 10 l401 (.split 6 11 d751 (.split 6 12 l15 (.split 6 13 l402 (.dead 6))))))))))))
noncomputable def d787 : Cert := (.split 3 0 l438 (.split 3 1 l3 (.split 3 2 l472 (.split 3 6 l4 (.split 3 7 l439 (.split 3 8 l440 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 (.leaf [11,3] [12,6,1,2,9] 0 3) (.split 3 12 l7 (.split 3 13 l155 (.dead 3))))))))))))
noncomputable def d795 : Cert := (.split 10 0 (.leaf [11,4,9,10,0,7,8] [12,5,6,1,2,3] 2 1) (.split 10 1 l20 (.split 10 4 l21 (.split 10 5 d787 (.split 10 6 l22 (.split 10 7 (.leaf [11,4,9,10,7,8] [12,5,6,1,2,3] 2 1) (.split 10 8 (.leaf [11,4,9,10,8] [12,5,6,1,2,3] 2 1) (.split 10 9 l23 (.split 10 11 l419 (.split 10 12 l24 (.split 10 13 (.leaf [11,4,9,10,13,0,7,8] [12,5,6,1,2,3] 2 1) (.dead 10))))))))))))
noncomputable def d800 : Cert := (.split 8 0 l410 (.split 8 3 l411 (.split 8 4 l81 (.split 8 5 l412 (.split 8 6 l413 (.split 8 7 l414 (.split 8 9 d795 (.split 8 10 l415 (.split 8 11 l163 (.split 8 12 l416 (.split 8 13 l417 (.dead 8))))))))))))
noncomputable def d803 : Cert := (.split 6 2 (.leaf [11,3,5,13,0,1] [12,6,2,9] 0 2) (.split 6 3 l399 (.split 6 4 l14 (.split 6 5 l400 (.split 6 7 (.leaf [11,3,5,13,0,1] [12,6,7,8,2,9] 0 4) (.split 6 8 (.leaf [11,3,5,13,0,1] [12,6,8,2,9] 0 3) (.split 6 9 (.leaf [11,3,5,13,0,1] [12,6,9,2] 0 2) (.split 6 10 l401 (.split 6 11 d800 (.split 6 12 l15 (.split 6 13 l402 (.dead 6))))))))))))
noncomputable def d829 : Cert := (.split 9 0 (.leaf [11,4,9,0,7,8] [12,5,6,1,2,3] 2 1) (.split 9 1 l16 (.split 9 3 (.leaf [11,3,4,9] [12,6,1,2,10] 1 3) (.split 9 4 l17 (.split 9 5 (.leaf [11,3,5,13,0,7,8,9] [12,6,1,2,10] 2 3) (.split 9 6 l18 (.split 9 7 (.leaf [11,4,9,7,8] [12,5,6,1,2,3] 2 1) (.split 9 8 (.leaf [11,4,9,8] [12,5,6,1,2,3] 2 1) (.split 9 11 (.leaf [11,4,9] [12,5,6,1,2,3] 0 1) (.split 9 12 l19 (.split 9 13 (.leaf [11,4,9,13,0,7,8] [12,5,6,1,2,3] 2 1) (.dead 9))))))))))))
noncomputable def d834 : Cert := (.split 8 0 l410 (.split 8 3 l411 (.split 8 4 l82 (.split 8 5 l412 (.split 8 6 l413 (.split 8 7 l414 (.split 8 9 d829 (.split 8 10 l415 (.split 8 11 l164 (.split 8 12 l416 (.split 8 13 l417 (.dead 8))))))))))))
noncomputable def d837 : Cert := (.split 6 2 (.leaf [11,3,5,13,0,1] [12,6,2,10] 0 2) (.split 6 3 l399 (.split 6 4 l14 (.split 6 5 l400 (.split 6 7 (.leaf [11,3,5,13,0,1] [12,6,7,8,2,10] 0 4) (.split 6 8 (.leaf [11,3,5,13,0,1] [12,6,8,2,10] 0 3) (.split 6 9 l484 (.split 6 10 l401 (.split 6 11 d834 (.split 6 12 l15 (.split 6 13 l402 (.dead 6))))))))))))
noncomputable def d840 : Cert := (.split 2 0 (.leaf [11,3,4,9,10] [12,6,0,1,2] 1 2) (.split 2 1 (.leaf [11,3,4,9,10] [12,6,1,2] 1 2) (.split 2 4 d754 (.split 2 5 (.leaf [11,3,4,9,10] [12,5,6,1,2] 1 1) (.split 2 6 (.leaf [11,3,4,9,10] [12,6,1,2] 1 1) (.split 2 7 (.leaf [11,3,4,9,10] [12,6,1,2,7] 1 2) (.split 2 8 (.leaf [11,3,4,9,10] [12,6,1,2,8] 1 2) (.split 2 9 d803 (.split 2 10 d837 (.split 2 12 (.leaf [11,3,4,9,10] [12,6,1,2] 1 0) (.split 2 13 (.leaf [11,3,4,9,10] [12,6,1,2,13] 1 1) (.dead 2))))))))))))
noncomputable def d843 : Cert := (.split 1 0 (.leaf [11,4,9,2] [12,6,0,1] 0 2) (.split 1 3 (.leaf [11,4,9,2] [12,5,6,1,3] 0 1) (.split 1 4 l0 (.split 1 5 (.leaf [11,4,9,2] [12,5,6,1] 0 1) (.split 1 6 l1 (.split 1 7 (.leaf [11,4,9,2] [12,6,1,7] 0 2) (.split 1 8 (.leaf [11,4,9,2] [12,6,1,8] 0 2) (.split 1 10 (.leaf [11,4,9,2] [12,5,6,1,10,3] 0 1) (.split 1 11 d840 (.split 1 12 l2 (.split 1 13 (.leaf [11,4,9,2] [12,6,1,13] 0 1) (.dead 1))))))))))))
noncomputable def d885 : Cert := (.split 3 0 l438 (.split 3 1 l3 (.split 3 2 l472 (.split 3 6 l4 (.split 3 7 l439 (.split 3 8 l440 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l215 (.split 3 12 l7 (.split 3 13 l155 (.dead 3))))))))))))
noncomputable def d893 : Cert := (.split 10 0 l553 (.split 10 1 l20 (.split 10 4 l21 (.split 10 5 d885 (.split 10 6 l22 (.split 10 7 l554 (.split 10 8 l555 (.split 10 9 l23 (.split 10 11 l544 (.split 10 12 l24 (.split 10 13 l556 (.dead 10))))))))))))
noncomputable def d902 : Cert := (.split 8 0 l531 (.split 8 3 l532 (.split 8 4 d893 (.split 8 5 l533 (.split 8 6 l534 (.split 8 7 l535 (.split 8 9 l228 (.split 8 10 l229 (.split 8 11 l230 (.split 8 12 l536 (.split 8 13 l537 (.dead 8))))))))))))
noncomputable def d905 : Cert := (.split 6 2 l102 (.split 6 3 l522 (.split 6 4 l14 (.split 6 5 l523 (.split 6 7 l221 (.split 6 8 l222 (.split 6 9 (.leaf [11,3,5,13,0,1,10] [12,6,9,2,4] 1 0) (.split 6 10 l245 (.split 6 11 d902 (.split 6 12 l15 (.split 6 13 l524 (.dead 6))))))))))))
noncomputable def d932 : Cert := (.split 3 0 l438 (.split 3 1 l3 (.split 3 2 l472 (.split 3 6 l4 (.split 3 7 l439 (.split 3 8 l440 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l477 (.split 3 12 l7 (.split 3 13 l155 (.dead 3))))))))))))
noncomputable def d940 : Cert := (.split 10 0 l574 (.split 10 1 l20 (.split 10 4 l21 (.split 10 5 d932 (.split 10 6 l22 (.split 10 7 l575 (.split 10 8 l576 (.split 10 9 l23 (.split 10 11 l544 (.split 10 12 l24 (.split 10 13 l577 (.dead 10))))))))))))
noncomputable def d944 : Cert := (.split 8 0 l531 (.split 8 3 l532 (.split 8 4 l82 (.split 8 5 l533 (.split 8 6 l534 (.split 8 7 l535 (.split 8 9 l565 (.split 8 10 d940 (.split 8 11 l164 (.split 8 12 l536 (.split 8 13 l537 (.dead 8))))))))))))
noncomputable def d947 : Cert := (.split 2 0 l511 (.split 2 1 l512 (.split 2 4 d905 (.split 2 5 l513 (.split 2 6 l514 (.split 2 7 l515 (.split 2 8 l516 (.split 2 9 l517 (.split 2 10 d944 (.split 2 12 l518 (.split 2 13 l519 (.dead 2))))))))))))
noncomputable def d974 : Cert := (.split 3 0 l438 (.split 3 1 l3 (.split 3 2 l472 (.split 3 6 l4 (.split 3 7 l439 (.split 3 8 l440 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l215 (.split 3 12 l7 (.split 3 13 l155 (.dead 3))))))))))))
noncomputable def d982 : Cert := (.split 10 0 l553 (.split 10 1 l20 (.split 10 4 l21 (.split 10 5 d974 (.split 10 6 l22 (.split 10 7 l554 (.split 10 8 l555 (.split 10 9 l23 (.split 10 11 l544 (.split 10 12 l24 (.split 10 13 l556 (.dead 10))))))))))))
noncomputable def d991 : Cert := (.split 8 0 l531 (.split 8 3 l532 (.split 8 4 d982 (.split 8 5 l533 (.split 8 6 l534 (.split 8 7 l535 (.split 8 9 l228 (.split 8 10 l229 (.split 8 11 l230 (.split 8 12 l536 (.split 8 13 l537 (.dead 8))))))))))))
noncomputable def d994 : Cert := (.split 6 2 l102 (.split 6 3 l522 (.split 6 4 l14 (.split 6 5 l523 (.split 6 7 l221 (.split 6 8 l222 (.split 6 9 (.leaf [11,3,5,13,0,1] [12,6,9,2,4] 0 0) (.split 6 10 l245 (.split 6 11 d991 (.split 6 12 l15 (.split 6 13 l524 (.dead 6))))))))))))
noncomputable def d1029 : Cert := (.split 3 0 l438 (.split 3 1 l3 (.split 3 2 l472 (.split 3 6 l4 (.split 3 7 l439 (.split 3 8 l440 (.split 3 9 l5 (.split 3 10 l6 (.split 3 11 l477 (.split 3 12 l7 (.split 3 13 l155 (.dead 3))))))))))))
noncomputable def d1037 : Cert := (.split 10 0 l574 (.split 10 1 l20 (.split 10 4 l21 (.split 10 5 d1029 (.split 10 6 l22 (.split 10 7 l575 (.split 10 8 l576 (.split 10 9 l23 (.split 10 11 l544 (.split 10 12 l24 (.split 10 13 l577 (.dead 10))))))))))))
noncomputable def d1041 : Cert := (.split 8 0 l531 (.split 8 3 l532 (.split 8 4 l82 (.split 8 5 l533 (.split 8 6 l534 (.split 8 7 l535 (.split 8 9 l565 (.split 8 10 d1037 (.split 8 11 l164 (.split 8 12 l536 (.split 8 13 l537 (.dead 8))))))))))))
noncomputable def d1044 : Cert := (.split 6 2 (.leaf [11,3,5,13,0,1,9] [12,6,2,10] 0 2) (.split 6 3 l522 (.split 6 4 l14 (.split 6 5 l523 (.split 6 7 (.leaf [11,3,5,13,0,1,9] [12,6,7,8,2,10] 0 4) (.split 6 8 (.leaf [11,3,5,13,0,1,9] [12,6,8,2,10] 0 3) (.split 6 9 l484 (.split 6 10 (.leaf [11,3,5,13,0,1,9] [12,6,10,2] 0 2) (.split 6 11 d1041 (.split 6 12 l15 (.split 6 13 l524 (.dead 6))))))))))))
noncomputable def d1047 : Cert := (.split 2 0 l511 (.split 2 1 l512 (.split 2 4 d994 (.split 2 5 l513 (.split 2 6 l514 (.split 2 7 l515 (.split 2 8 l516 (.split 2 9 l517 (.split 2 10 d1044 (.split 2 12 l518 (.split 2 13 l519 (.dead 2))))))))))))
noncomputable def d1050 : Cert := (.split 1 0 (.leaf [11,3,4,10] [12,6,0,1] 1 2) (.split 1 3 (.leaf [11,4,10,2] [12,5,6,1,3] 0 1) (.split 1 4 l0 (.split 1 5 (.leaf [11,3,4,10] [12,5,6,1] 1 1) (.split 1 6 l1 (.split 1 7 (.leaf [11,3,4,10] [12,6,1,7] 1 2) (.split 1 8 (.leaf [11,3,4,10] [12,6,1,8] 1 2) (.split 1 10 d947 (.split 1 11 d1047 (.split 1 12 l2 (.split 1 13 (.leaf [11,3,4,10] [12,6,1,13] 1 1) (.dead 1))))))))))))
noncomputable def d1053 : Cert := (.split 9 0 (.leaf [11,3,4,10] [12,6,0,1,9] 1 2) (.split 9 1 l16 (.split 9 3 (.leaf [11,4,10,2] [12,5,6,1,9,3] 0 1) (.split 9 4 l17 (.split 9 5 (.leaf [11,3,4,10] [12,5,6,1,9] 1 1) (.split 9 6 l18 (.split 9 7 (.leaf [11,3,4,10] [12,6,1,9,7] 1 2) (.split 9 8 (.leaf [11,3,4,10] [12,6,1,9,8] 1 2) (.split 9 11 d1050 (.split 9 12 l19 (.split 9 13 (.leaf [11,3,4,10] [12,6,1,9,13] 1 1) (.dead 9))))))))))))
noncomputable def d1056 : Cert := (.split 4 0 (.leaf [11,4,0,7,8,2] [12,5,6,1,9,10,3] 0 1) (.split 4 1 d199 (.split 4 2 (.leaf [11,4,2] [12,5,6,1,9,10,3] 0 1) (.split 4 3 d454 (.split 4 6 d697 (.split 4 7 (.leaf [11,4,7,8,2] [12,5,6,1,9,10,3] 0 1) (.split 4 8 (.leaf [11,4,8,2] [12,5,6,1,9,10,3] 0 1) (.split 4 9 d843 (.split 4 10 d1053 (.split 4 11 (.leaf [11,4] [12,5,6,1,2,3] 0 1) (.split 4 13 (.leaf [11,4,13,0,7,8,2] [12,5,6,1,9,10,3] 0 1) (.dead 4))))))))))))
noncomputable def cert : Cert := d1056

set_option maxRecDepth 100000 in
theorem ok : chkTop 14 NN 11 12 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29803_aux

theorem PEqualNP.Outside.L_lib_29803 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29803_aux.sound 14 PEqualNP.Outside.L_lib_29803_aux.NN 11 12 PEqualNP.Outside.L_lib_29803_aux.arcs PEqualNP.Outside.L_lib_29803_aux.cert (by decide) PEqualNP.Outside.L_lib_29803_aux.ok
