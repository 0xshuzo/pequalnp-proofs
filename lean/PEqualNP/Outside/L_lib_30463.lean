import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30463_aux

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

def NN : List (List ℕ) := [[2, 8], [3, 7], [1, 3], [4, 11], [5, 13], [6, 15], [0, 2], [3, 4], [2, 9], [1, 10], [1, 2], [4, 12], [4, 5], [5, 14], [5, 6], [0, 6]]

def arcs : List ℕ := [2,8,35,39,65,67,100,107,133,141,166,175,192,194,227,228,258,265,289,298,321,322,356,364,388,389,421,430,453,454,480,486]

noncomputable def l8 : Cert := (.leaf [1,3,11,12,5,15,0,8,9] [7,4,13,14,6,2] 0 1)
noncomputable def l9 : Cert := (.leaf [1,3,11,12,5,15,0,8,9] [7,4,13,14,6,2] 0 4)
noncomputable def l10 : Cert := (.leaf [1,3,11,12,5,15,0,8,9] [7,4,13,14,6,2] 0 0)
noncomputable def l11 : Cert := (.leaf [1,3,11,12,5,15,0,8,9] [7,4,13,14,6,2,10] 0 5)
noncomputable def l12 : Cert := (.leaf [1,3,11,12,5,15,0,8,9] [7,4,13,14,6,2] 0 2)
noncomputable def l13 : Cert := (.leaf [1,3,11,12,5,15,0,8,9] [7,4,13,14,6,2] 0 3)
noncomputable def l14 : Cert := (.leaf [1,3,11,12,5,6,2] [7,4] 0 0)
noncomputable def l15 : Cert := (.leaf [1,3,11,12,5,15,0,2] [7,4,13,14,6] 0 1)
noncomputable def l16 : Cert := (.leaf [1,3,11,12,5,15,0,2] [7,4,13,14,6] 0 0)
noncomputable def l17 : Cert := (.leaf [1,3,11,12,5,15,0,2] [7,4,13,14,6] 0 2)
noncomputable def l18 : Cert := (.leaf [1,3,11,12,5,15,0,2] [7,4,13,14,6] 0 3)
noncomputable def l19 : Cert := (.leaf [1,3,11,12,5,6,2] [7,4,13] 0 1)
noncomputable def l20 : Cert := (.leaf [1,3,11,12,5,6,2] [7,4,13] 0 0)
noncomputable def l21 : Cert := (.leaf [1,3,11,12,5,6,2] [7,4,13,14] 0 1)
noncomputable def l22 : Cert := (.leaf [1,3,11,12,5,6,2] [7,4,13,14] 0 0)
noncomputable def l23 : Cert := (.leaf [1,3,11,12,5,6,2] [7,4,13,14] 0 2)
noncomputable def l105 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0] 0 1)
noncomputable def l106 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0] 0 4)
noncomputable def l107 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0] 0 0)
noncomputable def l108 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0] 0 2)
noncomputable def l109 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0] 0 3)
noncomputable def l110 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0] 0 5)
noncomputable def l111 : Cert := (.leaf [1,4,5,6,0,8,9] [7,3,2] 0 1)
noncomputable def l112 : Cert := (.leaf [1,4,5,15,0,8,9] [7,3,6,2] 0 1)
noncomputable def l113 : Cert := (.leaf [1,4,5,6,2] [7,3] 0 0)
noncomputable def l114 : Cert := (.leaf [1,4,5,6,0,8,9] [7,3,10,2] 0 1)
noncomputable def l115 : Cert := (.leaf [1,4,5,15,0,8,9] [7,3,13,14,6,2] 0 1)
noncomputable def l116 : Cert := (.leaf [1,4,5,15,0,8,9] [7,3,14,6,2] 0 1)
noncomputable def l117 : Cert := (.leaf [1,4,0,8,9] [7,3,11,12,5,6,2] 0 1)
noncomputable def l118 : Cert := (.leaf [1,4] [7,3,11,12,5,6,2] 0 1)
noncomputable def l119 : Cert := (.leaf [1,4,8,9] [7,3,11,12,5,6,2] 0 1)
noncomputable def l120 : Cert := (.leaf [1,4,9] [7,3,11,12,5,6,2] 0 1)
noncomputable def l121 : Cert := (.leaf [1,4,10] [7,3,11,12,5,6,2] 0 1)
noncomputable def l122 : Cert := (.leaf [1,4,15,0,8,9] [7,3,11,12,5,6,2] 0 1)
noncomputable def l123 : Cert := (.leaf [1,4,13,14,6,0,8,9] [7,3,11,12,5,2] 0 1)
noncomputable def l124 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5] 0 1)
noncomputable def l125 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5] 0 0)
noncomputable def l126 : Cert := (.leaf [1,4,13,14,6,0,8,9] [7,3,11,12,5,10,2] 0 1)
noncomputable def l127 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5] 0 2)
noncomputable def l128 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5] 0 3)
noncomputable def l129 : Cert := (.leaf [1,4,13,14,6] [7,3,11,12,5,15,0,2] 0 1)
noncomputable def l130 : Cert := (.leaf [1,4,13,14,6,8,9] [7,3,11,12,5,15,0,2] 0 1)
noncomputable def l131 : Cert := (.leaf [1,4,13,14,6,9] [7,3,11,12,5,15,0,2] 0 1)
noncomputable def l132 : Cert := (.leaf [1,4,13,14,6,10] [7,3,11,12,5,15,0,2] 0 1)
noncomputable def l133 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8] 0 6)
noncomputable def l134 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8] 0 1)
noncomputable def l135 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8] 0 4)
noncomputable def l136 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8] 0 0)
noncomputable def l137 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8] 0 2)
noncomputable def l138 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8] 0 3)
noncomputable def l139 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8] 0 5)
noncomputable def l157 : Cert := (.leaf [1,4,5,6,0,8,9] [7,3,11,2] 0 1)
noncomputable def l158 : Cert := (.leaf [1,4,5,6,2] [7,3,11] 0 1)
noncomputable def l159 : Cert := (.leaf [1,4,5,15,0,8,9] [7,3,11,6,2] 0 1)
noncomputable def l160 : Cert := (.leaf [1,4,5,6,2] [7,3,11] 0 0)
noncomputable def l161 : Cert := (.leaf [1,4,5,6,0,8,9] [7,3,11,10,2] 0 1)
noncomputable def l162 : Cert := (.leaf [1,4,5,15,0,8,9] [7,3,11,13,14,6,2] 0 1)
noncomputable def l163 : Cert := (.leaf [1,4,5,15,0,8,9] [7,3,11,14,6,2] 0 1)
noncomputable def l164 : Cert := (.leaf [1,4,5,6,0,8,9] [7,3,11,12,2] 0 1)
noncomputable def l165 : Cert := (.leaf [1,4,5,6,2] [7,3,11,12] 0 1)
noncomputable def l166 : Cert := (.leaf [1,4,5,15,0,8,9] [7,3,11,12,6,2] 0 1)
noncomputable def l167 : Cert := (.leaf [1,4,5,6,2] [7,3,11,12] 0 0)
noncomputable def l168 : Cert := (.leaf [1,4,5,6,0,8,9] [7,3,11,12,10,2] 0 1)
noncomputable def l169 : Cert := (.leaf [1,4,5,6,2] [7,3,11,12] 0 2)
noncomputable def l170 : Cert := (.leaf [1,4,5,15,0,8,9] [7,3,11,12,13,14,6,2] 0 1)
noncomputable def l171 : Cert := (.leaf [1,4,5,15,0,8,9] [7,3,11,12,14,6,2] 0 1)
noncomputable def l172 : Cert := (.leaf [1,4,13,0,8,9] [7,3,11,12,5,6,2] 0 1)
noncomputable def l173 : Cert := (.leaf [1,4,13] [7,3,11,12,5,6,2] 0 1)
noncomputable def l174 : Cert := (.leaf [1,4,13,8,9] [7,3,11,12,5,6,2] 0 1)
noncomputable def l175 : Cert := (.leaf [1,4,13,9] [7,3,11,12,5,6,2] 0 1)
noncomputable def l176 : Cert := (.leaf [1,4,13,10] [7,3,11,12,5,6,2] 0 1)
noncomputable def l177 : Cert := (.leaf [1,4,13,15,0,8,9] [7,3,11,12,5,6,2] 0 1)
noncomputable def l178 : Cert := (.leaf [1,4,13,14,0,8,9] [7,3,11,12,5,6,2] 0 1)
noncomputable def l179 : Cert := (.leaf [1,4,13,14] [7,3,11,12,5,6,2] 0 1)
noncomputable def l180 : Cert := (.leaf [1,4,13,14,8,9] [7,3,11,12,5,6,2] 0 1)
noncomputable def l181 : Cert := (.leaf [1,4,13,14,9] [7,3,11,12,5,6,2] 0 1)
noncomputable def l182 : Cert := (.leaf [1,4,13,14,10] [7,3,11,12,5,6,2] 0 1)
noncomputable def l183 : Cert := (.leaf [1,4,13,14,15,0,8,9] [7,3,11,12,5,6,2] 0 1)
noncomputable def l184 : Cert := (.leaf [1,4,13,14,6,0,8,9] [7,3,11,12,5,15,2] 0 1)
noncomputable def l185 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15] 0 1)
noncomputable def l186 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15] 0 4)
noncomputable def l187 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15] 0 0)
noncomputable def l188 : Cert := (.leaf [1,4,13,14,6,0,8,9] [7,3,11,12,5,15,10,2] 0 1)
noncomputable def l189 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15] 0 2)
noncomputable def l190 : Cert := (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15] 0 3)
noncomputable def l205 : Cert := (.leaf [1,4,5,15] [7,3,11,12,0,2] 1 1)
noncomputable def l207 : Cert := (.leaf [1,4,5,15,9] [7,3,11,12,0,2] 0 1)
noncomputable def l208 : Cert := (.leaf [1,4,5,15,13] [7,3,11,12,0,2] 2 1)
noncomputable def l209 : Cert := (.leaf [1,4,5,15,14] [7,3,11,12,0,2] 2 1)
noncomputable def l210 : Cert := (.leaf [1,4,5,6,0] [7,3,11,12,8,2] 0 1)
noncomputable def l211 : Cert := (.leaf [1,4,5,6,0] [7,3,11,12,8,2] 1 1)
noncomputable def l212 : Cert := (.leaf [1,4,5,6,0] [7,3,11,12,8,2] 3 1)
noncomputable def l215 : Cert := (.leaf [1,3,11,12,8,2] [7,4,5,6,0,13] 0 2)
noncomputable def l216 : Cert := (.leaf [1,3,11,12,8,2] [7,4,5,6,0,14] 0 2)
noncomputable def l243 : Cert := (.leaf [1,4,5,6] [7,3,11,12,9,10,2] 2 1)
noncomputable def l244 : Cert := (.leaf [1,3,11,12,9] [7,4,5,6,15] 0 3)
noncomputable def l252 : Cert := (.leaf [1,3,11,12,9] [7,4,5,15,13] 0 2)
noncomputable def l253 : Cert := (.leaf [1,3,11,12,9] [7,4,5,15,14] 0 2)
noncomputable def l255 : Cert := (.leaf [1,4,5,0,8,9] [7,3,11,12,15,6,2] 0 1)
noncomputable def l256 : Cert := (.leaf [1,4,5] [7,3,11,12,15,0,2] 1 1)
noncomputable def l257 : Cert := (.leaf [1,4,5,8,9] [7,3,11,12,15,0,2] 0 1)
noncomputable def l258 : Cert := (.leaf [1,4,5,9] [7,3,11,12,15,0,2] 0 1)
noncomputable def l259 : Cert := (.leaf [1,4,5,13] [7,3,11,12,15,0,2] 2 1)
noncomputable def l260 : Cert := (.leaf [1,4,5,14] [7,3,11,12,15,0,2] 2 1)
noncomputable def l263 : Cert := (.leaf [1,4,2] [7,3,11,12,5,6,0,8,9,10] 0 5)
noncomputable def l264 : Cert := (.leaf [1,3,11,12,5] [7,4,13,14,6,0,8,9,10] 0 4)
noncomputable def l266 : Cert := (.leaf [1,3,11,12] [7,4,5,6,0,8,9,10] 0 3)
noncomputable def l269 : Cert := (.leaf [1,3,11,12,5,15] [7,4,13,14,6,0,8,9,10] 0 4)
noncomputable def l270 : Cert := (.leaf [1,3,4,13,14] [7,0,8,9,10,6] 1 1)
noncomputable def l271 : Cert := (.leaf [1,3,4,13,14] [7,5,6,0,8,9,10] 1 2)
noncomputable def l272 : Cert := (.leaf [1,3,4,13,14] [7,6,0,8,9,10] 1 1)
noncomputable def l273 : Cert := (.leaf [1,3,4,13,14] [7,8,9,10,6,0] 1 1)
noncomputable def l274 : Cert := (.leaf [1,3,4,13,14] [7,9,10,6,0,8] 1 1)
noncomputable def l275 : Cert := (.leaf [1,3,4,13,14] [7,10,6,0,8,9] 1 1)
noncomputable def l276 : Cert := (.leaf [1,3,4,13,14] [7,11,12,5,6,0,8,9,10] 1 4)
noncomputable def l277 : Cert := (.leaf [1,3,4,13,14] [7,12,5,6,0,8,9,10] 1 3)
noncomputable def l278 : Cert := (.leaf [1,3,4,13,14] [7,15,0,8,9,10,6] 1 2)
noncomputable def l285 : Cert := (.leaf [1,4,5,15,8,9] [7,3,11,12,0,2] 0 1)
noncomputable def l286 : Cert := (.leaf [1,3,11,12,8,2] [7,4,5,6,0,9,10] 0 3)
noncomputable def l287 : Cert := (.leaf [1,3,11,12,8,2] [7,4,5,6,0,10] 0 3)
noncomputable def l310 : Cert := (.leaf [1,3,4,13,14] [7,2,0] 1 1)
noncomputable def l311 : Cert := (.leaf [1,3,4,13,14] [7,2,5,6] 1 1)
noncomputable def l312 : Cert := (.leaf [1,3,4,13,14] [7,2,8] 1 1)
noncomputable def l313 : Cert := (.leaf [1,3,4,13,14] [7,2,9,10] 1 1)
noncomputable def l314 : Cert := (.leaf [1,3,4,13,14] [7,2,11,12,5,6] 1 1)
noncomputable def l315 : Cert := (.leaf [1,3,4,13,14] [7,2,12,5,6] 1 1)
noncomputable def l316 : Cert := (.leaf [1,3,4,13,14] [7,2,15,0] 1 1)
noncomputable def l333 : Cert := (.leaf [1,4,6,0] [7,3,11,12,5,15,8,2] 0 1)
noncomputable def l334 : Cert := (.leaf [1,4,6,0] [7,3,11,12,5,15,8,2] 1 1)
noncomputable def l335 : Cert := (.leaf [1,4,6,0] [7,3,11,12,5,15,8,2] 2 1)
noncomputable def l336 : Cert := (.leaf [1,4,6,0,9] [7,3,11,12,5,15,8,2] 0 1)
noncomputable def l337 : Cert := (.leaf [1,4,6,0,10] [7,3,11,12,5,15,8,2] 0 1)
noncomputable def l349 : Cert := (.leaf [1,4,6,0,8] [7,3,11,12,5,15,9,10,2] 0 1)
noncomputable def l350 : Cert := (.leaf [1,4,6,0,8] [7,3,11,12,5,15,9,10,2] 1 1)
noncomputable def l351 : Cert := (.leaf [1,4,5,15,9] [7,13,14,6,0,8] 0 3)
noncomputable def l360 : Cert := (.leaf [1,3,4,13] [7,14,6,0,8,9,10] 1 2)
noncomputable def l363 : Cert := (.leaf [1,4,5,15] [7,14,6,0,8,9,10] 1 2)
noncomputable def l364 : Cert := (.leaf [1,4,5,15,13] [7,14,6,0,8,9,10] 2 2)
noncomputable def l365 : Cert := (.leaf [1,4,13,6,2] [7,14,5,15,0] 0 1)
noncomputable def l367 : Cert := (.leaf [1,4,13,6,2] [7,14,5,15,0,8] 0 1)
noncomputable def l369 : Cert := (.leaf [1,4,13,6,2] [7,14,5,15] 0 1)
noncomputable def l377 : Cert := (.leaf [1,4,5,15,9] [7,14,6,0,8] 0 2)
noncomputable def l378 : Cert := (.leaf [1,4,5,15,9] [7,14,6,0,8,10] 0 2)
noncomputable def l379 : Cert := (.leaf [1,4,14,6,2] [7,3,11,12,5,15,0,13] 0 4)
noncomputable def l380 : Cert := (.leaf [1,4,14,6,2] [7,3,11,12,5,15,0,8,13] 0 4)
noncomputable def l392 : Cert := (.leaf [1,3,0,2] [7,4,13,14,11] 0 1)
noncomputable def l393 : Cert := (.leaf [1,3,5,6,2] [7,4,13,14,11] 0 1)
noncomputable def l394 : Cert := (.leaf [1,3,8,2] [7,4,13,14,11] 0 1)
noncomputable def l395 : Cert := (.leaf [1,3,9] [7,4,13,14,11] 0 1)
noncomputable def l396 : Cert := (.leaf [1,4,13,14,11] [7,3,12,5,6,2] 1 1)
noncomputable def l397 : Cert := (.leaf [1,3,15,0,2] [7,4,13,14,11] 0 1)
noncomputable def l418 : Cert := (.leaf [1,3,11,0,2] [7,4,13,14,12] 0 1)
noncomputable def l419 : Cert := (.leaf [1,4,13,14,12] [7,3,11,5,6,2] 1 1)
noncomputable def l420 : Cert := (.leaf [1,3,11,8,2] [7,4,13,14,12] 0 1)
noncomputable def l421 : Cert := (.leaf [1,3,11,9] [7,4,13,14,12] 0 1)
noncomputable def l422 : Cert := (.leaf [1,4,13,14,12] [7,3,11,15,0,2] 1 1)
noncomputable def l423 : Cert := (.leaf [1,3] [7,4,5,6,0,8,9,10,13] 0 2)
noncomputable def l427 : Cert := (.leaf [1,3,11,12,5] [7,4,13,14,6,0,8,9,10] 0 2)
noncomputable def l428 : Cert := (.leaf [1,3,11] [7,4,5,6,0,8,9,10,13] 0 2)
noncomputable def l429 : Cert := (.leaf [1,3,11,12] [7,4,5,6,0,8,9,10,13] 0 2)
noncomputable def l430 : Cert := (.leaf [1,3,11,12,5,15] [7,4,13,14,6,0,8,9,10] 0 2)
noncomputable def l448 : Cert := (.leaf [1,3,11,12,8,2] [7,4,5,6,0,9,10,13] 0 2)
noncomputable def l449 : Cert := (.leaf [1,3,11,12,8,2] [7,4,5,6,0,10,13] 0 2)
noncomputable def l483 : Cert := (.leaf [1,4,11] [7,3,0,2] 1 1)
noncomputable def l484 : Cert := (.leaf [1,4,11] [7,3,5,6,2] 1 1)
noncomputable def l485 : Cert := (.leaf [1,4,11] [7,3,8,2] 1 1)
noncomputable def l486 : Cert := (.leaf [1,3,9] [7,4,11] 0 1)
noncomputable def l487 : Cert := (.leaf [1,4,11] [7,3,12,5,6,2] 1 1)
noncomputable def l488 : Cert := (.leaf [1,4,11] [7,3,15,0,2] 1 1)
noncomputable def l513 : Cert := (.leaf [1,4,12] [7,3,11,0,2] 1 1)
noncomputable def l514 : Cert := (.leaf [1,4,12] [7,3,11,5,6,2] 1 1)
noncomputable def l515 : Cert := (.leaf [1,4,12] [7,3,11,8,2] 1 1)
noncomputable def l516 : Cert := (.leaf [1,4,12] [7,3,11,9,10,2] 1 1)
noncomputable def l517 : Cert := (.leaf [1,4,12] [7,3,11,15,0,2] 1 1)
noncomputable def l518 : Cert := (.leaf [1,3] [7,4,5,6,0,8,9,10,14] 0 2)
noncomputable def l519 : Cert := (.leaf [1,4,2] [7,3,11,12,5,6,0,8,9,10,14] 0 4)
noncomputable def l520 : Cert := (.leaf [1,4,6,2] [7,3,11,12,5,15,0,8,9,10,14] 0 4)
noncomputable def l521 : Cert := (.leaf [1,3,11,12,5] [7,4,13,14,6,0,8,9,10] 0 3)
noncomputable def l522 : Cert := (.leaf [1,3,11] [7,4,5,6,0,8,9,10,14] 0 2)
noncomputable def l523 : Cert := (.leaf [1,3,11,12] [7,4,5,6,0,8,9,10,14] 0 2)
noncomputable def l526 : Cert := (.leaf [1,3,11,12,5,15] [7,4,13,14,6,0,8,9,10] 0 3)
noncomputable def l527 : Cert := (.leaf [1,3,4,13] [7,0,8,9,10,14,6] 1 1)
noncomputable def l528 : Cert := (.leaf [1,3,4,13] [7,5,6,0,8,9,10,14] 1 1)
noncomputable def l529 : Cert := (.leaf [1,3,4,13] [7,6,0,8,9,10,14] 1 1)
noncomputable def l530 : Cert := (.leaf [1,3,4,13] [7,8,9,10,14,6,0] 1 1)
noncomputable def l531 : Cert := (.leaf [1,3,4,13] [7,9,10,14,6,0,8] 1 1)
noncomputable def l532 : Cert := (.leaf [1,3,4,13] [7,10,14,6,0,8,9] 1 1)
noncomputable def l533 : Cert := (.leaf [1,3,4,13] [7,11,12,5,6,0,8,9,10,14] 1 3)
noncomputable def l534 : Cert := (.leaf [1,3,4,13] [7,12,5,6,0,8,9,10,14] 1 2)
noncomputable def l535 : Cert := (.leaf [1,3,4,13] [7,14,6,0,8,9,10] 1 1)
noncomputable def l536 : Cert := (.leaf [1,3,4,13] [7,15,0,8,9,10,14,5] 1 1)
noncomputable def l543 : Cert := (.leaf [1,3,11,12,8,2] [7,4,5,6,0,9,10,14] 0 2)
noncomputable def l544 : Cert := (.leaf [1,3,11,12,8,2] [7,4,5,6,0,10,14] 0 2)
noncomputable def l554 : Cert := (.leaf [1,4,5,15,0,2] [7,3,11,12,9,10,14,6] 0 1)
noncomputable def l555 : Cert := (.leaf [1,4,5,15,0,2] [7,3,11,12,9,10,14,6] 0 2)
noncomputable def l556 : Cert := (.leaf [1,4,5,15,0,2] [7,3,11,12,9,10,14,6] 0 3)
noncomputable def l569 : Cert := (.leaf [1,4,14,6,2] [7,3,11,12,5,13] 0 1)
noncomputable def l570 : Cert := (.leaf [1,4,14,6,2] [7,3,11,12,5,15,13] 0 1)
noncomputable def l584 : Cert := (.leaf [1,3,4,13] [7,2,0] 1 1)
noncomputable def l585 : Cert := (.leaf [1,3,4,13] [7,2,5,6] 1 1)
noncomputable def l586 : Cert := (.leaf [1,3,4,13] [7,2,8] 1 1)
noncomputable def l587 : Cert := (.leaf [1,3,4,13] [7,2,9,10] 1 1)
noncomputable def l588 : Cert := (.leaf [1,3,4,13] [7,2,11,12,5,6] 1 1)
noncomputable def l589 : Cert := (.leaf [1,3,4,13] [7,2,12,5,6] 1 1)
noncomputable def l590 : Cert := (.leaf [1,3,4,13] [7,2,15,0] 1 1)
noncomputable def l611 : Cert := (.leaf [1,3,0,2] [7,4,5,15,14] 0 2)
noncomputable def l612 : Cert := (.leaf [1,3,8,2] [7,4,5,15,14] 0 2)
noncomputable def l613 : Cert := (.leaf [1,3,9] [7,4,5,15,14] 0 2)
noncomputable def l614 : Cert := (.leaf [1,3,11,0,2] [7,4,5,15,14] 0 2)
noncomputable def l615 : Cert := (.leaf [1,3,11,8,2] [7,4,5,15,14] 0 2)
noncomputable def l616 : Cert := (.leaf [1,3,11,9] [7,4,5,15,14] 0 2)
noncomputable def l651 : Cert := (.leaf [1,6,2] [7,3,4,5,15,0] 0 1)
noncomputable def l652 : Cert := (.leaf [1,6,2] [7,4,5,15,0] 0 1)
noncomputable def l653 : Cert := (.leaf [1,6,2] [7,4,5,15,0] 0 2)
noncomputable def l654 : Cert := (.leaf [1,6,2] [7,4,5,15,0] 0 0)
noncomputable def l655 : Cert := (.leaf [1,6,2] [7,4,5,15,0,11] 0 1)
noncomputable def l656 : Cert := (.leaf [1,6,2] [7,4,5,15,0,12] 0 1)
noncomputable def l657 : Cert := (.leaf [1,6,2] [7,4,5,15,0,13] 0 2)
noncomputable def l658 : Cert := (.leaf [1,6,2] [7,4,5,15,0,14] 0 2)
noncomputable def l659 : Cert := (.leaf [1,6,2] [7,4,5,15,0] 0 3)
noncomputable def l681 : Cert := (.leaf [1,6,2] [7,4,5,15,0,8] 0 4)
noncomputable def l682 : Cert := (.leaf [1,6,2] [7,3,4,5,15,0,8] 0 1)
noncomputable def l683 : Cert := (.leaf [1,6,2] [7,4,5,15,0,8] 0 1)
noncomputable def l684 : Cert := (.leaf [1,6,2] [7,4,5,15,0,8] 0 2)
noncomputable def l685 : Cert := (.leaf [1,6,2] [7,4,5,15,0,8] 0 0)
noncomputable def l686 : Cert := (.leaf [1,6,2] [7,4,5,15,0,8,11] 0 1)
noncomputable def l687 : Cert := (.leaf [1,6,2] [7,4,5,15,0,8,12] 0 1)
noncomputable def l688 : Cert := (.leaf [1,6,2] [7,4,5,15,0,8,13] 0 2)
noncomputable def l689 : Cert := (.leaf [1,6,2] [7,4,5,15,0,8,14] 0 2)
noncomputable def l690 : Cert := (.leaf [1,6,2] [7,4,5,15,0,8] 0 3)
noncomputable def l733 : Cert := (.leaf [1,6,0,8,9] [7,3,4,5,15,2] 0 1)
noncomputable def l734 : Cert := (.leaf [1,6,2] [7,3,4,5,15] 0 1)
noncomputable def l735 : Cert := (.leaf [1,6,2] [7,4,5,15] 0 1)
noncomputable def l736 : Cert := (.leaf [1,6,2] [7,4,5,15] 0 2)
noncomputable def l737 : Cert := (.leaf [1,6,2] [7,4,5,15] 0 0)
noncomputable def l738 : Cert := (.leaf [1,6,0,8,9] [7,3,4,5,15,10,2] 0 1)
noncomputable def l739 : Cert := (.leaf [1,6,2] [7,4,5,15,11] 0 1)
noncomputable def l740 : Cert := (.leaf [1,6,2] [7,4,5,15,12] 0 1)
noncomputable def l741 : Cert := (.leaf [1,6,2] [7,4,5,15,13] 0 2)
noncomputable def l742 : Cert := (.leaf [1,6,2] [7,4,5,15,14] 0 2)
noncomputable def l743 : Cert := (.leaf [1,6,0] [7,3,4,5,15,8,2] 0 1)
noncomputable def l744 : Cert := (.leaf [1,6,0] [7,3,4,5,15,8,2] 1 1)
noncomputable def l745 : Cert := (.leaf [1,6,0,9] [7,3,4,5,15,8,2] 0 1)
noncomputable def l746 : Cert := (.leaf [1,6,0,10] [7,3,4,5,15,8,2] 0 1)
noncomputable def l761 : Cert := (.leaf [1,3,11,12,5,15,9] [7,4,13,14,6,0,8,10] 0 4)
noncomputable def l762 : Cert := (.leaf [1,13,14,6,2] [7,3,4,5,15,0] 0 1)
noncomputable def l763 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0] 0 1)
noncomputable def l764 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0] 0 2)
noncomputable def l765 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0] 0 0)
noncomputable def l766 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,11] 0 1)
noncomputable def l767 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,12] 0 1)
noncomputable def l768 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0] 0 3)
noncomputable def l769 : Cert := (.leaf [1,13,5,6,0,8,9] [7,3,2] 0 1)
noncomputable def l770 : Cert := (.leaf [1,13,5,15,0,8,9] [7,3,6,2] 0 1)
noncomputable def l771 : Cert := (.leaf [1,13,5,6,2] [7,3] 0 0)
noncomputable def l772 : Cert := (.leaf [1,13,5,6,0,8,9] [7,3,10,2] 0 1)
noncomputable def l773 : Cert := (.leaf [1,13,5,15,0,8,9] [7,3,14,6,2] 0 1)
noncomputable def l774 : Cert := (.leaf [1,13,5,6,0,8,9] [7,3,4,2] 0 1)
noncomputable def l775 : Cert := (.leaf [1,13,5,6,2] [7,3,4] 0 1)
noncomputable def l776 : Cert := (.leaf [1,13,5,15,0,8,9] [7,3,4,6,2] 0 1)
noncomputable def l777 : Cert := (.leaf [1,13,5,6,0,8,9] [7,3,4,10,2] 0 1)
noncomputable def l778 : Cert := (.leaf [1,13,5,6,2] [7,4,11] 0 1)
noncomputable def l779 : Cert := (.leaf [1,13,5,6,2] [7,4,12] 0 1)
noncomputable def l780 : Cert := (.leaf [1,13,5,15,0,8,9] [7,3,4,14,6,2] 0 1)
noncomputable def l781 : Cert := (.leaf [1,13,14,6,0,8,9] [7,3,4,5,2] 0 1)
noncomputable def l782 : Cert := (.leaf [1,13,14,6,2] [7,3,4,5] 0 1)
noncomputable def l783 : Cert := (.leaf [1,13,14,6,2] [7,4,5] 0 1)
noncomputable def l784 : Cert := (.leaf [1,13,14,6,2] [7,4,5] 0 0)
noncomputable def l785 : Cert := (.leaf [1,13,14,6,0,8,9] [7,3,4,5,10,2] 0 1)
noncomputable def l786 : Cert := (.leaf [1,13,14,6,2] [7,4,5,11] 0 1)
noncomputable def l787 : Cert := (.leaf [1,13,14,6,2] [7,4,5,12] 0 1)
noncomputable def l788 : Cert := (.leaf [1,13,14,6] [7,3,4,5,15,0,2] 0 1)
noncomputable def l789 : Cert := (.leaf [1,13,14,6,8,9] [7,3,4,5,15,0,2] 0 1)
noncomputable def l790 : Cert := (.leaf [1,13,14,6,9] [7,3,4,5,15,0,2] 0 1)
noncomputable def l791 : Cert := (.leaf [1,13,14,6,10] [7,3,4,5,15,0,2] 0 1)
noncomputable def l792 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8] 0 4)
noncomputable def l793 : Cert := (.leaf [1,13,14,6,2] [7,3,4,5,15,0,8] 0 1)
noncomputable def l794 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8] 0 1)
noncomputable def l795 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8] 0 2)
noncomputable def l796 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8] 0 0)
noncomputable def l797 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8,11] 0 1)
noncomputable def l798 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8,12] 0 1)
noncomputable def l799 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8] 0 3)
noncomputable def l800 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9] 0 4)
noncomputable def l801 : Cert := (.leaf [1,13,14,6,2] [7,3,4,5,15,0,8,9] 0 1)
noncomputable def l802 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9] 0 1)
noncomputable def l803 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9] 0 2)
noncomputable def l804 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9] 0 0)
noncomputable def l805 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9] 0 5)
noncomputable def l806 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9,11] 0 1)
noncomputable def l807 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9,12] 0 1)
noncomputable def l808 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9] 0 3)
noncomputable def l819 : Cert := (.leaf [1,13,5,6,0,8,9] [7,3,11,2] 0 1)
noncomputable def l820 : Cert := (.leaf [1,13,5,6,2] [7,3,11] 0 1)
noncomputable def l821 : Cert := (.leaf [1,13,5,15,0,8,9] [7,3,11,6,2] 0 1)
noncomputable def l822 : Cert := (.leaf [1,13,5,6,2] [7,3,11] 0 0)
noncomputable def l823 : Cert := (.leaf [1,13,5,6,0,8,9] [7,3,11,10,2] 0 1)
noncomputable def l824 : Cert := (.leaf [1,13,5,15,0,8,9] [7,3,11,14,6,2] 0 1)
noncomputable def l825 : Cert := (.leaf [1,13,5,6,0,8,9] [7,3,11,12,2] 0 1)
noncomputable def l826 : Cert := (.leaf [1,13,5,6,2] [7,3,11,12] 0 1)
noncomputable def l827 : Cert := (.leaf [1,13,5,15,0,8,9] [7,3,11,12,6,2] 0 1)
noncomputable def l828 : Cert := (.leaf [1,13,5,6,2] [7,3,11,12] 0 0)
noncomputable def l829 : Cert := (.leaf [1,13,5,6,0,8,9] [7,3,11,12,10,2] 0 1)
noncomputable def l830 : Cert := (.leaf [1,13,5,6,2] [7,3,11,12] 0 2)
noncomputable def l831 : Cert := (.leaf [1,13,5,15,0,8,9] [7,3,11,12,14,6,2] 0 1)
noncomputable def l832 : Cert := (.leaf [1,13,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l833 : Cert := (.leaf [1,13] [7,3,4,5,6,2] 0 1)
noncomputable def l834 : Cert := (.leaf [1,13,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l835 : Cert := (.leaf [1,13,9] [7,3,4,5,6,2] 0 1)
noncomputable def l836 : Cert := (.leaf [1,13,10] [7,3,4,5,6,2] 0 1)
noncomputable def l837 : Cert := (.leaf [1,13,15,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l838 : Cert := (.leaf [1,13,14,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l839 : Cert := (.leaf [1,13,14] [7,3,4,5,6,2] 0 1)
noncomputable def l840 : Cert := (.leaf [1,13,14,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l841 : Cert := (.leaf [1,13,14,9] [7,3,4,5,6,2] 0 1)
noncomputable def l842 : Cert := (.leaf [1,13,14,10] [7,3,4,5,6,2] 0 1)
noncomputable def l843 : Cert := (.leaf [1,13,14,15,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l844 : Cert := (.leaf [1,13,14,6,0,8,9] [7,3,4,5,15,2] 0 1)
noncomputable def l845 : Cert := (.leaf [1,13,14,6,2] [7,3,4,5,15] 0 1)
noncomputable def l846 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15] 0 1)
noncomputable def l847 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15] 0 2)
noncomputable def l848 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15] 0 0)
noncomputable def l849 : Cert := (.leaf [1,13,14,6,0,8,9] [7,3,4,5,15,10,2] 0 1)
noncomputable def l850 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,11] 0 1)
noncomputable def l851 : Cert := (.leaf [1,13,14,6,2] [7,4,5,15,12] 0 1)
noncomputable def l856 : Cert := (.leaf [1,3,11,12,13,14] [7,4,5,6,0,8,9,10] 1 3)
noncomputable def l865 : Cert := (.leaf [1,13,11,12,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l866 : Cert := (.leaf [1,13,12,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l867 : Cert := (.leaf [1,13,5,15,8,9] [7,3,11,12,0,2] 0 1)
noncomputable def l868 : Cert := (.leaf [1,13,5,15,9] [7,3,11,12,0,2] 0 1)
noncomputable def l869 : Cert := (.leaf [1,13,5,15] [7,3,11,12,0,2] 1 1)
noncomputable def l870 : Cert := (.leaf [1,13,5,15,14] [7,3,11,12,0,2] 2 1)
noncomputable def l871 : Cert := (.leaf [1,13,5,6,0] [7,3,11,12,8,2] 0 1)
noncomputable def l872 : Cert := (.leaf [1,13,5,6,0] [7,3,11,12,8,2] 3 1)
noncomputable def l882 : Cert := (.leaf [1,13,11,12,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l883 : Cert := (.leaf [1,13,12,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l885 : Cert := (.leaf [1,13,5,15] [7,3,11,12,8,2] 1 1)
noncomputable def l886 : Cert := (.leaf [1,13,5,15,14] [7,3,11,12,8,2] 2 1)
noncomputable def l890 : Cert := (.leaf [1,13,5,15,0,2] [7,3,11,12,9,10,6] 0 1)
noncomputable def l892 : Cert := (.leaf [1,13,5,15,0,2] [7,3,11,12,9,10,6] 0 2)
noncomputable def l893 : Cert := (.leaf [1,13,5,15,0,2] [7,3,11,12,9,10,6] 0 3)
noncomputable def l895 : Cert := (.leaf [1,13,11,12,9] [7,3,4,5,6,2] 0 1)
noncomputable def l896 : Cert := (.leaf [1,13,12,9] [7,3,4,5,6,2] 0 1)
noncomputable def l898 : Cert := (.leaf [1,13,5,0,8,9] [7,3,11,12,15,6,2] 0 1)
noncomputable def l899 : Cert := (.leaf [1,13,5,8,9] [7,3,11,12,15,0,2] 0 1)
noncomputable def l900 : Cert := (.leaf [1,13,5,9] [7,3,11,12,15,0,2] 0 1)
noncomputable def l901 : Cert := (.leaf [1,13,5] [7,3,11,12,15,0,2] 1 1)
noncomputable def l902 : Cert := (.leaf [1,13,5,14] [7,3,11,12,15,0,2] 2 1)
noncomputable def l905 : Cert := (.leaf [1,13,11,12,15,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l906 : Cert := (.leaf [1,13,12,15,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l908 : Cert := (.leaf [1,13,5,6,2] [7,3,11,12,15,14] 0 1)
noncomputable def l912 : Cert := (.leaf [1,13,5,6] [7,3,11,12,9,10,2] 2 1)
noncomputable def l948 : Cert := (.leaf [1,13,5,15,8,9] [7,3,4,0,2] 0 1)
noncomputable def l949 : Cert := (.leaf [1,13,5,15,9] [7,3,4,0,2] 0 1)
noncomputable def l950 : Cert := (.leaf [1,13,5,15] [7,3,4,0,2] 1 1)
noncomputable def l952 : Cert := (.leaf [1,13,5,6,0] [7,3,4,8,2] 0 1)
noncomputable def l953 : Cert := (.leaf [1,3,4,8,2] [7,13,5,6,0] 0 3)
noncomputable def l956 : Cert := (.leaf [1,3,4,8,2] [7,13,5,6,0] 0 1)
noncomputable def l957 : Cert := (.leaf [1,3,4,8,2] [7,13,14,6,0] 0 2)
noncomputable def l973 : Cert := (.leaf [1,13,5,15] [7,3,4,8,2] 1 1)
noncomputable def l989 : Cert := (.leaf [1,3,4,9] [7,13,5,6] 0 2)
noncomputable def l990 : Cert := (.leaf [1,3,4,9] [7,13,5,6,11,12] 0 2)
noncomputable def l991 : Cert := (.leaf [1,3,4,9] [7,13,5,6,12] 0 2)
noncomputable def l992 : Cert := (.leaf [1,3,4,9] [7,13,5,6,15] 0 3)
noncomputable def l1004 : Cert := (.leaf [1,13,5,0,8,9] [7,3,4,15,6,2] 0 1)
noncomputable def l1005 : Cert := (.leaf [1,13,5,8,9] [7,3,4,15,0,2] 0 1)
noncomputable def l1006 : Cert := (.leaf [1,13,5,9] [7,3,4,15,0,2] 0 1)
noncomputable def l1007 : Cert := (.leaf [1,13,5] [7,3,4,15,0,2] 1 1)
noncomputable def l1008 : Cert := (.leaf [1,13,5,14] [7,3,4,15,0,2] 2 1)
noncomputable def l1054 : Cert := (.leaf [1,13,14,11,12,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1055 : Cert := (.leaf [1,13,14,11,12,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1056 : Cert := (.leaf [1,13,14,11,12,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1057 : Cert := (.leaf [1,13,14,11,12] [7,3,4,5,6,2] 1 1)
noncomputable def l1058 : Cert := (.leaf [1,13,14,11,12,15,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1068 : Cert := (.leaf [1,13,14,12,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1069 : Cert := (.leaf [1,13,14,12,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1070 : Cert := (.leaf [1,13,14,12,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1071 : Cert := (.leaf [1,13,14,12] [7,3,4,5,6,2] 1 1)
noncomputable def l1072 : Cert := (.leaf [1,13,14,12,15,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1074 : Cert := (.leaf [1,13,14,2] [7,3,4,5,6] 0 1)
noncomputable def l1075 : Cert := (.leaf [1,13,14,2] [7,4,5,6] 0 2)
noncomputable def l1076 : Cert := (.leaf [1,13,14,2] [7,4,5,6,11] 0 1)
noncomputable def l1077 : Cert := (.leaf [1,13,14,2] [7,4,5,6,12] 0 1)
noncomputable def l1078 : Cert := (.leaf [1,13,14,2] [7,4,5,6,15] 0 3)
noncomputable def l1080 : Cert := (.leaf [1,13,14,6,0] [7,3,4,5,15,8,2] 0 1)
noncomputable def l1081 : Cert := (.leaf [1,13,14,6,0] [7,3,4,5,15,8,2] 3 1)
noncomputable def l1082 : Cert := (.leaf [1,13,14,6,0,9] [7,3,4,5,15,8,2] 0 1)
noncomputable def l1083 : Cert := (.leaf [1,13,14,6,0,10] [7,3,4,5,15,8,2] 0 1)
noncomputable def l1084 : Cert := (.leaf [1,13,14,6,0] [7,3,4,5,15,8,2] 1 1)
noncomputable def l1085 : Cert := (.leaf [1,13,14,6,0] [7,3,4,5,15,8,2] 2 1)
noncomputable def l1093 : Cert := (.leaf [1,3,11,12,5,15,9] [7,4,13,14,6,0,8,10] 0 2)
noncomputable def l1096 : Cert := (.leaf [1,3,0,2] [7,4,5,15,13] 0 2)
noncomputable def l1097 : Cert := (.leaf [1,3,8,2] [7,4,5,15,13] 0 2)
noncomputable def l1098 : Cert := (.leaf [1,3,9] [7,4,5,15,13] 0 2)
noncomputable def l1100 : Cert := (.leaf [1,13,5,15] [7,3,11,0,2] 1 1)
noncomputable def l1101 : Cert := (.leaf [1,13,5,15] [7,3,11,8,2] 1 1)
noncomputable def l1102 : Cert := (.leaf [1,3,11,9] [7,4,5,15,13] 0 2)
noncomputable def l1103 : Cert := (.leaf [1,3,4] [7,0,8,9,10,13,5,6] 0 1)
noncomputable def l1104 : Cert := (.leaf [1,3,4] [7,5,15,13] 0 1)
noncomputable def l1105 : Cert := (.leaf [1,3,4] [7,6,0,8,9,10,13,5] 0 1)
noncomputable def l1107 : Cert := (.leaf [1,3,4] [7,9,10,13,5,15] 0 3)
noncomputable def l1108 : Cert := (.leaf [1,3,4] [7,10,13,5,15] 0 2)
noncomputable def l1109 : Cert := (.leaf [1,3,4] [7,11,12,5,15,13] 0 3)
noncomputable def l1110 : Cert := (.leaf [1,3,4] [7,12,5,15,13] 0 2)
noncomputable def l1111 : Cert := (.leaf [1,3,4] [7,13,5,15] 0 1)
noncomputable def l1112 : Cert := (.leaf [1,3,4] [7,14,5,15,13] 0 2)
noncomputable def l1113 : Cert := (.leaf [1,3,4] [7,15,13,5] 0 1)
noncomputable def l1115 : Cert := (.leaf [1,3,11,12,13,14] [7,4,5,6,0,2] 1 4)
noncomputable def l1116 : Cert := (.leaf [1,3,11,12,13,14] [7,4,5,6,2] 1 2)
noncomputable def l1117 : Cert := (.leaf [1,3,11,12,13,14] [7,4,5,6,2,8] 1 4)
noncomputable def l1119 : Cert := (.leaf [1,3,11,12,13,14] [7,4,5,6,2,15] 1 3)
noncomputable def l1120 : Cert := (.leaf [1,3,11,12,13,14] [7,4,5,6] 1 2)
noncomputable def l1121 : Cert := (.leaf [1,13,14,6,11,12] [7,3,4,5,15,0,2] 1 1)
noncomputable def l1122 : Cert := (.leaf [1,13,14,6,12] [7,3,4,5,15,0,2] 1 1)
noncomputable def l1123 : Cert := (.leaf [1,3,11,12,13,14] [7,4,5,6,15] 1 3)
noncomputable def l1125 : Cert := (.leaf [1,13,11,12] [7,3,4,5,6,2] 1 1)
noncomputable def l1126 : Cert := (.leaf [1,13,12] [7,3,4,5,6,2] 1 1)
noncomputable def l1128 : Cert := (.leaf [1,3,5,15,0,8,9] [7,4,13,14,6,2,11] 0 1)
noncomputable def l1129 : Cert := (.leaf [1,3,12,13,14] [7,4,5,6,2,11] 1 1)
noncomputable def l1130 : Cert := (.leaf [1,3,13,14] [7,4,5,6,2,11] 1 1)
noncomputable def l1131 : Cert := (.leaf [1,3,15,13,14] [7,4,5,6,2,11] 1 1)
noncomputable def l1135 : Cert := (.leaf [1,3,11,5,15,0,8,9] [7,4,13,14,6,2,12] 0 1)
noncomputable def l1136 : Cert := (.leaf [1,3,11,13,14] [7,4,5,6,2,12] 1 1)
noncomputable def l1137 : Cert := (.leaf [1,3,11,15,13,14] [7,4,5,6,2,12] 1 1)
noncomputable def l1145 : Cert := (.leaf [1,13,5,15,14] [7,3,4,0,2] 2 1)
noncomputable def l1146 : Cert := (.leaf [1,13,5,15,14] [7,3,4,8,2] 2 1)
noncomputable def l1148 : Cert := (.leaf [1,13,5,6,2] [7,3,4,15,14] 0 1)
noncomputable def l1150 : Cert := (.leaf [1,13,2] [7,4,5,15,14] 0 2)
noncomputable def l1151 : Cert := (.leaf [1,13,6,2] [7,4,5,15,14] 0 2)
noncomputable def l1161 : Cert := (.leaf [1,3,11,12,13] [7,4,5,15,14] 1 2)
noncomputable def l1163 : Cert := (.leaf [1,13,14,2] [7,4,5,6,0,8,9] 0 3)
noncomputable def l1174 : Cert := (.leaf [1,3,11,12,13,14] [7,4,5,6,0,8,9] 1 3)
noncomputable def l1284 : Cert := (.leaf [1,3,11,12,13] [7,4,5,6,0,8,9,10,14] 1 2)
noncomputable def l1290 : Cert := (.leaf [1,13,5,15,0,2] [7,3,11,12,9,10,14,6] 0 1)
noncomputable def l1291 : Cert := (.leaf [1,13,5,15,0,2] [7,3,11,12,9,10,14,6] 0 2)
noncomputable def l1292 : Cert := (.leaf [1,13,5,15,0,2] [7,3,11,12,9,10,14,6] 0 3)
noncomputable def l1340 : Cert := (.leaf [1,14,6,2] [7,3,4,5,15,0] 0 1)
noncomputable def l1341 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0] 0 1)
noncomputable def l1342 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0] 0 2)
noncomputable def l1343 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0] 0 0)
noncomputable def l1344 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,11] 0 1)
noncomputable def l1345 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,12] 0 1)
noncomputable def l1346 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,13] 0 2)
noncomputable def l1347 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0] 0 3)
noncomputable def l1348 : Cert := (.leaf [1,14,6,0,8,9] [7,3,2] 0 1)
noncomputable def l1349 : Cert := (.leaf [1,14,5,15,0,8,9] [7,3,6,2] 0 1)
noncomputable def l1350 : Cert := (.leaf [1,14,6,2] [7,3] 0 0)
noncomputable def l1351 : Cert := (.leaf [1,14,6,0,8,9] [7,3,10,2] 0 1)
noncomputable def l1358 : Cert := (.leaf [1,14,6,0,8,9] [7,3,4,5,2] 0 1)
noncomputable def l1359 : Cert := (.leaf [1,14,6,2] [7,3,4,5] 0 1)
noncomputable def l1360 : Cert := (.leaf [1,14,6,2] [7,4,5] 0 1)
noncomputable def l1361 : Cert := (.leaf [1,14,6,2] [7,4,5] 0 0)
noncomputable def l1362 : Cert := (.leaf [1,14,6,0,8,9] [7,3,4,5,10,2] 0 1)
noncomputable def l1363 : Cert := (.leaf [1,14,6,2] [7,4,5,11] 0 1)
noncomputable def l1364 : Cert := (.leaf [1,14,6,2] [7,4,5,12] 0 1)
noncomputable def l1365 : Cert := (.leaf [1,14,6,2] [7,4,5,13] 0 2)
noncomputable def l1366 : Cert := (.leaf [1,14,6] [7,3,4,5,15,0,2] 0 1)
noncomputable def l1367 : Cert := (.leaf [1,14,6,8,9] [7,3,4,5,15,0,2] 0 1)
noncomputable def l1368 : Cert := (.leaf [1,14,6,9] [7,3,4,5,15,0,2] 0 1)
noncomputable def l1369 : Cert := (.leaf [1,14,6,10] [7,3,4,5,15,0,2] 0 1)
noncomputable def l1370 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8] 0 4)
noncomputable def l1371 : Cert := (.leaf [1,14,6,2] [7,3,4,5,15,0,8] 0 1)
noncomputable def l1372 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8] 0 1)
noncomputable def l1373 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8] 0 2)
noncomputable def l1374 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8] 0 0)
noncomputable def l1375 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8,11] 0 1)
noncomputable def l1376 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8,12] 0 1)
noncomputable def l1377 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8,13] 0 2)
noncomputable def l1378 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8] 0 3)
noncomputable def l1379 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8,9] 0 4)
noncomputable def l1380 : Cert := (.leaf [1,14,6,2] [7,3,4,5,15,0,8,9] 0 1)
noncomputable def l1381 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8,9] 0 1)
noncomputable def l1382 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8,9] 0 2)
noncomputable def l1383 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8,9] 0 0)
noncomputable def l1384 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8,9] 0 5)
noncomputable def l1385 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8,9,11] 0 1)
noncomputable def l1386 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8,9,12] 0 1)
noncomputable def l1387 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8,9,13] 0 2)
noncomputable def l1388 : Cert := (.leaf [1,14,6,2] [7,4,5,15,0,8,9] 0 3)
noncomputable def l1400 : Cert := (.leaf [1,14,6,0,8,9] [7,3,11,2] 0 1)
noncomputable def l1401 : Cert := (.leaf [1,14,6,2] [7,3,11] 0 1)
noncomputable def l1402 : Cert := (.leaf [1,14,5,15,0,8,9] [7,3,11,6,2] 0 1)
noncomputable def l1403 : Cert := (.leaf [1,14,6,2] [7,3,11] 0 0)
noncomputable def l1404 : Cert := (.leaf [1,14,6,0,8,9] [7,3,11,10,2] 0 1)
noncomputable def l1405 : Cert := (.leaf [1,14,6,0,8,9] [7,3,11,12,2] 0 1)
noncomputable def l1406 : Cert := (.leaf [1,14,6,2] [7,3,11,12] 0 1)
noncomputable def l1407 : Cert := (.leaf [1,14,5,15,0,8,9] [7,3,11,12,6,2] 0 1)
noncomputable def l1408 : Cert := (.leaf [1,14,6,2] [7,3,11,12] 0 0)
noncomputable def l1409 : Cert := (.leaf [1,14,6,0,8,9] [7,3,11,12,10,2] 0 1)
noncomputable def l1410 : Cert := (.leaf [1,14,6,2] [7,3,11,12] 0 2)
noncomputable def l1411 : Cert := (.leaf [1,14,6,0,8,9] [7,3,4,13,2] 0 1)
noncomputable def l1412 : Cert := (.leaf [1,14,6,2] [7,3,4,13] 0 1)
noncomputable def l1413 : Cert := (.leaf [1,14,5,15,0,8,9] [7,3,4,13,6,2] 0 1)
noncomputable def l1414 : Cert := (.leaf [1,14,6,0,8,9] [7,3,4,13,10,2] 0 1)
noncomputable def l1415 : Cert := (.leaf [1,14,6,2] [7,4,13,11] 0 1)
noncomputable def l1416 : Cert := (.leaf [1,14,6,2] [7,4,13,12] 0 1)
noncomputable def l1417 : Cert := (.leaf [1,14,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1418 : Cert := (.leaf [1,14] [7,3,4,5,6,2] 0 1)
noncomputable def l1419 : Cert := (.leaf [1,14,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1420 : Cert := (.leaf [1,14,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1421 : Cert := (.leaf [1,14,10] [7,3,4,5,6,2] 0 1)
noncomputable def l1422 : Cert := (.leaf [1,14,15,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1423 : Cert := (.leaf [1,14,6,0,8,9] [7,3,4,5,15,2] 0 1)
noncomputable def l1424 : Cert := (.leaf [1,14,6,2] [7,3,4,5,15] 0 1)
noncomputable def l1425 : Cert := (.leaf [1,14,6,2] [7,4,5,15] 0 1)
noncomputable def l1426 : Cert := (.leaf [1,14,6,2] [7,4,5,15] 0 2)
noncomputable def l1427 : Cert := (.leaf [1,14,6,2] [7,4,5,15] 0 0)
noncomputable def l1428 : Cert := (.leaf [1,14,6,0,8,9] [7,3,4,5,15,10,2] 0 1)
noncomputable def l1429 : Cert := (.leaf [1,14,6,2] [7,4,5,15,11] 0 1)
noncomputable def l1430 : Cert := (.leaf [1,14,6,2] [7,4,5,15,12] 0 1)
noncomputable def l1431 : Cert := (.leaf [1,14,6,2] [7,4,5,15,13] 0 2)
noncomputable def l1432 : Cert := (.leaf [1,14,2] [7,4,5,6,0,8,9,10] 0 3)
noncomputable def l1435 : Cert := (.leaf [1,3,11,12,14] [7,4,5,6,0,8,9,10] 1 3)
noncomputable def l1436 : Cert := (.leaf [1,14,6,0] [7,3,4,5,15,8,2] 0 1)
noncomputable def l1437 : Cert := (.leaf [1,14,6,0] [7,3,4,5,15,8,2] 2 1)
noncomputable def l1438 : Cert := (.leaf [1,14,6,0,9] [7,3,4,5,15,8,2] 0 1)
noncomputable def l1439 : Cert := (.leaf [1,14,6,0,10] [7,3,4,5,15,8,2] 0 1)
noncomputable def l1440 : Cert := (.leaf [1,14,6,0] [7,3,4,5,15,8,2] 1 1)
noncomputable def l1467 : Cert := (.leaf [1,14,5,15] [7,3,11,12,0,2] 1 1)
noncomputable def l1468 : Cert := (.leaf [1,14,5,15] [7,3,11,12,8,2] 1 1)
noncomputable def l1469 : Cert := (.leaf [1,3,11,12,15,14] [7,4,5,6,0,8,9,10] 1 3)
noncomputable def l1470 : Cert := (.leaf [1,14,5,15] [7,3,4,13,0,2] 1 1)
noncomputable def l1471 : Cert := (.leaf [1,14,5,15] [7,3,4,13,8,2] 1 1)
noncomputable def l1488 : Cert := (.leaf [1,14,11,12,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1489 : Cert := (.leaf [1,14,11,12,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1490 : Cert := (.leaf [1,14,11,12,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1491 : Cert := (.leaf [1,14,11,12,13] [7,3,4,5,6,2] 1 1)
noncomputable def l1492 : Cert := (.leaf [1,14,11,12] [7,3,4,5,6,2] 1 1)
noncomputable def l1493 : Cert := (.leaf [1,14,11,12,15,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1503 : Cert := (.leaf [1,14,12,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1504 : Cert := (.leaf [1,14,12,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1505 : Cert := (.leaf [1,14,12,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1506 : Cert := (.leaf [1,14,12,13] [7,3,4,5,6,2] 1 1)
noncomputable def l1507 : Cert := (.leaf [1,14,12] [7,3,4,5,6,2] 1 1)
noncomputable def l1508 : Cert := (.leaf [1,14,12,15,0,8,9] [7,3,4,5,6,2] 0 1)
noncomputable def l1512 : Cert := (.leaf [1,14,6,0,8] [7,3,4,5,15,9,10,2] 0 1)
noncomputable def l1513 : Cert := (.leaf [1,14,6,0,8] [7,3,4,5,15,9,10,2] 2 1)
noncomputable def l1514 : Cert := (.leaf [1,14,6,0,8] [7,3,4,5,15,9,10,2] 1 1)
noncomputable def l1518 : Cert := (.leaf [1,14,5,15] [7,3,4,13,9,10,2] 1 1)
noncomputable def l1521 : Cert := (.leaf [1,3,13] [7,4,5,15,14] 0 2)
noncomputable def l1532 : Cert := (.leaf [1,3,11,13] [7,4,5,15,14] 0 2)
noncomputable def l1533 : Cert := (.leaf [1,3,11,12,13] [7,4,5,15,14] 0 2)
noncomputable def l1534 : Cert := (.leaf [1,14,6,11,12] [7,3,4,5,15,0,2] 1 1)
noncomputable def l1535 : Cert := (.leaf [1,14,6,12] [7,3,4,5,15,0,2] 1 1)
noncomputable def l1538 : Cert := (.leaf [1,14,2] [7,3,4,5,6] 0 1)
noncomputable def l1539 : Cert := (.leaf [1,14,2] [7,4,5,6] 0 2)
noncomputable def l1540 : Cert := (.leaf [1,14,2] [7,4,5,6,15] 0 3)
noncomputable def l1543 : Cert := (.leaf [1,3,11,12,14] [7,4,5,6,0,2] 1 4)
noncomputable def l1544 : Cert := (.leaf [1,3,11,12,14] [7,4,5,6,2] 1 2)
noncomputable def l1545 : Cert := (.leaf [1,3,11,12,14] [7,4,5,6,2,8] 1 4)
noncomputable def l1547 : Cert := (.leaf [1,3,11,12,14] [7,4,5,6,2,15] 1 3)
noncomputable def l1548 : Cert := (.leaf [1,3,11,12,14] [7,4,5,6] 1 2)
noncomputable def l1549 : Cert := (.leaf [1,3,11,12,14] [7,4,5,6,15] 1 3)
noncomputable def l1551 : Cert := (.leaf [1,3,12,14] [7,4,5,6,2,11] 1 1)
noncomputable def l1552 : Cert := (.leaf [1,3,14] [7,4,5,6,2,11] 1 1)
noncomputable def l1553 : Cert := (.leaf [1,3,15,14] [7,4,5,6,2,11] 1 1)
noncomputable def l1558 : Cert := (.leaf [1,3,11,14] [7,4,5,6,2,12] 1 1)
noncomputable def l1559 : Cert := (.leaf [1,3,11,15,14] [7,4,5,6,2,12] 1 1)
noncomputable def l1560 : Cert := (.leaf [1,14,5,0,8,9] [7,3,11,12,15,6,2] 0 1)
noncomputable def l1561 : Cert := (.leaf [1,14,5,8,9] [7,3,11,12,15,0,2] 0 1)
noncomputable def l1562 : Cert := (.leaf [1,14,5,9] [7,3,11,12,15,0,2] 0 1)
noncomputable def l1563 : Cert := (.leaf [1,14,5] [7,3,11,12,15,0,2] 1 1)
noncomputable def l1565 : Cert := (.leaf [1,14,5,0,8,9] [7,3,4,13,15,6,2] 0 1)
noncomputable def l1566 : Cert := (.leaf [1,14,5,8,9] [7,3,4,13,15,0,2] 0 1)
noncomputable def l1567 : Cert := (.leaf [1,14,5,9] [7,3,4,13,15,0,2] 0 1)
noncomputable def l1568 : Cert := (.leaf [1,14,5] [7,3,4,13,15,0,2] 1 1)
noncomputable def l1577 : Cert := (.leaf [1,3,11,12,5,15,9] [7,4,13,14,6,0,8,10] 0 3)
noncomputable def d14 : Cert := (.split 10 0 (.leaf [1,2] [7,4,5,6,0,8,9,10] 0 4) (.split 10 3 (.leaf [1,2] [7,3,4,5,6,0,8,9,10] 0 1) (.split 10 4 (.leaf [1,2] [7,4,5,6,0,8,9,10] 0 1) (.split 10 5 (.leaf [1,2] [7,4,5,6,0,8,9,10] 0 2) (.split 10 6 (.leaf [1,2] [7,4,5,6,0,8,9,10] 0 3) (.split 10 7 (.leaf [1,2] [7,4,5,6,0,8,9,10] 0 0) (.split 10 8 (.leaf [1,2] [7,4,5,6,0,8,9,10] 0 5) (.split 10 9 (.leaf [1,2] [7,4,5,6,0,8,9,10] 0 6) (.split 10 11 (.leaf [1,2] [7,4,5,6,0,8,9,10,11] 0 1) (.split 10 12 (.leaf [1,2] [7,4,5,6,0,8,9,10,12] 0 1) (.split 10 13 (.leaf [1,2] [7,4,5,6,0,8,9,10,13] 0 2) (.split 10 14 (.leaf [1,2] [7,4,5,6,0,8,9,10,14] 0 2) (.split 10 15 (.leaf [1,2] [7,4,5,15,0,8,9,10] 0 3) (.dead 10))))))))))))))
noncomputable def d30 : Cert := (.split 15 1 (.leaf [1,3,11,12,5,15] [7,4,13,14,6,0,8,9,10] 0 1) (.split 15 2 l184 (.split 15 3 l185 (.split 15 4 l205 (.split 15 5 l186 (.split 15 7 l187 (.split 15 8 (.leaf [1,3,11,12,0,2] [7,4,5,15,8,9,10] 0 1) (.split 15 9 l207 (.split 15 10 l188 (.split 15 11 l189 (.split 15 12 l190 (.split 15 13 l208 (.split 15 14 l209 (.dead 15))))))))))))))
noncomputable def d49 : Cert := (.split 0 1 l210 (.split 0 3 l105 (.split 0 4 l211 (.split 0 5 l106 (.split 0 6 l212 (.split 0 7 l107 (.split 0 9 (.leaf [1,3,11,12,8,2] [7,4,5,6,0,9,10] 0 1) (.split 0 10 (.leaf [1,3,11,12,8,2] [7,4,5,6,0,10] 0 1) (.split 0 11 l108 (.split 0 12 l109 (.split 0 13 l215 (.split 0 14 l216 (.split 0 15 l110 (.dead 0))))))))))))))
noncomputable def d63 : Cert := (.split 8 0 l133 (.split 8 1 (.leaf [1,4,5,6,0,8] [7,3,11,12,9,10,2] 0 1) (.split 8 3 l134 (.split 8 4 (.leaf [1,3,11,12,9] [7,4,5,6,0,8] 0 1) (.split 8 5 l135 (.split 8 6 (.leaf [1,3,11,12,9] [7,4,5,6,0,8] 0 3) (.split 8 7 l136 (.split 8 10 (.leaf [1,3,11,12,9] [7,4,5,6,0,8,10] 0 1) (.split 8 11 l137 (.split 8 12 l138 (.split 8 13 (.leaf [1,3,11,12,9] [7,4,5,6,0,8,13] 0 2) (.split 8 14 (.leaf [1,3,11,12,9] [7,4,5,6,0,8,14] 0 2) (.split 8 15 l139 (.dead 8))))))))))))))
noncomputable def d81 : Cert := (.split 5 0 l255 (.split 5 1 (.leaf [1,3,11,12,5] [7,4,13,14,6,0,8,9,10] 0 1) (.split 5 2 l123 (.split 5 3 l124 (.split 5 4 l256 (.split 5 7 l125 (.split 5 8 l257 (.split 5 9 l258 (.split 5 10 l126 (.split 5 11 l127 (.split 5 12 l128 (.split 5 13 l259 (.split 5 14 l260 (.dead 5))))))))))))))
noncomputable def d82 : Cert := (.split 12 0 d30 (.split 12 1 (.leaf [1,3,11,12] [7,4,5,6,0,8,9,10] 0 1) (.split 12 2 l164 (.split 12 3 l165 (.split 12 6 l166 (.split 12 7 l167 (.split 12 8 d49 (.split 12 9 d63 (.split 12 10 l168 (.split 12 11 l169 (.split 12 13 l170 (.split 12 14 l171 (.split 12 15 d81 (.dead 12))))))))))))))
noncomputable def d101 : Cert := (.split 15 1 l269 (.split 15 2 l184 (.split 15 3 l185 (.split 15 4 l205 (.split 15 5 l186 (.split 15 7 l187 (.split 15 8 l285 (.split 15 9 l207 (.split 15 10 l188 (.split 15 11 l189 (.split 15 12 l190 (.split 15 13 l208 (.split 15 14 l209 (.dead 15))))))))))))))
noncomputable def d120 : Cert := (.split 0 1 l210 (.split 0 3 l105 (.split 0 4 l211 (.split 0 5 l106 (.split 0 6 l212 (.split 0 7 l107 (.split 0 9 l286 (.split 0 10 l287 (.split 0 11 l108 (.split 0 12 l109 (.split 0 13 l215 (.split 0 14 l216 (.split 0 15 l110 (.dead 0))))))))))))))
noncomputable def d134 : Cert := (.split 6 1 l129 (.split 6 3 (.leaf [1,4,5,15,0,2] [7,3,11,12,9,10,6] 0 1) (.split 6 4 l15 (.split 6 5 l243 (.split 6 7 l16 (.split 6 8 l130 (.split 6 9 l131 (.split 6 10 l132 (.split 6 11 (.leaf [1,4,5,15,0,2] [7,3,11,12,9,10,6] 0 2) (.split 6 12 (.leaf [1,4,5,15,0,2] [7,3,11,12,9,10,6] 0 3) (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d152 : Cert := (.split 5 0 l255 (.split 5 1 l264 (.split 5 2 l123 (.split 5 3 l124 (.split 5 4 l256 (.split 5 7 l125 (.split 5 8 l257 (.split 5 9 l258 (.split 5 10 l126 (.split 5 11 l127 (.split 5 12 l128 (.split 5 13 l259 (.split 5 14 l260 (.dead 5))))))))))))))
noncomputable def d153 : Cert := (.split 12 0 d101 (.split 12 1 l266 (.split 12 2 l164 (.split 12 3 l165 (.split 12 6 l166 (.split 12 7 l167 (.split 12 8 d120 (.split 12 9 d134 (.split 12 10 l168 (.split 12 11 l169 (.split 12 13 l170 (.split 12 14 l171 (.split 12 15 d152 (.dead 12))))))))))))))
noncomputable def d167 : Cert := (.split 2 0 l310 (.split 2 4 l8 (.split 2 5 l311 (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 l312 (.split 2 9 l313 (.split 2 10 l11 (.split 2 11 l314 (.split 2 12 l315 (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 l316 (.dead 2))))))))))))))
noncomputable def d198 : Cert := (.split 0 1 l333 (.split 0 3 l105 (.split 0 4 l334 (.split 0 5 l106 (.split 0 6 l335 (.split 0 7 l107 (.split 0 9 l336 (.split 0 10 l337 (.split 0 11 l108 (.split 0 12 l109 (.split 0 13 (.leaf [1,4,6,2] [7,13,5,15,0] 0 1) (.split 0 14 (.leaf [1,4,6,2] [7,13,5,15,0,14] 0 2) (.split 0 15 l110 (.dead 0))))))))))))))
noncomputable def d212 : Cert := (.split 8 0 l133 (.split 8 1 l349 (.split 8 3 l134 (.split 8 4 l350 (.split 8 5 l135 (.split 8 6 l351 (.split 8 7 l136 (.split 8 10 (.leaf [1,4,5,15,9] [7,13,14,6,0,8,10] 0 3) (.split 8 11 l137 (.split 8 12 l138 (.split 8 13 (.leaf [1,4,6,2] [7,13,5,15,0,8] 0 1) (.split 8 14 (.leaf [1,4,6,2] [7,13,5,15,0,8,14] 0 2) (.split 8 15 l139 (.dead 8))))))))))))))
noncomputable def d218 : Cert := (.split 15 1 l269 (.split 15 2 l184 (.split 15 3 l185 (.split 15 4 (.leaf [1,4,5,15] [7,13,14,6,0,8,9,10] 1 3) (.split 15 5 l186 (.split 15 7 l187 (.split 15 8 d198 (.split 15 9 d212 (.split 15 10 l188 (.split 15 11 l189 (.split 15 12 l190 (.split 15 13 (.leaf [1,4,6,2] [7,13,5,15] 0 1) (.split 15 14 (.leaf [1,4,6,2] [7,13,5,15,14] 0 2) (.dead 15))))))))))))))
noncomputable def d227 : Cert := (.split 4 0 l117 (.split 4 1 l118 (.split 4 2 l263 (.split 4 3 (.leaf [1,3,4] [7,13,5,6,0,8,9,10] 1 3) (.split 4 6 d218 (.split 4 7 l14 (.split 4 8 l119 (.split 4 9 l120 (.split 4 10 l121 (.split 4 11 (.leaf [1,4,11] [7,13,5,6,0,8,9,10] 1 3) (.split 4 12 (.leaf [1,4,12] [7,13,5,6,0,8,9,10] 1 3) (.split 4 14 (.leaf [1,3,4,14] [7,13,5,6,0,8,9,10] 1 3) (.split 4 15 l122 (.dead 4))))))))))))))
noncomputable def d256 : Cert := (.split 0 1 l333 (.split 0 3 l105 (.split 0 4 l334 (.split 0 5 l106 (.split 0 6 l335 (.split 0 7 l107 (.split 0 9 l336 (.split 0 10 l337 (.split 0 11 l108 (.split 0 12 l109 (.split 0 13 (.leaf [1,4,6,2] [7,14,5,15,0,13] 0 2) (.split 0 14 l365 (.split 0 15 l110 (.dead 0))))))))))))))
noncomputable def d270 : Cert := (.split 8 0 l133 (.split 8 1 l349 (.split 8 3 l134 (.split 8 4 l350 (.split 8 5 l135 (.split 8 6 l377 (.split 8 7 l136 (.split 8 10 l378 (.split 8 11 l137 (.split 8 12 l138 (.split 8 13 (.leaf [1,4,6,2] [7,14,5,15,0,8,13] 0 2) (.split 8 14 l367 (.split 8 15 l139 (.dead 8))))))))))))))
noncomputable def d276 : Cert := (.split 15 1 l269 (.split 15 2 l184 (.split 15 3 l185 (.split 15 4 l363 (.split 15 5 l186 (.split 15 7 l187 (.split 15 8 d256 (.split 15 9 d270 (.split 15 10 l188 (.split 15 11 l189 (.split 15 12 l190 (.split 15 13 l364 (.split 15 14 l369 (.dead 15))))))))))))))
noncomputable def d302 : Cert := (.split 0 1 (.leaf [1,4,13,6,0] [7,3,11,12,5,15,8,2] 0 1) (.split 0 3 l105 (.split 0 4 (.leaf [1,4,13,6,0] [7,3,11,12,5,15,8,2] 1 1) (.split 0 5 l106 (.split 0 6 (.leaf [1,4,13,6,0] [7,3,11,12,5,15,8,2] 3 1) (.split 0 7 l107 (.split 0 9 (.leaf [1,4,5,15,8,2] [7,14,6,0,9,10] 0 2) (.split 0 10 (.leaf [1,4,5,15,8,2] [7,14,6,0,10] 0 2) (.split 0 11 l108 (.split 0 12 l109 (.split 0 13 l379 (.split 0 14 l365 (.split 0 15 l110 (.dead 0))))))))))))))
noncomputable def d316 : Cert := (.split 8 0 l133 (.split 8 1 (.leaf [1,4,13,6,0,8] [7,3,11,12,5,15,9,10,2] 0 1) (.split 8 3 l134 (.split 8 4 (.leaf [1,4,13,6,0,8] [7,3,11,12,5,15,9,10,2] 1 1) (.split 8 5 l135 (.split 8 6 l377 (.split 8 7 l136 (.split 8 10 l378 (.split 8 11 l137 (.split 8 12 l138 (.split 8 13 l380 (.split 8 14 l367 (.split 8 15 l139 (.dead 8))))))))))))))
noncomputable def d322 : Cert := (.split 15 1 l269 (.split 15 2 l184 (.split 15 3 l185 (.split 15 4 l363 (.split 15 5 l186 (.split 15 7 l187 (.split 15 8 d302 (.split 15 9 d316 (.split 15 10 l188 (.split 15 11 l189 (.split 15 12 l190 (.split 15 13 l364 (.split 15 14 l369 (.dead 15))))))))))))))
noncomputable def d324 : Cert := (.split 4 0 l117 (.split 4 1 l118 (.split 4 2 l263 (.split 4 3 (.leaf [1,3,4] [7,14,6,0,8,9,10] 1 2) (.split 4 6 d276 (.split 4 7 l14 (.split 4 8 l119 (.split 4 9 l120 (.split 4 10 l121 (.split 4 11 (.leaf [1,4,11] [7,14,6,0,8,9,10] 1 2) (.split 4 12 (.leaf [1,4,12] [7,14,6,0,8,9,10] 1 2) (.split 4 14 d322 (.split 4 15 l122 (.dead 4))))))))))))))
noncomputable def d332 : Cert := (.split 13 0 l172 (.split 13 1 l173 (.split 13 2 (.leaf [1,4,13,2] [7,3,11,12,5,6,0,8,9,10] 0 5) (.split 13 3 l360 (.split 13 4 l19 (.split 13 6 d324 (.split 13 7 l20 (.split 13 8 l174 (.split 13 9 l175 (.split 13 10 l176 (.split 13 11 (.leaf [1,4,13,11] [7,14,6,0,8,9,10] 1 2) (.split 13 12 (.leaf [1,4,13,12] [7,14,6,0,8,9,10] 1 2) (.split 13 15 l177 (.dead 13))))))))))))))
noncomputable def d334 : Cert := (.split 7 0 l270 (.split 7 1 d153 (.split 7 2 d167 (.split 7 5 l271 (.split 7 6 l272 (.split 7 8 l273 (.split 7 9 l274 (.split 7 10 l275 (.split 7 11 l276 (.split 7 12 l277 (.split 7 13 d227 (.split 7 14 d332 (.split 7 15 l278 (.dead 7))))))))))))))
noncomputable def d353 : Cert := (.split 3 0 l392 (.split 3 1 (.leaf [1,3] [7,4,5,6,0,8,9,10] 0 3) (.split 3 2 l111 (.split 3 5 l393 (.split 3 6 l112 (.split 3 7 l113 (.split 3 8 l394 (.split 3 9 l395 (.split 3 10 l114 (.split 3 12 l396 (.split 3 13 l115 (.split 3 14 l116 (.split 3 15 l397 (.dead 3))))))))))))))
noncomputable def d367 : Cert := (.split 11 0 l418 (.split 11 1 (.leaf [1,3,11] [7,4,5,6,0,8,9,10] 0 3) (.split 11 2 l157 (.split 11 3 l158 (.split 11 5 l419 (.split 11 6 l159 (.split 11 7 l160 (.split 11 8 l420 (.split 11 9 l421 (.split 11 10 l161 (.split 11 13 l162 (.split 11 14 l163 (.split 11 15 l422 (.dead 11))))))))))))))
noncomputable def d370 : Cert := (.split 14 0 l178 (.split 14 1 l179 (.split 14 2 (.leaf [1,4,13,14,2] [7,3,11,12,5,6,0,8,9,10] 0 5) (.split 14 3 d334 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l180 (.split 14 9 l181 (.split 14 10 l182 (.split 14 11 d353 (.split 14 12 d367 (.split 14 13 l23 (.split 14 15 l183 (.dead 14))))))))))))))
noncomputable def d393 : Cert := (.split 15 1 l430 (.split 15 2 l184 (.split 15 3 l185 (.split 15 4 l205 (.split 15 5 l186 (.split 15 7 l187 (.split 15 8 l285 (.split 15 9 l207 (.split 15 10 l188 (.split 15 11 l189 (.split 15 12 l190 (.split 15 13 l208 (.split 15 14 l209 (.dead 15))))))))))))))
noncomputable def d412 : Cert := (.split 0 1 l210 (.split 0 3 l105 (.split 0 4 l211 (.split 0 5 l106 (.split 0 6 l212 (.split 0 7 l107 (.split 0 9 l448 (.split 0 10 l449 (.split 0 11 l108 (.split 0 12 l109 (.split 0 13 l215 (.split 0 14 l216 (.split 0 15 l110 (.dead 0))))))))))))))
noncomputable def d426 : Cert := (.split 6 1 l129 (.split 6 3 (.leaf [1,4,5,15,0,2] [7,3,11,12,9,10,13,14,6] 0 1) (.split 6 4 l15 (.split 6 5 l243 (.split 6 7 l16 (.split 6 8 l130 (.split 6 9 l131 (.split 6 10 l132 (.split 6 11 (.leaf [1,4,5,15,0,2] [7,3,11,12,9,10,13,14,6] 0 2) (.split 6 12 (.leaf [1,4,5,15,0,2] [7,3,11,12,9,10,13,14,6] 0 3) (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d444 : Cert := (.split 5 0 l255 (.split 5 1 l427 (.split 5 2 l123 (.split 5 3 l124 (.split 5 4 l256 (.split 5 7 l125 (.split 5 8 l257 (.split 5 9 l258 (.split 5 10 l126 (.split 5 11 l127 (.split 5 12 l128 (.split 5 13 l259 (.split 5 14 l260 (.dead 5))))))))))))))
noncomputable def d445 : Cert := (.split 12 0 d393 (.split 12 1 l429 (.split 12 2 l164 (.split 12 3 l165 (.split 12 6 l166 (.split 12 7 l167 (.split 12 8 d412 (.split 12 9 d426 (.split 12 10 l168 (.split 12 11 l169 (.split 12 13 l170 (.split 12 14 l171 (.split 12 15 d444 (.dead 12))))))))))))))
noncomputable def d459 : Cert := (.split 2 0 (.leaf [1,3,4] [7,2,0] 1 1) (.split 2 4 l8 (.split 2 5 (.leaf [1,3,4] [7,2,5,6] 1 1) (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 (.leaf [1,3,4] [7,2,8] 1 1) (.split 2 9 (.leaf [1,3,4] [7,2,9,10] 1 1) (.split 2 10 l11 (.split 2 11 (.leaf [1,3,4] [7,2,11,12,5,6] 1 1) (.split 2 12 (.leaf [1,3,4] [7,2,12,5,6] 1 1) (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 (.leaf [1,3,4] [7,2,15,0] 1 1) (.dead 2))))))))))))))
noncomputable def d470 : Cert := (.split 7 0 (.leaf [1,3,4] [7,0,8,9,10,13,5,6] 1 1) (.split 7 1 d445 (.split 7 2 d459 (.split 7 5 (.leaf [1,3,4] [7,5,6,0,8,9,10,13] 1 1) (.split 7 6 (.leaf [1,3,4] [7,6,0,8,9,10,13,5] 1 1) (.split 7 8 (.leaf [1,3,4] [7,8,9,10,13,5,6,0] 1 1) (.split 7 9 (.leaf [1,3,4] [7,9,10,13,5,6,0,8] 1 1) (.split 7 10 (.leaf [1,3,4] [7,10,13,5,6,0,8,9] 1 1) (.split 7 11 (.leaf [1,3,4] [7,11,12,5,6,0,8,9,10,13] 1 3) (.split 7 12 (.leaf [1,3,4] [7,12,5,6,0,8,9,10,13] 1 2) (.split 7 13 (.leaf [1,3,4] [7,13,5,6,0,8,9,10] 1 1) (.split 7 14 (.leaf [1,3,4] [7,14,6,0,8,9,10,13] 1 1) (.split 7 15 (.leaf [1,3,4] [7,15,0,8,9,10,13,5] 1 1) (.dead 7))))))))))))))
noncomputable def d489 : Cert := (.split 3 0 l483 (.split 3 1 l423 (.split 3 2 l111 (.split 3 5 l484 (.split 3 6 l112 (.split 3 7 l113 (.split 3 8 l485 (.split 3 9 l486 (.split 3 10 l114 (.split 3 12 l487 (.split 3 13 l115 (.split 3 14 l116 (.split 3 15 l488 (.dead 3))))))))))))))
noncomputable def d503 : Cert := (.split 11 0 l513 (.split 11 1 l428 (.split 11 2 l157 (.split 11 3 l158 (.split 11 5 l514 (.split 11 6 l159 (.split 11 7 l160 (.split 11 8 l515 (.split 11 9 l516 (.split 11 10 l161 (.split 11 13 l162 (.split 11 14 l163 (.split 11 15 l517 (.dead 11))))))))))))))
noncomputable def d506 : Cert := (.split 4 0 l117 (.split 4 1 l118 (.split 4 2 (.leaf [1,4,2] [7,3,11,12,5,6,0,8,9,10,13] 0 4) (.split 4 3 d470 (.split 4 6 (.leaf [1,4,6,2] [7,3,11,12,5,15,0,8,9,10,13] 0 4) (.split 4 7 l14 (.split 4 8 l119 (.split 4 9 l120 (.split 4 10 l121 (.split 4 11 d489 (.split 4 12 d503 (.split 4 14 (.leaf [1,4,14,6,2] [7,3,11,12,5,15,0,8,9,10,13] 0 4) (.split 4 15 l122 (.dead 4))))))))))))))
noncomputable def d527 : Cert := (.split 15 1 l526 (.split 15 2 l184 (.split 15 3 l185 (.split 15 4 l205 (.split 15 5 l186 (.split 15 7 l187 (.split 15 8 l285 (.split 15 9 l207 (.split 15 10 l188 (.split 15 11 l189 (.split 15 12 l190 (.split 15 13 l208 (.split 15 14 l209 (.dead 15))))))))))))))
noncomputable def d546 : Cert := (.split 0 1 l210 (.split 0 3 l105 (.split 0 4 l211 (.split 0 5 l106 (.split 0 6 l212 (.split 0 7 l107 (.split 0 9 l543 (.split 0 10 l544 (.split 0 11 l108 (.split 0 12 l109 (.split 0 13 l215 (.split 0 14 l216 (.split 0 15 l110 (.dead 0))))))))))))))
noncomputable def d560 : Cert := (.split 6 1 l129 (.split 6 3 l554 (.split 6 4 l15 (.split 6 5 l243 (.split 6 7 l16 (.split 6 8 l130 (.split 6 9 l131 (.split 6 10 l132 (.split 6 11 l555 (.split 6 12 l556 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d578 : Cert := (.split 5 0 l255 (.split 5 1 l521 (.split 5 2 l123 (.split 5 3 l124 (.split 5 4 l256 (.split 5 7 l125 (.split 5 8 l257 (.split 5 9 l258 (.split 5 10 l126 (.split 5 11 l127 (.split 5 12 l128 (.split 5 13 l259 (.split 5 14 l260 (.dead 5))))))))))))))
noncomputable def d579 : Cert := (.split 12 0 d527 (.split 12 1 l523 (.split 12 2 l164 (.split 12 3 l165 (.split 12 6 l166 (.split 12 7 l167 (.split 12 8 d546 (.split 12 9 d560 (.split 12 10 l168 (.split 12 11 l169 (.split 12 13 l170 (.split 12 14 l171 (.split 12 15 d578 (.dead 12))))))))))))))
noncomputable def d598 : Cert := (.split 3 0 l483 (.split 3 1 l518 (.split 3 2 l111 (.split 3 5 l484 (.split 3 6 l112 (.split 3 7 l113 (.split 3 8 l485 (.split 3 9 l486 (.split 3 10 l114 (.split 3 12 l487 (.split 3 13 l115 (.split 3 14 l116 (.split 3 15 l488 (.dead 3))))))))))))))
noncomputable def d612 : Cert := (.split 11 0 l513 (.split 11 1 l522 (.split 11 2 l157 (.split 11 3 l158 (.split 11 5 l514 (.split 11 6 l159 (.split 11 7 l160 (.split 11 8 l515 (.split 11 9 l516 (.split 11 10 l161 (.split 11 13 l162 (.split 11 14 l163 (.split 11 15 l517 (.dead 11))))))))))))))
noncomputable def d627 : Cert := (.split 15 1 l526 (.split 15 2 l184 (.split 15 3 l185 (.split 15 4 l205 (.split 15 5 l186 (.split 15 7 l187 (.split 15 8 l285 (.split 15 9 l207 (.split 15 10 l188 (.split 15 11 l189 (.split 15 12 l190 (.split 15 13 l570 (.split 15 14 l209 (.dead 15))))))))))))))
noncomputable def d646 : Cert := (.split 0 1 l210 (.split 0 3 l105 (.split 0 4 l211 (.split 0 5 l106 (.split 0 6 l212 (.split 0 7 l107 (.split 0 9 l543 (.split 0 10 l544 (.split 0 11 l108 (.split 0 12 l109 (.split 0 13 l379 (.split 0 14 l216 (.split 0 15 l110 (.dead 0))))))))))))))
noncomputable def d660 : Cert := (.split 6 1 l129 (.split 6 3 l554 (.split 6 4 l15 (.split 6 5 l243 (.split 6 7 l16 (.split 6 8 l130 (.split 6 9 l131 (.split 6 10 l132 (.split 6 11 l555 (.split 6 12 l556 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d678 : Cert := (.split 5 0 l255 (.split 5 1 l521 (.split 5 2 l123 (.split 5 3 l124 (.split 5 4 l256 (.split 5 7 l125 (.split 5 8 l257 (.split 5 9 l258 (.split 5 10 l126 (.split 5 11 l127 (.split 5 12 l128 (.split 5 13 l569 (.split 5 14 l260 (.dead 5))))))))))))))
noncomputable def d679 : Cert := (.split 12 0 d627 (.split 12 1 l523 (.split 12 2 l164 (.split 12 3 l165 (.split 12 6 l166 (.split 12 7 l167 (.split 12 8 d646 (.split 12 9 d660 (.split 12 10 l168 (.split 12 11 l169 (.split 12 13 l170 (.split 12 14 l171 (.split 12 15 d678 (.dead 12))))))))))))))
noncomputable def d694 : Cert := (.split 15 1 l526 (.split 15 2 l184 (.split 15 3 l185 (.split 15 4 l205 (.split 15 5 l186 (.split 15 7 l187 (.split 15 8 l285 (.split 15 9 l207 (.split 15 10 l188 (.split 15 11 l189 (.split 15 12 l190 (.split 15 13 l570 (.split 15 14 l209 (.dead 15))))))))))))))
noncomputable def d713 : Cert := (.split 0 1 l210 (.split 0 3 l105 (.split 0 4 l211 (.split 0 5 l106 (.split 0 6 l212 (.split 0 7 l107 (.split 0 9 l543 (.split 0 10 l544 (.split 0 11 l108 (.split 0 12 l109 (.split 0 13 l379 (.split 0 14 l216 (.split 0 15 l110 (.dead 0))))))))))))))
noncomputable def d727 : Cert := (.split 6 1 l129 (.split 6 3 l554 (.split 6 4 l15 (.split 6 5 l243 (.split 6 7 l16 (.split 6 8 l130 (.split 6 9 l131 (.split 6 10 l132 (.split 6 11 l555 (.split 6 12 l556 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d745 : Cert := (.split 5 0 l255 (.split 5 1 l521 (.split 5 2 l123 (.split 5 3 l124 (.split 5 4 l256 (.split 5 7 l125 (.split 5 8 l257 (.split 5 9 l258 (.split 5 10 l126 (.split 5 11 l127 (.split 5 12 l128 (.split 5 13 l569 (.split 5 14 l260 (.dead 5))))))))))))))
noncomputable def d746 : Cert := (.split 12 0 d694 (.split 12 1 l523 (.split 12 2 l164 (.split 12 3 l165 (.split 12 6 l166 (.split 12 7 l167 (.split 12 8 d713 (.split 12 9 d727 (.split 12 10 l168 (.split 12 11 l169 (.split 12 13 l170 (.split 12 14 l171 (.split 12 15 d745 (.dead 12))))))))))))))
noncomputable def d764 : Cert := (.split 12 0 (.leaf [1,4,5,6,2] [7,3,11,12,0,8,9,10,14] 0 1) (.split 12 1 l523 (.split 12 2 l164 (.split 12 3 l165 (.split 12 6 l166 (.split 12 7 l167 (.split 12 8 (.leaf [1,4,5,6,2] [7,3,11,12,8,9,10,14] 0 1) (.split 12 9 (.leaf [1,4,5,6,2] [7,3,11,12,9,10,14] 0 1) (.split 12 10 l168 (.split 12 11 l169 (.split 12 13 l170 (.split 12 14 l171 (.split 12 15 (.leaf [1,4,5,6,2] [7,3,11,12,15,0,8,9,10,14] 0 1) (.dead 12))))))))))))))
noncomputable def d783 : Cert := (.split 3 0 l392 (.split 3 1 l518 (.split 3 2 l111 (.split 3 5 l393 (.split 3 6 l112 (.split 3 7 l113 (.split 3 8 l394 (.split 3 9 l395 (.split 3 10 l114 (.split 3 12 l396 (.split 3 13 l115 (.split 3 14 l116 (.split 3 15 l397 (.dead 3))))))))))))))
noncomputable def d797 : Cert := (.split 11 0 l418 (.split 11 1 l522 (.split 11 2 l157 (.split 11 3 l158 (.split 11 5 l419 (.split 11 6 l159 (.split 11 7 l160 (.split 11 8 l420 (.split 11 9 l421 (.split 11 10 l161 (.split 11 13 l162 (.split 11 14 l163 (.split 11 15 l422 (.dead 11))))))))))))))
noncomputable def d800 : Cert := (.split 14 0 l178 (.split 14 1 l179 (.split 14 2 (.leaf [1,4,14,2] [7,3,11,12,5,6,0,8,9] 0 5) (.split 14 3 d764 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l180 (.split 14 9 l181 (.split 14 10 l182 (.split 14 11 d783 (.split 14 12 d797 (.split 14 13 l23 (.split 14 15 l183 (.dead 14))))))))))))))
noncomputable def d819 : Cert := (.split 15 1 l526 (.split 15 2 l184 (.split 15 3 l185 (.split 15 4 l205 (.split 15 5 l186 (.split 15 7 l187 (.split 15 8 l285 (.split 15 9 l207 (.split 15 10 l188 (.split 15 11 l189 (.split 15 12 l190 (.split 15 13 l570 (.split 15 14 l209 (.dead 15))))))))))))))
noncomputable def d838 : Cert := (.split 0 1 l210 (.split 0 3 l105 (.split 0 4 l211 (.split 0 5 l106 (.split 0 6 l212 (.split 0 7 l107 (.split 0 9 l543 (.split 0 10 l544 (.split 0 11 l108 (.split 0 12 l109 (.split 0 13 l379 (.split 0 14 l216 (.split 0 15 l110 (.dead 0))))))))))))))
noncomputable def d852 : Cert := (.split 6 1 l129 (.split 6 3 l554 (.split 6 4 l15 (.split 6 5 l243 (.split 6 7 l16 (.split 6 8 l130 (.split 6 9 l131 (.split 6 10 l132 (.split 6 11 l555 (.split 6 12 l556 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d870 : Cert := (.split 5 0 l255 (.split 5 1 l521 (.split 5 2 l123 (.split 5 3 l124 (.split 5 4 l256 (.split 5 7 l125 (.split 5 8 l257 (.split 5 9 l258 (.split 5 10 l126 (.split 5 11 l127 (.split 5 12 l128 (.split 5 13 l569 (.split 5 14 l260 (.dead 5))))))))))))))
noncomputable def d871 : Cert := (.split 12 0 d819 (.split 12 1 l523 (.split 12 2 l164 (.split 12 3 l165 (.split 12 6 l166 (.split 12 7 l167 (.split 12 8 d838 (.split 12 9 d852 (.split 12 10 l168 (.split 12 11 l169 (.split 12 13 l170 (.split 12 14 l171 (.split 12 15 d870 (.dead 12))))))))))))))
noncomputable def d873 : Cert := (.split 9 0 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9] 0 6) (.split 9 2 d679 (.split 9 3 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9] 0 1) (.split 9 4 d746 (.split 9 5 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9] 0 4) (.split 9 6 d800 (.split 9 7 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9] 0 0) (.split 9 8 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9] 0 7) (.split 9 11 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9] 0 2) (.split 9 12 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9] 0 3) (.split 9 13 (.leaf [1,4,14,6,2] [7,3,11,12,5,15,0,8,9,13] 0 4) (.split 9 14 d871 (.split 9 15 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9] 0 5) (.dead 9))))))))))))))
noncomputable def d875 : Cert := (.split 4 0 l117 (.split 4 1 l118 (.split 4 2 l519 (.split 4 3 d579 (.split 4 6 l520 (.split 4 7 l14 (.split 4 8 l119 (.split 4 9 l120 (.split 4 10 l121 (.split 4 11 d598 (.split 4 12 d612 (.split 4 14 d873 (.split 4 15 l122 (.dead 4))))))))))))))
noncomputable def d889 : Cert := (.split 2 0 l584 (.split 2 4 l8 (.split 2 5 l585 (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 l586 (.split 2 9 l587 (.split 2 10 l11 (.split 2 11 l588 (.split 2 12 l589 (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 l590 (.dead 2))))))))))))))
noncomputable def d927 : Cert := (.split 0 1 (.leaf [1,4,14,6,0] [7,3,11,12,5,15,8,2] 0 1) (.split 0 3 l105 (.split 0 4 (.leaf [1,4,14,6,0] [7,3,11,12,5,15,8,2] 1 1) (.split 0 5 l106 (.split 0 6 (.leaf [1,4,14,6,0] [7,3,11,12,5,15,8,2] 3 1) (.split 0 7 l107 (.split 0 9 (.leaf [1,4,5,15,8,2] [7,13,14,6,0,9,10] 0 2) (.split 0 10 (.leaf [1,4,5,15,8,2] [7,13,14,6,0,10] 0 2) (.split 0 11 l108 (.split 0 12 l109 (.split 0 13 l379 (.split 0 14 (.leaf [1,4,14,6,0] [7,3,11,12,5,15,8,2] 2 1) (.split 0 15 l110 (.dead 0))))))))))))))
noncomputable def d941 : Cert := (.split 8 0 l133 (.split 8 1 (.leaf [1,4,14,6,0,8] [7,3,11,12,5,15,9,10,2] 0 1) (.split 8 3 l134 (.split 8 4 (.leaf [1,4,14,6,0,8] [7,3,11,12,5,15,9,10,2] 1 1) (.split 8 5 l135 (.split 8 6 l351 (.split 8 7 l136 (.split 8 10 (.leaf [1,4,5,15,9] [7,13,14,6,0,8,10] 0 2) (.split 8 11 l137 (.split 8 12 l138 (.split 8 13 l380 (.split 8 14 (.leaf [1,4,5,15,9] [7,13,14,6,0,8] 0 2) (.split 8 15 l139 (.dead 8))))))))))))))
noncomputable def d971 : Cert := (.split 5 0 l255 (.split 5 1 l521 (.split 5 2 l123 (.split 5 3 l124 (.split 5 4 (.leaf [1,4,5] [7,13,14,6,0,8,9,10] 1 2) (.split 5 7 l125 (.split 5 8 l257 (.split 5 9 l258 (.split 5 10 l126 (.split 5 11 l127 (.split 5 12 l128 (.split 5 13 l569 (.split 5 14 l260 (.dead 5))))))))))))))
noncomputable def d972 : Cert := (.split 12 0 l209 (.split 12 1 l523 (.split 12 2 l164 (.split 12 3 l165 (.split 12 6 l166 (.split 12 7 l167 (.split 12 8 (.leaf [1,4,5,15,14] [7,3,11,12,8,2] 2 1) (.split 12 9 l253 (.split 12 10 l168 (.split 12 11 l169 (.split 12 13 l170 (.split 12 14 l171 (.split 12 15 d971 (.dead 12))))))))))))))
noncomputable def d973 : Cert := (.split 15 1 l526 (.split 15 2 l184 (.split 15 3 l185 (.split 15 4 (.leaf [1,4,5,15] [7,13,14,6,0,8,9,10] 1 2) (.split 15 5 l186 (.split 15 7 l187 (.split 15 8 d927 (.split 15 9 d941 (.split 15 10 l188 (.split 15 11 l189 (.split 15 12 l190 (.split 15 13 l570 (.split 15 14 d972 (.dead 15))))))))))))))
noncomputable def d975 : Cert := (.split 4 0 l117 (.split 4 1 l118 (.split 4 2 l519 (.split 4 3 (.leaf [1,3,4] [7,13,14,6,0,8,9,10] 1 2) (.split 4 6 l520 (.split 4 7 l14 (.split 4 8 l119 (.split 4 9 l120 (.split 4 10 l121 (.split 4 11 (.leaf [1,4,11] [7,13,14,6,0,8,9,10] 1 2) (.split 4 12 (.leaf [1,4,12] [7,13,14,6,0,8,9,10] 1 2) (.split 4 14 d973 (.split 4 15 l122 (.dead 4))))))))))))))
noncomputable def d978 : Cert := (.split 7 0 l527 (.split 7 1 d875 (.split 7 2 d889 (.split 7 5 l528 (.split 7 6 l529 (.split 7 8 l530 (.split 7 9 l531 (.split 7 10 l532 (.split 7 11 l533 (.split 7 12 l534 (.split 7 13 d975 (.split 7 14 l535 (.split 7 15 l536 (.dead 7))))))))))))))
noncomputable def d998 : Cert := (.split 3 0 (.leaf [1,3,0,2] [7,4,13,11] 0 1) (.split 3 1 l518 (.split 3 2 l111 (.split 3 5 (.leaf [1,4,13,11] [7,3,5,6,2] 1 1) (.split 3 6 l112 (.split 3 7 l113 (.split 3 8 (.leaf [1,3,8,2] [7,4,13,11] 0 1) (.split 3 9 (.leaf [1,3,9] [7,4,13,11] 0 1) (.split 3 10 l114 (.split 3 12 (.leaf [1,4,13,11] [7,3,12,5,6,2] 1 1) (.split 3 13 l115 (.split 3 14 l116 (.split 3 15 (.leaf [1,4,13,11] [7,3,15,0,2] 1 1) (.dead 3))))))))))))))
noncomputable def d1012 : Cert := (.split 11 0 (.leaf [1,4,13,12] [7,3,11,0,2] 1 1) (.split 11 1 l522 (.split 11 2 l157 (.split 11 3 l158 (.split 11 5 (.leaf [1,4,13,12] [7,3,11,5,6,2] 1 1) (.split 11 6 l159 (.split 11 7 l160 (.split 11 8 (.leaf [1,4,13,12] [7,3,11,8,2] 1 1) (.split 11 9 (.leaf [1,3,11,9] [7,4,13,12] 0 1) (.split 11 10 l161 (.split 11 13 l162 (.split 11 14 l163 (.split 11 15 (.leaf [1,4,13,12] [7,3,11,15,0,2] 1 1) (.dead 11))))))))))))))
noncomputable def d1014 : Cert := (.split 13 0 l172 (.split 13 1 l173 (.split 13 2 (.leaf [1,4,13,2] [7,3,11,12,5,6,0,8,9,10,14] 0 4) (.split 13 3 d978 (.split 13 4 l19 (.split 13 6 (.leaf [1,4,13,6,2] [7,3,11,12,5,15,0,8,9,10,14] 0 4) (.split 13 7 l20 (.split 13 8 l174 (.split 13 9 l175 (.split 13 10 l176 (.split 13 11 d998 (.split 13 12 d1012 (.split 13 15 l177 (.dead 13))))))))))))))
noncomputable def d1016 : Cert := (.split 10 0 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9,10] 0 6) (.split 10 3 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9,10] 0 1) (.split 10 4 d82 (.split 10 5 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9,10] 0 4) (.split 10 6 d370 (.split 10 7 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9,10] 0 0) (.split 10 8 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9,10] 0 7) (.split 10 9 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9,10] 0 8) (.split 10 11 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9,10] 0 2) (.split 10 12 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9,10] 0 3) (.split 10 13 d506 (.split 10 14 d1014 (.split 10 15 (.leaf [1,4,13,14,6,2] [7,3,11,12,5,15,0,8,9,10] 0 5) (.dead 10))))))))))))))
noncomputable def d1042 : Cert := (.split 0 1 l743 (.split 0 3 l651 (.split 0 4 l652 (.split 0 5 l653 (.split 0 6 l744 (.split 0 7 l654 (.split 0 9 l745 (.split 0 10 l746 (.split 0 11 l655 (.split 0 12 l656 (.split 0 13 l657 (.split 0 14 l658 (.split 0 15 l659 (.dead 0))))))))))))))
noncomputable def d1056 : Cert := (.split 8 0 l681 (.split 8 1 (.leaf [1,6,0,8] [7,3,4,5,15,9,2] 0 1) (.split 8 3 l682 (.split 8 4 l683 (.split 8 5 l684 (.split 8 6 (.leaf [1,6,0,8] [7,3,4,5,15,9,2] 1 1) (.split 8 7 l685 (.split 8 10 (.leaf [1,6,0,8,10] [7,3,4,5,15,9,2] 0 1) (.split 8 11 l686 (.split 8 12 l687 (.split 8 13 l688 (.split 8 14 l689 (.split 8 15 l690 (.dead 8))))))))))))))
noncomputable def d1062 : Cert := (.split 15 1 l269 (.split 15 2 l733 (.split 15 3 l734 (.split 15 4 l735 (.split 15 5 l736 (.split 15 7 l737 (.split 15 8 d1042 (.split 15 9 d1056 (.split 15 10 l738 (.split 15 11 l739 (.split 15 12 l740 (.split 15 13 l741 (.split 15 14 l742 (.dead 15))))))))))))))
noncomputable def d1085 : Cert := (.split 0 1 l743 (.split 0 3 l651 (.split 0 4 l652 (.split 0 5 l653 (.split 0 6 l744 (.split 0 7 l654 (.split 0 9 l745 (.split 0 10 l746 (.split 0 11 l655 (.split 0 12 l656 (.split 0 13 l657 (.split 0 14 l658 (.split 0 15 l659 (.dead 0))))))))))))))
noncomputable def d1099 : Cert := (.split 8 0 l681 (.split 8 1 (.leaf [1,6,0,8] [7,3,4,5,15,9,10,2] 0 1) (.split 8 3 l682 (.split 8 4 l683 (.split 8 5 l684 (.split 8 6 (.leaf [1,6,0,8] [7,3,4,5,15,9,10,2] 1 1) (.split 8 7 l685 (.split 8 10 l761 (.split 8 11 l686 (.split 8 12 l687 (.split 8 13 l688 (.split 8 14 l689 (.split 8 15 l690 (.dead 8))))))))))))))
noncomputable def d1105 : Cert := (.split 15 1 l269 (.split 15 2 l733 (.split 15 3 l734 (.split 15 4 l735 (.split 15 5 l736 (.split 15 7 l737 (.split 15 8 d1085 (.split 15 9 d1099 (.split 15 10 l738 (.split 15 11 l739 (.split 15 12 l740 (.split 15 13 l741 (.split 15 14 l742 (.dead 15))))))))))))))
noncomputable def d1113 : Cert := (.split 9 0 (.leaf [1,6,2] [7,4,5,15,0,8,9] 0 4) (.split 9 2 d1062 (.split 9 3 (.leaf [1,6,2] [7,3,4,5,15,0,8,9] 0 1) (.split 9 4 (.leaf [1,6,2] [7,4,5,15,0,8,9] 0 1) (.split 9 5 (.leaf [1,6,2] [7,4,5,15,0,8,9] 0 2) (.split 9 6 d1105 (.split 9 7 (.leaf [1,6,2] [7,4,5,15,0,8,9] 0 0) (.split 9 8 (.leaf [1,6,2] [7,4,5,15,0,8,9] 0 5) (.split 9 11 (.leaf [1,6,2] [7,4,5,15,0,8,9,11] 0 1) (.split 9 12 (.leaf [1,6,2] [7,4,5,15,0,8,9,12] 0 1) (.split 9 13 (.leaf [1,6,2] [7,4,5,15,0,8,9,13] 0 2) (.split 9 14 (.leaf [1,6,2] [7,4,5,15,0,8,9,14] 0 2) (.split 9 15 (.leaf [1,6,2] [7,4,5,15,0,8,9] 0 3) (.dead 9))))))))))))))
noncomputable def d1122 : Cert := (.split 10 0 (.leaf [1,6,2] [7,4,5,15,0,8,9,10] 0 4) (.split 10 3 (.leaf [1,6,2] [7,3,4,5,15,0,8,9,10] 0 1) (.split 10 4 (.leaf [1,6,2] [7,4,5,15,0,8,9,10] 0 1) (.split 10 5 (.leaf [1,6,2] [7,4,5,15,0,8,9,10] 0 2) (.split 10 6 d1113 (.split 10 7 (.leaf [1,6,2] [7,4,5,15,0,8,9,10] 0 0) (.split 10 8 (.leaf [1,6,2] [7,4,5,15,0,8,9,10] 0 5) (.split 10 9 (.leaf [1,6,2] [7,4,5,15,0,8,9,10] 0 6) (.split 10 11 (.leaf [1,6,2] [7,4,5,15,0,8,9,10,11] 0 1) (.split 10 12 (.leaf [1,6,2] [7,4,5,15,0,8,9,10,12] 0 1) (.split 10 13 (.leaf [1,6,2] [7,4,5,15,0,8,9,10,13] 0 2) (.split 10 14 (.leaf [1,6,2] [7,4,5,15,0,8,9,10,14] 0 2) (.split 10 15 (.leaf [1,6,2] [7,4,5,15,0,8,9,10] 0 3) (.dead 10))))))))))))))
noncomputable def d1150 : Cert := (.split 15 1 l269 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 l867 (.split 15 9 l868 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 l869 (.split 15 14 l870 (.dead 15))))))))))))))
noncomputable def d1169 : Cert := (.split 0 1 l871 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l872 (.split 0 7 l765 (.split 0 9 l286 (.split 0 10 l287 (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l215 (.split 0 14 l216 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d1183 : Cert := (.split 6 1 l788 (.split 6 3 l890 (.split 6 4 l15 (.split 6 5 (.leaf [1,13,5,6] [7,3,11,12,9,2] 2 1) (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l892 (.split 6 12 l893 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d1201 : Cert := (.split 5 0 l898 (.split 5 1 l264 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l899 (.split 5 9 l900 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l901 (.split 5 14 l902 (.dead 5))))))))))))))
noncomputable def d1202 : Cert := (.split 12 0 d1150 (.split 12 1 l266 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 d1169 (.split 12 9 d1183 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l856 (.split 12 14 l831 (.split 12 15 d1201 (.dead 12))))))))))))))
noncomputable def d1219 : Cert := (.split 15 1 l269 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 l867 (.split 15 9 l868 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 l869 (.split 15 14 l870 (.dead 15))))))))))))))
noncomputable def d1238 : Cert := (.split 0 1 l871 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l872 (.split 0 7 l765 (.split 0 9 l286 (.split 0 10 l287 (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l215 (.split 0 14 l216 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d1252 : Cert := (.split 6 1 l788 (.split 6 3 l890 (.split 6 4 l15 (.split 6 5 l912 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l892 (.split 6 12 l893 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d1270 : Cert := (.split 5 0 l898 (.split 5 1 l264 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l899 (.split 5 9 l900 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l901 (.split 5 14 l902 (.dead 5))))))))))))))
noncomputable def d1271 : Cert := (.split 12 0 d1219 (.split 12 1 l266 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 d1238 (.split 12 9 d1252 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l856 (.split 12 14 l831 (.split 12 15 d1270 (.dead 12))))))))))))))
noncomputable def d1289 : Cert := (.split 15 1 l269 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 l867 (.split 15 9 l868 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 l869 (.split 15 14 l870 (.dead 15))))))))))))))
noncomputable def d1308 : Cert := (.split 0 1 l871 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l872 (.split 0 7 l765 (.split 0 9 l286 (.split 0 10 l287 (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l215 (.split 0 14 l216 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d1322 : Cert := (.split 6 1 l788 (.split 6 3 l890 (.split 6 4 l15 (.split 6 5 l912 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l892 (.split 6 12 l893 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d1340 : Cert := (.split 5 0 l898 (.split 5 1 l264 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l899 (.split 5 9 l900 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l901 (.split 5 14 l902 (.dead 5))))))))))))))
noncomputable def d1341 : Cert := (.split 12 0 d1289 (.split 12 1 l266 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 d1308 (.split 12 9 d1322 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l856 (.split 12 14 l831 (.split 12 15 d1340 (.dead 12))))))))))))))
noncomputable def d1355 : Cert := (.split 12 0 (.leaf [1,13,5,6,2] [7,3,11,12,0,8,9,14] 0 1) (.split 12 1 l266 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 (.leaf [1,13,5,6,2] [7,3,11,12,8,9,14] 0 1) (.split 12 9 (.leaf [1,13,5,6,2] [7,3,11,12,9,14] 0 1) (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l856 (.split 12 14 l831 (.split 12 15 (.leaf [1,13,5,6,2] [7,3,11,12,15,0,8,9,14] 0 1) (.dead 12))))))))))))))
noncomputable def d1357 : Cert := (.split 9 0 l800 (.split 9 2 d1202 (.split 9 3 l801 (.split 9 4 l802 (.split 9 5 l803 (.split 9 6 d1271 (.split 9 7 l804 (.split 9 8 l805 (.split 9 11 l806 (.split 9 12 l807 (.split 9 13 d1341 (.split 9 14 d1355 (.split 9 15 l808 (.dead 9))))))))))))))
noncomputable def d1371 : Cert := (.split 2 0 l310 (.split 2 4 l8 (.split 2 5 l311 (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 l312 (.split 2 9 l313 (.split 2 10 l11 (.split 2 11 l314 (.split 2 12 l315 (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 l316 (.dead 2))))))))))))))
noncomputable def d1392 : Cert := (.split 15 1 l269 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 l948 (.split 15 9 l949 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 l950 (.split 15 14 (.leaf [1,3,4,0,2] [7,13,5,15,14] 0 2) (.dead 15))))))))))))))
noncomputable def d1411 : Cert := (.split 0 1 l952 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l953 (.split 0 7 l765 (.split 0 9 (.leaf [1,3,4,8,2] [7,13,5,6,0,9,10] 0 3) (.split 0 10 (.leaf [1,3,4,8,2] [7,13,5,6,0,10] 0 3) (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l956 (.split 0 14 l957 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d1425 : Cert := (.split 6 1 l788 (.split 6 3 (.leaf [1,13,5,15,0,2] [7,3,4,9,10,6] 0 1) (.split 6 4 l15 (.split 6 5 l989 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l990 (.split 6 12 l991 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l992 (.dead 6))))))))))))))
noncomputable def d1443 : Cert := (.split 5 0 l1004 (.split 5 1 l264 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l1005 (.split 5 9 l1006 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l1007 (.split 5 14 l1008 (.dead 5))))))))))))))
noncomputable def d1444 : Cert := (.split 4 0 d1392 (.split 4 1 (.leaf [1,3,4] [7,13,5,6,0,8,9,10] 0 3) (.split 4 2 l774 (.split 4 3 l775 (.split 4 6 l776 (.split 4 7 l14 (.split 4 8 d1411 (.split 4 9 d1425 (.split 4 10 l777 (.split 4 11 l778 (.split 4 12 l779 (.split 4 14 l780 (.split 4 15 d1443 (.dead 4))))))))))))))
noncomputable def d1469 : Cert := (.split 0 1 (.leaf [1,13,6,0] [7,3,4,5,15,8,2] 0 1) (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 (.leaf [1,13,6,0] [7,3,4,5,15,8,2] 2 1) (.split 0 7 l765 (.split 0 9 (.leaf [1,13,6,0,9] [7,3,4,5,15,8,2] 0 1) (.split 0 10 (.leaf [1,13,6,0,10] [7,3,4,5,15,8,2] 0 1) (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 (.leaf [1,13,6,0] [7,3,4,5,15,8,2] 1 1) (.split 0 14 (.leaf [1,13,6,2] [7,14,5,15,0] 0 1) (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d1483 : Cert := (.split 8 0 l792 (.split 8 1 (.leaf [1,13,6,0,8] [7,3,4,5,15,9,10,2] 0 1) (.split 8 3 l793 (.split 8 4 l794 (.split 8 5 l795 (.split 8 6 (.leaf [1,13,5,15,9] [7,14,6,0,8] 0 2) (.split 8 7 l796 (.split 8 10 l761 (.split 8 11 l797 (.split 8 12 l798 (.split 8 13 (.leaf [1,13,6,0,8] [7,3,4,5,15,9,10,2] 1 1) (.split 8 14 (.leaf [1,13,6,2] [7,14,5,15,0,8] 0 1) (.split 8 15 l799 (.dead 8))))))))))))))
noncomputable def d1489 : Cert := (.split 15 1 l269 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 d1469 (.split 15 9 d1483 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 (.leaf [1,13,5,15] [7,14,6,0,8,9,10] 1 2) (.split 15 14 (.leaf [1,13,6,2] [7,14,5,15] 0 1) (.dead 15))))))))))))))
noncomputable def d1497 : Cert := (.split 13 0 l832 (.split 13 1 l833 (.split 13 2 (.leaf [1,13,2] [7,4,5,6,0,8,9,10] 0 3) (.split 13 3 l360 (.split 13 4 l19 (.split 13 6 d1489 (.split 13 7 l20 (.split 13 8 l834 (.split 13 9 l835 (.split 13 10 l836 (.split 13 11 (.leaf [1,13,11,4] [7,14,6,0,8,9,10] 1 2) (.split 13 12 (.leaf [1,13,12,4] [7,14,6,0,8,9,10] 1 2) (.split 13 15 l837 (.dead 13))))))))))))))
noncomputable def d1499 : Cert := (.split 7 0 l270 (.split 7 1 d1357 (.split 7 2 d1371 (.split 7 5 l271 (.split 7 6 l272 (.split 7 8 l273 (.split 7 9 l274 (.split 7 10 l275 (.split 7 11 l276 (.split 7 12 l277 (.split 7 13 d1444 (.split 7 14 d1497 (.split 7 15 l278 (.dead 7))))))))))))))
noncomputable def d1518 : Cert := (.split 12 0 l1054 (.split 12 1 l266 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l1055 (.split 12 9 l1056 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1057 (.split 12 14 l831 (.split 12 15 l1058 (.dead 12))))))))))))))
noncomputable def d1532 : Cert := (.split 12 0 l1068 (.split 12 1 l266 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l1069 (.split 12 9 l1070 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1071 (.split 12 14 l831 (.split 12 15 l1072 (.dead 12))))))))))))))
noncomputable def d1535 : Cert := (.split 14 0 l838 (.split 14 1 l839 (.split 14 2 (.leaf [1,13,14,2] [7,4,5,6,0,8,9,10] 0 3) (.split 14 3 d1499 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l840 (.split 14 9 l841 (.split 14 10 l842 (.split 14 11 d1518 (.split 14 12 d1532 (.split 14 13 l23 (.split 14 15 l843 (.dead 14))))))))))))))
noncomputable def d1557 : Cert := (.split 6 1 l788 (.split 6 3 l1074 (.split 6 4 l15 (.split 6 5 l1075 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l1076 (.split 6 12 l1077 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l1078 (.dead 6))))))))))))))
noncomputable def d1577 : Cert := (.split 0 1 l1080 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l1081 (.split 0 7 l765 (.split 0 9 l1082 (.split 0 10 l1083 (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l1084 (.split 0 14 l1085 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d1591 : Cert := (.split 8 0 l792 (.split 8 1 (.leaf [1,13,14,6,0,8] [7,3,4,5,15,9,2] 0 1) (.split 8 3 l793 (.split 8 4 l794 (.split 8 5 l795 (.split 8 6 (.leaf [1,13,14,6,0,8] [7,3,4,5,15,9,2] 3 1) (.split 8 7 l796 (.split 8 10 l1093 (.split 8 11 l797 (.split 8 12 l798 (.split 8 13 (.leaf [1,13,14,6,0,8] [7,3,4,5,15,9,2] 1 1) (.split 8 14 (.leaf [1,13,14,6,0,8] [7,3,4,5,15,9,2] 2 1) (.split 8 15 l799 (.dead 8))))))))))))))
noncomputable def d1629 : Cert := (.split 3 0 l1096 (.split 3 1 l423 (.split 3 2 l769 (.split 3 5 l1128 (.split 3 6 l770 (.split 3 7 l771 (.split 3 8 l1097 (.split 3 9 l1098 (.split 3 10 l772 (.split 3 12 l1129 (.split 3 13 l1130 (.split 3 14 l773 (.split 3 15 l1131 (.dead 3))))))))))))))
noncomputable def d1643 : Cert := (.split 11 0 l1100 (.split 11 1 l428 (.split 11 2 l819 (.split 11 3 l820 (.split 11 5 l1135 (.split 11 6 l821 (.split 11 7 l822 (.split 11 8 l1101 (.split 11 9 l1102 (.split 11 10 l823 (.split 11 13 l1136 (.split 11 14 l824 (.split 11 15 l1137 (.dead 11))))))))))))))
noncomputable def d1647 : Cert := (.split 2 0 l1115 (.split 2 4 l8 (.split 2 5 l1116 (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 l1117 (.split 2 9 (.leaf [1,3,11,12,13,14] [7,4,5,6,2,9] 1 4) (.split 2 10 l11 (.split 2 11 d1629 (.split 2 12 d1643 (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 l1119 (.dead 2))))))))))))))
noncomputable def d1659 : Cert := (.split 6 1 l788 (.split 6 3 d1647 (.split 6 4 l15 (.split 6 5 l1120 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l1121 (.split 6 12 l1122 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l1123 (.dead 6))))))))))))))
noncomputable def d1674 : Cert := (.split 5 0 l898 (.split 5 1 l427 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l899 (.split 5 9 l900 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l901 (.split 5 14 l902 (.dead 5))))))))))))))
noncomputable def d1675 : Cert := (.split 12 0 l869 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l885 (.split 12 9 l252 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 d1659 (.split 12 14 l831 (.split 12 15 d1674 (.dead 12))))))))))))))
noncomputable def d1689 : Cert := (.split 2 0 l310 (.split 2 4 l8 (.split 2 5 l311 (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 l312 (.split 2 9 l313 (.split 2 10 l11 (.split 2 11 l314 (.split 2 12 l315 (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 l316 (.dead 2))))))))))))))
noncomputable def d1700 : Cert := (.split 7 0 l1103 (.split 7 1 d1675 (.split 7 2 d1689 (.split 7 5 l1104 (.split 7 6 l1105 (.split 7 8 (.leaf [1,3,4] [7,8,9,10,13,5,15] 0 4) (.split 7 9 l1107 (.split 7 10 l1108 (.split 7 11 l1109 (.split 7 12 l1110 (.split 7 13 l1111 (.split 7 14 l1112 (.split 7 15 l1113 (.dead 7))))))))))))))
noncomputable def d1724 : Cert := (.split 5 0 l1004 (.split 5 1 l427 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l1005 (.split 5 9 l1006 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l1007 (.split 5 14 l1008 (.dead 5))))))))))))))
noncomputable def d1725 : Cert := (.split 4 0 l950 (.split 4 1 d1700 (.split 4 2 l774 (.split 4 3 l775 (.split 4 6 l776 (.split 4 7 l14 (.split 4 8 l973 (.split 4 9 (.leaf [1,13,5,15] [7,3,4,9,2] 1 1) (.split 4 10 l777 (.split 4 11 l778 (.split 4 12 l779 (.split 4 14 l780 (.split 4 15 d1724 (.dead 4))))))))))))))
noncomputable def d1750 : Cert := (.split 13 0 l832 (.split 13 1 l833 (.split 13 2 l1150 (.split 13 3 l1161 (.split 13 4 l19 (.split 13 6 l1151 (.split 13 7 l20 (.split 13 8 l834 (.split 13 9 l835 (.split 13 10 l836 (.split 13 11 l1125 (.split 13 12 l1126 (.split 13 15 l837 (.dead 13))))))))))))))
noncomputable def d1753 : Cert := (.split 12 0 l870 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l886 (.split 12 9 l253 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 d1750 (.split 12 14 l831 (.split 12 15 l908 (.dead 12))))))))))))))
noncomputable def d1765 : Cert := (.split 4 0 l1145 (.split 4 1 d1753 (.split 4 2 l774 (.split 4 3 l775 (.split 4 6 l776 (.split 4 7 l14 (.split 4 8 l1146 (.split 4 9 (.leaf [1,13,5,15,14] [7,3,4,9,2] 2 1) (.split 4 10 l777 (.split 4 11 l778 (.split 4 12 l779 (.split 4 14 l780 (.split 4 15 l1148 (.dead 4))))))))))))))
noncomputable def d1766 : Cert := (.split 15 1 l430 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 d1577 (.split 15 9 d1591 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 d1725 (.split 15 14 d1765 (.dead 15))))))))))))))
noncomputable def d1785 : Cert := (.split 12 0 l1054 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l1055 (.split 12 9 l1056 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1057 (.split 12 14 l831 (.split 12 15 l1058 (.dead 12))))))))))))))
noncomputable def d1799 : Cert := (.split 12 0 l1068 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l1069 (.split 12 9 l1070 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1071 (.split 12 14 l831 (.split 12 15 l1072 (.dead 12))))))))))))))
noncomputable def d1802 : Cert := (.split 14 0 l838 (.split 14 1 l839 (.split 14 2 d1557 (.split 14 3 d1766 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l840 (.split 14 9 l841 (.split 14 10 l842 (.split 14 11 d1785 (.split 14 12 d1799 (.split 14 13 l23 (.split 14 15 l843 (.dead 14))))))))))))))
noncomputable def d1822 : Cert := (.split 15 1 l430 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 l867 (.split 15 9 l868 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 l869 (.split 15 14 l870 (.dead 15))))))))))))))
noncomputable def d1841 : Cert := (.split 0 1 l871 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l872 (.split 0 7 l765 (.split 0 9 l448 (.split 0 10 l449 (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l215 (.split 0 14 l216 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d1855 : Cert := (.split 6 1 l788 (.split 6 3 (.leaf [1,13,5,15,0,2] [7,3,11,12,9,6] 0 1) (.split 6 4 l15 (.split 6 5 l912 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 (.leaf [1,13,5,15,0,2] [7,3,11,12,9,6] 0 2) (.split 6 12 (.leaf [1,13,5,15,0,2] [7,3,11,12,9,6] 0 3) (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d1873 : Cert := (.split 5 0 l898 (.split 5 1 l427 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l899 (.split 5 9 l900 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l901 (.split 5 14 l902 (.dead 5))))))))))))))
noncomputable def d1874 : Cert := (.split 12 0 d1822 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 d1841 (.split 12 9 d1855 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1174 (.split 12 14 l831 (.split 12 15 d1873 (.dead 12))))))))))))))
noncomputable def d1893 : Cert := (.split 12 0 l1054 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l1055 (.split 12 9 l1056 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1057 (.split 12 14 l831 (.split 12 15 l1058 (.dead 12))))))))))))))
noncomputable def d1907 : Cert := (.split 12 0 l1068 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l1069 (.split 12 9 l1070 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1071 (.split 12 14 l831 (.split 12 15 l1072 (.dead 12))))))))))))))
noncomputable def d1910 : Cert := (.split 14 0 l838 (.split 14 1 l839 (.split 14 2 l1163 (.split 14 3 d1874 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l840 (.split 14 9 l841 (.split 14 10 l842 (.split 14 11 d1893 (.split 14 12 d1907 (.split 14 13 l23 (.split 14 15 l843 (.dead 14))))))))))))))
noncomputable def d1930 : Cert := (.split 6 1 l788 (.split 6 3 l1074 (.split 6 4 l15 (.split 6 5 l1075 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l1076 (.split 6 12 l1077 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l1078 (.dead 6))))))))))))))
noncomputable def d1950 : Cert := (.split 0 1 l1080 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l1081 (.split 0 7 l765 (.split 0 9 l1082 (.split 0 10 l1083 (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l1084 (.split 0 14 l1085 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d1964 : Cert := (.split 8 0 l792 (.split 8 1 (.leaf [1,13,14,6,0,8] [7,3,4,5,15,9,10,2] 0 1) (.split 8 3 l793 (.split 8 4 l794 (.split 8 5 l795 (.split 8 6 (.leaf [1,13,14,6,0,8] [7,3,4,5,15,9,10,2] 3 1) (.split 8 7 l796 (.split 8 10 l1093 (.split 8 11 l797 (.split 8 12 l798 (.split 8 13 (.leaf [1,13,14,6,0,8] [7,3,4,5,15,9,10,2] 1 1) (.split 8 14 (.leaf [1,13,14,6,0,8] [7,3,4,5,15,9,10,2] 2 1) (.split 8 15 l799 (.dead 8))))))))))))))
noncomputable def d2002 : Cert := (.split 3 0 l1096 (.split 3 1 l423 (.split 3 2 l769 (.split 3 5 l1128 (.split 3 6 l770 (.split 3 7 l771 (.split 3 8 l1097 (.split 3 9 l1098 (.split 3 10 l772 (.split 3 12 l1129 (.split 3 13 l1130 (.split 3 14 l773 (.split 3 15 l1131 (.dead 3))))))))))))))
noncomputable def d2016 : Cert := (.split 11 0 l1100 (.split 11 1 l428 (.split 11 2 l819 (.split 11 3 l820 (.split 11 5 l1135 (.split 11 6 l821 (.split 11 7 l822 (.split 11 8 l1101 (.split 11 9 l1102 (.split 11 10 l823 (.split 11 13 l1136 (.split 11 14 l824 (.split 11 15 l1137 (.dead 11))))))))))))))
noncomputable def d2020 : Cert := (.split 2 0 l1115 (.split 2 4 l8 (.split 2 5 l1116 (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 l1117 (.split 2 9 (.leaf [1,3,11,12,13,14] [7,4,5,6,2,9,10] 1 4) (.split 2 10 l11 (.split 2 11 d2002 (.split 2 12 d2016 (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 l1119 (.dead 2))))))))))))))
noncomputable def d2032 : Cert := (.split 6 1 l788 (.split 6 3 d2020 (.split 6 4 l15 (.split 6 5 l1120 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l1121 (.split 6 12 l1122 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l1123 (.dead 6))))))))))))))
noncomputable def d2047 : Cert := (.split 5 0 l898 (.split 5 1 l427 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l899 (.split 5 9 l900 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l901 (.split 5 14 l902 (.dead 5))))))))))))))
noncomputable def d2048 : Cert := (.split 12 0 l869 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l885 (.split 12 9 l252 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 d2032 (.split 12 14 l831 (.split 12 15 d2047 (.dead 12))))))))))))))
noncomputable def d2062 : Cert := (.split 2 0 l310 (.split 2 4 l8 (.split 2 5 l311 (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 l312 (.split 2 9 l313 (.split 2 10 l11 (.split 2 11 l314 (.split 2 12 l315 (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 l316 (.dead 2))))))))))))))
noncomputable def d2073 : Cert := (.split 7 0 l1103 (.split 7 1 d2048 (.split 7 2 d2062 (.split 7 5 l1104 (.split 7 6 l1105 (.split 7 8 (.leaf [1,3,4] [7,8,9,10,13,5,6,0] 0 1) (.split 7 9 l1107 (.split 7 10 l1108 (.split 7 11 l1109 (.split 7 12 l1110 (.split 7 13 l1111 (.split 7 14 l1112 (.split 7 15 l1113 (.dead 7))))))))))))))
noncomputable def d2097 : Cert := (.split 5 0 l1004 (.split 5 1 l427 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l1005 (.split 5 9 l1006 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l1007 (.split 5 14 l1008 (.dead 5))))))))))))))
noncomputable def d2098 : Cert := (.split 4 0 l950 (.split 4 1 d2073 (.split 4 2 l774 (.split 4 3 l775 (.split 4 6 l776 (.split 4 7 l14 (.split 4 8 l973 (.split 4 9 (.leaf [1,13,5,15] [7,3,4,9,10,2] 1 1) (.split 4 10 l777 (.split 4 11 l778 (.split 4 12 l779 (.split 4 14 l780 (.split 4 15 d2097 (.dead 4))))))))))))))
noncomputable def d2123 : Cert := (.split 13 0 l832 (.split 13 1 l833 (.split 13 2 l1150 (.split 13 3 l1161 (.split 13 4 l19 (.split 13 6 l1151 (.split 13 7 l20 (.split 13 8 l834 (.split 13 9 l835 (.split 13 10 l836 (.split 13 11 l1125 (.split 13 12 l1126 (.split 13 15 l837 (.dead 13))))))))))))))
noncomputable def d2126 : Cert := (.split 12 0 l870 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l886 (.split 12 9 l253 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 d2123 (.split 12 14 l831 (.split 12 15 l908 (.dead 12))))))))))))))
noncomputable def d2138 : Cert := (.split 4 0 l1145 (.split 4 1 d2126 (.split 4 2 l774 (.split 4 3 l775 (.split 4 6 l776 (.split 4 7 l14 (.split 4 8 l1146 (.split 4 9 (.leaf [1,13,5,15,14] [7,3,4,9,10,2] 2 1) (.split 4 10 l777 (.split 4 11 l778 (.split 4 12 l779 (.split 4 14 l780 (.split 4 15 l1148 (.dead 4))))))))))))))
noncomputable def d2139 : Cert := (.split 15 1 l430 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 d1950 (.split 15 9 d1964 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 d2098 (.split 15 14 d2138 (.dead 15))))))))))))))
noncomputable def d2158 : Cert := (.split 12 0 l1054 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l1055 (.split 12 9 l1056 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1057 (.split 12 14 l831 (.split 12 15 l1058 (.dead 12))))))))))))))
noncomputable def d2172 : Cert := (.split 12 0 l1068 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l1069 (.split 12 9 l1070 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1071 (.split 12 14 l831 (.split 12 15 l1072 (.dead 12))))))))))))))
noncomputable def d2175 : Cert := (.split 14 0 l838 (.split 14 1 l839 (.split 14 2 d1930 (.split 14 3 d2139 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l840 (.split 14 9 l841 (.split 14 10 l842 (.split 14 11 d2158 (.split 14 12 d2172 (.split 14 13 l23 (.split 14 15 l843 (.dead 14))))))))))))))
noncomputable def d2193 : Cert := (.split 15 1 l430 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 l867 (.split 15 9 l868 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 l869 (.split 15 14 l870 (.dead 15))))))))))))))
noncomputable def d2212 : Cert := (.split 0 1 l871 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l872 (.split 0 7 l765 (.split 0 9 l448 (.split 0 10 l449 (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l215 (.split 0 14 l216 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d2226 : Cert := (.split 6 1 l788 (.split 6 3 (.leaf [1,13,5,15,0,2] [7,3,11,12,9,14,6] 0 1) (.split 6 4 l15 (.split 6 5 l912 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 (.leaf [1,13,5,15,0,2] [7,3,11,12,9,14,6] 0 2) (.split 6 12 (.leaf [1,13,5,15,0,2] [7,3,11,12,9,14,6] 0 3) (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d2244 : Cert := (.split 5 0 l898 (.split 5 1 l427 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l899 (.split 5 9 l900 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l901 (.split 5 14 l902 (.dead 5))))))))))))))
noncomputable def d2245 : Cert := (.split 12 0 d2193 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 d2212 (.split 12 9 d2226 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 (.leaf [1,3,11,12,13] [7,4,5,6,0,8,9,14] 1 2) (.split 12 14 l831 (.split 12 15 d2244 (.dead 12))))))))))))))
noncomputable def d2259 : Cert := (.split 2 0 l584 (.split 2 4 l8 (.split 2 5 l585 (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 l586 (.split 2 9 l587 (.split 2 10 l11 (.split 2 11 l588 (.split 2 12 l589 (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 l590 (.dead 2))))))))))))))
noncomputable def d2277 : Cert := (.split 2 0 (.leaf [1,3,4,13] [7,10,2,0] 1 2) (.split 2 4 l8 (.split 2 5 (.leaf [1,3,4,13] [7,10,2,5,6] 1 2) (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 (.leaf [1,3,4,13] [7,10,2,8] 1 2) (.split 2 9 (.leaf [1,3,4,13] [7,10,2,9] 1 1) (.split 2 10 l11 (.split 2 11 (.leaf [1,3,4,13] [7,10,2,11,12,5,6] 1 2) (.split 2 12 (.leaf [1,3,4,13] [7,10,2,12,5,6] 1 2) (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 (.leaf [1,3,4,13] [7,10,2,15,0] 1 2) (.dead 2))))))))))))))
noncomputable def d2293 : Cert := (.split 15 1 l430 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 l948 (.split 15 9 l949 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 l950 (.split 15 14 l1145 (.dead 15))))))))))))))
noncomputable def d2312 : Cert := (.split 0 1 l952 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l953 (.split 0 7 l765 (.split 0 9 (.leaf [1,3,4,8,2] [7,13,14,6,0,9] 0 2) (.split 0 10 (.leaf [1,3,4,8,2] [7,13,5,6,0,10] 0 1) (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l956 (.split 0 14 l957 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d2326 : Cert := (.split 6 1 l788 (.split 6 3 (.leaf [1,13,5,15,0,2] [7,3,4,9,14,6] 0 1) (.split 6 4 l15 (.split 6 5 l989 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l990 (.split 6 12 l991 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l992 (.dead 6))))))))))))))
noncomputable def d2344 : Cert := (.split 5 0 l1004 (.split 5 1 l427 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l1005 (.split 5 9 l1006 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l1007 (.split 5 14 l1008 (.dead 5))))))))))))))
noncomputable def d2345 : Cert := (.split 4 0 d2293 (.split 4 1 (.leaf [1,3,4] [7,13,14,6,0,8,9] 0 2) (.split 4 2 l774 (.split 4 3 l775 (.split 4 6 l776 (.split 4 7 l14 (.split 4 8 d2312 (.split 4 9 d2326 (.split 4 10 l777 (.split 4 11 l778 (.split 4 12 l779 (.split 4 14 l780 (.split 4 15 d2344 (.dead 4))))))))))))))
noncomputable def d2348 : Cert := (.split 7 0 (.leaf [1,3,4,13] [7,0,8,9,14,6] 1 1) (.split 7 1 d2245 (.split 7 2 d2259 (.split 7 5 (.leaf [1,3,4,13] [7,5,6,0,8,9,14] 1 1) (.split 7 6 (.leaf [1,3,4,13] [7,6,0,8,9,14] 1 1) (.split 7 8 (.leaf [1,3,4,13] [7,8,9,14,6,0] 1 1) (.split 7 9 (.leaf [1,3,4,13] [7,9,14,6,0,8] 1 1) (.split 7 10 d2277 (.split 7 11 (.leaf [1,3,4,13] [7,11,12,5,6,0,8,9,14] 1 3) (.split 7 12 (.leaf [1,3,4,13] [7,12,5,6,0,8,9,14] 1 2) (.split 7 13 d2345 (.split 7 14 (.leaf [1,3,4,13] [7,14,6,0,8,9] 1 1) (.split 7 15 (.leaf [1,3,4,13] [7,15,0,8,9,14,5] 1 1) (.dead 7))))))))))))))
noncomputable def d2368 : Cert := (.split 12 0 l865 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l882 (.split 12 9 l895 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1125 (.split 12 14 l831 (.split 12 15 l905 (.dead 12))))))))))))))
noncomputable def d2382 : Cert := (.split 12 0 l866 (.split 12 1 l429 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l883 (.split 12 9 l896 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1126 (.split 12 14 l831 (.split 12 15 l906 (.dead 12))))))))))))))
noncomputable def d2384 : Cert := (.split 13 0 l832 (.split 13 1 l833 (.split 13 2 (.leaf [1,13,2] [7,4,5,6,0,8,9,14] 0 2) (.split 13 3 d2348 (.split 13 4 l19 (.split 13 6 (.leaf [1,13,6,2] [7,4,5,15,0,8,9,14] 0 2) (.split 13 7 l20 (.split 13 8 l834 (.split 13 9 l835 (.split 13 10 l836 (.split 13 11 d2368 (.split 13 12 d2382 (.split 13 15 l837 (.dead 13))))))))))))))
noncomputable def d2386 : Cert := (.split 9 0 l800 (.split 9 2 d1802 (.split 9 3 l801 (.split 9 4 l802 (.split 9 5 l803 (.split 9 6 d1910 (.split 9 7 l804 (.split 9 8 l805 (.split 9 11 l806 (.split 9 12 l807 (.split 9 13 d2175 (.split 9 14 d2384 (.split 9 15 l808 (.dead 9))))))))))))))
noncomputable def d2405 : Cert := (.split 15 1 l526 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 l867 (.split 15 9 l868 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 l869 (.split 15 14 l870 (.dead 15))))))))))))))
noncomputable def d2424 : Cert := (.split 0 1 l871 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l872 (.split 0 7 l765 (.split 0 9 l543 (.split 0 10 l544 (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l215 (.split 0 14 l216 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d2438 : Cert := (.split 6 1 l788 (.split 6 3 l1290 (.split 6 4 l15 (.split 6 5 l912 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l1291 (.split 6 12 l1292 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d2456 : Cert := (.split 5 0 l898 (.split 5 1 l521 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l899 (.split 5 9 l900 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l901 (.split 5 14 l902 (.dead 5))))))))))))))
noncomputable def d2457 : Cert := (.split 12 0 d2405 (.split 12 1 l523 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 d2424 (.split 12 9 d2438 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1284 (.split 12 14 l831 (.split 12 15 d2456 (.dead 12))))))))))))))
noncomputable def d2477 : Cert := (.split 12 0 (.leaf [1,13,5,6,2] [7,3,11,12,0,8,9,10,14] 0 1) (.split 12 1 l523 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 (.leaf [1,13,5,6,2] [7,3,11,12,8,9,10,14] 0 1) (.split 12 9 (.leaf [1,13,5,6,2] [7,3,11,12,9,10,14] 0 1) (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1284 (.split 12 14 l831 (.split 12 15 (.leaf [1,13,5,6,2] [7,3,11,12,15,0,8,9,10,14] 0 1) (.dead 12))))))))))))))
noncomputable def d2496 : Cert := (.split 3 0 l392 (.split 3 1 l518 (.split 3 2 l769 (.split 3 5 l393 (.split 3 6 l770 (.split 3 7 l771 (.split 3 8 l394 (.split 3 9 l395 (.split 3 10 l772 (.split 3 12 (.leaf [1,13,14,11,4] [7,3,12,5,6,2] 1 1) (.split 3 13 (.leaf [1,3,13] [7,4,5,6,0,8,9,10,14] 1 2) (.split 3 14 l773 (.split 3 15 l397 (.dead 3))))))))))))))
noncomputable def d2510 : Cert := (.split 11 0 l418 (.split 11 1 l522 (.split 11 2 l819 (.split 11 3 l820 (.split 11 5 (.leaf [1,13,14,12,4] [7,3,11,5,6,2] 1 1) (.split 11 6 l821 (.split 11 7 l822 (.split 11 8 l420 (.split 11 9 l421 (.split 11 10 l823 (.split 11 13 (.leaf [1,3,11,13] [7,4,5,6,0,8,9,10,14] 1 2) (.split 11 14 l824 (.split 11 15 (.leaf [1,13,14,12,4] [7,3,11,15,0,2] 1 1) (.dead 11))))))))))))))
noncomputable def d2513 : Cert := (.split 14 0 l838 (.split 14 1 l839 (.split 14 2 l1163 (.split 14 3 d2477 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l840 (.split 14 9 l841 (.split 14 10 l842 (.split 14 11 d2496 (.split 14 12 d2510 (.split 14 13 l23 (.split 14 15 l843 (.dead 14))))))))))))))
noncomputable def d2531 : Cert := (.split 15 1 l526 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 l867 (.split 15 9 l868 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 l869 (.split 15 14 l870 (.dead 15))))))))))))))
noncomputable def d2550 : Cert := (.split 0 1 l871 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l872 (.split 0 7 l765 (.split 0 9 l543 (.split 0 10 l544 (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l215 (.split 0 14 l216 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d2564 : Cert := (.split 6 1 l788 (.split 6 3 l1290 (.split 6 4 l15 (.split 6 5 l912 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l1291 (.split 6 12 l1292 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d2582 : Cert := (.split 5 0 l898 (.split 5 1 l521 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l899 (.split 5 9 l900 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l901 (.split 5 14 l902 (.dead 5))))))))))))))
noncomputable def d2583 : Cert := (.split 12 0 d2531 (.split 12 1 l523 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 d2550 (.split 12 9 d2564 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1284 (.split 12 14 l831 (.split 12 15 d2582 (.dead 12))))))))))))))
noncomputable def d2597 : Cert := (.split 15 1 l526 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 l867 (.split 15 9 l868 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 l869 (.split 15 14 l870 (.dead 15))))))))))))))
noncomputable def d2616 : Cert := (.split 0 1 l871 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l872 (.split 0 7 l765 (.split 0 9 l543 (.split 0 10 l544 (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l215 (.split 0 14 l216 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d2630 : Cert := (.split 6 1 l788 (.split 6 3 l1290 (.split 6 4 l15 (.split 6 5 l912 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l1291 (.split 6 12 l1292 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l244 (.dead 6))))))))))))))
noncomputable def d2648 : Cert := (.split 5 0 l898 (.split 5 1 l521 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l899 (.split 5 9 l900 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l901 (.split 5 14 l902 (.dead 5))))))))))))))
noncomputable def d2649 : Cert := (.split 12 0 d2597 (.split 12 1 l523 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 d2616 (.split 12 9 d2630 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1284 (.split 12 14 l831 (.split 12 15 d2648 (.dead 12))))))))))))))
noncomputable def d2651 : Cert := (.split 9 0 l800 (.split 9 2 d2457 (.split 9 3 l801 (.split 9 4 l802 (.split 9 5 l803 (.split 9 6 d2513 (.split 9 7 l804 (.split 9 8 l805 (.split 9 11 l806 (.split 9 12 l807 (.split 9 13 d2583 (.split 9 14 d2649 (.split 9 15 l808 (.dead 9))))))))))))))
noncomputable def d2665 : Cert := (.split 2 0 l584 (.split 2 4 l8 (.split 2 5 l585 (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 l586 (.split 2 9 l587 (.split 2 10 l11 (.split 2 11 l588 (.split 2 12 l589 (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 l590 (.dead 2))))))))))))))
noncomputable def d2686 : Cert := (.split 15 1 l526 (.split 15 2 l844 (.split 15 3 l845 (.split 15 4 l846 (.split 15 5 l847 (.split 15 7 l848 (.split 15 8 l948 (.split 15 9 l949 (.split 15 10 l849 (.split 15 11 l850 (.split 15 12 l851 (.split 15 13 l950 (.split 15 14 l1145 (.dead 15))))))))))))))
noncomputable def d2705 : Cert := (.split 0 1 l952 (.split 0 3 l762 (.split 0 4 l763 (.split 0 5 l764 (.split 0 6 l953 (.split 0 7 l765 (.split 0 9 (.leaf [1,3,4,8,2] [7,13,14,6,0,9,10] 0 2) (.split 0 10 (.leaf [1,3,4,8,2] [7,13,14,6,0,10] 0 2) (.split 0 11 l766 (.split 0 12 l767 (.split 0 13 l956 (.split 0 14 l957 (.split 0 15 l768 (.dead 0))))))))))))))
noncomputable def d2719 : Cert := (.split 6 1 l788 (.split 6 3 (.leaf [1,13,5,15,0,2] [7,3,4,9,10,14,6] 0 1) (.split 6 4 l15 (.split 6 5 l989 (.split 6 7 l16 (.split 6 8 l789 (.split 6 9 l790 (.split 6 10 l791 (.split 6 11 l990 (.split 6 12 l991 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l992 (.dead 6))))))))))))))
noncomputable def d2737 : Cert := (.split 5 0 l1004 (.split 5 1 l521 (.split 5 2 l781 (.split 5 3 l782 (.split 5 4 l783 (.split 5 7 l784 (.split 5 8 l1005 (.split 5 9 l1006 (.split 5 10 l785 (.split 5 11 l786 (.split 5 12 l787 (.split 5 13 l1007 (.split 5 14 l1008 (.dead 5))))))))))))))
noncomputable def d2738 : Cert := (.split 4 0 d2686 (.split 4 1 (.leaf [1,3,4] [7,13,14,6,0,8,9,10] 0 2) (.split 4 2 l774 (.split 4 3 l775 (.split 4 6 l776 (.split 4 7 l14 (.split 4 8 d2705 (.split 4 9 d2719 (.split 4 10 l777 (.split 4 11 l778 (.split 4 12 l779 (.split 4 14 l780 (.split 4 15 d2737 (.dead 4))))))))))))))
noncomputable def d2741 : Cert := (.split 7 0 l527 (.split 7 1 d2651 (.split 7 2 d2665 (.split 7 5 l528 (.split 7 6 l529 (.split 7 8 l530 (.split 7 9 l531 (.split 7 10 l532 (.split 7 11 l533 (.split 7 12 l534 (.split 7 13 d2738 (.split 7 14 l535 (.split 7 15 l536 (.dead 7))))))))))))))
noncomputable def d2761 : Cert := (.split 12 0 l865 (.split 12 1 l523 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l882 (.split 12 9 l895 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1125 (.split 12 14 l831 (.split 12 15 l905 (.dead 12))))))))))))))
noncomputable def d2775 : Cert := (.split 12 0 l866 (.split 12 1 l523 (.split 12 2 l825 (.split 12 3 l826 (.split 12 6 l827 (.split 12 7 l828 (.split 12 8 l883 (.split 12 9 l896 (.split 12 10 l829 (.split 12 11 l830 (.split 12 13 l1126 (.split 12 14 l831 (.split 12 15 l906 (.dead 12))))))))))))))
noncomputable def d2777 : Cert := (.split 13 0 l832 (.split 13 1 l833 (.split 13 2 (.leaf [1,13,2] [7,4,5,6,0,8,9,10,14] 0 2) (.split 13 3 d2741 (.split 13 4 l19 (.split 13 6 (.leaf [1,13,6,2] [7,4,5,15,0,8,9,10,14] 0 2) (.split 13 7 l20 (.split 13 8 l834 (.split 13 9 l835 (.split 13 10 l836 (.split 13 11 d2761 (.split 13 12 d2775 (.split 13 15 l837 (.dead 13))))))))))))))
noncomputable def d2779 : Cert := (.split 10 0 (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9,10] 0 4) (.split 10 3 (.leaf [1,13,14,6,2] [7,3,4,5,15,0,8,9,10] 0 1) (.split 10 4 (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9,10] 0 1) (.split 10 5 (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9,10] 0 2) (.split 10 6 d1535 (.split 10 7 (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9,10] 0 0) (.split 10 8 (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9,10] 0 5) (.split 10 9 (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9,10] 0 6) (.split 10 11 (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9,10,11] 0 1) (.split 10 12 (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9,10,12] 0 1) (.split 10 13 d2386 (.split 10 14 d2777 (.split 10 15 (.leaf [1,13,14,6,2] [7,4,5,15,0,8,9,10] 0 3) (.dead 10))))))))))))))
noncomputable def d2807 : Cert := (.split 0 1 l1436 (.split 0 3 l1340 (.split 0 4 l1341 (.split 0 5 l1342 (.split 0 6 l1437 (.split 0 7 l1343 (.split 0 9 l1438 (.split 0 10 l1439 (.split 0 11 l1344 (.split 0 12 l1345 (.split 0 13 l1346 (.split 0 14 l1440 (.split 0 15 l1347 (.dead 0))))))))))))))
noncomputable def d2821 : Cert := (.split 8 0 l1370 (.split 8 1 (.leaf [1,14,6,0,8] [7,3,4,5,15,9,2] 0 1) (.split 8 3 l1371 (.split 8 4 l1372 (.split 8 5 l1373 (.split 8 6 (.leaf [1,14,6,0,8] [7,3,4,5,15,9,2] 2 1) (.split 8 7 l1374 (.split 8 10 l761 (.split 8 11 l1375 (.split 8 12 l1376 (.split 8 13 l1377 (.split 8 14 (.leaf [1,14,6,0,8] [7,3,4,5,15,9,2] 1 1) (.split 8 15 l1378 (.dead 8))))))))))))))
noncomputable def d2839 : Cert := (.split 12 0 l1467 (.split 12 1 l266 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1468 (.split 12 9 l253 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l856 (.split 12 14 l1435 (.split 12 15 l1469 (.dead 12))))))))))))))
noncomputable def d2840 : Cert := (.split 15 1 l269 (.split 15 2 l1423 (.split 15 3 l1424 (.split 15 4 l1425 (.split 15 5 l1426 (.split 15 7 l1427 (.split 15 8 d2807 (.split 15 9 d2821 (.split 15 10 l1428 (.split 15 11 l1429 (.split 15 12 l1430 (.split 15 13 l1431 (.split 15 14 d2839 (.dead 15))))))))))))))
noncomputable def d2859 : Cert := (.split 12 0 l1488 (.split 12 1 l266 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1489 (.split 12 9 l1490 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l1491 (.split 12 14 l1492 (.split 12 15 l1493 (.dead 12))))))))))))))
noncomputable def d2873 : Cert := (.split 12 0 l1503 (.split 12 1 l266 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1504 (.split 12 9 l1505 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l1506 (.split 12 14 l1507 (.split 12 15 l1508 (.dead 12))))))))))))))
noncomputable def d2876 : Cert := (.split 14 0 l1417 (.split 14 1 l1418 (.split 14 2 l1432 (.split 14 3 d2840 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l1419 (.split 14 9 l1420 (.split 14 10 l1421 (.split 14 11 d2859 (.split 14 12 d2873 (.split 14 13 l23 (.split 14 15 l1422 (.dead 14))))))))))))))
noncomputable def d2902 : Cert := (.split 0 1 l1436 (.split 0 3 l1340 (.split 0 4 l1341 (.split 0 5 l1342 (.split 0 6 l1437 (.split 0 7 l1343 (.split 0 9 l1438 (.split 0 10 l1439 (.split 0 11 l1344 (.split 0 12 l1345 (.split 0 13 l1346 (.split 0 14 l1440 (.split 0 15 l1347 (.dead 0))))))))))))))
noncomputable def d2916 : Cert := (.split 8 0 l1370 (.split 8 1 l1512 (.split 8 3 l1371 (.split 8 4 l1372 (.split 8 5 l1373 (.split 8 6 l1513 (.split 8 7 l1374 (.split 8 10 l761 (.split 8 11 l1375 (.split 8 12 l1376 (.split 8 13 l1377 (.split 8 14 l1514 (.split 8 15 l1378 (.dead 8))))))))))))))
noncomputable def d2934 : Cert := (.split 12 0 l1467 (.split 12 1 l266 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1468 (.split 12 9 l253 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l1174 (.split 12 14 l1435 (.split 12 15 l1469 (.dead 12))))))))))))))
noncomputable def d2935 : Cert := (.split 15 1 l269 (.split 15 2 l1423 (.split 15 3 l1424 (.split 15 4 l1425 (.split 15 5 l1426 (.split 15 7 l1427 (.split 15 8 d2902 (.split 15 9 d2916 (.split 15 10 l1428 (.split 15 11 l1429 (.split 15 12 l1430 (.split 15 13 l1431 (.split 15 14 d2934 (.dead 15))))))))))))))
noncomputable def d2954 : Cert := (.split 12 0 l1488 (.split 12 1 l266 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1489 (.split 12 9 l1490 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l1491 (.split 12 14 l1492 (.split 12 15 l1493 (.dead 12))))))))))))))
noncomputable def d2968 : Cert := (.split 12 0 l1503 (.split 12 1 l266 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1504 (.split 12 9 l1505 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l1506 (.split 12 14 l1507 (.split 12 15 l1508 (.dead 12))))))))))))))
noncomputable def d2971 : Cert := (.split 14 0 l1417 (.split 14 1 l1418 (.split 14 2 l1432 (.split 14 3 d2935 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l1419 (.split 14 9 l1420 (.split 14 10 l1421 (.split 14 11 d2954 (.split 14 12 d2968 (.split 14 13 l23 (.split 14 15 l1422 (.dead 14))))))))))))))
noncomputable def d2999 : Cert := (.split 0 1 l1436 (.split 0 3 l1340 (.split 0 4 l1341 (.split 0 5 l1342 (.split 0 6 l1437 (.split 0 7 l1343 (.split 0 9 l1438 (.split 0 10 l1439 (.split 0 11 l1344 (.split 0 12 l1345 (.split 0 13 l1346 (.split 0 14 l1440 (.split 0 15 l1347 (.dead 0))))))))))))))
noncomputable def d3013 : Cert := (.split 8 0 l1370 (.split 8 1 l1512 (.split 8 3 l1371 (.split 8 4 l1372 (.split 8 5 l1373 (.split 8 6 l1513 (.split 8 7 l1374 (.split 8 10 l761 (.split 8 11 l1375 (.split 8 12 l1376 (.split 8 13 l1377 (.split 8 14 l1514 (.split 8 15 l1378 (.dead 8))))))))))))))
noncomputable def d3031 : Cert := (.split 12 0 l1467 (.split 12 1 l266 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1468 (.split 12 9 l253 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l856 (.split 12 14 l1435 (.split 12 15 l1469 (.dead 12))))))))))))))
noncomputable def d3032 : Cert := (.split 15 1 l269 (.split 15 2 l1423 (.split 15 3 l1424 (.split 15 4 l1425 (.split 15 5 l1426 (.split 15 7 l1427 (.split 15 8 d2999 (.split 15 9 d3013 (.split 15 10 l1428 (.split 15 11 l1429 (.split 15 12 l1430 (.split 15 13 l1431 (.split 15 14 d3031 (.dead 15))))))))))))))
noncomputable def d3051 : Cert := (.split 12 0 l1488 (.split 12 1 l266 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1489 (.split 12 9 l1490 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l1491 (.split 12 14 l1492 (.split 12 15 l1493 (.dead 12))))))))))))))
noncomputable def d3065 : Cert := (.split 12 0 l1503 (.split 12 1 l266 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1504 (.split 12 9 l1505 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l1506 (.split 12 14 l1507 (.split 12 15 l1508 (.dead 12))))))))))))))
noncomputable def d3068 : Cert := (.split 14 0 l1417 (.split 14 1 l1418 (.split 14 2 l1432 (.split 14 3 d3032 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l1419 (.split 14 9 l1420 (.split 14 10 l1421 (.split 14 11 d3051 (.split 14 12 d3065 (.split 14 13 l23 (.split 14 15 l1422 (.dead 14))))))))))))))
noncomputable def d3070 : Cert := (.split 9 0 l1379 (.split 9 2 d2876 (.split 9 3 l1380 (.split 9 4 l1381 (.split 9 5 l1382 (.split 9 6 d2971 (.split 9 7 l1383 (.split 9 8 l1384 (.split 9 11 l1385 (.split 9 12 l1386 (.split 9 13 l1387 (.split 9 14 d3068 (.split 9 15 l1388 (.dead 9))))))))))))))
noncomputable def d3097 : Cert := (.split 0 1 l1436 (.split 0 3 l1340 (.split 0 4 l1341 (.split 0 5 l1342 (.split 0 6 l1437 (.split 0 7 l1343 (.split 0 9 l1438 (.split 0 10 l1439 (.split 0 11 l1344 (.split 0 12 l1345 (.split 0 13 l1346 (.split 0 14 l1440 (.split 0 15 l1347 (.dead 0))))))))))))))
noncomputable def d3111 : Cert := (.split 8 0 l1370 (.split 8 1 l1512 (.split 8 3 l1371 (.split 8 4 l1372 (.split 8 5 l1373 (.split 8 6 l1513 (.split 8 7 l1374 (.split 8 10 (.leaf [1,14,6,0,8,10] [7,3,4,5,15,9,2] 0 1) (.split 8 11 l1375 (.split 8 12 l1376 (.split 8 13 l1377 (.split 8 14 l1514 (.split 8 15 l1378 (.dead 8))))))))))))))
noncomputable def d3143 : Cert := (.split 6 1 l1366 (.split 6 3 l1538 (.split 6 4 l15 (.split 6 5 l1539 (.split 6 7 l16 (.split 6 8 l1367 (.split 6 9 l1368 (.split 6 10 l1369 (.split 6 11 l1534 (.split 6 12 l1535 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l1540 (.dead 6))))))))))))))
noncomputable def d3166 : Cert := (.split 3 0 l611 (.split 3 1 l518 (.split 3 2 l1348 (.split 3 5 l1128 (.split 3 6 l1349 (.split 3 7 l1350 (.split 3 8 l612 (.split 3 9 l613 (.split 3 10 l1351 (.split 3 12 l1551 (.split 3 13 l1521 (.split 3 14 l1552 (.split 3 15 l1553 (.dead 3))))))))))))))
noncomputable def d3180 : Cert := (.split 11 0 l614 (.split 11 1 l522 (.split 11 2 l1400 (.split 11 3 l1401 (.split 11 5 l1135 (.split 11 6 l1402 (.split 11 7 l1403 (.split 11 8 l615 (.split 11 9 l616 (.split 11 10 l1404 (.split 11 13 l1532 (.split 11 14 l1558 (.split 11 15 l1559 (.dead 11))))))))))))))
noncomputable def d3184 : Cert := (.split 2 0 l1543 (.split 2 4 l8 (.split 2 5 l1544 (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 l1545 (.split 2 9 (.leaf [1,3,11,12,14] [7,4,5,6,2,9] 1 4) (.split 2 10 l11 (.split 2 11 d3166 (.split 2 12 d3180 (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 l1547 (.dead 2))))))))))))))
noncomputable def d3196 : Cert := (.split 6 1 l1366 (.split 6 3 d3184 (.split 6 4 l15 (.split 6 5 l1548 (.split 6 7 l16 (.split 6 8 l1367 (.split 6 9 l1368 (.split 6 10 l1369 (.split 6 11 l1534 (.split 6 12 l1535 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l1549 (.dead 6))))))))))))))
noncomputable def d3206 : Cert := (.split 14 0 l1417 (.split 14 1 l1418 (.split 14 2 d3143 (.split 14 3 d3196 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l1419 (.split 14 9 l1420 (.split 14 10 l1421 (.split 14 11 l1492 (.split 14 12 l1507 (.split 14 13 l23 (.split 14 15 l1422 (.dead 14))))))))))))))
noncomputable def d3220 : Cert := (.split 5 0 l1560 (.split 5 1 l521 (.split 5 2 l1358 (.split 5 3 l1359 (.split 5 4 l1360 (.split 5 7 l1361 (.split 5 8 l1561 (.split 5 9 l1562 (.split 5 10 l1362 (.split 5 11 l1363 (.split 5 12 l1364 (.split 5 13 l1365 (.split 5 14 l1563 (.dead 5))))))))))))))
noncomputable def d3221 : Cert := (.split 12 0 l1467 (.split 12 1 l523 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1468 (.split 12 9 l253 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l1533 (.split 12 14 d3206 (.split 12 15 d3220 (.dead 12))))))))))))))
noncomputable def d3245 : Cert := (.split 5 0 l1565 (.split 5 1 l521 (.split 5 2 l1358 (.split 5 3 l1359 (.split 5 4 l1360 (.split 5 7 l1361 (.split 5 8 l1566 (.split 5 9 l1567 (.split 5 10 l1362 (.split 5 11 l1363 (.split 5 12 l1364 (.split 5 13 l1365 (.split 5 14 l1568 (.dead 5))))))))))))))
noncomputable def d3246 : Cert := (.split 13 0 l1470 (.split 13 1 d3221 (.split 13 2 l1411 (.split 13 3 l1412 (.split 13 4 l19 (.split 13 6 l1413 (.split 13 7 l20 (.split 13 8 l1471 (.split 13 9 l1518 (.split 13 10 l1414 (.split 13 11 l1415 (.split 13 12 l1416 (.split 13 15 d3245 (.dead 13))))))))))))))
noncomputable def d3247 : Cert := (.split 15 1 l526 (.split 15 2 l1423 (.split 15 3 l1424 (.split 15 4 l1425 (.split 15 5 l1426 (.split 15 7 l1427 (.split 15 8 d3097 (.split 15 9 d3111 (.split 15 10 l1428 (.split 15 11 l1429 (.split 15 12 l1430 (.split 15 13 l1431 (.split 15 14 d3246 (.dead 15))))))))))))))
noncomputable def d3273 : Cert := (.split 0 1 l1436 (.split 0 3 l1340 (.split 0 4 l1341 (.split 0 5 l1342 (.split 0 6 l1437 (.split 0 7 l1343 (.split 0 9 l1438 (.split 0 10 l1439 (.split 0 11 l1344 (.split 0 12 l1345 (.split 0 13 l1346 (.split 0 14 l1440 (.split 0 15 l1347 (.dead 0))))))))))))))
noncomputable def d3287 : Cert := (.split 8 0 l1370 (.split 8 1 l1512 (.split 8 3 l1371 (.split 8 4 l1372 (.split 8 5 l1373 (.split 8 6 l1513 (.split 8 7 l1374 (.split 8 10 l1577 (.split 8 11 l1375 (.split 8 12 l1376 (.split 8 13 l1377 (.split 8 14 l1514 (.split 8 15 l1378 (.dead 8))))))))))))))
noncomputable def d3305 : Cert := (.split 12 0 l1467 (.split 12 1 l523 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1468 (.split 12 9 l253 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l1174 (.split 12 14 (.leaf [1,3,11,12,14] [7,4,5,6,0,8,9] 1 3) (.split 12 15 (.leaf [1,3,11,12,15,14] [7,4,5,6,0,8,9] 1 3) (.dead 12))))))))))))))
noncomputable def d3306 : Cert := (.split 15 1 l526 (.split 15 2 l1423 (.split 15 3 l1424 (.split 15 4 l1425 (.split 15 5 l1426 (.split 15 7 l1427 (.split 15 8 d3273 (.split 15 9 d3287 (.split 15 10 l1428 (.split 15 11 l1429 (.split 15 12 l1430 (.split 15 13 l1431 (.split 15 14 d3305 (.dead 15))))))))))))))
noncomputable def d3325 : Cert := (.split 12 0 l1488 (.split 12 1 l523 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1489 (.split 12 9 l1490 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l1491 (.split 12 14 l1492 (.split 12 15 l1493 (.dead 12))))))))))))))
noncomputable def d3339 : Cert := (.split 12 0 l1503 (.split 12 1 l523 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1504 (.split 12 9 l1505 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l1506 (.split 12 14 l1507 (.split 12 15 l1508 (.dead 12))))))))))))))
noncomputable def d3342 : Cert := (.split 14 0 l1417 (.split 14 1 l1418 (.split 14 2 (.leaf [1,14,2] [7,4,5,6,0,8,9] 0 3) (.split 14 3 d3306 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l1419 (.split 14 9 l1420 (.split 14 10 l1421 (.split 14 11 d3325 (.split 14 12 d3339 (.split 14 13 l23 (.split 14 15 l1422 (.dead 14))))))))))))))
noncomputable def d3367 : Cert := (.split 0 1 l1436 (.split 0 3 l1340 (.split 0 4 l1341 (.split 0 5 l1342 (.split 0 6 l1437 (.split 0 7 l1343 (.split 0 9 l1438 (.split 0 10 l1439 (.split 0 11 l1344 (.split 0 12 l1345 (.split 0 13 l1346 (.split 0 14 l1440 (.split 0 15 l1347 (.dead 0))))))))))))))
noncomputable def d3381 : Cert := (.split 8 0 l1370 (.split 8 1 l1512 (.split 8 3 l1371 (.split 8 4 l1372 (.split 8 5 l1373 (.split 8 6 l1513 (.split 8 7 l1374 (.split 8 10 l1577 (.split 8 11 l1375 (.split 8 12 l1376 (.split 8 13 l1377 (.split 8 14 l1514 (.split 8 15 l1378 (.dead 8))))))))))))))
noncomputable def d3413 : Cert := (.split 6 1 l1366 (.split 6 3 l1538 (.split 6 4 l15 (.split 6 5 l1539 (.split 6 7 l16 (.split 6 8 l1367 (.split 6 9 l1368 (.split 6 10 l1369 (.split 6 11 l1534 (.split 6 12 l1535 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l1540 (.dead 6))))))))))))))
noncomputable def d3436 : Cert := (.split 3 0 l611 (.split 3 1 l518 (.split 3 2 l1348 (.split 3 5 l1128 (.split 3 6 l1349 (.split 3 7 l1350 (.split 3 8 l612 (.split 3 9 l613 (.split 3 10 l1351 (.split 3 12 l1551 (.split 3 13 l1521 (.split 3 14 l1552 (.split 3 15 l1553 (.dead 3))))))))))))))
noncomputable def d3450 : Cert := (.split 11 0 l614 (.split 11 1 l522 (.split 11 2 l1400 (.split 11 3 l1401 (.split 11 5 l1135 (.split 11 6 l1402 (.split 11 7 l1403 (.split 11 8 l615 (.split 11 9 l616 (.split 11 10 l1404 (.split 11 13 l1532 (.split 11 14 l1558 (.split 11 15 l1559 (.dead 11))))))))))))))
noncomputable def d3454 : Cert := (.split 2 0 l1543 (.split 2 4 l8 (.split 2 5 l1544 (.split 2 6 l9 (.split 2 7 l10 (.split 2 8 l1545 (.split 2 9 (.leaf [1,3,11,12,14] [7,4,5,6,2,9,10] 1 4) (.split 2 10 l11 (.split 2 11 d3436 (.split 2 12 d3450 (.split 2 13 l12 (.split 2 14 l13 (.split 2 15 l1547 (.dead 2))))))))))))))
noncomputable def d3466 : Cert := (.split 6 1 l1366 (.split 6 3 d3454 (.split 6 4 l15 (.split 6 5 l1548 (.split 6 7 l16 (.split 6 8 l1367 (.split 6 9 l1368 (.split 6 10 l1369 (.split 6 11 l1534 (.split 6 12 l1535 (.split 6 13 l17 (.split 6 14 l18 (.split 6 15 l1549 (.dead 6))))))))))))))
noncomputable def d3476 : Cert := (.split 14 0 l1417 (.split 14 1 l1418 (.split 14 2 d3413 (.split 14 3 d3466 (.split 14 4 l21 (.split 14 7 l22 (.split 14 8 l1419 (.split 14 9 l1420 (.split 14 10 l1421 (.split 14 11 l1492 (.split 14 12 l1507 (.split 14 13 l23 (.split 14 15 l1422 (.dead 14))))))))))))))
noncomputable def d3490 : Cert := (.split 5 0 l1560 (.split 5 1 l521 (.split 5 2 l1358 (.split 5 3 l1359 (.split 5 4 l1360 (.split 5 7 l1361 (.split 5 8 l1561 (.split 5 9 l1562 (.split 5 10 l1362 (.split 5 11 l1363 (.split 5 12 l1364 (.split 5 13 l1365 (.split 5 14 l1563 (.dead 5))))))))))))))
noncomputable def d3491 : Cert := (.split 12 0 l1467 (.split 12 1 l523 (.split 12 2 l1405 (.split 12 3 l1406 (.split 12 6 l1407 (.split 12 7 l1408 (.split 12 8 l1468 (.split 12 9 l253 (.split 12 10 l1409 (.split 12 11 l1410 (.split 12 13 l1533 (.split 12 14 d3476 (.split 12 15 d3490 (.dead 12))))))))))))))
noncomputable def d3515 : Cert := (.split 5 0 l1565 (.split 5 1 l521 (.split 5 2 l1358 (.split 5 3 l1359 (.split 5 4 l1360 (.split 5 7 l1361 (.split 5 8 l1566 (.split 5 9 l1567 (.split 5 10 l1362 (.split 5 11 l1363 (.split 5 12 l1364 (.split 5 13 l1365 (.split 5 14 l1568 (.dead 5))))))))))))))
noncomputable def d3516 : Cert := (.split 13 0 l1470 (.split 13 1 d3491 (.split 13 2 l1411 (.split 13 3 l1412 (.split 13 4 l19 (.split 13 6 l1413 (.split 13 7 l20 (.split 13 8 l1471 (.split 13 9 l1518 (.split 13 10 l1414 (.split 13 11 l1415 (.split 13 12 l1416 (.split 13 15 d3515 (.dead 13))))))))))))))
noncomputable def d3517 : Cert := (.split 15 1 l526 (.split 15 2 l1423 (.split 15 3 l1424 (.split 15 4 l1425 (.split 15 5 l1426 (.split 15 7 l1427 (.split 15 8 d3367 (.split 15 9 d3381 (.split 15 10 l1428 (.split 15 11 l1429 (.split 15 12 l1430 (.split 15 13 l1431 (.split 15 14 d3516 (.dead 15))))))))))))))
noncomputable def d3519 : Cert := (.split 9 0 l1379 (.split 9 2 d3247 (.split 9 3 l1380 (.split 9 4 l1381 (.split 9 5 l1382 (.split 9 6 d3342 (.split 9 7 l1383 (.split 9 8 l1384 (.split 9 11 l1385 (.split 9 12 l1386 (.split 9 13 l1387 (.split 9 14 d3517 (.split 9 15 l1388 (.dead 9))))))))))))))
noncomputable def d3521 : Cert := (.split 10 0 (.leaf [1,14,6,2] [7,4,5,15,0,8,9,10] 0 4) (.split 10 3 (.leaf [1,14,6,2] [7,3,4,5,15,0,8,9,10] 0 1) (.split 10 4 (.leaf [1,14,6,2] [7,4,5,15,0,8,9,10] 0 1) (.split 10 5 (.leaf [1,14,6,2] [7,4,5,15,0,8,9,10] 0 2) (.split 10 6 d3070 (.split 10 7 (.leaf [1,14,6,2] [7,4,5,15,0,8,9,10] 0 0) (.split 10 8 (.leaf [1,14,6,2] [7,4,5,15,0,8,9,10] 0 5) (.split 10 9 (.leaf [1,14,6,2] [7,4,5,15,0,8,9,10] 0 6) (.split 10 11 (.leaf [1,14,6,2] [7,4,5,15,0,8,9,10,11] 0 1) (.split 10 12 (.leaf [1,14,6,2] [7,4,5,15,0,8,9,10,12] 0 1) (.split 10 13 (.leaf [1,14,6,2] [7,4,5,15,0,8,9,10,13] 0 2) (.split 10 14 d3519 (.split 10 15 (.leaf [1,14,6,2] [7,4,5,15,0,8,9,10] 0 3) (.dead 10))))))))))))))
noncomputable def d3523 : Cert := (.split 1 0 (.leaf [1,0,8,9] [7,3,4,5,6,2] 0 1) (.split 1 2 d14 (.split 1 4 d1016 (.split 1 5 (.leaf [1,5,15,0,8,9] [7,3,4,13,14,6,2] 0 1) (.split 1 6 d1122 (.split 1 8 (.leaf [1,8,9] [7,3,4,5,6,2] 0 1) (.split 1 9 (.leaf [1,9] [7,3,4,5,6,2] 0 1) (.split 1 10 (.leaf [1,10] [7,3,4,5,6,2] 0 1) (.split 1 11 (.leaf [1,11,12,5,15,0,8,9] [7,3,4,13,14,6,2] 0 1) (.split 1 12 (.leaf [1,12,5,15,0,8,9] [7,3,4,13,14,6,2] 0 1) (.split 1 13 d2779 (.split 1 14 d3521 (.split 1 15 (.leaf [1,15,0,8,9] [7,3,4,5,6,2] 0 1) (.dead 1))))))))))))))
noncomputable def cert : Cert := d3523

set_option maxRecDepth 100000 in
theorem ok : chkTop 16 NN 1 7 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30463_aux

theorem PEqualNP.Outside.L_lib_30463 : let N : List (List ℕ) := [[2, 8], [3, 7], [1, 3], [4, 11], [5, 13], [6, 15], [0, 2], [3, 4], [2, 9], [1, 10], [1, 2], [4, 12], [4, 5], [5, 14], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30463_aux.sound 16 PEqualNP.Outside.L_lib_30463_aux.NN 1 7 PEqualNP.Outside.L_lib_30463_aux.arcs PEqualNP.Outside.L_lib_30463_aux.cert (by decide) PEqualNP.Outside.L_lib_30463_aux.ok
