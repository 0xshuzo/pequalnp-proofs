import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29789_aux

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

def NN : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [10, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [3, 4], [4, 5, 11], [4, 5], [0, 6], [0, 1]]

def arcs : List ℕ := [7,8,34,35,67,73,106,107,133,134,166,172,192,205,225,226,232,257,258,291,292,324,325,331,356,357,384,390,416,417]

noncomputable def l4 : Cert := (.leaf [3,10,4,6,13,1] [5,12,0,7,2] 0 2)
noncomputable def l5 : Cert := (.leaf [3,10,4,6,13,1] [5,12,0,7,2] 0 0)
noncomputable def l6 : Cert := (.leaf [3,10,4,6,13,1] [5,12,0,7,2] 0 3)
noncomputable def l7 : Cert := (.leaf [3,10,4,6,13,1] [5,12,0,8,2] 0 3)
noncomputable def l8 : Cert := (.leaf [3,11,4,6,13,1] [5,12,0,7,2,10] 0 0)
noncomputable def l9 : Cert := (.leaf [3,10,4,6,13,1] [5,12,0,7,2,11] 0 0)
noncomputable def l10 : Cert := (.leaf [3,10,4,6,13,1] [5,12,0,7,2] 0 1)
noncomputable def l16 : Cert := (.leaf [3,11,4,6,13,1] [5,10] 0 0)
noncomputable def l17 : Cert := (.leaf [3,10,4,6,13,1] [5,11] 0 0)
noncomputable def l18 : Cert := (.leaf [3,10,4,6,13,1] [5,12,0,8] 0 2)
noncomputable def l19 : Cert := (.leaf [3,10,4,6,13,1] [5,12,0,8] 0 0)
noncomputable def l20 : Cert := (.leaf [3,10,4,6,13,1] [5,12,0,7,8] 0 3)
noncomputable def l21 : Cert := (.leaf [3,11,4,6,13,1] [5,12,0,8,10] 0 0)
noncomputable def l22 : Cert := (.leaf [3,10,4,6,13,1] [5,12,0,8,11] 0 0)
noncomputable def l23 : Cert := (.leaf [3,10,4,6,13,1] [5,12,0,8] 0 1)
noncomputable def l32 : Cert := (.leaf [3,11,1] [5,6,0,7,2,9,4] 0 0)
noncomputable def l33 : Cert := (.leaf [3,11] [5,6,0,7,2,9,4] 0 0)
noncomputable def l34 : Cert := (.leaf [3,11,6,13,1] [5,12,0,7,2,9,4] 0 0)
noncomputable def l35 : Cert := (.leaf [3,11,7,1] [5,6,0,8,2,9,4] 0 0)
noncomputable def l36 : Cert := (.leaf [3,11,8,1] [5,6,0,7,2,9,4] 0 0)
noncomputable def l37 : Cert := (.leaf [3,10,11] [5,6,0,7,2,9,4] 1 0)
noncomputable def l38 : Cert := (.leaf [3,11,13,1] [5,6,0,7,2,9,4] 0 0)
noncomputable def l39 : Cert := (.leaf [3,10,4,6,13,1] [5,12] 0 0)
noncomputable def l40 : Cert := (.leaf [3,11,4,6,13,1] [5,12,10] 0 0)
noncomputable def l41 : Cert := (.leaf [3,10,4,6,13,1] [5,12,11] 0 0)
noncomputable def l42 : Cert := (.leaf [3,10,4] [5,6,13,1,2,9] 0 3)
noncomputable def l43 : Cert := (.leaf [3,10,4] [5,6,13,1,2,9] 1 3)
noncomputable def l44 : Cert := (.leaf [3,11,4] [5,6,13,1,2,9] 1 3)
noncomputable def l45 : Cert := (.leaf [3,10,4,6] [5,12,0,7,1,2,9] 0 4)
noncomputable def l46 : Cert := (.leaf [3,10,4,6] [5,12,0,7,1,2,9] 2 4)
noncomputable def l47 : Cert := (.leaf [3,10,4,6] [5,12,0,7,1,2,9] 1 4)
noncomputable def l48 : Cert := (.leaf [3,11,4,6] [5,12,0,7,1,2,9] 1 4)
noncomputable def l49 : Cert := (.leaf [3,10,4,6,13] [5,12,0,7,1,2,9] 0 4)
noncomputable def l50 : Cert := (.leaf [3,10,4,6,13] [5,12,0,7,1,2,9] 2 4)
noncomputable def l51 : Cert := (.leaf [3,10,4,6,13] [5,12,0,7,1,2,9] 3 4)
noncomputable def l52 : Cert := (.leaf [3,10,4,6,13] [5,12,0,7,1,2,9] 1 4)
noncomputable def l53 : Cert := (.leaf [3,11,4,6,13] [5,12,0,7,1,2,9] 1 4)
noncomputable def l55 : Cert := (.leaf [3,10,4,9] [5,6,13,1,2] 0 3)
noncomputable def l56 : Cert := (.leaf [3,10,4,6,9] [5,12,0,7,1,2] 0 4)
noncomputable def l57 : Cert := (.leaf [3,11,9] [5,6,13,1,2] 0 3)
noncomputable def l58 : Cert := (.leaf [3,10,4,6,13,9] [5,12,0,7,1,2] 0 4)
noncomputable def l61 : Cert := (.leaf [3,11,0,7,2] [5,6,13,1,4] 0 0)
noncomputable def l75 : Cert := (.leaf [3,11,0,7,1] [5,6,2,9,4] 0 0)
noncomputable def l79 : Cert := (.leaf [3,11,0,7,1] [5,6,12] 0 1)
noncomputable def l87 : Cert := (.leaf [3,11,0,7,1] [5,6,13,2,9,4] 0 0)
noncomputable def l88 : Cert := (.leaf [3,11,0,7,1] [5,6,13] 0 0)
noncomputable def l89 : Cert := (.leaf [3,11,0,8,1] [5,6,13,7,2,9,4] 0 0)
noncomputable def l90 : Cert := (.leaf [3,11,0,7,1] [5,6,13,8,2,9,4] 0 0)
noncomputable def l91 : Cert := (.leaf [3,11,0,7,1] [5,6,13,12] 0 1)
noncomputable def l96 : Cert := (.leaf [3,11,2] [5,6,0,7,1] 0 2)
noncomputable def l97 : Cert := (.leaf [3,11,2] [5,6,13,1,4] 0 0)
noncomputable def l98 : Cert := (.leaf [3,11,2] [5,6,13,1] 0 0)
noncomputable def l99 : Cert := (.leaf [3,11,2] [5,6,13,1] 0 1)
noncomputable def l100 : Cert := (.leaf [3,11,2] [5,6,0,7,1] 0 3)
noncomputable def l101 : Cert := (.leaf [3,11,2] [5,6,0,8,1] 0 3)
noncomputable def l102 : Cert := (.leaf [3,11,2] [5,6,13,1,9] 0 3)
noncomputable def l103 : Cert := (.leaf [3,11,2] [5,6,13,1,10] 0 0)
noncomputable def l104 : Cert := (.leaf [3,11,2] [5,6,13,1,12] 0 1)
noncomputable def l105 : Cert := (.leaf [3,11,2] [5,6,13,1] 0 2)
noncomputable def l109 : Cert := (.leaf [3,11,2] [5,6,12] 0 1)
noncomputable def l116 : Cert := (.leaf [3,11,2] [5,6,13] 0 0)
noncomputable def l117 : Cert := (.leaf [3,11,2] [5,6,13,12] 0 1)
noncomputable def l121 : Cert := (.leaf [3,10,4,0,7,2] [5,6,13,1,11] 0 0)
noncomputable def l122 : Cert := (.leaf [3,10,4,2] [5,6,13,1,11] 0 0)
noncomputable def l125 : Cert := (.leaf [3,10,4,12,0,7,2] [5,6,13,1,11] 0 0)
noncomputable def l130 : Cert := (.leaf [3,10,4,6,2] [5,12,0,7,1,11] 0 0)
noncomputable def l137 : Cert := (.leaf [3,10,4,6,13,2] [5,12,0,7,1,11] 0 0)
noncomputable def l138 : Cert := (.leaf [3,10,4,6,13,7,2] [5,12,0,8,1,11] 0 0)
noncomputable def l139 : Cert := (.leaf [3,10,4,6,13,8,2] [5,12,0,7,1,11] 0 0)
noncomputable def l142 : Cert := (.leaf [3,11,12,0,7,2] [5,6,13,1,4] 0 0)
noncomputable def l152 : Cert := (.leaf [3,11,12,0,7,1] [5,4] 0 0)
noncomputable def l155 : Cert := (.leaf [3,11,12,0,7,1] [5,9,4] 0 0)
noncomputable def l156 : Cert := (.leaf [3,11,12,0,7,1] [5,6,2,9,4] 0 0)
noncomputable def l157 : Cert := (.leaf [3,11,12,0,7,1] [5,6] 0 0)
noncomputable def l158 : Cert := (.leaf [3,11,12,0,8,1] [5,6,7,2,9,4] 0 0)
noncomputable def l159 : Cert := (.leaf [3,11,12,0,7,1] [5,6,8,2,9,4] 0 0)
noncomputable def l160 : Cert := (.leaf [3,11,12,0,8] [5,6,13,1,2] 0 3)
noncomputable def l161 : Cert := (.leaf [3,11,12,0,8,9] [5,6,13,1,2] 0 3)
noncomputable def l162 : Cert := (.leaf [3,11,12,1] [5,6,0,7,2,9,4] 0 0)
noncomputable def l164 : Cert := (.leaf [3,11,12,7,1] [5,6,0,8,2,9,4] 0 0)
noncomputable def l165 : Cert := (.leaf [3,11,12,8,1] [5,6,0,7,2,9,4] 0 0)
noncomputable def l167 : Cert := (.leaf [3,11,12,13,1] [5,6,0,7,2,9,4] 0 0)
noncomputable def l168 : Cert := (.leaf [3,11,12,0,7,1] [5,6,13,2,9,4] 0 0)
noncomputable def l169 : Cert := (.leaf [3,11,12,0,7,1] [5,6,13] 0 0)
noncomputable def l170 : Cert := (.leaf [3,11,12,0,8,1] [5,6,13,7,2,9,4] 0 0)
noncomputable def l171 : Cert := (.leaf [3,11,12,0,7,1] [5,6,13,8,2,9,4] 0 0)
noncomputable def l174 : Cert := (.leaf [3,10,4,0,7,1] [5,6,13,12] 0 1)
noncomputable def l175 : Cert := (.leaf [3,10,4,1] [5,6,13,12] 0 1)
noncomputable def l176 : Cert := (.leaf [3,10,4,2] [5,6,13,12] 0 1)
noncomputable def l177 : Cert := (.leaf [3,10,4,7,1] [5,6,13,12] 0 1)
noncomputable def l178 : Cert := (.leaf [3,10,4,8,1] [5,6,13,12] 0 1)
noncomputable def l181 : Cert := (.leaf [3,10,4,12,0,8] [5,6,13,1,2] 2 3)
noncomputable def l182 : Cert := (.leaf [3,10,4,12] [5,6,13,1,2] 2 3)
noncomputable def l186 : Cert := (.leaf [3,11,12,2] [5,6,0,8] 0 1)
noncomputable def l187 : Cert := (.leaf [3,11,12,2] [5,6,0,8,13] 0 2)
noncomputable def l189 : Cert := (.leaf [3,10,4,13,1] [5,6,12] 0 1)
noncomputable def l190 : Cert := (.leaf [3,10,4,13,1] [5,6,0,8] 0 1)
noncomputable def l198 : Cert := (.leaf [3,10,4,6,1] [5,12,0,8,13] 0 2)
noncomputable def l200 : Cert := (.leaf [3,11,9] [5,6,0,7,2,4] 0 0)
noncomputable def l203 : Cert := (.leaf [3,11,0,7,1] [5,6,9,4] 0 0)
noncomputable def l206 : Cert := (.leaf [3,11,0,7,1] [5,6,13,9,4] 0 0)
noncomputable def l207 : Cert := (.leaf [3,11,2] [5,6,9,4] 0 0)
noncomputable def l208 : Cert := (.leaf [3,11,2] [5,6,13,9,4] 0 0)
noncomputable def l209 : Cert := (.leaf [3,10,4,9] [5,6,13,1,11] 0 0)
noncomputable def l212 : Cert := (.leaf [3,11,12,0,7,1] [5,6,9,4] 0 0)
noncomputable def l213 : Cert := (.leaf [3,11,12,0,8] [5,6,13,1,2,4] 0 0)
noncomputable def l214 : Cert := (.leaf [3,11,12,0,8,9] [5,6,13,1,2,4] 0 0)
noncomputable def l215 : Cert := (.leaf [3,11,12] [5,6,0,7,2,4] 0 0)
noncomputable def l216 : Cert := (.leaf [3,11,12,9] [5,6,0,7,2,4] 0 0)
noncomputable def l217 : Cert := (.leaf [3,11,12,0,7,1] [5,6,13,9,4] 0 0)
noncomputable def l221 : Cert := (.leaf [3,10,4,12,0,8] [5,6,13,1,2,9] 2 3)
noncomputable def l222 : Cert := (.leaf [3,10,4,12] [5,6,13,1,2,9] 2 3)
noncomputable def l230 : Cert := (.leaf [3,10,4,9] [5,6,0,7,2] 0 1)
noncomputable def l231 : Cert := (.leaf [3,10,4,13,1] [5,6,0,7,2] 0 1)
noncomputable def l232 : Cert := (.leaf [3,11,9] [5,6,0,7,2] 0 1)
noncomputable def l242 : Cert := (.leaf [3,10,4,0,7,2] [5,6,13,1,12] 0 1)
noncomputable def l245 : Cert := (.leaf [3,10,4,0,7,1] [5,6] 0 0)
noncomputable def l248 : Cert := (.leaf [3,10,4,0,7,1] [5,6,12] 0 1)
noncomputable def l253 : Cert := (.leaf [3,10,4,0,7,1] [5,6,13] 0 0)
noncomputable def l256 : Cert := (.leaf [3,10,4,6,13,9] [5,12,0,7,1] 0 2)
noncomputable def l262 : Cert := (.leaf [3,10,4,2] [5,6,0,7,1] 0 2)
noncomputable def l263 : Cert := (.leaf [3,10,4,2] [5,6,13,1] 0 0)
noncomputable def l264 : Cert := (.leaf [3,10,4,2] [5,6,13,1] 0 1)
noncomputable def l265 : Cert := (.leaf [3,10,4,2] [5,6,0,7,1] 0 3)
noncomputable def l266 : Cert := (.leaf [3,10,4,2] [5,6,0,8,1] 0 3)
noncomputable def l268 : Cert := (.leaf [3,11,4,2] [5,6,13,1,10] 0 0)
noncomputable def l269 : Cert := (.leaf [3,10,4,2] [5,6,13,1,12] 0 1)
noncomputable def l270 : Cert := (.leaf [3,10,4,2] [5,6,13,1] 0 2)
noncomputable def l271 : Cert := (.leaf [3,10,4,2] [5,6] 0 0)
noncomputable def l272 : Cert := (.leaf [3,10,4,2] [5,6,12] 0 1)
noncomputable def l289 : Cert := (.leaf [3,10,4,12,0,7,1] [5,6] 0 0)
noncomputable def l292 : Cert := (.leaf [3,10,4,12,0,8] [5,6,13,1,2] 0 1)
noncomputable def l293 : Cert := (.leaf [3,10,4,12,0,8,9] [5,6,13,1,2] 0 1)
noncomputable def l295 : Cert := (.leaf [3,10,4,12] [5,6,0,7,2] 0 1)
noncomputable def l298 : Cert := (.leaf [3,10,4,12,9] [5,6,0,7,2] 0 1)
noncomputable def l299 : Cert := (.leaf [3,10,4,12,13,1] [5,6,0,7,2] 0 1)
noncomputable def l308 : Cert := (.leaf [3,10,4,12,2] [5,6,0,8] 0 1)
noncomputable def l309 : Cert := (.leaf [3,10,4,12,2] [5,6,0,8,13] 0 2)
noncomputable def l311 : Cert := (.leaf [3,10,4,1] [5,6,0,7,2,13] 0 2)
noncomputable def l312 : Cert := (.leaf [3,10,4,7,1] [5,6,0,8,2,13] 0 2)
noncomputable def l313 : Cert := (.leaf [3,10,4,8,1] [5,6,0,7,2,13] 0 2)
noncomputable def l314 : Cert := (.leaf [3,10,4,9] [5,6,13,1,2] 0 2)
noncomputable def l315 : Cert := (.leaf [3,10,4,6,1] [5,12,0,7,2,13] 0 2)
noncomputable def l318 : Cert := (.leaf [3,10,4,6,9] [5,12,0,7,2,13] 0 2)
noncomputable def l319 : Cert := (.leaf [3,11,9] [5,6,13,1,2] 0 2)
noncomputable def l321 : Cert := (.leaf [3,10,4,6,2] [5,12,0,7,1] 0 2)
noncomputable def l322 : Cert := (.leaf [3,10,4,6,2] [5,12,0,7,1] 0 0)
noncomputable def l323 : Cert := (.leaf [3,10,4,6,2] [5,12,0,7,1] 0 3)
noncomputable def l324 : Cert := (.leaf [3,10,4,6,2] [5,12,0,8,1] 0 3)
noncomputable def l326 : Cert := (.leaf [3,11,4,6,2] [5,12,0,7,1,10] 0 0)
noncomputable def l327 : Cert := (.leaf [3,10,4,6,2] [5,12,0,7,1] 0 1)
noncomputable def l328 : Cert := (.leaf [3,10,4,6,2] [5,12,0,7,1,13] 0 2)
noncomputable def l335 : Cert := (.leaf [3,10,4,13,1] [5,6] 0 0)
noncomputable def l338 : Cert := (.leaf [3,10,4,6,12] [5,0,7,2,13] 3 1)
noncomputable def l344 : Cert := (.leaf [3,10,4,6,12] [5,13,1,2] 3 1)
noncomputable def l347 : Cert := (.leaf [3,10,4,12,0,8] [5,6,13,1,2] 0 2)
noncomputable def l348 : Cert := (.leaf [3,10,4,12,0,8,9] [5,6,13,1,2] 0 2)
noncomputable def l350 : Cert := (.leaf [3,10,4,12] [5,6,13,1,2] 0 2)
noncomputable def l353 : Cert := (.leaf [3,10,4,12,9] [5,6,13,1,2] 0 2)
noncomputable def l358 : Cert := (.leaf [3,10,4,1] [5,6,0,7,2,9] 0 1)
noncomputable def l359 : Cert := (.leaf [3,10,4] [5,6,0,7,2,9] 0 1)
noncomputable def l360 : Cert := (.leaf [3,10,4,7,1] [5,6,0,8,2,9] 0 1)
noncomputable def l361 : Cert := (.leaf [3,10,4,8,1] [5,6,0,7,2,9] 0 1)
noncomputable def l362 : Cert := (.leaf [3,10,4] [5,6,0,7,2,9] 1 1)
noncomputable def l363 : Cert := (.leaf [3,11,4] [5,6,0,7,2,9] 1 1)
noncomputable def l364 : Cert := (.leaf [3,10,4,13,1] [5,6,0,7,2,9] 0 1)
noncomputable def l384 : Cert := (.leaf [3,10,4,0,7,1] [5,6,13,2,9] 0 1)
noncomputable def l385 : Cert := (.leaf [3,10,4,0,8,1] [5,6,13,7,2,9] 0 1)
noncomputable def l386 : Cert := (.leaf [3,10,4,0,7,1] [5,6,13,8,2,9] 0 1)
noncomputable def l388 : Cert := (.leaf [3,10,4,2] [5,6,13,1,9] 0 1)
noncomputable def l396 : Cert := (.leaf [3,10,4,12,0,8] [5,6,13,1,2] 0 3)
noncomputable def l397 : Cert := (.leaf [3,10,4,12,0,8,9] [5,6,13,1,2] 0 3)
noncomputable def l398 : Cert := (.leaf [3,10,4,12,1] [5,6,0,7,2,9] 0 1)
noncomputable def l399 : Cert := (.leaf [3,10,4,12] [5,6,13,1,2] 0 3)
noncomputable def l400 : Cert := (.leaf [3,10,4,12,7,1] [5,6,0,8,2,9] 0 1)
noncomputable def l401 : Cert := (.leaf [3,10,4,12,8,1] [5,6,0,7,2,9] 0 1)
noncomputable def l402 : Cert := (.leaf [3,10,4,12,9] [5,6,13,1,2] 0 3)
noncomputable def l403 : Cert := (.leaf [3,10,4,12,13,1] [5,6,0,7,2,9] 0 1)
noncomputable def l418 : Cert := (.leaf [3,10,4,6,13] [5,12,0,7,1] 0 2)
noncomputable def l419 : Cert := (.leaf [3,11,4,6,13] [5,12,0,7,1] 1 2)
noncomputable def l437 : Cert := (.leaf [3,11,12,2] [5,6,0,8,4] 0 0)
noncomputable def l440 : Cert := (.leaf [3,10,4,12] [5,6,0,7,2,9] 2 1)
noncomputable def l474 : Cert := (.leaf [3,10,4,6] [5,12,0,7,2,13] 0 2)
noncomputable def l475 : Cert := (.leaf [3,10,4,6] [5,12,0,7,2,13] 2 2)
noncomputable def l476 : Cert := (.leaf [3,10,4,6] [5,12,0,7,2,13] 1 2)
noncomputable def l477 : Cert := (.leaf [3,11,4,6] [5,12,0,7,2,13] 1 2)
noncomputable def l484 : Cert := (.leaf [3,10,4,6,12] [5,1,2,13] 3 1)
noncomputable def l485 : Cert := (.leaf [3,10,4,6,12] [5,2,13,1] 3 1)
noncomputable def l486 : Cert := (.leaf [3,10,4,6,12] [5,7,1,2,13] 3 2)
noncomputable def l487 : Cert := (.leaf [3,10,4,6,12] [5,8,1,2,13] 3 2)
noncomputable def l488 : Cert := (.leaf [3,10,4,1] [5,6,0,7,2,9,13] 0 2)
noncomputable def l489 : Cert := (.leaf [3,10,4] [5,6,13,1,2,9] 0 2)
noncomputable def l490 : Cert := (.leaf [3,10,4,7,1] [5,6,0,8,2,9,13] 0 2)
noncomputable def l491 : Cert := (.leaf [3,10,4,8,1] [5,6,0,7,2,9,13] 0 2)
noncomputable def l492 : Cert := (.leaf [3,10,4] [5,6,13,1,2,9] 1 2)
noncomputable def l493 : Cert := (.leaf [3,11,4] [5,6,13,1,2,9] 1 2)
noncomputable def l494 : Cert := (.leaf [3,10,4,6,1] [5,12,0,7,2,9,13] 0 2)
noncomputable def l495 : Cert := (.leaf [3,10,4,6] [5,12,0,7,2,9,13] 0 2)
noncomputable def l496 : Cert := (.leaf [3,10,4,6] [5,12,0,7,2,9,13] 2 2)
noncomputable def l497 : Cert := (.leaf [3,10,4,6,7,1] [5,12,0,8,2,9,13] 0 2)
noncomputable def l498 : Cert := (.leaf [3,10,4,6,8,1] [5,12,0,7,2,9,13] 0 2)
noncomputable def l499 : Cert := (.leaf [3,10,4,6] [5,12,0,7,2,9,13] 1 2)
noncomputable def l500 : Cert := (.leaf [3,11,4,6] [5,12,0,7,2,9,13] 1 2)
noncomputable def l512 : Cert := (.leaf [3,10,4,12,1] [5,6,0,7,2,9,13] 0 2)
noncomputable def l513 : Cert := (.leaf [3,10,4,12,7,1] [5,6,0,8,2,9,13] 0 2)
noncomputable def l514 : Cert := (.leaf [3,10,4,12,8,1] [5,6,0,7,2,9,13] 0 2)
noncomputable def l520 : Cert := (.leaf [3,11,2] [5,6,13,1,9] 0 2)
noncomputable def l522 : Cert := (.leaf [3,10,4,9] [5,6,12] 0 1)
noncomputable def l526 : Cert := (.leaf [3,10,4,12,0,8] [5,6,13,1,2,9] 2 2)
noncomputable def l527 : Cert := (.leaf [3,10,4,12] [5,6,13,1,2,9] 2 2)
noncomputable def d13 : Cert := (.split 13 2 l87 (.split 13 3 l49 (.split 13 4 l50 (.split 13 5 l88 (.split 13 6 l51 (.split 13 7 l89 (.split 13 8 l90 (.split 13 9 l58 (.split 13 10 l52 (.split 13 11 l53 (.split 13 12 l91 (.dead 13))))))))))))
noncomputable def d34 : Cert := (.split 13 2 l137 (.split 13 3 l49 (.split 13 4 l50 (.split 13 5 l116 (.split 13 6 l51 (.split 13 7 l138 (.split 13 8 l139 (.split 13 9 l58 (.split 13 10 l52 (.split 13 11 l53 (.split 13 12 l117 (.dead 13))))))))))))
noncomputable def d37 : Cert := (.split 1 0 l96 (.split 1 4 l97 (.split 1 5 l98 (.split 1 6 l99 (.split 1 7 l100 (.split 1 8 l101 (.split 1 9 l102 (.split 1 10 l103 (.split 1 11 d34 (.split 1 12 l104 (.split 1 13 l105 (.dead 1))))))))))))
noncomputable def d75 : Cert := (.split 8 0 l18 (.split 8 3 l160 (.split 8 4 l181 (.split 8 5 l19 (.split 8 6 l186 (.split 8 7 l20 (.split 8 9 l161 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l187 (.dead 8))))))))))))
noncomputable def d85 : Cert := (.split 12 1 l162 (.split 12 2 d75 (.split 12 3 (.leaf [3,11,12] [5,6,13,1,2] 0 3) (.split 12 4 l182 (.split 12 5 l39 (.split 12 7 l164 (.split 12 8 l165 (.split 12 9 (.leaf [3,11,12,9] [5,6,13,1,2] 0 3) (.split 12 10 l40 (.split 12 11 l41 (.split 12 13 l167 (.dead 12))))))))))))
noncomputable def d97 : Cert := (.split 8 0 l18 (.split 8 3 l160 (.split 8 4 (.leaf [3,10,4,13,0,8] [5,6,1,2] 2 2) (.split 8 5 l19 (.split 8 6 l190 (.split 8 7 l20 (.split 8 9 l161 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l198 (.dead 8))))))))))))
noncomputable def d108 : Cert := (.split 6 1 d97 (.split 6 2 l156 (.split 6 3 l45 (.split 6 4 l46 (.split 6 5 l157 (.split 6 7 l158 (.split 6 8 l159 (.split 6 9 l56 (.split 6 10 l47 (.split 6 11 l48 (.split 6 12 l189 (.dead 6))))))))))))
noncomputable def d109 : Cert := (.split 4 0 l174 (.split 4 1 l175 (.split 4 2 l176 (.split 4 3 l42 (.split 4 7 l177 (.split 4 8 l178 (.split 4 9 l55 (.split 4 10 l43 (.split 4 11 l44 (.split 4 12 d85 (.split 4 13 d108 (.dead 4))))))))))))
noncomputable def d110 : Cert := (.split 13 2 l168 (.split 13 3 l49 (.split 13 4 l50 (.split 13 5 l169 (.split 13 6 l51 (.split 13 7 l170 (.split 13 8 l171 (.split 13 9 l58 (.split 13 10 l52 (.split 13 11 l53 (.split 13 12 d109 (.dead 13))))))))))))
noncomputable def d112 : Cert := (.split 11 0 d13 (.split 11 1 l32 (.split 11 2 d37 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l57 (.split 11 10 l37 (.split 11 12 d110 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d124 : Cert := (.split 13 2 l87 (.split 13 3 l49 (.split 13 4 l50 (.split 13 5 l88 (.split 13 6 l51 (.split 13 7 l89 (.split 13 8 l90 (.split 13 9 l206 (.split 13 10 l52 (.split 13 11 l53 (.split 13 12 l91 (.dead 13))))))))))))
noncomputable def d145 : Cert := (.split 13 2 l137 (.split 13 3 l49 (.split 13 4 l50 (.split 13 5 l116 (.split 13 6 l51 (.split 13 7 l138 (.split 13 8 l139 (.split 13 9 l208 (.split 13 10 l52 (.split 13 11 l53 (.split 13 12 l117 (.dead 13))))))))))))
noncomputable def d148 : Cert := (.split 1 0 l96 (.split 1 4 l97 (.split 1 5 l98 (.split 1 6 l99 (.split 1 7 l100 (.split 1 8 l101 (.split 1 9 l102 (.split 1 10 l103 (.split 1 11 d145 (.split 1 12 l104 (.split 1 13 l105 (.dead 1))))))))))))
noncomputable def d186 : Cert := (.split 8 0 l18 (.split 8 3 l213 (.split 8 4 l221 (.split 8 5 l19 (.split 8 6 l186 (.split 8 7 l20 (.split 8 9 l214 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l187 (.dead 8))))))))))))
noncomputable def d196 : Cert := (.split 12 1 l162 (.split 12 2 d186 (.split 12 3 l215 (.split 12 4 l222 (.split 12 5 l39 (.split 12 7 l164 (.split 12 8 l165 (.split 12 9 l216 (.split 12 10 l40 (.split 12 11 l41 (.split 12 13 l167 (.dead 12))))))))))))
noncomputable def d208 : Cert := (.split 8 0 l18 (.split 8 3 l213 (.split 8 4 (.leaf [3,10,4,13,0,8] [5,6,1,2,9] 2 2) (.split 8 5 l19 (.split 8 6 l190 (.split 8 7 l20 (.split 8 9 l214 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l198 (.dead 8))))))))))))
noncomputable def d219 : Cert := (.split 6 1 d208 (.split 6 2 l156 (.split 6 3 l45 (.split 6 4 l46 (.split 6 5 l157 (.split 6 7 l158 (.split 6 8 l159 (.split 6 9 l212 (.split 6 10 l47 (.split 6 11 l48 (.split 6 12 l189 (.dead 6))))))))))))
noncomputable def d220 : Cert := (.split 4 0 l174 (.split 4 1 l175 (.split 4 2 l176 (.split 4 3 l42 (.split 4 7 l177 (.split 4 8 l178 (.split 4 9 (.leaf [3,10,4,9] [5,6,13,12] 0 1) (.split 4 10 l43 (.split 4 11 l44 (.split 4 12 d196 (.split 4 13 d219 (.dead 4))))))))))))
noncomputable def d221 : Cert := (.split 13 2 l168 (.split 13 3 l49 (.split 13 4 l50 (.split 13 5 l169 (.split 13 6 l51 (.split 13 7 l170 (.split 13 8 l171 (.split 13 9 l217 (.split 13 10 l52 (.split 13 11 l53 (.split 13 12 d220 (.dead 13))))))))))))
noncomputable def d223 : Cert := (.split 11 0 d124 (.split 11 1 l32 (.split 11 2 d148 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l200 (.split 11 10 l37 (.split 11 12 d221 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d243 : Cert := (.split 11 0 l206 (.split 11 1 l32 (.split 11 2 l208 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l232 (.split 11 10 l37 (.split 11 12 l217 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d247 : Cert := (.split 13 2 (.leaf [3,10,4,0,7,1] [5,6,13,2] 0 1) (.split 13 3 l49 (.split 13 4 l50 (.split 13 5 l253 (.split 13 6 l51 (.split 13 7 (.leaf [3,10,4,0,8,1] [5,6,13,7,2] 0 1) (.split 13 8 (.leaf [3,10,4,0,7,1] [5,6,13,8,2] 0 1) (.split 13 9 d243 (.split 13 10 l52 (.split 13 11 l53 (.split 13 12 l174 (.dead 13))))))))))))
noncomputable def d261 : Cert := (.split 11 0 l61 (.split 11 1 l32 (.split 11 2 l97 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l232 (.split 11 10 l37 (.split 11 12 l142 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d271 : Cert := (.split 1 0 l262 (.split 1 4 d261 (.split 1 5 l263 (.split 1 6 l264 (.split 1 7 l265 (.split 1 8 l266 (.split 1 9 (.leaf [3,10,4,2] [5,6,13,1,9] 0 3) (.split 1 10 l268 (.split 1 11 l122 (.split 1 12 l269 (.split 1 13 l270 (.dead 1))))))))))))
noncomputable def d290 : Cert := (.split 8 0 l18 (.split 8 3 l292 (.split 8 4 l221 (.split 8 5 l19 (.split 8 6 l308 (.split 8 7 l20 (.split 8 9 l293 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l309 (.dead 8))))))))))))
noncomputable def d300 : Cert := (.split 12 1 (.leaf [3,10,4,12,1] [5,6,0,7,2] 0 1) (.split 12 2 d290 (.split 12 3 l295 (.split 12 4 l222 (.split 12 5 l39 (.split 12 7 (.leaf [3,10,4,12,7,1] [5,6,0,8,2] 0 1) (.split 12 8 (.leaf [3,10,4,12,8,1] [5,6,0,7,2] 0 1) (.split 12 9 l298 (.split 12 10 l40 (.split 12 11 l41 (.split 12 13 l299 (.dead 12))))))))))))
noncomputable def d302 : Cert := (.split 4 0 d247 (.split 4 1 (.leaf [3,10,4,1] [5,6,0,7,2] 0 1) (.split 4 2 d271 (.split 4 3 l42 (.split 4 7 (.leaf [3,10,4,7,1] [5,6,0,8,2] 0 1) (.split 4 8 (.leaf [3,10,4,8,1] [5,6,0,7,2] 0 1) (.split 4 9 l230 (.split 4 10 l43 (.split 4 11 l44 (.split 4 12 d300 (.split 4 13 l231 (.dead 4))))))))))))
noncomputable def d322 : Cert := (.split 1 0 l321 (.split 1 4 l97 (.split 1 5 l322 (.split 1 6 l99 (.split 1 7 l323 (.split 1 8 l324 (.split 1 9 (.leaf [3,10,4,6,2] [5,12,0,7,1,9] 0 4) (.split 1 10 l326 (.split 1 11 l130 (.split 1 12 l327 (.split 1 13 l328 (.dead 1))))))))))))
noncomputable def d331 : Cert := (.split 11 0 l75 (.split 11 1 l32 (.split 11 2 d322 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l319 (.split 11 10 l37 (.split 11 12 l156 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d345 : Cert := (.split 4 0 l245 (.split 4 1 l311 (.split 4 2 l271 (.split 4 3 l42 (.split 4 7 l312 (.split 4 8 l313 (.split 4 9 l314 (.split 4 10 l43 (.split 4 11 l44 (.split 4 12 l289 (.split 4 13 l335 (.dead 4))))))))))))
noncomputable def d384 : Cert := (.split 8 0 l18 (.split 8 3 l347 (.split 8 4 l221 (.split 8 5 l19 (.split 8 6 l308 (.split 8 7 l20 (.split 8 9 l348 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l309 (.dead 8))))))))))))
noncomputable def d394 : Cert := (.split 12 1 (.leaf [3,10,4,12,1] [5,6,0,7,2,13] 0 2) (.split 12 2 d384 (.split 12 3 l350 (.split 12 4 l222 (.split 12 5 l39 (.split 12 7 (.leaf [3,10,4,12,7,1] [5,6,0,8,2,13] 0 2) (.split 12 8 (.leaf [3,10,4,12,8,1] [5,6,0,7,2,13] 0 2) (.split 12 9 l353 (.split 12 10 l40 (.split 12 11 l41 (.split 12 13 l167 (.dead 12))))))))))))
noncomputable def d402 : Cert := (.split 5 0 l338 (.split 5 1 (.leaf [3,10,4,6,12] [5,1,2,9] 3 1) (.split 5 2 (.leaf [3,10,4,6,12] [5,2,9,1] 3 1) (.split 5 3 d394 (.split 5 4 l152 (.split 5 7 (.leaf [3,10,4,6,12] [5,7,1,2,9] 3 2) (.split 5 8 (.leaf [3,10,4,6,12] [5,8,1,2,9] 3 2) (.split 5 9 (.leaf [3,10,4,6,12] [5,9,1,2] 3 1) (.split 5 10 l16 (.split 5 11 l17 (.split 5 13 l344 (.dead 5))))))))))))
noncomputable def d404 : Cert := (.split 11 0 l79 (.split 11 1 l32 (.split 11 2 l109 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l319 (.split 11 10 l37 (.split 11 12 d402 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d406 : Cert := (.split 4 0 l248 (.split 4 1 l311 (.split 4 2 l272 (.split 4 3 l42 (.split 4 7 l312 (.split 4 8 l313 (.split 4 9 l314 (.split 4 10 l43 (.split 4 11 l44 (.split 4 12 d404 (.split 4 13 l189 (.dead 4))))))))))))
noncomputable def d407 : Cert := (.split 6 1 l315 (.split 6 2 d331 (.split 6 3 l45 (.split 6 4 l46 (.split 6 5 d345 (.split 6 7 (.leaf [3,10,4,6,7,1] [5,12,0,8,2,13] 0 2) (.split 6 8 (.leaf [3,10,4,6,8,1] [5,12,0,7,2,13] 0 2) (.split 6 9 l318 (.split 6 10 l47 (.split 6 11 l48 (.split 6 12 d406 (.dead 6))))))))))))
noncomputable def d408 : Cert := (.split 2 0 l4 (.split 2 1 d112 (.split 2 4 d223 (.split 2 5 l5 (.split 2 6 d302 (.split 2 7 l6 (.split 2 8 l7 (.split 2 10 l8 (.split 2 11 l9 (.split 2 12 l10 (.split 2 13 d407 (.dead 2))))))))))))
noncomputable def d423 : Cert := (.split 13 2 l384 (.split 13 3 (.leaf [3,10,4,6,13] [5,12,0,7,1,2] 0 4) (.split 13 4 (.leaf [3,10,4,6,13] [5,12,0,7,1,2] 2 4) (.split 13 5 l253 (.split 13 6 (.leaf [3,10,4,6,13] [5,12,0,7,1,2] 3 4) (.split 13 7 l385 (.split 13 8 l386 (.split 13 9 l58 (.split 13 10 (.leaf [3,10,4,6,13] [5,12,0,7,1,2] 1 4) (.split 13 11 (.leaf [3,11,4,6,13] [5,12,0,7,1,2] 1 4) (.split 13 12 l174 (.dead 13))))))))))))
noncomputable def d437 : Cert := (.split 11 0 l61 (.split 11 1 l32 (.split 11 2 l97 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l57 (.split 11 10 l37 (.split 11 12 l142 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d447 : Cert := (.split 1 0 l262 (.split 1 4 d437 (.split 1 5 l263 (.split 1 6 l264 (.split 1 7 l265 (.split 1 8 l266 (.split 1 9 l388 (.split 1 10 l268 (.split 1 11 l122 (.split 1 12 l269 (.split 1 13 l270 (.dead 1))))))))))))
noncomputable def d466 : Cert := (.split 8 0 l18 (.split 8 3 l396 (.split 8 4 l181 (.split 8 5 l19 (.split 8 6 l308 (.split 8 7 l20 (.split 8 9 l397 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l309 (.dead 8))))))))))))
noncomputable def d476 : Cert := (.split 12 1 l398 (.split 12 2 d466 (.split 12 3 l399 (.split 12 4 l182 (.split 12 5 l39 (.split 12 7 l400 (.split 12 8 l401 (.split 12 9 l402 (.split 12 10 l40 (.split 12 11 l41 (.split 12 13 l403 (.dead 12))))))))))))
noncomputable def d478 : Cert := (.split 4 0 d423 (.split 4 1 l358 (.split 4 2 d447 (.split 4 3 l359 (.split 4 7 l360 (.split 4 8 l361 (.split 4 9 l55 (.split 4 10 l362 (.split 4 11 l363 (.split 4 12 d476 (.split 4 13 l364 (.dead 4))))))))))))
noncomputable def d490 : Cert := (.split 13 2 l87 (.split 13 3 l418 (.split 13 4 (.leaf [3,11,0,7,1] [5,6,13,4] 0 0) (.split 13 5 l88 (.split 13 6 (.leaf [3,11,0,7,1] [5,6,13] 0 1) (.split 13 7 l89 (.split 13 8 l90 (.split 13 9 l256 (.split 13 10 (.leaf [3,11,0,7,1] [5,6,13,10] 0 0) (.split 13 11 l419 (.split 13 12 l91 (.dead 13))))))))))))
noncomputable def d509 : Cert := (.split 4 0 l121 (.split 4 1 l358 (.split 4 2 l122 (.split 4 3 l359 (.split 4 7 l360 (.split 4 8 l361 (.split 4 9 l209 (.split 4 10 l362 (.split 4 11 l363 (.split 4 12 l125 (.split 4 13 l364 (.dead 4))))))))))))
noncomputable def d512 : Cert := (.split 1 0 d490 (.split 1 4 l61 (.split 1 5 (.leaf [3,11,0,7,2] [5,6,13,1] 0 0) (.split 1 6 (.leaf [3,11,0,7,2] [5,6,13,1] 0 1) (.split 1 7 (.leaf [3,11,0,8,2] [5,6,13,1,7] 0 3) (.split 1 8 (.leaf [3,11,0,7,2] [5,6,13,1,8] 0 3) (.split 1 9 (.leaf [3,11,0,7,2] [5,6,13,1,9] 0 1) (.split 1 10 (.leaf [3,11,0,7,2] [5,6,13,1,10] 0 0) (.split 1 11 d509 (.split 1 12 (.leaf [3,11,0,7,2] [5,6,13,1,12] 0 1) (.split 1 13 (.leaf [3,11,0,7,2] [5,6,13,1] 0 2) (.dead 1))))))))))))
noncomputable def d533 : Cert := (.split 4 0 l121 (.split 4 1 l358 (.split 4 2 l122 (.split 4 3 l359 (.split 4 7 l360 (.split 4 8 l361 (.split 4 9 l209 (.split 4 10 l362 (.split 4 11 l363 (.split 4 12 l125 (.split 4 13 l364 (.dead 4))))))))))))
noncomputable def d536 : Cert := (.split 1 0 l96 (.split 1 4 l97 (.split 1 5 l98 (.split 1 6 l99 (.split 1 7 l100 (.split 1 8 l101 (.split 1 9 (.leaf [3,11,2] [5,6,13,1,9] 0 1) (.split 1 10 l103 (.split 1 11 d533 (.split 1 12 l104 (.split 1 13 l105 (.dead 1))))))))))))
noncomputable def d555 : Cert := (.split 8 0 l18 (.split 8 3 l213 (.split 8 4 l437 (.split 8 5 l19 (.split 8 6 l186 (.split 8 7 l20 (.split 8 9 l214 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l187 (.dead 8))))))))))))
noncomputable def d568 : Cert := (.split 13 2 l384 (.split 13 3 l418 (.split 13 4 (.leaf [3,11,12,0,7,1] [5,6,13,4] 0 0) (.split 13 5 l253 (.split 13 6 (.leaf [3,11,12,0,7,1] [5,6,13] 0 1) (.split 13 7 l385 (.split 13 8 l386 (.split 13 9 l256 (.split 13 10 (.leaf [3,11,12,0,7,1] [5,6,13,10] 0 0) (.split 13 11 l419 (.split 13 12 l174 (.dead 13))))))))))))
noncomputable def d579 : Cert := (.split 4 0 d568 (.split 4 1 l358 (.split 4 2 l262 (.split 4 3 l359 (.split 4 7 l360 (.split 4 8 l361 (.split 4 9 (.leaf [3,10,4,9] [5,6,0,7,1] 0 2) (.split 4 10 l362 (.split 4 11 l363 (.split 4 12 l440 (.split 4 13 l364 (.dead 4))))))))))))
noncomputable def d598 : Cert := (.split 4 0 l121 (.split 4 1 l358 (.split 4 2 l122 (.split 4 3 l359 (.split 4 7 l360 (.split 4 8 l361 (.split 4 9 l209 (.split 4 10 l362 (.split 4 11 l363 (.split 4 12 l440 (.split 4 13 l364 (.dead 4))))))))))))
noncomputable def d610 : Cert := (.split 4 0 l242 (.split 4 1 l358 (.split 4 2 l269 (.split 4 3 l359 (.split 4 7 l360 (.split 4 8 l361 (.split 4 9 (.leaf [3,10,4,9] [5,6,13,1,12] 0 1) (.split 4 10 l362 (.split 4 11 l363 (.split 4 12 l440 (.split 4 13 l364 (.dead 4))))))))))))
noncomputable def d612 : Cert := (.split 1 0 d579 (.split 1 4 l142 (.split 1 5 (.leaf [3,11,12,0,7,2] [5,6,13,1] 0 0) (.split 1 6 (.leaf [3,11,12,0,7,2] [5,6,13,1] 0 1) (.split 1 7 (.leaf [3,11,12,0,8,2] [5,6,13,1,7] 0 3) (.split 1 8 (.leaf [3,11,12,0,7,2] [5,6,13,1,8] 0 3) (.split 1 9 (.leaf [3,11,12,0,7,2] [5,6,13,1,9] 0 1) (.split 1 10 (.leaf [3,11,12,0,7,2] [5,6,13,1,10] 0 0) (.split 1 11 d598 (.split 1 12 d610 (.split 1 13 (.leaf [3,11,12,0,7,2] [5,6,13,1] 0 2) (.dead 1))))))))))))
noncomputable def d620 : Cert := (.split 12 1 l162 (.split 12 2 d555 (.split 12 3 l215 (.split 12 4 d612 (.split 12 5 l39 (.split 12 7 l164 (.split 12 8 l165 (.split 12 9 l216 (.split 12 10 l40 (.split 12 11 l41 (.split 12 13 l167 (.dead 12))))))))))))
noncomputable def d622 : Cert := (.split 11 0 d512 (.split 11 1 l32 (.split 11 2 d536 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l200 (.split 11 10 l37 (.split 11 12 d620 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d635 : Cert := (.split 13 2 l384 (.split 13 3 l418 (.split 13 4 (.leaf [3,10,4,6,13] [5,12,0,7,1] 2 2) (.split 13 5 l253 (.split 13 6 (.leaf [3,10,4,0,7,1] [5,6,13] 0 1) (.split 13 7 l385 (.split 13 8 l386 (.split 13 9 (.leaf [3,10,4,0,7,1] [5,6,13,9] 0 1) (.split 13 10 (.leaf [3,11,4,0,7,1] [5,6,13,10] 0 0) (.split 13 11 (.leaf [3,10,4,0,7,1] [5,6,13,11] 0 0) (.split 13 12 l174 (.dead 13))))))))))))
noncomputable def d647 : Cert := (.split 11 0 l61 (.split 11 1 l32 (.split 11 2 l97 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l232 (.split 11 10 l37 (.split 11 12 l142 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d657 : Cert := (.split 1 0 d635 (.split 1 4 d647 (.split 1 5 (.leaf [3,10,4,0,7,2] [5,6,13,1] 0 0) (.split 1 6 (.leaf [3,10,4,0,7,2] [5,6,13,1] 0 1) (.split 1 7 (.leaf [3,10,4,0,8,2] [5,6,13,1,7] 0 3) (.split 1 8 (.leaf [3,10,4,0,7,2] [5,6,13,1,8] 0 3) (.split 1 9 (.leaf [3,10,4,0,7,2] [5,6,13,1,9] 0 1) (.split 1 10 (.leaf [3,11,4,0,7,2] [5,6,13,1,10] 0 0) (.split 1 11 l121 (.split 1 12 l242 (.split 1 13 (.leaf [3,10,4,0,7,2] [5,6,13,1] 0 2) (.dead 1))))))))))))
noncomputable def d671 : Cert := (.split 11 0 l61 (.split 11 1 l32 (.split 11 2 l97 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l232 (.split 11 10 l37 (.split 11 12 l142 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d681 : Cert := (.split 1 0 l262 (.split 1 4 d671 (.split 1 5 l263 (.split 1 6 l264 (.split 1 7 l265 (.split 1 8 l266 (.split 1 9 l388 (.split 1 10 l268 (.split 1 11 l122 (.split 1 12 l269 (.split 1 13 l270 (.dead 1))))))))))))
noncomputable def d700 : Cert := (.split 8 0 l18 (.split 8 3 l292 (.split 8 4 (.leaf [3,10,4,12,0,8] [5,6,13,1,2] 2 1) (.split 8 5 l19 (.split 8 6 l308 (.split 8 7 l20 (.split 8 9 l293 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l309 (.dead 8))))))))))))
noncomputable def d710 : Cert := (.split 12 1 l398 (.split 12 2 d700 (.split 12 3 l295 (.split 12 4 l440 (.split 12 5 l39 (.split 12 7 l400 (.split 12 8 l401 (.split 12 9 l298 (.split 12 10 l40 (.split 12 11 l41 (.split 12 13 l403 (.dead 12))))))))))))
noncomputable def d712 : Cert := (.split 4 0 d657 (.split 4 1 l358 (.split 4 2 d681 (.split 4 3 l359 (.split 4 7 l360 (.split 4 8 l361 (.split 4 9 l230 (.split 4 10 l362 (.split 4 11 l363 (.split 4 12 d710 (.split 4 13 l364 (.dead 4))))))))))))
noncomputable def d729 : Cert := (.split 6 1 l315 (.split 6 2 (.leaf [3,10,4,0,7,1] [5,6,2,9] 0 1) (.split 6 3 l474 (.split 6 4 l475 (.split 6 5 l245 (.split 6 7 (.leaf [3,10,4,0,8,1] [5,6,7,2,9] 0 1) (.split 6 8 (.leaf [3,10,4,0,7,1] [5,6,8,2,9] 0 1) (.split 6 9 (.leaf [3,10,4,0,7,1] [5,6,9] 0 1) (.split 6 10 l476 (.split 6 11 l477 (.split 6 12 l248 (.dead 6))))))))))))
noncomputable def d743 : Cert := (.split 11 0 l61 (.split 11 1 l32 (.split 11 2 l97 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l319 (.split 11 10 l37 (.split 11 12 l142 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d753 : Cert := (.split 1 0 l262 (.split 1 4 d743 (.split 1 5 l263 (.split 1 6 l264 (.split 1 7 l265 (.split 1 8 l266 (.split 1 9 l388 (.split 1 10 l268 (.split 1 11 l122 (.split 1 12 l269 (.split 1 13 l270 (.dead 1))))))))))))
noncomputable def d794 : Cert := (.split 8 0 l18 (.split 8 3 l347 (.split 8 4 (.leaf [3,10,4,12,0,8] [5,6,13,1,2] 2 2) (.split 8 5 l19 (.split 8 6 l308 (.split 8 7 l20 (.split 8 9 l348 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l309 (.dead 8))))))))))))
noncomputable def d804 : Cert := (.split 12 1 l398 (.split 12 2 d794 (.split 12 3 l350 (.split 12 4 l440 (.split 12 5 l39 (.split 12 7 l400 (.split 12 8 l401 (.split 12 9 l353 (.split 12 10 l40 (.split 12 11 l41 (.split 12 13 l403 (.dead 12))))))))))))
noncomputable def d812 : Cert := (.split 5 0 l338 (.split 5 1 l484 (.split 5 2 l485 (.split 5 3 d804 (.split 5 4 l152 (.split 5 7 l486 (.split 5 8 l487 (.split 5 9 l155 (.split 5 10 l16 (.split 5 11 l17 (.split 5 13 l344 (.dead 5))))))))))))
noncomputable def d814 : Cert := (.split 11 0 l79 (.split 11 1 l32 (.split 11 2 l109 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l319 (.split 11 10 l37 (.split 11 12 d812 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d815 : Cert := (.split 6 1 l315 (.split 6 2 (.leaf [3,10,4,12,0,7,1] [5,6,2,9] 0 1) (.split 6 3 l474 (.split 6 4 l475 (.split 6 5 l289 (.split 6 7 (.leaf [3,10,4,12,0,8,1] [5,6,7,2,9] 0 1) (.split 6 8 (.leaf [3,10,4,12,0,7,1] [5,6,8,2,9] 0 1) (.split 6 9 (.leaf [3,10,4,12,0,7,1] [5,6,9] 0 1) (.split 6 10 l476 (.split 6 11 l477 (.split 6 12 d814 (.dead 6))))))))))))
noncomputable def d817 : Cert := (.split 4 0 d729 (.split 4 1 l358 (.split 4 2 d753 (.split 4 3 l359 (.split 4 7 l360 (.split 4 8 l361 (.split 4 9 l314 (.split 4 10 l362 (.split 4 11 l363 (.split 4 12 d815 (.split 4 13 l364 (.dead 4))))))))))))
noncomputable def d818 : Cert := (.split 2 0 l4 (.split 2 1 d478 (.split 2 4 d622 (.split 2 5 l5 (.split 2 6 d712 (.split 2 7 l6 (.split 2 8 l7 (.split 2 10 l8 (.split 2 11 l9 (.split 2 12 l10 (.split 2 13 d817 (.dead 2))))))))))))
noncomputable def d839 : Cert := (.split 1 0 l321 (.split 1 4 l97 (.split 1 5 l322 (.split 1 6 l99 (.split 1 7 l323 (.split 1 8 l324 (.split 1 9 (.leaf [3,10,4,6,2] [5,12,0,7,1,9,13] 0 2) (.split 1 10 l326 (.split 1 11 l130 (.split 1 12 l327 (.split 1 13 l328 (.dead 1))))))))))))
noncomputable def d848 : Cert := (.split 11 0 l75 (.split 11 1 l32 (.split 11 2 d839 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l57 (.split 11 10 l37 (.split 11 12 l156 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d862 : Cert := (.split 4 0 l245 (.split 4 1 l488 (.split 4 2 l271 (.split 4 3 l489 (.split 4 7 l490 (.split 4 8 l491 (.split 4 9 l55 (.split 4 10 l492 (.split 4 11 l493 (.split 4 12 l289 (.split 4 13 l335 (.dead 4))))))))))))
noncomputable def d901 : Cert := (.split 8 0 l18 (.split 8 3 l396 (.split 8 4 l437 (.split 8 5 l19 (.split 8 6 l308 (.split 8 7 l20 (.split 8 9 l397 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l309 (.dead 8))))))))))))
noncomputable def d911 : Cert := (.split 12 1 l512 (.split 12 2 d901 (.split 12 3 l399 (.split 12 4 l182 (.split 12 5 l39 (.split 12 7 l513 (.split 12 8 l514 (.split 12 9 l402 (.split 12 10 l40 (.split 12 11 l41 (.split 12 13 l167 (.dead 12))))))))))))
noncomputable def d919 : Cert := (.split 5 0 (.leaf [3,10,4,6,12] [5,0,7,1,2] 3 3) (.split 5 1 (.leaf [3,10,4,6,12] [5,1,2] 3 1) (.split 5 2 (.leaf [3,10,4,6,12] [5,2,1] 3 1) (.split 5 3 d911 (.split 5 4 l152 (.split 5 7 (.leaf [3,10,4,6,12] [5,7,1,2] 3 2) (.split 5 8 (.leaf [3,10,4,6,12] [5,8,1,2] 3 2) (.split 5 9 (.leaf [3,10,4,6,12] [5,9,13,1,2] 3 3) (.split 5 10 l16 (.split 5 11 l17 (.split 5 13 (.leaf [3,10,4,6,12] [5,13,1,2] 3 2) (.dead 5))))))))))))
noncomputable def d921 : Cert := (.split 11 0 l79 (.split 11 1 l32 (.split 11 2 l109 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l57 (.split 11 10 l37 (.split 11 12 d919 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d923 : Cert := (.split 4 0 l248 (.split 4 1 l488 (.split 4 2 l272 (.split 4 3 l489 (.split 4 7 l490 (.split 4 8 l491 (.split 4 9 l55 (.split 4 10 l492 (.split 4 11 l493 (.split 4 12 d921 (.split 4 13 l189 (.dead 4))))))))))))
noncomputable def d924 : Cert := (.split 6 1 l494 (.split 6 2 d848 (.split 6 3 l495 (.split 6 4 l496 (.split 6 5 d862 (.split 6 7 l497 (.split 6 8 l498 (.split 6 9 l56 (.split 6 10 l499 (.split 6 11 l500 (.split 6 12 d923 (.dead 6))))))))))))
noncomputable def d936 : Cert := (.split 6 1 l494 (.split 6 2 l75 (.split 6 3 l495 (.split 6 4 l496 (.split 6 5 (.leaf [3,11,0,7,1] [5,6] 0 0) (.split 6 7 l497 (.split 6 8 l498 (.split 6 9 l203 (.split 6 10 l499 (.split 6 11 l500 (.split 6 12 l79 (.dead 6))))))))))))
noncomputable def d957 : Cert := (.split 6 1 l494 (.split 6 2 l130 (.split 6 3 l495 (.split 6 4 l496 (.split 6 5 (.leaf [3,11,2] [5,6] 0 0) (.split 6 7 l497 (.split 6 8 l498 (.split 6 9 l207 (.split 6 10 l499 (.split 6 11 l500 (.split 6 12 l109 (.dead 6))))))))))))
noncomputable def d960 : Cert := (.split 1 0 l96 (.split 1 4 l97 (.split 1 5 l98 (.split 1 6 l99 (.split 1 7 l100 (.split 1 8 l101 (.split 1 9 l520 (.split 1 10 l103 (.split 1 11 d957 (.split 1 12 l104 (.split 1 13 l105 (.dead 1))))))))))))
noncomputable def d1001 : Cert := (.split 8 0 l18 (.split 8 3 l213 (.split 8 4 l526 (.split 8 5 l19 (.split 8 6 l308 (.split 8 7 l20 (.split 8 9 l214 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l309 (.dead 8))))))))))))
noncomputable def d1011 : Cert := (.split 12 1 l512 (.split 12 2 d1001 (.split 12 3 l215 (.split 12 4 l527 (.split 12 5 l39 (.split 12 7 l513 (.split 12 8 l514 (.split 12 9 l216 (.split 12 10 l40 (.split 12 11 l41 (.split 12 13 l167 (.dead 12))))))))))))
noncomputable def d1019 : Cert := (.split 5 0 (.leaf [3,11,12,6,13,1] [5,0,7,2,9,4] 0 0) (.split 5 1 (.leaf [3,11,12,6] [5,1,2,4] 2 0) (.split 5 2 (.leaf [3,11,12,0,7,1] [5,2,9,4] 0 0) (.split 5 3 d1011 (.split 5 4 l152 (.split 5 7 (.leaf [3,11,12,0,8,1] [5,7,2,9,4] 0 0) (.split 5 8 (.leaf [3,11,12,0,7,1] [5,8,2,9,4] 0 0) (.split 5 9 l155 (.split 5 10 l16 (.split 5 11 l17 (.split 5 13 (.leaf [3,11,12,6] [5,13,1,2,4] 2 0) (.dead 5))))))))))))
noncomputable def d1021 : Cert := (.split 4 0 l248 (.split 4 1 l488 (.split 4 2 l272 (.split 4 3 l489 (.split 4 7 l490 (.split 4 8 l491 (.split 4 9 l522 (.split 4 10 l492 (.split 4 11 l493 (.split 4 12 d1019 (.split 4 13 l189 (.dead 4))))))))))))
noncomputable def d1022 : Cert := (.split 6 1 l494 (.split 6 2 l156 (.split 6 3 l495 (.split 6 4 l496 (.split 6 5 l157 (.split 6 7 l497 (.split 6 8 l498 (.split 6 9 l212 (.split 6 10 l499 (.split 6 11 l500 (.split 6 12 d1021 (.dead 6))))))))))))
noncomputable def d1024 : Cert := (.split 11 0 d936 (.split 11 1 l32 (.split 11 2 d960 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l200 (.split 11 10 l37 (.split 11 12 d1022 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d1044 : Cert := (.split 11 0 l203 (.split 11 1 l32 (.split 11 2 l207 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l232 (.split 11 10 l37 (.split 11 12 l212 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d1048 : Cert := (.split 6 1 l494 (.split 6 2 (.leaf [3,10,4,0,7,1] [5,6,2] 0 1) (.split 6 3 l495 (.split 6 4 l496 (.split 6 5 l245 (.split 6 7 l497 (.split 6 8 l498 (.split 6 9 d1044 (.split 6 10 l499 (.split 6 11 l500 (.split 6 12 l248 (.dead 6))))))))))))
noncomputable def d1062 : Cert := (.split 11 0 l61 (.split 11 1 l32 (.split 11 2 l97 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l232 (.split 11 10 l37 (.split 11 12 l142 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d1072 : Cert := (.split 1 0 l262 (.split 1 4 d1062 (.split 1 5 l263 (.split 1 6 l264 (.split 1 7 l265 (.split 1 8 l266 (.split 1 9 (.leaf [3,10,4,2] [5,6,13,1,9] 0 2) (.split 1 10 l268 (.split 1 11 l122 (.split 1 12 l269 (.split 1 13 l270 (.dead 1))))))))))))
noncomputable def d1091 : Cert := (.split 8 0 l18 (.split 8 3 l292 (.split 8 4 l526 (.split 8 5 l19 (.split 8 6 l308 (.split 8 7 l20 (.split 8 9 l293 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l309 (.dead 8))))))))))))
noncomputable def d1101 : Cert := (.split 12 1 l512 (.split 12 2 d1091 (.split 12 3 l295 (.split 12 4 l527 (.split 12 5 l39 (.split 12 7 l513 (.split 12 8 l514 (.split 12 9 l298 (.split 12 10 l40 (.split 12 11 l41 (.split 12 13 l299 (.dead 12))))))))))))
noncomputable def d1103 : Cert := (.split 4 0 d1048 (.split 4 1 l488 (.split 4 2 d1072 (.split 4 3 l489 (.split 4 7 l490 (.split 4 8 l491 (.split 4 9 l230 (.split 4 10 l492 (.split 4 11 l493 (.split 4 12 d1101 (.split 4 13 l231 (.dead 4))))))))))))
noncomputable def d1123 : Cert := (.split 1 0 l321 (.split 1 4 l97 (.split 1 5 l322 (.split 1 6 l99 (.split 1 7 l323 (.split 1 8 l324 (.split 1 9 l520 (.split 1 10 l326 (.split 1 11 l130 (.split 1 12 l327 (.split 1 13 l328 (.dead 1))))))))))))
noncomputable def d1132 : Cert := (.split 11 0 l75 (.split 11 1 l32 (.split 11 2 d1123 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l319 (.split 11 10 l37 (.split 11 12 l156 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d1146 : Cert := (.split 4 0 l245 (.split 4 1 l488 (.split 4 2 l271 (.split 4 3 l489 (.split 4 7 l490 (.split 4 8 l491 (.split 4 9 l314 (.split 4 10 l492 (.split 4 11 l493 (.split 4 12 l289 (.split 4 13 l335 (.dead 4))))))))))))
noncomputable def d1185 : Cert := (.split 8 0 l18 (.split 8 3 l347 (.split 8 4 l526 (.split 8 5 l19 (.split 8 6 l308 (.split 8 7 l20 (.split 8 9 l348 (.split 8 10 l21 (.split 8 11 l22 (.split 8 12 l23 (.split 8 13 l309 (.dead 8))))))))))))
noncomputable def d1195 : Cert := (.split 12 1 l512 (.split 12 2 d1185 (.split 12 3 l350 (.split 12 4 l527 (.split 12 5 l39 (.split 12 7 l513 (.split 12 8 l514 (.split 12 9 l353 (.split 12 10 l40 (.split 12 11 l41 (.split 12 13 l167 (.dead 12))))))))))))
noncomputable def d1203 : Cert := (.split 5 0 l338 (.split 5 1 l484 (.split 5 2 l485 (.split 5 3 d1195 (.split 5 4 l152 (.split 5 7 l486 (.split 5 8 l487 (.split 5 9 (.leaf [3,10,4,6,12] [5,9,13,1,2] 3 1) (.split 5 10 l16 (.split 5 11 l17 (.split 5 13 l344 (.dead 5))))))))))))
noncomputable def d1205 : Cert := (.split 11 0 l79 (.split 11 1 l32 (.split 11 2 l109 (.split 11 3 l33 (.split 11 6 l34 (.split 11 7 l35 (.split 11 8 l36 (.split 11 9 l319 (.split 11 10 l37 (.split 11 12 d1203 (.split 11 13 l38 (.dead 11))))))))))))
noncomputable def d1207 : Cert := (.split 4 0 l248 (.split 4 1 l488 (.split 4 2 l272 (.split 4 3 l489 (.split 4 7 l490 (.split 4 8 l491 (.split 4 9 l522 (.split 4 10 l492 (.split 4 11 l493 (.split 4 12 d1205 (.split 4 13 l189 (.dead 4))))))))))))
noncomputable def d1208 : Cert := (.split 6 1 l494 (.split 6 2 d1132 (.split 6 3 l495 (.split 6 4 l496 (.split 6 5 d1146 (.split 6 7 l497 (.split 6 8 l498 (.split 6 9 l318 (.split 6 10 l499 (.split 6 11 l500 (.split 6 12 d1207 (.dead 6))))))))))))
noncomputable def d1209 : Cert := (.split 2 0 l4 (.split 2 1 d924 (.split 2 4 d1024 (.split 2 5 l5 (.split 2 6 d1103 (.split 2 7 l6 (.split 2 8 l7 (.split 2 10 l8 (.split 2 11 l9 (.split 2 12 l10 (.split 2 13 d1208 (.dead 2))))))))))))
noncomputable def d1210 : Cert := (.split 9 0 (.leaf [3,10,4,6,13,1] [5,12,0,7,2,9] 0 2) (.split 9 1 d408 (.split 9 2 (.leaf [3,10,4,6,13,1] [5,12,0,7,2,9] 0 4) (.split 9 5 (.leaf [3,10,4,6,13,1] [5,12,0,7,2,9] 0 0) (.split 9 6 d818 (.split 9 7 (.leaf [3,10,4,6,13,1] [5,12,0,7,2,9] 0 3) (.split 9 8 (.leaf [3,10,4,6,13,1] [5,12,0,8,2,9] 0 3) (.split 9 10 (.leaf [3,11,4,6,13,1] [5,12,0,7,2,9,10] 0 0) (.split 9 11 (.leaf [3,10,4,6,13,1] [5,12,0,7,2,9,11] 0 0) (.split 9 12 (.leaf [3,10,4,6,13,1] [5,12,0,7,2,9] 0 1) (.split 9 13 d1209 (.dead 9))))))))))))
noncomputable def cert : Cert := d1210

set_option maxRecDepth 100000 in
theorem ok : chkTop 14 NN 3 5 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29789_aux

theorem PEqualNP.Outside.L_lib_29789 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [10, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [3, 4], [4, 5, 11], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29789_aux.sound 14 PEqualNP.Outside.L_lib_29789_aux.NN 3 5 PEqualNP.Outside.L_lib_29789_aux.arcs PEqualNP.Outside.L_lib_29789_aux.cert (by decide) PEqualNP.Outside.L_lib_29789_aux.ok
