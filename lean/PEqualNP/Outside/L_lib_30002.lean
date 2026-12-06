import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30002_aux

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

def NN : List (List ℕ) := [[1, 4], [2, 10], [0, 13], [0, 11], [1, 5], [2, 6], [1, 7], [2, 8], [1, 2], [0, 1], [2, 3], [2, 12], [0, 2], [0, 14], [1, 9]]

def arcs : List ℕ := [1,4,34,42,64,77,96,107,129,133,162,166,193,199,226,232,257,258,288,289,322,323,354,364,384,386,416,430,449,457]

noncomputable def l0 : Cert := (.leaf [3,0] [9,1,2,13,14] 0 1)
noncomputable def l1 : Cert := (.leaf [3,11,2,13,14,1] [9,0] 2 0)
noncomputable def l2 : Cert := (.leaf [3,0,10] [9,1,2,13,14] 0 1)
noncomputable def l3 : Cert := (.leaf [3,0,11,12] [9,1,2,13,14] 1 1)
noncomputable def l4 : Cert := (.leaf [3,0,12] [9,1,2,13,14] 1 1)
noncomputable def l5 : Cert := (.leaf [3,0,4,5,2] [9,1,6] 1 1)
noncomputable def l6 : Cert := (.leaf [3,0,4,5,2] [9,1,7,8] 1 1)
noncomputable def l7 : Cert := (.leaf [3,0,4,5,2] [9,1,8] 1 1)
noncomputable def l8 : Cert := (.leaf [3,0,4,5,2] [9,1] 1 0)
noncomputable def l9 : Cert := (.leaf [3,0,4,5,2] [9,1,13,14] 1 1)
noncomputable def l10 : Cert := (.leaf [3,0,4,5,2] [9,1,14] 1 1)
noncomputable def l18 : Cert := (.leaf [3,0,4] [9,1,2,13,14] 1 1)
noncomputable def l19 : Cert := (.leaf [3,0,4] [9,1,2,13,14] 0 1)
noncomputable def l20 : Cert := (.leaf [3,11,2,13,14,1] [9,0,4] 2 0)
noncomputable def l21 : Cert := (.leaf [3,0,4,10] [9,1,2,13,14] 0 1)
noncomputable def l22 : Cert := (.leaf [3,0,4,11,12] [9,1,2,13,14] 1 1)
noncomputable def l23 : Cert := (.leaf [3,0,4,12] [9,1,2,13,14] 1 1)
noncomputable def l24 : Cert := (.leaf [3,0,4,5] [9,1,2,13,14] 1 1)
noncomputable def l25 : Cert := (.leaf [3,0,4,5] [9,1,2,13,14] 0 1)
noncomputable def l26 : Cert := (.leaf [3,0,4,5] [9,1,2,13,14] 2 1)
noncomputable def l27 : Cert := (.leaf [3,11,2,13,14,1] [9,0,4,5] 2 0)
noncomputable def l28 : Cert := (.leaf [3,0,4,5,10] [9,1,2,13,14] 0 1)
noncomputable def l29 : Cert := (.leaf [3,0,4,5,11,12] [9,1,2,13,14] 1 1)
noncomputable def l30 : Cert := (.leaf [3,0,4,5,12] [9,1,2,13,14] 1 1)
noncomputable def l31 : Cert := (.leaf [3,0,4,5,6] [9,1,2,13,14] 1 1)
noncomputable def l32 : Cert := (.leaf [3,0,4,5,6] [9,1,2,13,14] 0 1)
noncomputable def l33 : Cert := (.leaf [3,0,4,5,6] [9,1,2,13,14] 2 1)
noncomputable def l34 : Cert := (.leaf [3,0,4,5,6] [9,1,2,13,14] 3 1)
noncomputable def l35 : Cert := (.leaf [3,11,2,13,14,1] [9,0,4,5,6] 2 0)
noncomputable def l36 : Cert := (.leaf [3,0,4,5,6,10] [9,1,2,13,14] 0 1)
noncomputable def l37 : Cert := (.leaf [3,0,4,5,6,11,12] [9,1,2,13,14] 1 1)
noncomputable def l38 : Cert := (.leaf [3,0,4,5,6,12] [9,1,2,13,14] 1 1)
noncomputable def l39 : Cert := (.leaf [3,0,4,5,6,7] [9,1,2,13,14] 1 1)
noncomputable def l40 : Cert := (.leaf [3,0,4,5,6,7] [9,1,2,13,14] 0 1)
noncomputable def l41 : Cert := (.leaf [3,0,4,5,6,7] [9,1,2,13,14] 2 1)
noncomputable def l42 : Cert := (.leaf [3,0,4,5,6,7] [9,1,2,13,14] 3 1)
noncomputable def l43 : Cert := (.leaf [3,0,4,5,6,7] [9,1,2,13,14] 4 1)
noncomputable def l44 : Cert := (.leaf [3,11,2,13,14,1] [9,0,4,5,6,7] 2 0)
noncomputable def l45 : Cert := (.leaf [3,0,4,5,6,7,10] [9,1,2,13,14] 0 1)
noncomputable def l46 : Cert := (.leaf [3,0,4,5,6,7,11,12] [9,1,2,13,14] 1 1)
noncomputable def l47 : Cert := (.leaf [3,11,2,13,14,1] [9,0,4,5,6,7,12] 2 1)
noncomputable def l58 : Cert := (.leaf [3,0,1,10] [9,2,13,14] 0 0)
noncomputable def l59 : Cert := (.leaf [3,0,1,10] [9,4,5,2,13,14] 0 0)
noncomputable def l60 : Cert := (.leaf [3,0,1,10] [9,5,2,13,14] 0 0)
noncomputable def l61 : Cert := (.leaf [3,0,1,10] [9,6,7,2,13,14] 0 0)
noncomputable def l62 : Cert := (.leaf [3,0,1,10] [9,7,2,13,14] 0 0)
noncomputable def l63 : Cert := (.leaf [3,0,1,10] [9,8,2,13,14] 0 0)
noncomputable def l64 : Cert := (.leaf [3,0,1,10] [9,11,2,13,14] 0 0)
noncomputable def l65 : Cert := (.leaf [3,0,1,10] [9,12,2,13,14] 0 0)
noncomputable def l66 : Cert := (.leaf [3,0,1,2] [9,13,14] 1 0)
noncomputable def l67 : Cert := (.leaf [3,0,1,2] [9,14] 1 0)
noncomputable def l68 : Cert := (.leaf [3,0,4,5,2] [9,1,10] 1 1)
noncomputable def l69 : Cert := (.leaf [3,0,4,5,2] [9,1,10,6] 1 1)
noncomputable def l70 : Cert := (.leaf [3,0,4,5,2] [9,1,10,7,8] 1 1)
noncomputable def l71 : Cert := (.leaf [3,0,4,5,2] [9,1,10,8] 1 1)
noncomputable def l72 : Cert := (.leaf [3,0,4,5,2] [9,1,10] 1 0)
noncomputable def l73 : Cert := (.leaf [3,0,4,5,2] [9,1,10,13,14] 1 1)
noncomputable def l74 : Cert := (.leaf [3,0,4,5,2] [9,1,10,14] 1 1)
noncomputable def l83 : Cert := (.leaf [3,11,12,1,10] [9,0,4,5,2] 0 1)
noncomputable def l84 : Cert := (.leaf [3,11,12] [9,0,1,2] 0 1)
noncomputable def l85 : Cert := (.leaf [3,11,12,6,1,10] [9,0,4,5,2] 0 1)
noncomputable def l86 : Cert := (.leaf [3,11,12,7,8,1,10] [9,0,4,5,2] 0 1)
noncomputable def l87 : Cert := (.leaf [3,11,12,8,1,10] [9,0,4,5,2] 0 1)
noncomputable def l88 : Cert := (.leaf [3,11,12,10] [9,0,1,2] 0 1)
noncomputable def l89 : Cert := (.leaf [3,11,12] [9,0,1,2] 1 1)
noncomputable def l90 : Cert := (.leaf [3,11,12,13,14,1,10] [9,0,4,5,2] 0 1)
noncomputable def l91 : Cert := (.leaf [3,11,12,14,1,10] [9,0,4,5,2] 0 1)
noncomputable def l92 : Cert := (.leaf [3,11,2,1] [9,0,4,5,6,7,8,13] 2 1)
noncomputable def l93 : Cert := (.leaf [3,11,2] [9,0,4,5,6,7,8,13] 0 1)
noncomputable def l94 : Cert := (.leaf [3,0,4,5,6,7,8,13] [9,1,2] 1 0)
noncomputable def l95 : Cert := (.leaf [3,11,2,10] [9,0,4,5,6,7,8,13] 2 1)
noncomputable def l96 : Cert := (.leaf [3,11,2] [9,0,4,5,6,7,8,13] 1 1)
noncomputable def l97 : Cert := (.leaf [3,11,2,12] [9,0,4,5,6,7,8,13] 2 1)
noncomputable def l98 : Cert := (.leaf [3,11,2,14,1] [9,0,4,5,6,7,8,13] 2 1)
noncomputable def l99 : Cert := (.leaf [3,11,12,4,1,10] [9,0,2] 0 1)
noncomputable def l100 : Cert := (.leaf [3,11,12,4,1,10] [9,0,5,2] 0 1)
noncomputable def l101 : Cert := (.leaf [3,11,12,4,1,10] [9,0,6,7,2] 0 1)
noncomputable def l102 : Cert := (.leaf [3,11,12,4,1,10] [9,0,7,2] 0 1)
noncomputable def l103 : Cert := (.leaf [3,11,12,4,1,10] [9,0,8,2] 0 1)
noncomputable def l104 : Cert := (.leaf [3,11,12,4,1,10] [9,0,13] 0 1)
noncomputable def l105 : Cert := (.leaf [3,11,12,4,1,10] [9,0,14] 0 0)
noncomputable def l130 : Cert := (.leaf [3,11,12,5,6,1,10] [9,0,4,2] 0 1)
noncomputable def l131 : Cert := (.leaf [3,11,12,5,6,1,10] [9,0,4,7,2] 0 1)
noncomputable def l132 : Cert := (.leaf [3,11,12,5,6,1,10] [9,0,4,8,2] 0 1)
noncomputable def l133 : Cert := (.leaf [3,11,12,5,6,1,10] [9,0,4,13] 0 1)
noncomputable def l134 : Cert := (.leaf [3,11,12,5,6,1,10] [9,0,4,14] 0 0)
noncomputable def l154 : Cert := (.leaf [3,11,2,5] [9,0,4,6,7,8,13] 2 1)
noncomputable def l155 : Cert := (.leaf [3,11,12,5,1,10] [9,0,4,6,7,2] 0 1)
noncomputable def l156 : Cert := (.leaf [3,11,12,5,8,1,10] [9,0,4,6,7,2] 0 1)
noncomputable def l157 : Cert := (.leaf [3,11,12,5,13,14,1,10] [9,0,4,6,7,2] 0 1)
noncomputable def l158 : Cert := (.leaf [3,11,12,5,14,1,10] [9,0,4,6,7,2] 0 1)
noncomputable def l159 : Cert := (.leaf [3,11,2,6,1] [9,0,4,5,7,8,13] 2 1)
noncomputable def l161 : Cert := (.leaf [3,11,12,5,7,1,10] [9,0,4,6,8,2] 0 1)
noncomputable def l166 : Cert := (.leaf [3,0,4,5,2] [9,1,10,11,12] 1 0)
noncomputable def l167 : Cert := (.leaf [3,0,4,5,2] [9,1,10,12] 1 0)
noncomputable def l168 : Cert := (.leaf [3,11,2,4,5] [9,0,1,10] 2 1)
noncomputable def l169 : Cert := (.leaf [3,11,2,5] [9,0,1,10] 2 1)
noncomputable def l170 : Cert := (.leaf [3,11,2,6,7] [9,0,1,10] 2 1)
noncomputable def l171 : Cert := (.leaf [3,11,2,7] [9,0,1,10] 2 1)
noncomputable def l175 : Cert := (.leaf [3,11,2,13,4,5] [9,0,1,10] 2 1)
noncomputable def l176 : Cert := (.leaf [3,11,2,13,5] [9,0,1,10] 2 1)
noncomputable def l177 : Cert := (.leaf [3,11,2,13,6,7] [9,0,1,10] 2 1)
noncomputable def l178 : Cert := (.leaf [3,11,2,13,7] [9,0,1,10] 2 1)
noncomputable def l182 : Cert := (.leaf [3,11,2,13,14] [9,0,1,10] 2 1)
noncomputable def l183 : Cert := (.leaf [3,11,2,13,14] [9,0,1,10] 0 1)
noncomputable def l186 : Cert := (.leaf [3,11,2,13,14,6,7] [9,0,1,10] 2 1)
noncomputable def l187 : Cert := (.leaf [3,11,2,13,14,7] [9,0,1,10] 2 1)
noncomputable def l188 : Cert := (.leaf [3,11,2,13,14,8] [9,0,1,10] 2 1)
noncomputable def l189 : Cert := (.leaf [3,11,2,13,14] [9,0,1,10] 1 1)
noncomputable def l190 : Cert := (.leaf [3,11,2,13,14,12] [9,0,1,10] 2 1)
noncomputable def l191 : Cert := (.leaf [3,11,2,13,14] [9,0,1,10] 3 1)
noncomputable def l192 : Cert := (.leaf [3,0,2] [9,1,10,4] 1 1)
noncomputable def l193 : Cert := (.leaf [3,0,5,2] [9,1,10,4] 1 1)
noncomputable def l194 : Cert := (.leaf [3,0,6,7,2] [9,1,10,4] 1 1)
noncomputable def l195 : Cert := (.leaf [3,0,7,2] [9,1,10,4] 1 1)
noncomputable def l196 : Cert := (.leaf [3,0,8,2] [9,1,10,4] 1 1)
noncomputable def l197 : Cert := (.leaf [3,0,13] [9,1,10,4] 1 1)
noncomputable def l198 : Cert := (.leaf [3,11,2,5] [9,1,10,4] 2 1)
noncomputable def l199 : Cert := (.leaf [3,11,2,6,7] [9,1,10,4] 2 1)
noncomputable def l200 : Cert := (.leaf [3,11,2,7] [9,1,10,4] 2 1)
noncomputable def l204 : Cert := (.leaf [3,11,2,13,5] [9,1,10,4] 2 1)
noncomputable def l205 : Cert := (.leaf [3,11,2,13,6,7] [9,1,10,4] 2 1)
noncomputable def l206 : Cert := (.leaf [3,11,2,13,7] [9,1,10,4] 2 1)
noncomputable def l210 : Cert := (.leaf [3,11,2,13,14] [9,1,10,4] 2 1)
noncomputable def l211 : Cert := (.leaf [3,11,2,13,14] [9,1,10,4] 0 1)
noncomputable def l213 : Cert := (.leaf [3,11,2,13,14,6,7] [9,1,10,4] 2 1)
noncomputable def l214 : Cert := (.leaf [3,11,2,13,14,7] [9,1,10,4] 2 1)
noncomputable def l215 : Cert := (.leaf [3,11,2,13,14,8] [9,1,10,4] 2 1)
noncomputable def l216 : Cert := (.leaf [3,11,2,13,14] [9,1,10,4] 1 1)
noncomputable def l217 : Cert := (.leaf [3,11,2,13,14,12] [9,1,10,4] 2 1)
noncomputable def l218 : Cert := (.leaf [3,11,2,13,14] [9,1,10,4] 3 1)
noncomputable def l219 : Cert := (.leaf [3,11,2,4,1] [9,0,14] 2 0)
noncomputable def l225 : Cert := (.leaf [3,11,2,13,4,1] [9,0,14] 2 0)
noncomputable def l228 : Cert := (.leaf [3,0,2] [9,1,10,5,6] 1 1)
noncomputable def l229 : Cert := (.leaf [3,0,7,2] [9,1,10,5,6] 1 1)
noncomputable def l230 : Cert := (.leaf [3,0,8,2] [9,1,10,5,6] 1 1)
noncomputable def l231 : Cert := (.leaf [3,0,13] [9,1,10,5,6] 1 1)
noncomputable def l232 : Cert := (.leaf [3,11,2,7] [9,1,10,5,6] 2 1)
noncomputable def l233 : Cert := (.leaf [3,11,2,8] [9,1,10,5,6] 2 1)
noncomputable def l234 : Cert := (.leaf [3,0,4,2] [9,1,10,5,6] 1 1)
noncomputable def l235 : Cert := (.leaf [3,0,4,7,2] [9,1,10,5,6] 1 1)
noncomputable def l236 : Cert := (.leaf [3,0,4,8,2] [9,1,10,5,6] 1 1)
noncomputable def l237 : Cert := (.leaf [3,0,4,13] [9,1,10,5,6] 1 1)
noncomputable def l240 : Cert := (.leaf [3,11,2,13,7] [9,1,10,5,6] 2 1)
noncomputable def l241 : Cert := (.leaf [3,11,2,13,8] [9,1,10,5,6] 2 1)
noncomputable def l244 : Cert := (.leaf [3,11,2,13,14] [9,1,10,5,6] 2 1)
noncomputable def l245 : Cert := (.leaf [3,11,2,13,14] [9,1,10,5,6] 0 1)
noncomputable def l246 : Cert := (.leaf [3,11,2,13,14,7] [9,1,10,5,6] 2 1)
noncomputable def l247 : Cert := (.leaf [3,11,2,13,14,8] [9,1,10,5,6] 2 1)
noncomputable def l248 : Cert := (.leaf [3,11,2,13,14] [9,1,10,5,6] 1 1)
noncomputable def l249 : Cert := (.leaf [3,11,2,13,14,12] [9,1,10,5,6] 2 1)
noncomputable def l250 : Cert := (.leaf [3,11,2,13,14] [9,1,10,5,6] 3 1)
noncomputable def l251 : Cert := (.leaf [3,0,4,6,7,2] [9,1,10,5] 1 1)
noncomputable def l252 : Cert := (.leaf [3,0,4,6,7,2] [9,1,10,5,8] 1 1)
noncomputable def l253 : Cert := (.leaf [3,0,4,6,7,2] [9,1,10,5,13,14] 1 1)
noncomputable def l254 : Cert := (.leaf [3,0,4,6,7,2] [9,1,10,5,14] 1 1)
noncomputable def l259 : Cert := (.leaf [3,11,2,4,1] [9,0,6,7,8,13] 2 1)
noncomputable def l261 : Cert := (.leaf [3,11,2,5] [9,0,4,14] 2 0)
noncomputable def l262 : Cert := (.leaf [3,11,2,6,1] [9,0,4,14] 2 0)
noncomputable def l266 : Cert := (.leaf [3,11,2,13,5] [9,0,4,14] 2 0)
noncomputable def l267 : Cert := (.leaf [3,11,2,13,6,1] [9,0,4,14] 2 0)
noncomputable def l271 : Cert := (.leaf [3,11,2,4,1] [9,0,5,6,7,8,13] 2 1)
noncomputable def l272 : Cert := (.leaf [3,11,2,8] [9,0,4,5,6,7,13] 2 1)
noncomputable def l273 : Cert := (.leaf [3,11,12,5,7,8,1,10] [9,0,4,6,2] 0 1)
noncomputable def l274 : Cert := (.leaf [3,11,12,5,7,13,14,1,10] [9,0,4,6,8,2] 0 1)
noncomputable def l275 : Cert := (.leaf [3,11,12,5,7,8,1,10] [9,0,4,6,13] 0 1)
noncomputable def l276 : Cert := (.leaf [3,11,12,5,7,8,1,10] [9,0,4,6,14] 0 0)
noncomputable def l277 : Cert := (.leaf [3,0,4,6,2] [9,1,10,5,7,8] 1 1)
noncomputable def l279 : Cert := (.leaf [3,0,4,6,13] [9,1,10,5,7,8] 1 1)
noncomputable def l280 : Cert := (.leaf [3,11,2,8] [9,0,4,5,6,7,14] 2 0)
noncomputable def l284 : Cert := (.leaf [3,11,2,13,8] [9,0,4,5,6,7,14] 2 0)
noncomputable def l288 : Cert := (.leaf [3,11,12,5,7,14,1,10] [9,0,4,6,8,2] 0 1)
noncomputable def l292 : Cert := (.leaf [3,0,1] [9,10,2,13,14] 1 0)
noncomputable def l293 : Cert := (.leaf [3,0,1] [9,10,2,13,14] 0 0)
noncomputable def l294 : Cert := (.leaf [3,0,1,4] [9,10,2,13,14] 2 0)
noncomputable def l295 : Cert := (.leaf [3,0,1,5,6] [9,10,2,13,14] 2 0)
noncomputable def l296 : Cert := (.leaf [3,0,1,11,12] [9,10,2,13,14] 1 0)
noncomputable def l297 : Cert := (.leaf [3,0,1,12] [9,10,2,13,14] 1 0)
noncomputable def l300 : Cert := (.leaf [3,11,2,1] [9,0,4,5,6,7,8,14] 2 0)
noncomputable def l301 : Cert := (.leaf [3,11,2] [9,0,4,5,6,7,8,14] 0 0)
noncomputable def l302 : Cert := (.leaf [3,11,2,10] [9,0,4,5,6,7,8,14] 2 0)
noncomputable def l303 : Cert := (.leaf [3,11,2] [9,0,4,5,6,7,8,14] 1 0)
noncomputable def l304 : Cert := (.leaf [3,11,2,12] [9,0,4,5,6,7,8,14] 2 0)
noncomputable def l305 : Cert := (.leaf [3,11,2,13,1] [9,0,4,5,6,7,8,14] 2 0)
noncomputable def l306 : Cert := (.leaf [3,11,2,13] [9,0,4,5,6,7,8,14] 2 0)
noncomputable def l307 : Cert := (.leaf [3,11,2,13] [9,0,4,5,6,7,8,14] 0 0)
noncomputable def l308 : Cert := (.leaf [3,11,2,13,10] [9,0,4,5,6,7,8,14] 2 0)
noncomputable def l309 : Cert := (.leaf [3,11,2,13] [9,0,4,5,6,7,8,14] 1 0)
noncomputable def l310 : Cert := (.leaf [3,11,2,13,12] [9,0,4,5,6,7,8,14] 2 0)
noncomputable def l332 : Cert := (.leaf [3,11,2,13,5] [9,0,4,6,7,8,14] 2 0)
noncomputable def l334 : Cert := (.leaf [3,11,2,13,6,1] [9,0,4,5,7,8,14] 2 0)
noncomputable def l335 : Cert := (.leaf [3,0,4,5,6,7,8,14] [9,1,2,13] 1 0)
noncomputable def l336 : Cert := (.leaf [3,0,4,5,6,7,8,14,10] [9,1,2,13] 1 0)
noncomputable def l337 : Cert := (.leaf [3,0,4,5,6,7,8,14] [9,1,2,13] 2 0)
noncomputable def l338 : Cert := (.leaf [3,0,14,10] [9,1,2,13] 0 0)
noncomputable def l348 : Cert := (.leaf [3,0,4,6,14,10] [9,1,2,13] 0 0)
noncomputable def l349 : Cert := (.leaf [3,11,2,13,4,1] [9,0,5,6,7,8,14] 2 0)
noncomputable def l350 : Cert := (.leaf [3,11,2,13,4,1] [9,0,6,7,8,14] 2 0)
noncomputable def l351 : Cert := (.leaf [3,0,4,5,6,7,8,14] [9,1,2,13] 3 0)
noncomputable def l352 : Cert := (.leaf [3,0,4,14,6,7,8] [9,1,2,13] 3 0)
noncomputable def l353 : Cert := (.leaf [3,0,4,14,10] [9,1,2,13] 0 0)
noncomputable def l354 : Cert := (.leaf [3,0,4,5,6,7,13] [9,1,2] 1 0)
noncomputable def l355 : Cert := (.leaf [3,11,2,14,1] [9,0,4,5,6,7,13] 2 1)
noncomputable def l365 : Cert := (.leaf [3,0,6,7,13] [9,1,2,4] 1 1)
noncomputable def d26 : Cert := (.split 0 2 l99 (.split 0 3 l0 (.split 0 5 l100 (.split 0 6 l101 (.split 0 7 l102 (.split 0 8 l103 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d46 : Cert := (.split 6 0 l31 (.split 6 2 (.leaf [3,11,12,5,7,1,10] [9,0,4,6,2] 0 1) (.split 6 3 l32 (.split 6 4 l33 (.split 6 5 l34 (.split 6 8 l161 (.split 6 9 l35 (.split 6 10 l36 (.split 6 11 l37 (.split 6 12 l38 (.split 6 13 (.leaf [3,11,12,5,7,1,10] [9,0,4,6,13] 0 1) (.split 6 14 (.leaf [3,11,12,5,7,1,10] [9,0,4,6,14] 0 0) (.dead 6)))))))))))))
noncomputable def d54 : Cert := (.split 5 0 l24 (.split 5 1 l155 (.split 5 3 l25 (.split 5 4 l26 (.split 5 7 d46 (.split 5 8 l156 (.split 5 9 l27 (.split 5 10 l28 (.split 5 11 l29 (.split 5 12 l30 (.split 5 13 l157 (.split 5 14 l158 (.dead 5)))))))))))))
noncomputable def d63 : Cert := (.split 4 0 l18 (.split 4 2 l130 (.split 4 3 l19 (.split 4 6 d54 (.split 4 7 l131 (.split 4 8 l132 (.split 4 9 l20 (.split 4 10 l21 (.split 4 11 l22 (.split 4 12 l23 (.split 4 13 l133 (.split 4 14 l134 (.dead 4)))))))))))))
noncomputable def d79 : Cert := (.split 2 1 l92 (.split 2 3 l93 (.split 2 4 l168 (.split 2 5 l169 (.split 2 6 l170 (.split 2 7 l171 (.split 2 8 (.leaf [3,11,2,8] [9,0,1,10] 2 1) (.split 2 9 l94 (.split 2 10 l95 (.split 2 11 l96 (.split 2 12 l97 (.split 2 14 l98 (.dead 2)))))))))))))
noncomputable def d104 : Cert := (.split 2 1 l92 (.split 2 3 l93 (.split 2 4 l219 (.split 2 5 l198 (.split 2 6 l199 (.split 2 7 l200 (.split 2 8 (.leaf [3,11,2,8] [9,1,10,4] 2 1) (.split 2 9 l94 (.split 2 10 l95 (.split 2 11 l96 (.split 2 12 l97 (.split 2 14 l98 (.dead 2)))))))))))))
noncomputable def d105 : Cert := (.split 0 2 l192 (.split 0 3 l0 (.split 0 5 l193 (.split 0 6 l194 (.split 0 7 l195 (.split 0 8 l196 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l197 (.split 0 14 d104 (.dead 0)))))))))))))
noncomputable def d127 : Cert := (.split 0 2 l228 (.split 0 3 l0 (.split 0 5 (.leaf [3,11,2,4,1] [9,0,5,7,8,13] 2 1) (.split 0 6 l259 (.split 0 7 l229 (.split 0 8 l230 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l231 (.split 0 14 l219 (.dead 0)))))))))))))
noncomputable def d137 : Cert := (.split 2 1 l92 (.split 2 3 l93 (.split 2 4 d127 (.split 2 5 l154 (.split 2 6 l159 (.split 2 7 l232 (.split 2 8 l233 (.split 2 9 l94 (.split 2 10 l95 (.split 2 11 l96 (.split 2 12 l97 (.split 2 14 l98 (.dead 2)))))))))))))
noncomputable def d145 : Cert := (.split 5 0 l24 (.split 5 1 l251 (.split 5 3 l25 (.split 5 4 l26 (.split 5 7 d137 (.split 5 8 l252 (.split 5 9 l27 (.split 5 10 l28 (.split 5 11 l29 (.split 5 12 l30 (.split 5 13 l253 (.split 5 14 l254 (.dead 5)))))))))))))
noncomputable def d167 : Cert := (.split 0 2 l228 (.split 0 3 l0 (.split 0 5 l271 (.split 0 6 l259 (.split 0 7 l229 (.split 0 8 l230 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l231 (.split 0 14 l219 (.dead 0)))))))))))))
noncomputable def d177 : Cert := (.split 2 1 l92 (.split 2 3 l93 (.split 2 4 d167 (.split 2 5 l261 (.split 2 6 l262 (.split 2 7 l232 (.split 2 8 l233 (.split 2 9 l94 (.split 2 10 l95 (.split 2 11 l96 (.split 2 12 l97 (.split 2 14 l98 (.dead 2)))))))))))))
noncomputable def d178 : Cert := (.split 4 0 l18 (.split 4 2 l234 (.split 4 3 l19 (.split 4 6 d145 (.split 4 7 l235 (.split 4 8 l236 (.split 4 9 l20 (.split 4 10 l21 (.split 4 11 l22 (.split 4 12 l23 (.split 4 13 l237 (.split 4 14 d177 (.dead 4)))))))))))))
noncomputable def d187 : Cert := (.split 10 0 d79 (.split 10 1 l68 (.split 10 4 d105 (.split 10 5 d178 (.split 10 6 l69 (.split 10 7 l70 (.split 10 8 l71 (.split 10 9 l72 (.split 10 11 l166 (.split 10 12 l167 (.split 10 13 l73 (.split 10 14 l74 (.dead 10)))))))))))))
noncomputable def d192 : Cert := (.split 12 1 l83 (.split 12 3 l84 (.split 12 4 d26 (.split 12 5 d63 (.split 12 6 l85 (.split 12 7 l86 (.split 12 8 l87 (.split 12 9 d187 (.split 12 10 l88 (.split 12 11 l89 (.split 12 13 l90 (.split 12 14 l91 (.dead 12)))))))))))))
noncomputable def d215 : Cert := (.split 0 2 l99 (.split 0 3 l0 (.split 0 5 l100 (.split 0 6 l101 (.split 0 7 l102 (.split 0 8 l103 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d235 : Cert := (.split 6 0 l31 (.split 6 2 l273 (.split 6 3 l32 (.split 6 4 l33 (.split 6 5 l34 (.split 6 8 l274 (.split 6 9 l35 (.split 6 10 l36 (.split 6 11 l37 (.split 6 12 l38 (.split 6 13 l275 (.split 6 14 l276 (.dead 6)))))))))))))
noncomputable def d243 : Cert := (.split 5 0 l24 (.split 5 1 l155 (.split 5 3 l25 (.split 5 4 l26 (.split 5 7 d235 (.split 5 8 l156 (.split 5 9 l27 (.split 5 10 l28 (.split 5 11 l29 (.split 5 12 l30 (.split 5 13 l157 (.split 5 14 l158 (.dead 5)))))))))))))
noncomputable def d252 : Cert := (.split 4 0 l18 (.split 4 2 l130 (.split 4 3 l19 (.split 4 6 d243 (.split 4 7 l131 (.split 4 8 l132 (.split 4 9 l20 (.split 4 10 l21 (.split 4 11 l22 (.split 4 12 l23 (.split 4 13 l133 (.split 4 14 l134 (.dead 4)))))))))))))
noncomputable def d268 : Cert := (.split 2 1 l92 (.split 2 3 l93 (.split 2 4 l168 (.split 2 5 l169 (.split 2 6 l170 (.split 2 7 l171 (.split 2 8 l272 (.split 2 9 l94 (.split 2 10 l95 (.split 2 11 l96 (.split 2 12 l97 (.split 2 14 l98 (.dead 2)))))))))))))
noncomputable def d293 : Cert := (.split 2 1 l92 (.split 2 3 l93 (.split 2 4 l219 (.split 2 5 l198 (.split 2 6 l199 (.split 2 7 l200 (.split 2 8 l272 (.split 2 9 l94 (.split 2 10 l95 (.split 2 11 l96 (.split 2 12 l97 (.split 2 14 l98 (.dead 2)))))))))))))
noncomputable def d294 : Cert := (.split 0 2 l192 (.split 0 3 l0 (.split 0 5 l193 (.split 0 6 l194 (.split 0 7 l195 (.split 0 8 l196 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l197 (.split 0 14 d293 (.dead 0)))))))))))))
noncomputable def d316 : Cert := (.split 0 2 l228 (.split 0 3 l0 (.split 0 5 l271 (.split 0 6 l259 (.split 0 7 l229 (.split 0 8 l230 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l231 (.split 0 14 l219 (.dead 0)))))))))))))
noncomputable def d326 : Cert := (.split 2 1 l92 (.split 2 3 l93 (.split 2 4 d316 (.split 2 5 l154 (.split 2 6 l159 (.split 2 7 l232 (.split 2 8 l272 (.split 2 9 l94 (.split 2 10 l95 (.split 2 11 l96 (.split 2 12 l97 (.split 2 14 l98 (.dead 2)))))))))))))
noncomputable def d334 : Cert := (.split 5 0 l24 (.split 5 1 l251 (.split 5 3 l25 (.split 5 4 l26 (.split 5 7 d326 (.split 5 8 l252 (.split 5 9 l27 (.split 5 10 l28 (.split 5 11 l29 (.split 5 12 l30 (.split 5 13 l253 (.split 5 14 l254 (.dead 5)))))))))))))
noncomputable def d356 : Cert := (.split 0 2 l228 (.split 0 3 l0 (.split 0 5 l271 (.split 0 6 l259 (.split 0 7 l229 (.split 0 8 l230 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l231 (.split 0 14 l219 (.dead 0)))))))))))))
noncomputable def d366 : Cert := (.split 2 1 l92 (.split 2 3 l93 (.split 2 4 d356 (.split 2 5 l261 (.split 2 6 l262 (.split 2 7 l232 (.split 2 8 l272 (.split 2 9 l94 (.split 2 10 l95 (.split 2 11 l96 (.split 2 12 l97 (.split 2 14 l98 (.dead 2)))))))))))))
noncomputable def d367 : Cert := (.split 4 0 l18 (.split 4 2 l234 (.split 4 3 l19 (.split 4 6 d334 (.split 4 7 l235 (.split 4 8 l236 (.split 4 9 l20 (.split 4 10 l21 (.split 4 11 l22 (.split 4 12 l23 (.split 4 13 l237 (.split 4 14 d366 (.dead 4)))))))))))))
noncomputable def d376 : Cert := (.split 10 0 d268 (.split 10 1 l68 (.split 10 4 d294 (.split 10 5 d367 (.split 10 6 l69 (.split 10 7 l70 (.split 10 8 l71 (.split 10 9 l72 (.split 10 11 l166 (.split 10 12 l167 (.split 10 13 l73 (.split 10 14 l74 (.dead 10)))))))))))))
noncomputable def d381 : Cert := (.split 12 1 l83 (.split 12 3 l84 (.split 12 4 d215 (.split 12 5 d252 (.split 12 6 l85 (.split 12 7 l86 (.split 12 8 l87 (.split 12 9 d376 (.split 12 10 l88 (.split 12 11 l89 (.split 12 13 l90 (.split 12 14 l91 (.dead 12)))))))))))))
noncomputable def d396 : Cert := (.split 0 2 l99 (.split 0 3 l0 (.split 0 5 l100 (.split 0 6 l101 (.split 0 7 l102 (.split 0 8 l103 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d416 : Cert := (.split 6 0 l31 (.split 6 2 l273 (.split 6 3 l32 (.split 6 4 l33 (.split 6 5 l34 (.split 6 8 l288 (.split 6 9 l35 (.split 6 10 l36 (.split 6 11 l37 (.split 6 12 l38 (.split 6 13 l275 (.split 6 14 l276 (.dead 6)))))))))))))
noncomputable def d424 : Cert := (.split 5 0 l24 (.split 5 1 l155 (.split 5 3 l25 (.split 5 4 l26 (.split 5 7 d416 (.split 5 8 l156 (.split 5 9 l27 (.split 5 10 l28 (.split 5 11 l29 (.split 5 12 l30 (.split 5 13 l157 (.split 5 14 l158 (.dead 5)))))))))))))
noncomputable def d433 : Cert := (.split 4 0 l18 (.split 4 2 l130 (.split 4 3 l19 (.split 4 6 d424 (.split 4 7 l131 (.split 4 8 l132 (.split 4 9 l20 (.split 4 10 l21 (.split 4 11 l22 (.split 4 12 l23 (.split 4 13 l133 (.split 4 14 l134 (.dead 4)))))))))))))
noncomputable def d449 : Cert := (.split 2 1 l92 (.split 2 3 l93 (.split 2 4 l168 (.split 2 5 l169 (.split 2 6 l170 (.split 2 7 l171 (.split 2 8 l280 (.split 2 9 l94 (.split 2 10 l95 (.split 2 11 l96 (.split 2 12 l97 (.split 2 14 l98 (.dead 2)))))))))))))
noncomputable def d474 : Cert := (.split 2 1 l92 (.split 2 3 l93 (.split 2 4 l219 (.split 2 5 l198 (.split 2 6 l199 (.split 2 7 l200 (.split 2 8 l280 (.split 2 9 l94 (.split 2 10 l95 (.split 2 11 l96 (.split 2 12 l97 (.split 2 14 l98 (.dead 2)))))))))))))
noncomputable def d475 : Cert := (.split 0 2 l192 (.split 0 3 l0 (.split 0 5 l193 (.split 0 6 l194 (.split 0 7 l195 (.split 0 8 l196 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l197 (.split 0 14 d474 (.dead 0)))))))))))))
noncomputable def d497 : Cert := (.split 0 2 l228 (.split 0 3 l0 (.split 0 5 l271 (.split 0 6 l259 (.split 0 7 l229 (.split 0 8 l230 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l231 (.split 0 14 l219 (.dead 0)))))))))))))
noncomputable def d507 : Cert := (.split 2 1 l92 (.split 2 3 l93 (.split 2 4 d497 (.split 2 5 l154 (.split 2 6 l159 (.split 2 7 l232 (.split 2 8 l280 (.split 2 9 l94 (.split 2 10 l95 (.split 2 11 l96 (.split 2 12 l97 (.split 2 14 l98 (.dead 2)))))))))))))
noncomputable def d515 : Cert := (.split 5 0 l24 (.split 5 1 l251 (.split 5 3 l25 (.split 5 4 l26 (.split 5 7 d507 (.split 5 8 l252 (.split 5 9 l27 (.split 5 10 l28 (.split 5 11 l29 (.split 5 12 l30 (.split 5 13 l253 (.split 5 14 l254 (.dead 5)))))))))))))
noncomputable def d537 : Cert := (.split 0 2 l228 (.split 0 3 l0 (.split 0 5 l271 (.split 0 6 l259 (.split 0 7 l229 (.split 0 8 l230 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l231 (.split 0 14 l219 (.dead 0)))))))))))))
noncomputable def d547 : Cert := (.split 2 1 l92 (.split 2 3 l93 (.split 2 4 d537 (.split 2 5 l261 (.split 2 6 l262 (.split 2 7 l232 (.split 2 8 l280 (.split 2 9 l94 (.split 2 10 l95 (.split 2 11 l96 (.split 2 12 l97 (.split 2 14 l98 (.dead 2)))))))))))))
noncomputable def d548 : Cert := (.split 4 0 l18 (.split 4 2 l234 (.split 4 3 l19 (.split 4 6 d515 (.split 4 7 l235 (.split 4 8 l236 (.split 4 9 l20 (.split 4 10 l21 (.split 4 11 l22 (.split 4 12 l23 (.split 4 13 l237 (.split 4 14 d547 (.dead 4)))))))))))))
noncomputable def d557 : Cert := (.split 10 0 d449 (.split 10 1 l68 (.split 10 4 d475 (.split 10 5 d548 (.split 10 6 l69 (.split 10 7 l70 (.split 10 8 l71 (.split 10 9 l72 (.split 10 11 l166 (.split 10 12 l167 (.split 10 13 l73 (.split 10 14 l74 (.dead 10)))))))))))))
noncomputable def d562 : Cert := (.split 12 1 l83 (.split 12 3 l84 (.split 12 4 d396 (.split 12 5 d433 (.split 12 6 l85 (.split 12 7 l86 (.split 12 8 l87 (.split 12 9 d557 (.split 12 10 l88 (.split 12 11 l89 (.split 12 13 l90 (.split 12 14 l91 (.dead 12)))))))))))))
noncomputable def d563 : Cert := (.split 7 0 l39 (.split 7 1 d192 (.split 7 3 l40 (.split 7 4 l41 (.split 7 5 l42 (.split 7 6 l43 (.split 7 9 l44 (.split 7 10 l45 (.split 7 11 l46 (.split 7 12 l47 (.split 7 13 d381 (.split 7 14 d562 (.dead 7)))))))))))))
noncomputable def d581 : Cert := (.split 1 0 l292 (.split 1 3 l293 (.split 1 4 l294 (.split 1 5 l295 (.split 1 6 l5 (.split 1 7 l6 (.split 1 8 l7 (.split 1 9 l8 (.split 1 11 l296 (.split 1 12 l297 (.split 1 13 l9 (.split 1 14 l10 (.dead 1)))))))))))))
noncomputable def d586 : Cert := (.split 9 2 l58 (.split 9 3 d563 (.split 9 4 l59 (.split 9 5 l60 (.split 9 6 l61 (.split 9 7 l62 (.split 9 8 l63 (.split 9 10 d581 (.split 9 11 l64 (.split 9 12 l65 (.split 9 13 l66 (.split 9 14 l67 (.dead 9)))))))))))))
noncomputable def d603 : Cert := (.split 0 2 l99 (.split 0 3 l0 (.split 0 5 l100 (.split 0 6 l101 (.split 0 7 l102 (.split 0 8 l103 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d623 : Cert := (.split 6 0 l31 (.split 6 2 l273 (.split 6 3 l32 (.split 6 4 l33 (.split 6 5 l34 (.split 6 8 l161 (.split 6 9 l35 (.split 6 10 l36 (.split 6 11 l37 (.split 6 12 l38 (.split 6 13 l275 (.split 6 14 l276 (.dead 6)))))))))))))
noncomputable def d631 : Cert := (.split 5 0 l24 (.split 5 1 l155 (.split 5 3 l25 (.split 5 4 l26 (.split 5 7 d623 (.split 5 8 l156 (.split 5 9 l27 (.split 5 10 l28 (.split 5 11 l29 (.split 5 12 l30 (.split 5 13 l157 (.split 5 14 l158 (.dead 5)))))))))))))
noncomputable def d640 : Cert := (.split 4 0 l18 (.split 4 2 l130 (.split 4 3 l19 (.split 4 6 d631 (.split 4 7 l131 (.split 4 8 l132 (.split 4 9 l20 (.split 4 10 l21 (.split 4 11 l22 (.split 4 12 l23 (.split 4 13 l133 (.split 4 14 l134 (.dead 4)))))))))))))
noncomputable def d664 : Cert := (.split 14 0 l335 (.split 14 2 l182 (.split 14 3 l183 (.split 14 4 (.leaf [3,11,2,13,14,4,5] [9,0,1,10] 2 1) (.split 14 5 (.leaf [3,11,2,13,14,5] [9,0,1,10] 2 1) (.split 14 6 l186 (.split 14 7 l187 (.split 14 8 l188 (.split 14 10 l336 (.split 14 11 l189 (.split 14 12 l190 (.split 14 13 l191 (.dead 14)))))))))))))
noncomputable def d668 : Cert := (.split 13 1 l305 (.split 13 2 l306 (.split 13 3 l307 (.split 13 4 l175 (.split 13 5 l176 (.split 13 6 l177 (.split 13 7 l178 (.split 13 8 (.leaf [3,11,2,13,8] [9,0,1,10] 2 1) (.split 13 9 d664 (.split 13 10 l308 (.split 13 11 l309 (.split 13 12 l310 (.dead 13)))))))))))))
noncomputable def d701 : Cert := (.split 14 0 l335 (.split 14 2 l210 (.split 14 3 l211 (.split 14 4 l337 (.split 14 5 (.leaf [3,11,2,13,14,5] [9,1,10,4] 2 1) (.split 14 6 l213 (.split 14 7 l214 (.split 14 8 l215 (.split 14 10 l338 (.split 14 11 l216 (.split 14 12 l217 (.split 14 13 l218 (.dead 14)))))))))))))
noncomputable def d705 : Cert := (.split 13 1 l305 (.split 13 2 l306 (.split 13 3 l307 (.split 13 4 l225 (.split 13 5 l204 (.split 13 6 l205 (.split 13 7 l206 (.split 13 8 (.leaf [3,11,2,13,8] [9,1,10,4] 2 1) (.split 13 9 d701 (.split 13 10 l308 (.split 13 11 l309 (.split 13 12 l310 (.dead 13)))))))))))))
noncomputable def d706 : Cert := (.split 0 2 l192 (.split 0 3 l0 (.split 0 5 l193 (.split 0 6 l194 (.split 0 7 l195 (.split 0 8 l196 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l197 (.split 0 14 d705 (.dead 0)))))))))))))
noncomputable def d740 : Cert := (.split 0 2 l228 (.split 0 3 l0 (.split 0 5 (.leaf [3,11,2,13,4,1] [9,0,5,6,14] 2 0) (.split 0 6 (.leaf [3,11,2,13,4,1] [9,0,6,14] 2 0) (.split 0 7 l229 (.split 0 8 l230 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l231 (.split 0 14 l225 (.dead 0)))))))))))))
noncomputable def d757 : Cert := (.split 14 0 (.leaf [3,0,4,6,14] [9,1,10,5,7] 1 1) (.split 14 2 l244 (.split 14 3 l245 (.split 14 4 (.leaf [3,0,4,6,14] [9,1,10,5,7] 2 1) (.split 14 5 (.leaf [3,0,4,5,6,14] [9,1,2,13] 3 0) (.split 14 6 (.leaf [3,0,4,6,14] [9,1,10,5,7] 3 1) (.split 14 7 l246 (.split 14 8 l247 (.split 14 10 l348 (.split 14 11 l248 (.split 14 12 l249 (.split 14 13 l250 (.dead 14)))))))))))))
noncomputable def d761 : Cert := (.split 13 1 l305 (.split 13 2 l306 (.split 13 3 l307 (.split 13 4 d740 (.split 13 5 l332 (.split 13 6 l334 (.split 13 7 l240 (.split 13 8 l241 (.split 13 9 d757 (.split 13 10 l308 (.split 13 11 l309 (.split 13 12 l310 (.dead 13)))))))))))))
noncomputable def d762 : Cert := (.split 6 0 l31 (.split 6 2 l277 (.split 6 3 l32 (.split 6 4 l33 (.split 6 5 l34 (.split 6 8 (.leaf [3,0,4,6,8,2] [9,1,10,5,7] 1 1) (.split 6 9 l35 (.split 6 10 l36 (.split 6 11 l37 (.split 6 12 l38 (.split 6 13 l279 (.split 6 14 d761 (.dead 6)))))))))))))
noncomputable def d770 : Cert := (.split 5 0 l24 (.split 5 1 l251 (.split 5 3 l25 (.split 5 4 l26 (.split 5 7 d762 (.split 5 8 l252 (.split 5 9 l27 (.split 5 10 l28 (.split 5 11 l29 (.split 5 12 l30 (.split 5 13 l253 (.split 5 14 l254 (.dead 5)))))))))))))
noncomputable def d793 : Cert := (.split 0 2 l228 (.split 0 3 l0 (.split 0 5 l349 (.split 0 6 l350 (.split 0 7 l229 (.split 0 8 l230 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l231 (.split 0 14 l225 (.dead 0)))))))))))))
noncomputable def d810 : Cert := (.split 14 0 l335 (.split 14 2 l244 (.split 14 3 l245 (.split 14 4 l337 (.split 14 5 l351 (.split 14 6 l352 (.split 14 7 l246 (.split 14 8 l247 (.split 14 10 l353 (.split 14 11 l248 (.split 14 12 l249 (.split 14 13 l250 (.dead 14)))))))))))))
noncomputable def d814 : Cert := (.split 13 1 l305 (.split 13 2 l306 (.split 13 3 l307 (.split 13 4 d793 (.split 13 5 l266 (.split 13 6 l267 (.split 13 7 l240 (.split 13 8 l241 (.split 13 9 d810 (.split 13 10 l308 (.split 13 11 l309 (.split 13 12 l310 (.dead 13)))))))))))))
noncomputable def d815 : Cert := (.split 4 0 l18 (.split 4 2 l234 (.split 4 3 l19 (.split 4 6 d770 (.split 4 7 l235 (.split 4 8 l236 (.split 4 9 l20 (.split 4 10 l21 (.split 4 11 l22 (.split 4 12 l23 (.split 4 13 l237 (.split 4 14 d814 (.dead 4)))))))))))))
noncomputable def d824 : Cert := (.split 10 0 d668 (.split 10 1 l68 (.split 10 4 d706 (.split 10 5 d815 (.split 10 6 l69 (.split 10 7 l70 (.split 10 8 l71 (.split 10 9 l72 (.split 10 11 l166 (.split 10 12 l167 (.split 10 13 l73 (.split 10 14 l74 (.dead 10)))))))))))))
noncomputable def d829 : Cert := (.split 12 1 l83 (.split 12 3 l84 (.split 12 4 d603 (.split 12 5 d640 (.split 12 6 l85 (.split 12 7 l86 (.split 12 8 l87 (.split 12 9 d824 (.split 12 10 l88 (.split 12 11 l89 (.split 12 13 l90 (.split 12 14 l91 (.dead 12)))))))))))))
noncomputable def d852 : Cert := (.split 0 2 l99 (.split 0 3 l0 (.split 0 5 l100 (.split 0 6 l101 (.split 0 7 l102 (.split 0 8 l103 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d872 : Cert := (.split 6 0 l31 (.split 6 2 l273 (.split 6 3 l32 (.split 6 4 l33 (.split 6 5 l34 (.split 6 8 l274 (.split 6 9 l35 (.split 6 10 l36 (.split 6 11 l37 (.split 6 12 l38 (.split 6 13 l275 (.split 6 14 l276 (.dead 6)))))))))))))
noncomputable def d880 : Cert := (.split 5 0 l24 (.split 5 1 l155 (.split 5 3 l25 (.split 5 4 l26 (.split 5 7 d872 (.split 5 8 l156 (.split 5 9 l27 (.split 5 10 l28 (.split 5 11 l29 (.split 5 12 l30 (.split 5 13 l157 (.split 5 14 l158 (.dead 5)))))))))))))
noncomputable def d889 : Cert := (.split 4 0 l18 (.split 4 2 l130 (.split 4 3 l19 (.split 4 6 d880 (.split 4 7 l131 (.split 4 8 l132 (.split 4 9 l20 (.split 4 10 l21 (.split 4 11 l22 (.split 4 12 l23 (.split 4 13 l133 (.split 4 14 l134 (.dead 4)))))))))))))
noncomputable def d905 : Cert := (.split 2 1 l300 (.split 2 3 l301 (.split 2 4 l168 (.split 2 5 l169 (.split 2 6 l170 (.split 2 7 l171 (.split 2 8 l272 (.split 2 9 l354 (.split 2 10 l302 (.split 2 11 l303 (.split 2 12 l304 (.split 2 14 l355 (.dead 2)))))))))))))
noncomputable def d930 : Cert := (.split 2 1 l300 (.split 2 3 l301 (.split 2 4 l219 (.split 2 5 l198 (.split 2 6 l199 (.split 2 7 l200 (.split 2 8 l272 (.split 2 9 l354 (.split 2 10 l302 (.split 2 11 l303 (.split 2 12 l304 (.split 2 14 l355 (.dead 2)))))))))))))
noncomputable def d931 : Cert := (.split 0 2 l192 (.split 0 3 l0 (.split 0 5 l193 (.split 0 6 l194 (.split 0 7 l195 (.split 0 8 l196 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l197 (.split 0 14 d930 (.dead 0)))))))))))))
noncomputable def d953 : Cert := (.split 0 2 l228 (.split 0 3 l0 (.split 0 5 (.leaf [3,0,5,7,13] [9,1,2,4] 1 1) (.split 0 6 l365 (.split 0 7 l229 (.split 0 8 l230 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l231 (.split 0 14 l219 (.dead 0)))))))))))))
noncomputable def d963 : Cert := (.split 2 1 l300 (.split 2 3 l301 (.split 2 4 d953 (.split 2 5 (.leaf [3,11,2,5] [9,0,4,6,7,8,14] 2 0) (.split 2 6 (.leaf [3,11,2,6,1] [9,0,4,5,7,8,14] 2 0) (.split 2 7 l232 (.split 2 8 l272 (.split 2 9 l354 (.split 2 10 l302 (.split 2 11 l303 (.split 2 12 l304 (.split 2 14 l355 (.dead 2)))))))))))))
noncomputable def d971 : Cert := (.split 5 0 l24 (.split 5 1 l251 (.split 5 3 l25 (.split 5 4 l26 (.split 5 7 d963 (.split 5 8 l252 (.split 5 9 l27 (.split 5 10 l28 (.split 5 11 l29 (.split 5 12 l30 (.split 5 13 l253 (.split 5 14 l254 (.dead 5)))))))))))))
noncomputable def d993 : Cert := (.split 0 2 l228 (.split 0 3 l0 (.split 0 5 (.leaf [3,11,2,4,1] [9,0,5,6,7,13] 2 1) (.split 0 6 l365 (.split 0 7 l229 (.split 0 8 l230 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l231 (.split 0 14 l219 (.dead 0)))))))))))))
noncomputable def d1003 : Cert := (.split 2 1 l300 (.split 2 3 l301 (.split 2 4 d993 (.split 2 5 l261 (.split 2 6 l262 (.split 2 7 l232 (.split 2 8 l272 (.split 2 9 l354 (.split 2 10 l302 (.split 2 11 l303 (.split 2 12 l304 (.split 2 14 l355 (.dead 2)))))))))))))
noncomputable def d1004 : Cert := (.split 4 0 l18 (.split 4 2 l234 (.split 4 3 l19 (.split 4 6 d971 (.split 4 7 l235 (.split 4 8 l236 (.split 4 9 l20 (.split 4 10 l21 (.split 4 11 l22 (.split 4 12 l23 (.split 4 13 l237 (.split 4 14 d1003 (.dead 4)))))))))))))
noncomputable def d1013 : Cert := (.split 10 0 d905 (.split 10 1 l68 (.split 10 4 d931 (.split 10 5 d1004 (.split 10 6 l69 (.split 10 7 l70 (.split 10 8 l71 (.split 10 9 l72 (.split 10 11 l166 (.split 10 12 l167 (.split 10 13 l73 (.split 10 14 l74 (.dead 10)))))))))))))
noncomputable def d1018 : Cert := (.split 12 1 l83 (.split 12 3 l84 (.split 12 4 d852 (.split 12 5 d889 (.split 12 6 l85 (.split 12 7 l86 (.split 12 8 l87 (.split 12 9 d1013 (.split 12 10 l88 (.split 12 11 l89 (.split 12 13 l90 (.split 12 14 l91 (.dead 12)))))))))))))
noncomputable def d1033 : Cert := (.split 0 2 l99 (.split 0 3 l0 (.split 0 5 l100 (.split 0 6 l101 (.split 0 7 l102 (.split 0 8 l103 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l104 (.split 0 14 l105 (.dead 0)))))))))))))
noncomputable def d1053 : Cert := (.split 6 0 l31 (.split 6 2 l273 (.split 6 3 l32 (.split 6 4 l33 (.split 6 5 l34 (.split 6 8 l288 (.split 6 9 l35 (.split 6 10 l36 (.split 6 11 l37 (.split 6 12 l38 (.split 6 13 l275 (.split 6 14 l276 (.dead 6)))))))))))))
noncomputable def d1061 : Cert := (.split 5 0 l24 (.split 5 1 l155 (.split 5 3 l25 (.split 5 4 l26 (.split 5 7 d1053 (.split 5 8 l156 (.split 5 9 l27 (.split 5 10 l28 (.split 5 11 l29 (.split 5 12 l30 (.split 5 13 l157 (.split 5 14 l158 (.dead 5)))))))))))))
noncomputable def d1070 : Cert := (.split 4 0 l18 (.split 4 2 l130 (.split 4 3 l19 (.split 4 6 d1061 (.split 4 7 l131 (.split 4 8 l132 (.split 4 9 l20 (.split 4 10 l21 (.split 4 11 l22 (.split 4 12 l23 (.split 4 13 l133 (.split 4 14 l134 (.dead 4)))))))))))))
noncomputable def d1094 : Cert := (.split 14 0 l335 (.split 14 2 l182 (.split 14 3 l183 (.split 14 4 l337 (.split 14 5 l351 (.split 14 6 l186 (.split 14 7 l187 (.split 14 8 l188 (.split 14 10 l336 (.split 14 11 l189 (.split 14 12 l190 (.split 14 13 l191 (.dead 14)))))))))))))
noncomputable def d1098 : Cert := (.split 13 1 l305 (.split 13 2 l306 (.split 13 3 l307 (.split 13 4 l175 (.split 13 5 l176 (.split 13 6 l177 (.split 13 7 l178 (.split 13 8 l284 (.split 13 9 d1094 (.split 13 10 l308 (.split 13 11 l309 (.split 13 12 l310 (.dead 13)))))))))))))
noncomputable def d1131 : Cert := (.split 14 0 l335 (.split 14 2 l210 (.split 14 3 l211 (.split 14 4 l337 (.split 14 5 l351 (.split 14 6 l213 (.split 14 7 l214 (.split 14 8 l215 (.split 14 10 l338 (.split 14 11 l216 (.split 14 12 l217 (.split 14 13 l218 (.dead 14)))))))))))))
noncomputable def d1135 : Cert := (.split 13 1 l305 (.split 13 2 l306 (.split 13 3 l307 (.split 13 4 l225 (.split 13 5 l204 (.split 13 6 l205 (.split 13 7 l206 (.split 13 8 l284 (.split 13 9 d1131 (.split 13 10 l308 (.split 13 11 l309 (.split 13 12 l310 (.dead 13)))))))))))))
noncomputable def d1136 : Cert := (.split 0 2 l192 (.split 0 3 l0 (.split 0 5 l193 (.split 0 6 l194 (.split 0 7 l195 (.split 0 8 l196 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l197 (.split 0 14 d1135 (.dead 0)))))))))))))
noncomputable def d1170 : Cert := (.split 0 2 l228 (.split 0 3 l0 (.split 0 5 l349 (.split 0 6 l350 (.split 0 7 l229 (.split 0 8 l230 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l231 (.split 0 14 l225 (.dead 0)))))))))))))
noncomputable def d1187 : Cert := (.split 14 0 (.leaf [3,0,4,6,14] [9,1,10,5,7,8] 1 1) (.split 14 2 l244 (.split 14 3 l245 (.split 14 4 (.leaf [3,0,4,6,14] [9,1,10,5,7,8] 2 1) (.split 14 5 l351 (.split 14 6 (.leaf [3,0,4,6,14] [9,1,10,5,7,8] 3 1) (.split 14 7 l246 (.split 14 8 l247 (.split 14 10 l348 (.split 14 11 l248 (.split 14 12 l249 (.split 14 13 l250 (.dead 14)))))))))))))
noncomputable def d1191 : Cert := (.split 13 1 l305 (.split 13 2 l306 (.split 13 3 l307 (.split 13 4 d1170 (.split 13 5 l332 (.split 13 6 l334 (.split 13 7 l240 (.split 13 8 l284 (.split 13 9 d1187 (.split 13 10 l308 (.split 13 11 l309 (.split 13 12 l310 (.dead 13)))))))))))))
noncomputable def d1192 : Cert := (.split 6 0 l31 (.split 6 2 l277 (.split 6 3 l32 (.split 6 4 l33 (.split 6 5 l34 (.split 6 8 (.leaf [3,0,4,6,8,2] [9,1,10,5,7,14] 1 1) (.split 6 9 l35 (.split 6 10 l36 (.split 6 11 l37 (.split 6 12 l38 (.split 6 13 l279 (.split 6 14 d1191 (.dead 6)))))))))))))
noncomputable def d1200 : Cert := (.split 5 0 l24 (.split 5 1 l251 (.split 5 3 l25 (.split 5 4 l26 (.split 5 7 d1192 (.split 5 8 l252 (.split 5 9 l27 (.split 5 10 l28 (.split 5 11 l29 (.split 5 12 l30 (.split 5 13 l253 (.split 5 14 l254 (.dead 5)))))))))))))
noncomputable def d1223 : Cert := (.split 0 2 l228 (.split 0 3 l0 (.split 0 5 l349 (.split 0 6 l350 (.split 0 7 l229 (.split 0 8 l230 (.split 0 9 l1 (.split 0 10 l2 (.split 0 11 l3 (.split 0 12 l4 (.split 0 13 l231 (.split 0 14 l225 (.dead 0)))))))))))))
noncomputable def d1240 : Cert := (.split 14 0 l335 (.split 14 2 l244 (.split 14 3 l245 (.split 14 4 l337 (.split 14 5 l351 (.split 14 6 l352 (.split 14 7 l246 (.split 14 8 l247 (.split 14 10 l353 (.split 14 11 l248 (.split 14 12 l249 (.split 14 13 l250 (.dead 14)))))))))))))
noncomputable def d1244 : Cert := (.split 13 1 l305 (.split 13 2 l306 (.split 13 3 l307 (.split 13 4 d1223 (.split 13 5 l266 (.split 13 6 l267 (.split 13 7 l240 (.split 13 8 l284 (.split 13 9 d1240 (.split 13 10 l308 (.split 13 11 l309 (.split 13 12 l310 (.dead 13)))))))))))))
noncomputable def d1245 : Cert := (.split 4 0 l18 (.split 4 2 l234 (.split 4 3 l19 (.split 4 6 d1200 (.split 4 7 l235 (.split 4 8 l236 (.split 4 9 l20 (.split 4 10 l21 (.split 4 11 l22 (.split 4 12 l23 (.split 4 13 l237 (.split 4 14 d1244 (.dead 4)))))))))))))
noncomputable def d1254 : Cert := (.split 10 0 d1098 (.split 10 1 l68 (.split 10 4 d1136 (.split 10 5 d1245 (.split 10 6 l69 (.split 10 7 l70 (.split 10 8 l71 (.split 10 9 l72 (.split 10 11 l166 (.split 10 12 l167 (.split 10 13 l73 (.split 10 14 l74 (.dead 10)))))))))))))
noncomputable def d1259 : Cert := (.split 12 1 l83 (.split 12 3 l84 (.split 12 4 d1033 (.split 12 5 d1070 (.split 12 6 l85 (.split 12 7 l86 (.split 12 8 l87 (.split 12 9 d1254 (.split 12 10 l88 (.split 12 11 l89 (.split 12 13 l90 (.split 12 14 l91 (.dead 12)))))))))))))
noncomputable def d1260 : Cert := (.split 7 0 l39 (.split 7 1 d829 (.split 7 3 l40 (.split 7 4 l41 (.split 7 5 l42 (.split 7 6 l43 (.split 7 9 l44 (.split 7 10 l45 (.split 7 11 l46 (.split 7 12 l47 (.split 7 13 d1018 (.split 7 14 d1259 (.dead 7)))))))))))))
noncomputable def d1278 : Cert := (.split 1 0 l292 (.split 1 3 l293 (.split 1 4 l294 (.split 1 5 l295 (.split 1 6 l5 (.split 1 7 l6 (.split 1 8 l7 (.split 1 9 l8 (.split 1 11 l296 (.split 1 12 l297 (.split 1 13 l9 (.split 1 14 l10 (.dead 1)))))))))))))
noncomputable def d1283 : Cert := (.split 9 2 l58 (.split 9 3 d1260 (.split 9 4 l59 (.split 9 5 l60 (.split 9 6 l61 (.split 9 7 l62 (.split 9 8 l63 (.split 9 10 d1278 (.split 9 11 l64 (.split 9 12 l65 (.split 9 13 l66 (.split 9 14 l67 (.dead 9)))))))))))))
noncomputable def d1284 : Cert := (.split 8 0 (.leaf [3,11,2,13,14,1] [9,0,4,5,6,7,8] 2 1) (.split 8 3 (.leaf [3,0,4,5,6,7,8] [9,1,2,13,14] 0 1) (.split 8 4 (.leaf [3,11,2,13,14,1] [9,0,4,5,6,7,8] 2 2) (.split 8 5 (.leaf [3,11,2,13,14,1] [9,0,4,5,6,7,8] 2 3) (.split 8 6 (.leaf [3,11,2,13,14,1] [9,0,4,5,6,7,8] 2 4) (.split 8 7 (.leaf [3,11,2,13,14,1] [9,0,4,5,6,7,8] 2 5) (.split 8 9 (.leaf [3,11,2,13,14,1] [9,0,4,5,6,7,8] 2 0) (.split 8 10 (.leaf [3,0,4,5,6,7,8,10] [9,1,2,13,14] 0 1) (.split 8 11 (.leaf [3,0,4,5,6,7,8,11,12] [9,1,2,13,14] 1 1) (.split 8 12 (.leaf [3,11,2,13,14,1] [9,0,4,5,6,7,8,12] 2 1) (.split 8 13 d586 (.split 8 14 d1283 (.dead 8)))))))))))))
noncomputable def cert : Cert := d1284

set_option maxRecDepth 100000 in
theorem ok : chkTop 15 NN 3 9 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30002_aux

theorem PEqualNP.Outside.L_lib_30002 : let N : List (List ℕ) := [[1, 4], [2, 10], [0, 13], [0, 11], [1, 5], [2, 6], [1, 7], [2, 8], [1, 2], [0, 1], [2, 3], [2, 12], [0, 2], [0, 14], [1, 9]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30002_aux.sound 15 PEqualNP.Outside.L_lib_30002_aux.NN 3 9 PEqualNP.Outside.L_lib_30002_aux.arcs PEqualNP.Outside.L_lib_30002_aux.cert (by decide) PEqualNP.Outside.L_lib_30002_aux.ok
