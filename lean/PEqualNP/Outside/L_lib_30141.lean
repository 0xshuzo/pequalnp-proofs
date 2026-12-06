import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30141_aux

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

def NN : List (List ℕ) := [[7, 8], [6, 10], [1, 9], [4, 12], [0, 5], [0, 2], [3, 11], [1, 2, 8], [1, 2], [1, 6], [3, 6], [3, 4], [4, 5]]

def arcs : List ℕ := [7,8,38,42,65,73,100,108,128,133,160,162,195,203,225,226,232,257,258,289,294,323,326,355,356,388,389]

noncomputable def l4 : Cert := (.leaf [1,0,7] [6,3,4,5,2,9] 0 0)
noncomputable def l5 : Cert := (.leaf [1,4,0,7] [6,3,12,5,2,9] 0 0)
noncomputable def l6 : Cert := (.leaf [1,7] [6,3,4,5,2,9] 0 0)
noncomputable def l7 : Cert := (.leaf [1,8] [6,3,4,5,2,9] 0 0)
noncomputable def l8 : Cert := (.leaf [1,11,4,0,7] [6,3,12,5,2,9] 0 0)
noncomputable def l9 : Cert := (.leaf [1,10,3,0,7] [6,11,4,5,2,9] 0 0)
noncomputable def l10 : Cert := (.leaf [1,10,3] [6,11,4,5,2,9] 0 0)
noncomputable def l11 : Cert := (.leaf [1,10,3,7] [6,11,4,5,2,9] 0 0)
noncomputable def l12 : Cert := (.leaf [1,10,3,8] [6,11,4,5,2,9] 0 0)
noncomputable def l13 : Cert := (.leaf [1,10,3] [6,11,4,5,2,9] 1 0)
noncomputable def l14 : Cert := (.leaf [1,10,3,12,5,0,7] [6,11,4,2,9] 0 0)
noncomputable def l15 : Cert := (.leaf [1,10,3,12,5,2] [6,11,4] 0 0)
noncomputable def l16 : Cert := (.leaf [1,10,3,12,5,0,8] [6,11,4,7,2,9] 0 0)
noncomputable def l17 : Cert := (.leaf [1,10,3,12,5,0,7] [6,11,4,8,2,9] 0 0)
noncomputable def l18 : Cert := (.leaf [1,10,3,12,5,2] [6,11,4,9] 0 0)
noncomputable def l19 : Cert := (.leaf [1,10,3,12,5,2] [6,11,4] 0 1)
noncomputable def l20 : Cert := (.leaf [1,10,3,12,5] [6,11,4,0,7,2,9] 0 0)
noncomputable def l21 : Cert := (.leaf [1,10,3,12,5] [6,11,4,0,7,2,9] 2 0)
noncomputable def l22 : Cert := (.leaf [1,10,3,12,5,7] [6,11,4,0,8,2,9] 0 0)
noncomputable def l23 : Cert := (.leaf [1,10,3,12,5,8] [6,11,4,0,7,2,9] 0 0)
noncomputable def l24 : Cert := (.leaf [1,10,3,12,5] [6,11,4,0,7,2,9] 1 0)
noncomputable def l25 : Cert := (.leaf [1,10,3,12,5] [6,11,4,0,7,2,9] 3 0)
noncomputable def l38 : Cert := (.leaf [1,10,0,7] [6,3,4,5,2,9] 0 0)
noncomputable def l39 : Cert := (.leaf [1,10] [6,3,4,5,2,9] 0 0)
noncomputable def l40 : Cert := (.leaf [1,10,4,0,7] [6,3,12,5,2,9] 0 0)
noncomputable def l41 : Cert := (.leaf [1,10,7] [6,3,4,5,2,9] 0 0)
noncomputable def l42 : Cert := (.leaf [1,10,8] [6,3,4,5,2,9] 0 0)
noncomputable def l43 : Cert := (.leaf [1,10,11,4,0,7] [6,3,12,5,2,9] 0 0)
noncomputable def l51 : Cert := (.leaf [1,10,3,12,0,7] [6,11,4,5,2,9] 0 0)
noncomputable def l52 : Cert := (.leaf [1,10,3,12] [6,11,4,5,2,9] 0 0)
noncomputable def l53 : Cert := (.leaf [1,10,3,12] [6,11,4,5,2,9] 2 0)
noncomputable def l54 : Cert := (.leaf [1,10,3,12,7] [6,11,4,5,2,9] 0 0)
noncomputable def l55 : Cert := (.leaf [1,10,3,12,8] [6,11,4,5,2,9] 0 0)
noncomputable def l56 : Cert := (.leaf [1,10,3,12] [6,11,4,5,2,9] 1 0)
noncomputable def l65 : Cert := (.leaf [1,10,3,2] [6,11,4,5] 0 2)
noncomputable def l67 : Cert := (.leaf [1,10,2] [6,3,4,5] 0 2)
noncomputable def l69 : Cert := (.leaf [1,10,3,12,2] [6,11,4,5] 0 2)
noncomputable def l70 : Cert := (.leaf [1,10,3,12,9] [6,11,4,5] 0 2)
noncomputable def l77 : Cert := (.leaf [1,10,5,2] [6,3,12] 0 0)
noncomputable def l78 : Cert := (.leaf [1,10,5,2] [6,3,12,11] 0 1)
noncomputable def l80 : Cert := (.leaf [1,10,12,4] [6,3,5,2,9] 0 0)
noncomputable def l81 : Cert := (.leaf [1,10,12,4] [6,3] 0 0)
noncomputable def l82 : Cert := (.leaf [1,10,12,4] [6,3,11] 0 1)
noncomputable def l87 : Cert := (.leaf [1,10,3,2] [6,11,4,5] 0 0)
noncomputable def l89 : Cert := (.leaf [1,10,2] [6,3,4,5] 0 0)
noncomputable def l91 : Cert := (.leaf [1,10,3,12,2] [6,11,4,5] 0 0)
noncomputable def l92 : Cert := (.leaf [1,10,3,12,9] [6,11,4,5] 0 0)
noncomputable def l94 : Cert := (.leaf [1,2] [6,3,4,5,9] 0 0)
noncomputable def l95 : Cert := (.leaf [1,10,3,12,5,9] [6,11,4,0,7,2] 0 3)
noncomputable def l96 : Cert := (.leaf [1,10,3,12,5,9] [6,11,4,0,7,2] 0 2)
noncomputable def l97 : Cert := (.leaf [1,10,3,12,5,9] [6,11,4,0,7,2] 0 0)
noncomputable def l98 : Cert := (.leaf [1,10,3,12,5,9] [6,11,4,0,7,2] 0 4)
noncomputable def l99 : Cert := (.leaf [1,10,3,12,5,9] [6,11,4,0,8,2] 0 4)
noncomputable def l100 : Cert := (.leaf [1,10,3,12,5,9] [6,11,4,0,7,2] 0 1)
noncomputable def l101 : Cert := (.leaf [1,10,3,2] [6,11,4,5,9] 0 0)
noncomputable def l102 : Cert := (.leaf [1,10,2] [6,3,4,5,9] 0 0)
noncomputable def l103 : Cert := (.leaf [1,10,3,12,2] [6,11,4,5,9] 0 0)
noncomputable def l107 : Cert := (.leaf [1,10,5,2] [6,3,12,9] 0 0)
noncomputable def l111 : Cert := (.leaf [1,10,9] [6,3,4,5,2] 0 1)
noncomputable def l113 : Cert := (.leaf [1,10,9] [6,3,12,5,2] 0 2)
noncomputable def l119 : Cert := (.leaf [1,10,9] [6,3,12] 0 0)
noncomputable def l121 : Cert := (.leaf [1,3,12,5,9] [6,11,4,0,7,2,10] 0 0)
noncomputable def l123 : Cert := (.leaf [1,9] [6,3,4,5,2,10] 0 1)
noncomputable def l124 : Cert := (.leaf [1,12,5,9] [6,3,4,0,7,2,10] 0 1)
noncomputable def l126 : Cert := (.leaf [1,10,12,4] [6,3,9] 0 0)
noncomputable def l140 : Cert := (.leaf [1,10,3,11] [6,4,5,2,9] 0 0)
noncomputable def l142 : Cert := (.leaf [1,10,3,12,11] [6,4,5,2,9] 0 0)
noncomputable def d10 : Cert := (.split 4 1 (.leaf [1,10,3,4] [6,11,0,7,2,9] 0 0) (.split 4 2 l14 (.split 4 3 (.leaf [1,10,3,4] [6,11,0,7,2,9] 2 0) (.split 4 6 l15 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 (.leaf [1,10,3,4] [6,11,0,7,2,9] 1 0) (.split 4 11 l19 (.split 4 12 (.leaf [1,10,3,4,12] [6,11,0,7,2,9] 3 0) (.dead 4)))))))))))
noncomputable def d28 : Cert := (.split 12 0 l51 (.split 12 1 l52 (.split 12 2 l69 (.split 12 3 l53 (.split 12 6 l77 (.split 12 7 l54 (.split 12 8 l55 (.split 12 9 l70 (.split 12 10 l56 (.split 12 11 l78 (.dead 12)))))))))))
noncomputable def d43 : Cert := (.split 3 0 l9 (.split 3 1 l10 (.split 3 2 l65 (.split 3 5 l80 (.split 3 6 l81 (.split 3 7 l11 (.split 3 8 l12 (.split 3 9 (.leaf [1,10,3,9] [6,11,4,5] 0 2) (.split 3 10 l13 (.split 3 11 l82 (.dead 3)))))))))))
noncomputable def d44 : Cert := (.split 10 0 l38 (.split 10 1 l39 (.split 10 2 l67 (.split 10 4 l40 (.split 10 5 d28 (.split 10 7 l41 (.split 10 8 l42 (.split 10 9 (.leaf [1,10,9] [6,3,4,5] 0 2) (.split 10 11 l43 (.split 10 12 d43 (.dead 10)))))))))))
noncomputable def d59 : Cert := (.split 12 0 l51 (.split 12 1 l52 (.split 12 2 l91 (.split 12 3 l53 (.split 12 6 l77 (.split 12 7 l54 (.split 12 8 l55 (.split 12 9 l92 (.split 12 10 l56 (.split 12 11 l78 (.dead 12)))))))))))
noncomputable def d74 : Cert := (.split 3 0 l9 (.split 3 1 l10 (.split 3 2 l87 (.split 3 5 l80 (.split 3 6 l81 (.split 3 7 l11 (.split 3 8 l12 (.split 3 9 (.leaf [1,10,3,9] [6,11,4,5] 0 0) (.split 3 10 l13 (.split 3 11 l82 (.dead 3)))))))))))
noncomputable def d75 : Cert := (.split 10 0 l38 (.split 10 1 l39 (.split 10 2 l89 (.split 10 4 l40 (.split 10 5 d59 (.split 10 7 l41 (.split 10 8 l42 (.split 10 9 (.leaf [1,10,9] [6,3,4,5] 0 0) (.split 10 11 l43 (.split 10 12 d74 (.dead 10)))))))))))
noncomputable def d92 : Cert := (.split 12 0 l51 (.split 12 1 l52 (.split 12 2 l103 (.split 12 3 l53 (.split 12 6 l77 (.split 12 7 l54 (.split 12 8 l55 (.split 12 9 l107 (.split 12 10 l56 (.split 12 11 l78 (.dead 12)))))))))))
noncomputable def d112 : Cert := (.split 1 0 l4 (.split 1 2 l94 (.split 1 3 l121 (.split 1 4 l5 (.split 1 5 (.leaf [1,5,9] [6,3,4,0,7,2,10] 0 1) (.split 1 7 l6 (.split 1 8 l7 (.split 1 9 l123 (.split 1 11 l8 (.split 1 12 l124 (.dead 1)))))))))))
noncomputable def d115 : Cert := (.split 2 0 l95 (.split 2 3 l111 (.split 2 4 l96 (.split 2 5 (.leaf [1,10,9] [6,3,4,5,2] 0 3) (.split 2 6 l97 (.split 2 7 l98 (.split 2 8 l99 (.split 2 10 d112 (.split 2 11 l100 (.split 2 12 l113 (.dead 2)))))))))))
noncomputable def d127 : Cert := (.split 3 0 l9 (.split 3 1 l10 (.split 3 2 l101 (.split 3 5 l80 (.split 3 6 l81 (.split 3 7 l11 (.split 3 8 l12 (.split 3 9 l126 (.split 3 10 l13 (.split 3 11 l82 (.dead 3)))))))))))
noncomputable def d128 : Cert := (.split 10 0 l38 (.split 10 1 l39 (.split 10 2 l102 (.split 10 4 l40 (.split 10 5 d92 (.split 10 7 l41 (.split 10 8 l42 (.split 10 9 d115 (.split 10 11 l43 (.split 10 12 d127 (.dead 10)))))))))))
noncomputable def d140 : Cert := (.split 10 0 l38 (.split 10 1 l39 (.split 10 2 (.leaf [1,10,2] [6,11,4,5] 0 1) (.split 10 4 l40 (.split 10 5 (.leaf [1,10,5,11] [6,3,4,0,7,2,9] 0 0) (.split 10 7 l41 (.split 10 8 l42 (.split 10 9 (.leaf [1,10,9] [6,11,4,5] 0 1) (.split 10 11 l43 (.split 10 12 (.leaf [1,10,12,5,11] [6,3,4,0,7,2,9] 0 0) (.dead 10)))))))))))
noncomputable def d142 : Cert := (.split 5 1 l20 (.split 5 3 l21 (.split 5 4 d44 (.split 5 6 d75 (.split 5 7 l22 (.split 5 8 l23 (.split 5 9 d128 (.split 5 10 l24 (.split 5 11 d140 (.split 5 12 l25 (.dead 5)))))))))))
noncomputable def d169 : Cert := (.split 3 0 l9 (.split 3 1 l10 (.split 3 2 l65 (.split 3 5 l80 (.split 3 6 l81 (.split 3 7 l11 (.split 3 8 l12 (.split 3 9 l126 (.split 3 10 l13 (.split 3 11 l140 (.dead 3)))))))))))
noncomputable def d170 : Cert := (.split 10 0 l38 (.split 10 1 l39 (.split 10 2 l67 (.split 10 4 l40 (.split 10 5 l77 (.split 10 7 l41 (.split 10 8 l42 (.split 10 9 l119 (.split 10 11 l43 (.split 10 12 d169 (.dead 10)))))))))))
noncomputable def d176 : Cert := (.split 12 0 l51 (.split 12 1 l52 (.split 12 2 l69 (.split 12 3 l53 (.split 12 6 d170 (.split 12 7 l54 (.split 12 8 l55 (.split 12 9 l70 (.split 12 10 l56 (.split 12 11 l142 (.dead 12)))))))))))
noncomputable def d200 : Cert := (.split 3 0 l9 (.split 3 1 l10 (.split 3 2 l87 (.split 3 5 l80 (.split 3 6 l81 (.split 3 7 l11 (.split 3 8 l12 (.split 3 9 l126 (.split 3 10 l13 (.split 3 11 l140 (.dead 3)))))))))))
noncomputable def d201 : Cert := (.split 10 0 l38 (.split 10 1 l39 (.split 10 2 l89 (.split 10 4 l40 (.split 10 5 l77 (.split 10 7 l41 (.split 10 8 l42 (.split 10 9 l119 (.split 10 11 l43 (.split 10 12 d200 (.dead 10)))))))))))
noncomputable def d207 : Cert := (.split 12 0 l51 (.split 12 1 l52 (.split 12 2 l91 (.split 12 3 l53 (.split 12 6 d201 (.split 12 7 l54 (.split 12 8 l55 (.split 12 9 l92 (.split 12 10 l56 (.split 12 11 l142 (.dead 12)))))))))))
noncomputable def d233 : Cert := (.split 3 0 l9 (.split 3 1 l10 (.split 3 2 l101 (.split 3 5 l80 (.split 3 6 l81 (.split 3 7 l11 (.split 3 8 l12 (.split 3 9 l126 (.split 3 10 l13 (.split 3 11 l140 (.dead 3)))))))))))
noncomputable def d234 : Cert := (.split 10 0 l38 (.split 10 1 l39 (.split 10 2 l102 (.split 10 4 l40 (.split 10 5 l77 (.split 10 7 l41 (.split 10 8 l42 (.split 10 9 l119 (.split 10 11 l43 (.split 10 12 d233 (.dead 10)))))))))))
noncomputable def d261 : Cert := (.split 1 0 l4 (.split 1 2 l94 (.split 1 3 l121 (.split 1 4 l5 (.split 1 5 (.leaf [1,5,2] [6,3,12,9] 0 0) (.split 1 7 l6 (.split 1 8 l7 (.split 1 9 l123 (.split 1 11 l8 (.split 1 12 l124 (.dead 1)))))))))))
noncomputable def d264 : Cert := (.split 2 0 l95 (.split 2 3 l111 (.split 2 4 l96 (.split 2 5 (.leaf [1,10,3,12,9] [6,4,5,2] 0 2) (.split 2 6 l97 (.split 2 7 l98 (.split 2 8 l99 (.split 2 10 d261 (.split 2 11 l100 (.split 2 12 l113 (.dead 2)))))))))))
noncomputable def d276 : Cert := (.split 3 0 l9 (.split 3 1 l10 (.split 3 2 l101 (.split 3 5 l80 (.split 3 6 l81 (.split 3 7 l11 (.split 3 8 l12 (.split 3 9 l126 (.split 3 10 l13 (.split 3 11 l140 (.dead 3)))))))))))
noncomputable def d277 : Cert := (.split 10 0 l38 (.split 10 1 l39 (.split 10 2 l102 (.split 10 4 l40 (.split 10 5 l107 (.split 10 7 l41 (.split 10 8 l42 (.split 10 9 d264 (.split 10 11 l43 (.split 10 12 d276 (.dead 10)))))))))))
noncomputable def d280 : Cert := (.split 12 0 l51 (.split 12 1 l52 (.split 12 2 l103 (.split 12 3 l53 (.split 12 6 d234 (.split 12 7 l54 (.split 12 8 l55 (.split 12 9 d277 (.split 12 10 l56 (.split 12 11 l142 (.dead 12)))))))))))
noncomputable def d284 : Cert := (.split 5 1 l20 (.split 5 3 l21 (.split 5 4 d176 (.split 5 6 d207 (.split 5 7 l22 (.split 5 8 l23 (.split 5 9 d280 (.split 5 10 l24 (.split 5 11 (.leaf [1,10,3,12,5,11] [6,4,0,7,2,9] 0 0) (.split 5 12 l25 (.dead 5)))))))))))
noncomputable def d299 : Cert := (.split 1 0 l4 (.split 1 2 (.leaf [1,2] [6,10] 0 0) (.split 1 3 (.leaf [1,3,4] [6,10] 0 0) (.split 1 4 l5 (.split 1 5 (.leaf [1,5,2] [6,10] 0 0) (.split 1 7 l6 (.split 1 8 l7 (.split 1 9 (.leaf [1,9] [6,10] 0 0) (.split 1 11 l8 (.split 1 12 (.leaf [1,12,4] [6,10] 0 0) (.dead 1)))))))))))
noncomputable def d301 : Cert := (.split 6 0 (.leaf [1,10,3,4] [6,0,7,2,9] 0 0) (.split 6 1 d142 (.split 6 2 (.leaf [1,10,3,4,0,7] [6,2,9] 0 0) (.split 6 4 d284 (.split 6 5 (.leaf [1,10,3,4,0,7] [6,5,2,9] 0 0) (.split 6 7 (.leaf [1,10,3,4,0,8] [6,7,2,9] 0 0) (.split 6 8 (.leaf [1,10,3,4,0,7] [6,8,2,9] 0 0) (.split 6 9 (.leaf [1,10,3,4,0,7] [6,9] 0 0) (.split 6 10 d299 (.split 6 12 (.leaf [1,10,3,4,0,7] [6,12,5,2,9] 0 0) (.dead 6)))))))))))
noncomputable def d313 : Cert := (.split 10 0 l38 (.split 10 1 l39 (.split 10 2 (.leaf [1,10,2] [6,3,4] 0 1) (.split 10 4 l40 (.split 10 5 (.leaf [1,10,5,2] [6,3,4] 0 1) (.split 10 7 l41 (.split 10 8 l42 (.split 10 9 (.leaf [1,10,9] [6,3,4] 0 1) (.split 10 11 l43 (.split 10 12 (.leaf [1,10,12,5,2] [6,3,4] 0 1) (.dead 10)))))))))))
noncomputable def d328 : Cert := (.split 1 0 l4 (.split 1 2 (.leaf [1,2] [6,3,4,10] 0 1) (.split 1 3 (.leaf [1,3,12,5,2] [6,11,4,10] 0 0) (.split 1 4 l5 (.split 1 5 (.leaf [1,5,2] [6,3,4,10] 0 1) (.split 1 7 l6 (.split 1 8 l7 (.split 1 9 (.leaf [1,9] [6,3,4,10] 0 1) (.split 1 11 l8 (.split 1 12 (.leaf [1,12,5,2] [6,3,4,10] 0 1) (.dead 1)))))))))))
noncomputable def d349 : Cert := (.split 3 0 l9 (.split 3 1 l10 (.split 3 2 (.leaf [1,10,3,2] [6,11,4,12] 0 2) (.split 3 5 (.leaf [1,10,3,5,2] [6,11,4,12] 0 2) (.split 3 6 (.leaf [1,10,12,4] [6,3] 2 0) (.split 3 7 l11 (.split 3 8 l12 (.split 3 9 (.leaf [1,10,3,9] [6,11,4,12] 0 2) (.split 3 10 l13 (.split 3 11 (.leaf [1,10,12,4] [6,3,11] 2 1) (.dead 3)))))))))))
noncomputable def d350 : Cert := (.split 10 0 l38 (.split 10 1 l39 (.split 10 2 (.leaf [1,10,2] [6,3,4,12] 0 2) (.split 10 4 l40 (.split 10 5 (.leaf [1,10,5,2] [6,3,4,12] 0 2) (.split 10 7 l41 (.split 10 8 l42 (.split 10 9 (.leaf [1,10,9] [6,3,4,12] 0 2) (.split 10 11 l43 (.split 10 12 d349 (.dead 10)))))))))))
noncomputable def d351 : Cert := (.split 4 1 d301 (.split 4 2 l14 (.split 4 3 d313 (.split 4 6 l15 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 d328 (.split 4 11 l19 (.split 4 12 d350 (.dead 4)))))))))))
noncomputable def d368 : Cert := (.split 1 0 l4 (.split 1 2 (.leaf [1,2] [6,11,10] 0 0) (.split 1 3 (.leaf [1,3,4,0,7] [6,11,10] 0 0) (.split 1 4 l5 (.split 1 5 (.leaf [1,5,2] [6,11,10] 0 0) (.split 1 7 l6 (.split 1 8 l7 (.split 1 9 (.leaf [1,9] [6,11,10] 0 0) (.split 1 11 l8 (.split 1 12 (.leaf [1,12,5,2] [6,11,10] 0 0) (.dead 1)))))))))))
noncomputable def d370 : Cert := (.split 11 0 d10 (.split 11 1 d351 (.split 11 2 (.leaf [1,10,3,4,0,7] [6,11,2,9] 0 0) (.split 11 5 (.leaf [1,10,3,4,0,7] [6,11,5,2,9] 0 0) (.split 11 6 (.leaf [1,10,3,4,0,7] [6,11] 0 0) (.split 11 7 (.leaf [1,10,3,4,0,8] [6,11,7,2,9] 0 0) (.split 11 8 (.leaf [1,10,3,4,0,7] [6,11,8,2,9] 0 0) (.split 11 9 (.leaf [1,10,3,4,0,7] [6,11,9] 0 0) (.split 11 10 d368 (.split 11 12 (.leaf [1,10,3,4,0,7] [6,11,12,5,2,9] 0 0) (.dead 11)))))))))))
noncomputable def cert : Cert := d370

set_option maxRecDepth 100000 in
theorem ok : chkTop 13 NN 1 6 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30141_aux

theorem PEqualNP.Outside.L_lib_30141 : let N : List (List ℕ) := [[7, 8], [6, 10], [1, 9], [4, 12], [0, 5], [0, 2], [3, 11], [1, 2, 8], [1, 2], [1, 6], [3, 6], [3, 4], [4, 5]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30141_aux.sound 13 PEqualNP.Outside.L_lib_30141_aux.NN 1 6 PEqualNP.Outside.L_lib_30141_aux.arcs PEqualNP.Outside.L_lib_30141_aux.cert (by decide) PEqualNP.Outside.L_lib_30141_aux.ok
