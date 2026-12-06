import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29826_aux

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

def NN : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 9], [5, 10], [6, 11], [0, 12], [1, 8], [1, 2], [4, 5], [5, 6], [0, 6], [0, 1]]

def arcs : List ℕ := [1,7,34,35,67,68,100,105,133,138,166,171,192,204,225,232,257,258,292,293,325,326,352,358,384,385]

noncomputable def l0 : Cert := (.leaf [3,9,5,11,0] [6,12,1,2,4,10] 0 0)
noncomputable def l1 : Cert := (.leaf [3,9,5,11,0] [6,12,1,2,4,10] 2 0)
noncomputable def l2 : Cert := (.leaf [3,9,5,11,0] [6,12,1,2,4,10] 1 0)
noncomputable def l3 : Cert := (.leaf [3,9,5,11,0] [6,12,1,2,4,10] 3 0)
noncomputable def l4 : Cert := (.leaf [3,9,5,11,0,7,8,2] [6,12,1,4,10] 0 0)
noncomputable def l5 : Cert := (.leaf [3,4,5,11,0,7,8,2] [6,12,1] 0 0)
noncomputable def l6 : Cert := (.leaf [3,4,5,11,0,7,8,2] [6,12,1,10] 0 0)
noncomputable def l7 : Cert := (.leaf [3,4,5,11,0,7,8,2] [6,12,1] 0 1)
noncomputable def l10 : Cert := (.leaf [3,9,5,1] [6,0,7,8,2,4,10] 0 0)
noncomputable def l11 : Cert := (.leaf [3,9,5] [6,0,1,2,4,10] 0 0)
noncomputable def l12 : Cert := (.leaf [3,9,5] [6,0,1,2,4,10] 1 0)
noncomputable def l13 : Cert := (.leaf [3,9,5,12,1] [6,0,7,8,2,4,10] 0 0)
noncomputable def l19 : Cert := (.leaf [3,9,5,11,0,7] [6,12,1,2,4,10] 4 0)
noncomputable def l20 : Cert := (.leaf [3,9,5,11,0,7] [6,12,1,2,4,10] 0 0)
noncomputable def l21 : Cert := (.leaf [3,9,5,11,0,7] [6,12,1,2,4,10] 2 0)
noncomputable def l22 : Cert := (.leaf [3,9,5,11,0,7] [6,12,1,2,4,10] 1 0)
noncomputable def l23 : Cert := (.leaf [3,9,5,11,0,7] [6,12,1,2,4,10] 3 0)
noncomputable def l30 : Cert := (.leaf [3,9,1] [6,0,7,8,2,4,5] 0 0)
noncomputable def l31 : Cert := (.leaf [3,9] [6,0,1,2,4,5] 0 0)
noncomputable def l32 : Cert := (.leaf [3,9,12,1] [6,0,7,8,2,4,5] 0 0)
noncomputable def l33 : Cert := (.leaf [3,9,5,11,1] [6,0,7,8,2,4,10] 0 0)
noncomputable def l34 : Cert := (.leaf [3,9,5,11] [6,0,1,2,4,10] 0 0)
noncomputable def l35 : Cert := (.leaf [3,9,5,11] [6,0,1,2,4,10] 2 0)
noncomputable def l36 : Cert := (.leaf [3,9,5,11] [6,0,1,2,4,10] 1 0)
noncomputable def l37 : Cert := (.leaf [3,9,5,11,12,1] [6,0,7,8,2,4,10] 0 0)
noncomputable def l44 : Cert := (.leaf [3,4,5,11,0,7,8] [6,12,1,2] 1 2)
noncomputable def l45 : Cert := (.leaf [3,4,5,11,0,7,8] [6,12,1,2] 1 0)
noncomputable def l46 : Cert := (.leaf [3,4,5,11,0,7,8] [6,12,1,2,10] 1 0)
noncomputable def l47 : Cert := (.leaf [3,4,5,11,0,7,8] [6,12,1,2] 1 1)
noncomputable def l49 : Cert := (.leaf [3,9,5,2] [6,0,7,8,4,10] 0 0)
noncomputable def l50 : Cert := (.leaf [3,9,2] [6,0,7,8,4,5] 0 0)
noncomputable def l52 : Cert := (.leaf [3,4,5,11] [6,0] 1 0)
noncomputable def l53 : Cert := (.leaf [3,4,5,11] [6,0,10] 1 0)
noncomputable def l54 : Cert := (.leaf [3,4,5,11] [6,0,12] 1 1)
noncomputable def l55 : Cert := (.leaf [3,4,5,11] [6,0,1] 1 1)
noncomputable def l56 : Cert := (.leaf [3,4,5,11] [6,0,1,7] 1 2)
noncomputable def l57 : Cert := (.leaf [3,4,5,11] [6,0,1,8] 1 2)
noncomputable def l58 : Cert := (.leaf [3,4,5,11] [6,0,1,2] 1 1)
noncomputable def l59 : Cert := (.leaf [3,4,5,11] [6,0,1,2,7] 1 2)
noncomputable def l60 : Cert := (.leaf [3,4,5,11] [6,0,1,2,8] 1 2)
noncomputable def l65 : Cert := (.leaf [3,9,5,8,1] [6,0,7,2,4,10] 0 0)
noncomputable def l66 : Cert := (.leaf [3,9,8,1] [6,0,7,2,4,5] 0 0)
noncomputable def l68 : Cert := (.leaf [3,9,5,7,1] [6,0,2,4,10] 0 0)
noncomputable def l69 : Cert := (.leaf [3,9,7,1] [6,0,2,4,5] 0 0)
noncomputable def l79 : Cert := (.leaf [3,9,0,2] [6,12,1,5] 0 0)
noncomputable def l80 : Cert := (.leaf [3,9,11,0,2] [6,12,1,5] 0 0)
noncomputable def l81 : Cert := (.leaf [3,4,10,0,2] [6,12,1,5] 0 0)
noncomputable def l82 : Cert := (.leaf [3,4,10,2] [6,0,1,5] 0 0)
noncomputable def l83 : Cert := (.leaf [3,4,10] [6,0,1,5] 0 0)
noncomputable def l84 : Cert := (.leaf [3,4,10] [6,0,1,5] 1 0)
noncomputable def l85 : Cert := (.leaf [3,4,10,7,2] [6,0,1,5] 0 0)
noncomputable def l86 : Cert := (.leaf [3,4,10,8] [6,0,1,5] 1 0)
noncomputable def l87 : Cert := (.leaf [3,4,10,9] [6,0,1,5] 1 0)
noncomputable def l88 : Cert := (.leaf [3,4,10,11] [6,0,1,5] 1 0)
noncomputable def l94 : Cert := (.leaf [3,4,10,1] [6,0,2,5] 0 0)
noncomputable def l95 : Cert := (.leaf [3,4,10,12,1] [6,0,2,5] 0 0)
noncomputable def l98 : Cert := (.leaf [3,4,5,0,7,8] [6,12,1,2,11] 1 0)
noncomputable def l105 : Cert := (.leaf [3,9,10,1] [6,0,2,4,5] 0 0)
noncomputable def l106 : Cert := (.leaf [3,9,10,12,1] [6,0,2,4,5] 0 0)
noncomputable def l117 : Cert := (.leaf [3,4,5,11] [6,0,1,9] 1 1)
noncomputable def l118 : Cert := (.leaf [3,4,5,11] [6,0,1,9] 1 0)
noncomputable def l119 : Cert := (.leaf [3,4,5,11] [6,0,1,9,10] 1 0)
noncomputable def l127 : Cert := (.leaf [3,4,5,0,2] [6,12,1,9,11] 0 0)
noncomputable def l128 : Cert := (.leaf [3,4,5] [6,0,1,9,11] 1 1)
noncomputable def l129 : Cert := (.leaf [3,4,5,10] [6,0,1,9,11] 2 1)
noncomputable def l139 : Cert := (.leaf [3,4,5,0,2] [6,12,1,11] 0 0)
noncomputable def l140 : Cert := (.leaf [3,4,5] [6,0,1,11] 1 1)
noncomputable def l141 : Cert := (.leaf [3,4,5,10] [6,0,1,11] 2 1)
noncomputable def l151 : Cert := (.leaf [3,9,5,7,1] [6,0,4,10] 0 0)
noncomputable def l152 : Cert := (.leaf [3,9,7,1] [6,0,4,5] 0 0)
noncomputable def l156 : Cert := (.leaf [3,9,0,7,2] [6,12,1,5] 0 0)
noncomputable def l157 : Cert := (.leaf [3,9,11,0,7,2] [6,12,1,5] 0 0)
noncomputable def l158 : Cert := (.leaf [3,4,10,0] [6,12,1,5] 1 0)
noncomputable def l159 : Cert := (.leaf [3,4,5,11] [6,0,1,2,9] 1 0)
noncomputable def l162 : Cert := (.leaf [3,4,10,1] [6,0,7,2,5] 0 0)
noncomputable def l163 : Cert := (.leaf [3,4,10,12,1] [6,0,7,2,5] 0 0)
noncomputable def l166 : Cert := (.leaf [3,4,5] [6,0,1,2,11] 1 1)
noncomputable def l167 : Cert := (.leaf [3,4,5,10] [6,0,1,2,11] 2 1)
noncomputable def l171 : Cert := (.leaf [3,9,10,1] [6,0,4,5] 0 0)
noncomputable def l172 : Cert := (.leaf [3,9,10,12,1] [6,0,4,5] 0 0)
noncomputable def l178 : Cert := (.leaf [3,4,5,0] [6,12,1,9,11] 1 0)
noncomputable def l181 : Cert := (.leaf [3,4,5,0] [6,12,1,11] 1 0)
noncomputable def l185 : Cert := (.leaf [3,9,5,7,1] [6,0,8,4,10] 0 0)
noncomputable def l186 : Cert := (.leaf [3,9,7,1] [6,0,8,4,5] 0 0)
noncomputable def l188 : Cert := (.leaf [3,4,10,0,8] [6,12,1,5] 1 0)
noncomputable def l189 : Cert := (.leaf [3,9,10,1] [6,0,8,4,5] 0 0)
noncomputable def l190 : Cert := (.leaf [3,9,10,12,1] [6,0,8,4,5] 0 0)
noncomputable def l193 : Cert := (.leaf [3,4,5,0,8] [6,12,1,9,11] 1 0)
noncomputable def l195 : Cert := (.leaf [3,4,5,0,8] [6,12,1,11] 1 0)
noncomputable def l198 : Cert := (.leaf [3,9,5,8,1] [6,0,7,4,10] 0 0)
noncomputable def l199 : Cert := (.leaf [3,9,8,1] [6,0,7,4,5] 0 0)
noncomputable def l201 : Cert := (.leaf [3,4,10,7] [6,0,1,5] 1 0)
noncomputable def l208 : Cert := (.leaf [3,9,0,7,8,2] [6,12,1,5] 0 0)
noncomputable def l209 : Cert := (.leaf [3,9,11,0,7,8,2] [6,12,1,5] 0 0)
noncomputable def l212 : Cert := (.leaf [3,4,10,1] [6,0,7,8,2,5] 0 0)
noncomputable def l213 : Cert := (.leaf [3,4,10,12,1] [6,0,7,8,2,5] 0 0)
noncomputable def l223 : Cert := (.leaf [3,9,5,11,7,1] [6,0,2,4,10] 0 0)
noncomputable def l224 : Cert := (.leaf [3,9,5,11,7,1] [6,0,4,10] 0 0)
noncomputable def l225 : Cert := (.leaf [3,4,5,11,7,1] [6,0] 0 0)
noncomputable def l227 : Cert := (.leaf [3,4,5,11,7,1] [6,0,10] 0 0)
noncomputable def l228 : Cert := (.leaf [3,4,5,11,7,1] [6,0,12] 0 1)
noncomputable def l240 : Cert := (.leaf [3,9,5,11,8,1] [6,0,7,2,4,10] 0 0)
noncomputable def l241 : Cert := (.leaf [3,9,5,11,8,1] [6,0,7,4,10] 0 0)
noncomputable def l253 : Cert := (.leaf [3,9,5,11,10] [6,0,1,2,4] 2 1)
noncomputable def l254 : Cert := (.leaf [3,9,5,11,10] [6,0,1,2,4] 2 2)
noncomputable def l255 : Cert := (.leaf [3,9,5,11,10] [6,0,1,2,4] 2 3)
noncomputable def l256 : Cert := (.leaf [3,9,5,11,10] [6,0,1,2,4] 2 0)
noncomputable def l257 : Cert := (.leaf [3,9,5,11,10] [6,0,7,8,4] 2 2)
noncomputable def l258 : Cert := (.leaf [3,9,5,11,10] [6,0,7,8,4] 2 3)
noncomputable def l259 : Cert := (.leaf [3,9,5,11,10] [6,12,1,2,4] 2 1)
noncomputable def l331 : Cert := (.leaf [3,4,5,11,8,1] [6,0,7] 0 0)
noncomputable def l332 : Cert := (.leaf [3,4,5,11,8,1] [6,0,7,10] 0 0)
noncomputable def l333 : Cert := (.leaf [3,4,5,11,8,1] [6,0,7,12] 0 1)
noncomputable def d24 : Cert := (.split 10 0 l81 (.split 10 1 l94 (.split 10 2 l82 (.split 10 3 l83 (.split 10 4 l84 (.split 10 7 l85 (.split 10 8 l86 (.split 10 9 l87 (.split 10 11 l88 (.split 10 12 l95 (.dead 10)))))))))))
noncomputable def d40 : Cert := (.split 5 0 l98 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 (.leaf [3,4,5] [6,0,2,11] 1 1) (.split 5 7 l68 (.split 5 8 l65 (.split 5 9 l12 (.split 5 10 (.leaf [3,4,5,10] [6,0,2,11] 2 1) (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d42 : Cert := (.split 2 0 l58 (.split 2 1 l44 (.split 2 5 d24 (.split 2 6 l45 (.split 2 7 l59 (.split 2 8 l60 (.split 2 9 (.leaf [3,4,5,11] [6,0,2,9] 1 0) (.split 2 10 l46 (.split 2 11 d40 (.split 2 12 l47 (.dead 2)))))))))))
noncomputable def d55 : Cert := (.split 10 0 l81 (.split 10 1 l105 (.split 10 2 l82 (.split 10 3 l83 (.split 10 4 l84 (.split 10 7 l85 (.split 10 8 l86 (.split 10 9 l87 (.split 10 11 l88 (.split 10 12 l106 (.dead 10)))))))))))
noncomputable def d58 : Cert := (.split 9 0 l79 (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 d42 (.split 9 7 l69 (.split 9 8 l66 (.split 9 10 d55 (.split 9 11 l80 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d80 : Cert := (.split 5 0 l127 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l128 (.split 5 7 l68 (.split 5 8 l65 (.split 5 9 l12 (.split 5 10 l129 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d82 : Cert := (.split 9 0 l117 (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 l118 (.split 9 7 l69 (.split 9 8 l66 (.split 9 10 l119 (.split 9 11 d80 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d94 : Cert := (.split 5 0 l139 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l140 (.split 5 7 l68 (.split 5 8 l65 (.split 5 9 l12 (.split 5 10 l141 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d96 : Cert := (.split 1 0 l55 (.split 1 4 l4 (.split 1 5 d58 (.split 1 6 l5 (.split 1 7 l56 (.split 1 8 l57 (.split 1 9 d82 (.split 1 10 l6 (.split 1 11 d94 (.split 1 12 l7 (.dead 1)))))))))))
noncomputable def d116 : Cert := (.split 10 0 l158 (.split 10 1 l162 (.split 10 2 l82 (.split 10 3 l83 (.split 10 4 l84 (.split 10 7 l85 (.split 10 8 l86 (.split 10 9 l87 (.split 10 11 l88 (.split 10 12 l163 (.dead 10)))))))))))
noncomputable def d132 : Cert := (.split 5 0 l98 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l166 (.split 5 7 l151 (.split 5 8 l65 (.split 5 9 l12 (.split 5 10 l167 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d134 : Cert := (.split 2 0 l58 (.split 2 1 l44 (.split 2 5 d116 (.split 2 6 l45 (.split 2 7 l59 (.split 2 8 l60 (.split 2 9 l159 (.split 2 10 l46 (.split 2 11 d132 (.split 2 12 l47 (.dead 2)))))))))))
noncomputable def d147 : Cert := (.split 10 0 l158 (.split 10 1 l171 (.split 10 2 l82 (.split 10 3 l83 (.split 10 4 l84 (.split 10 7 l85 (.split 10 8 l86 (.split 10 9 l87 (.split 10 11 l88 (.split 10 12 l172 (.dead 10)))))))))))
noncomputable def d150 : Cert := (.split 9 0 l156 (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 d134 (.split 9 7 l152 (.split 9 8 l66 (.split 9 10 d147 (.split 9 11 l157 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d172 : Cert := (.split 5 0 l178 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l128 (.split 5 7 l151 (.split 5 8 l65 (.split 5 9 l12 (.split 5 10 l129 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d174 : Cert := (.split 9 0 l117 (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 l118 (.split 9 7 l152 (.split 9 8 l66 (.split 9 10 l119 (.split 9 11 d172 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d186 : Cert := (.split 5 0 l181 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l140 (.split 5 7 l151 (.split 5 8 l65 (.split 5 9 l12 (.split 5 10 l141 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d188 : Cert := (.split 1 0 l55 (.split 1 4 l4 (.split 1 5 d150 (.split 1 6 l5 (.split 1 7 l56 (.split 1 8 l57 (.split 1 9 d174 (.split 1 10 l6 (.split 1 11 d186 (.split 1 12 l7 (.dead 1)))))))))))
noncomputable def d209 : Cert := (.split 10 0 l188 (.split 10 1 l162 (.split 10 2 l82 (.split 10 3 l83 (.split 10 4 l84 (.split 10 7 l85 (.split 10 8 l86 (.split 10 9 l87 (.split 10 11 l88 (.split 10 12 l163 (.dead 10)))))))))))
noncomputable def d225 : Cert := (.split 5 0 l98 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l166 (.split 5 7 l185 (.split 5 8 l65 (.split 5 9 l12 (.split 5 10 l167 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d227 : Cert := (.split 2 0 l58 (.split 2 1 l44 (.split 2 5 d209 (.split 2 6 l45 (.split 2 7 l59 (.split 2 8 l60 (.split 2 9 l159 (.split 2 10 l46 (.split 2 11 d225 (.split 2 12 l47 (.dead 2)))))))))))
noncomputable def d240 : Cert := (.split 10 0 l188 (.split 10 1 l189 (.split 10 2 l82 (.split 10 3 l83 (.split 10 4 l84 (.split 10 7 l85 (.split 10 8 l86 (.split 10 9 l87 (.split 10 11 l88 (.split 10 12 l190 (.dead 10)))))))))))
noncomputable def d243 : Cert := (.split 9 0 l156 (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 d227 (.split 9 7 l186 (.split 9 8 l66 (.split 9 10 d240 (.split 9 11 l157 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d265 : Cert := (.split 5 0 l193 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l128 (.split 5 7 l185 (.split 5 8 l65 (.split 5 9 l12 (.split 5 10 l129 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d267 : Cert := (.split 9 0 l117 (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 l118 (.split 9 7 l186 (.split 9 8 l66 (.split 9 10 l119 (.split 9 11 d265 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d279 : Cert := (.split 5 0 l195 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l140 (.split 5 7 l185 (.split 5 8 l65 (.split 5 9 l12 (.split 5 10 l141 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d281 : Cert := (.split 1 0 l55 (.split 1 4 l4 (.split 1 5 d243 (.split 1 6 l5 (.split 1 7 l56 (.split 1 8 l57 (.split 1 9 d267 (.split 1 10 l6 (.split 1 11 d279 (.split 1 12 l7 (.dead 1)))))))))))
noncomputable def d286 : Cert := (.split 0 2 d96 (.split 0 3 l0 (.split 0 4 d188 (.split 0 5 l1 (.split 0 6 l52 (.split 0 8 d281 (.split 0 9 l2 (.split 0 10 l53 (.split 0 11 l3 (.split 0 12 l54 (.dead 0)))))))))))
noncomputable def d306 : Cert := (.split 10 0 l81 (.split 10 1 l94 (.split 10 2 l82 (.split 10 3 l83 (.split 10 4 l84 (.split 10 7 l201 (.split 10 8 l86 (.split 10 9 l87 (.split 10 11 l88 (.split 10 12 l95 (.dead 10)))))))))))
noncomputable def d322 : Cert := (.split 5 0 l98 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l166 (.split 5 7 l68 (.split 5 8 l198 (.split 5 9 l12 (.split 5 10 l167 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d324 : Cert := (.split 2 0 l58 (.split 2 1 l44 (.split 2 5 d306 (.split 2 6 l45 (.split 2 7 l59 (.split 2 8 l60 (.split 2 9 l159 (.split 2 10 l46 (.split 2 11 d322 (.split 2 12 l47 (.dead 2)))))))))))
noncomputable def d337 : Cert := (.split 10 0 l81 (.split 10 1 l105 (.split 10 2 l82 (.split 10 3 l83 (.split 10 4 l84 (.split 10 7 l201 (.split 10 8 l86 (.split 10 9 l87 (.split 10 11 l88 (.split 10 12 l106 (.dead 10)))))))))))
noncomputable def d340 : Cert := (.split 9 0 l79 (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 d324 (.split 9 7 l69 (.split 9 8 l199 (.split 9 10 d337 (.split 9 11 l80 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d362 : Cert := (.split 5 0 l127 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l128 (.split 5 7 l68 (.split 5 8 l198 (.split 5 9 l12 (.split 5 10 l129 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d364 : Cert := (.split 9 0 l117 (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 l118 (.split 9 7 l69 (.split 9 8 l199 (.split 9 10 l119 (.split 9 11 d362 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d376 : Cert := (.split 5 0 l139 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l140 (.split 5 7 l68 (.split 5 8 l198 (.split 5 9 l12 (.split 5 10 l141 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d378 : Cert := (.split 1 0 l55 (.split 1 4 l4 (.split 1 5 d340 (.split 1 6 l5 (.split 1 7 l56 (.split 1 8 l57 (.split 1 9 d364 (.split 1 10 l6 (.split 1 11 d376 (.split 1 12 l7 (.dead 1)))))))))))
noncomputable def d398 : Cert := (.split 10 0 l158 (.split 10 1 l212 (.split 10 2 l82 (.split 10 3 l83 (.split 10 4 l84 (.split 10 7 l201 (.split 10 8 l86 (.split 10 9 l87 (.split 10 11 l88 (.split 10 12 l213 (.dead 10)))))))))))
noncomputable def d414 : Cert := (.split 5 0 l98 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l166 (.split 5 7 l151 (.split 5 8 l198 (.split 5 9 l12 (.split 5 10 l167 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d416 : Cert := (.split 2 0 l58 (.split 2 1 l44 (.split 2 5 d398 (.split 2 6 l45 (.split 2 7 l59 (.split 2 8 l60 (.split 2 9 l159 (.split 2 10 l46 (.split 2 11 d414 (.split 2 12 l47 (.dead 2)))))))))))
noncomputable def d429 : Cert := (.split 10 0 l158 (.split 10 1 l171 (.split 10 2 l82 (.split 10 3 l83 (.split 10 4 l84 (.split 10 7 l201 (.split 10 8 l86 (.split 10 9 l87 (.split 10 11 l88 (.split 10 12 l172 (.dead 10)))))))))))
noncomputable def d432 : Cert := (.split 9 0 l208 (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 d416 (.split 9 7 l152 (.split 9 8 l199 (.split 9 10 d429 (.split 9 11 l209 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d454 : Cert := (.split 5 0 l178 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l128 (.split 5 7 l151 (.split 5 8 l198 (.split 5 9 l12 (.split 5 10 l129 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d456 : Cert := (.split 9 0 l117 (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 l118 (.split 9 7 l152 (.split 9 8 l199 (.split 9 10 l119 (.split 9 11 d454 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d468 : Cert := (.split 5 0 l181 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l140 (.split 5 7 l151 (.split 5 8 l198 (.split 5 9 l12 (.split 5 10 l141 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d470 : Cert := (.split 1 0 l55 (.split 1 4 l4 (.split 1 5 d432 (.split 1 6 l5 (.split 1 7 l56 (.split 1 8 l57 (.split 1 9 d456 (.split 1 10 l6 (.split 1 11 d468 (.split 1 12 l7 (.dead 1)))))))))))
noncomputable def d491 : Cert := (.split 10 0 l188 (.split 10 1 l212 (.split 10 2 l82 (.split 10 3 l83 (.split 10 4 l84 (.split 10 7 l201 (.split 10 8 l86 (.split 10 9 l87 (.split 10 11 l88 (.split 10 12 l213 (.dead 10)))))))))))
noncomputable def d507 : Cert := (.split 5 0 l98 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l166 (.split 5 7 l185 (.split 5 8 l198 (.split 5 9 l12 (.split 5 10 l167 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d509 : Cert := (.split 2 0 l58 (.split 2 1 l44 (.split 2 5 d491 (.split 2 6 l45 (.split 2 7 l59 (.split 2 8 l60 (.split 2 9 l159 (.split 2 10 l46 (.split 2 11 d507 (.split 2 12 l47 (.dead 2)))))))))))
noncomputable def d522 : Cert := (.split 10 0 l188 (.split 10 1 l189 (.split 10 2 l82 (.split 10 3 l83 (.split 10 4 l84 (.split 10 7 l201 (.split 10 8 l86 (.split 10 9 l87 (.split 10 11 l88 (.split 10 12 l190 (.dead 10)))))))))))
noncomputable def d525 : Cert := (.split 9 0 l208 (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 d509 (.split 9 7 l186 (.split 9 8 l199 (.split 9 10 d522 (.split 9 11 l209 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d547 : Cert := (.split 5 0 l193 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l128 (.split 5 7 l185 (.split 5 8 l198 (.split 5 9 l12 (.split 5 10 l129 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d549 : Cert := (.split 9 0 l117 (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 l118 (.split 9 7 l186 (.split 9 8 l199 (.split 9 10 l119 (.split 9 11 d547 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d561 : Cert := (.split 5 0 l195 (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l140 (.split 5 7 l185 (.split 5 8 l198 (.split 5 9 l12 (.split 5 10 l141 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d563 : Cert := (.split 1 0 l55 (.split 1 4 l4 (.split 1 5 d525 (.split 1 6 l5 (.split 1 7 l56 (.split 1 8 l57 (.split 1 9 d549 (.split 1 10 l6 (.split 1 11 d561 (.split 1 12 l7 (.dead 1)))))))))))
noncomputable def d568 : Cert := (.split 0 2 d378 (.split 0 3 l0 (.split 0 4 d470 (.split 0 5 l1 (.split 0 6 l52 (.split 0 8 d563 (.split 0 9 l2 (.split 0 10 l53 (.split 0 11 l3 (.split 0 12 l54 (.dead 0)))))))))))
noncomputable def d575 : Cert := (.split 7 0 l19 (.split 7 2 d286 (.split 7 3 l20 (.split 7 4 d568 (.split 7 5 l21 (.split 7 6 (.leaf [3,4,5,11] [6,0,7] 1 0) (.split 7 9 l22 (.split 7 10 (.leaf [3,4,5,11] [6,0,7,10] 1 0) (.split 7 11 l23 (.split 7 12 (.leaf [3,4,5,11] [6,0,7,12] 1 1) (.dead 7)))))))))))
noncomputable def d587 : Cert := (.split 0 2 l223 (.split 0 3 l0 (.split 0 4 l224 (.split 0 5 l1 (.split 0 6 l225 (.split 0 8 (.leaf [3,9,5,11,7,1] [6,0,8,4,10] 0 0) (.split 0 9 l2 (.split 0 10 l227 (.split 0 11 l3 (.split 0 12 l228 (.dead 0)))))))))))
noncomputable def d598 : Cert := (.split 7 0 l19 (.split 7 2 l240 (.split 7 3 l20 (.split 7 4 l241 (.split 7 5 l21 (.split 7 6 (.leaf [3,4,5,11,8] [6,0,7] 1 0) (.split 7 9 l22 (.split 7 10 (.leaf [3,4,5,11,8] [6,0,7,10] 1 0) (.split 7 11 l23 (.split 7 12 (.leaf [3,4,5,11,8] [6,0,7,12] 1 1) (.dead 7)))))))))))
noncomputable def d612 : Cert := (.split 4 0 l253 (.split 4 1 l254 (.split 4 2 l255 (.split 4 3 (.leaf [3,4] [6,0,1,5] 0 0) (.split 4 6 l256 (.split 4 7 l257 (.split 4 8 l258 (.split 4 9 (.leaf [3,4,9] [6,0,1,5] 1 0) (.split 4 11 (.leaf [3,4,11,0,7,8] [6,12,1,5] 1 0) (.split 4 12 l259 (.dead 4)))))))))))
noncomputable def d651 : Cert := (.split 5 0 (.leaf [3,4,5,0,7,8] [6,12,1,9,11] 1 0) (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l128 (.split 5 7 (.leaf [3,4,5,7,8] [6,0,1,9,11] 1 1) (.split 5 8 (.leaf [3,4,5,8] [6,0,1,9,11] 1 1) (.split 5 9 l12 (.split 5 10 l129 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d653 : Cert := (.split 9 0 (.leaf [3,4,5,11,10] [6,0,1,9] 2 1) (.split 9 1 l30 (.split 9 2 l50 (.split 9 3 l31 (.split 9 6 (.leaf [3,4,5,11,10] [6,0,1,9] 2 0) (.split 9 7 (.leaf [3,4,5,11,10] [6,0,1,9,7] 2 2) (.split 9 8 (.leaf [3,4,5,11,10] [6,0,1,9,8] 2 2) (.split 9 10 (.leaf [3,4,5,11,0,7,8] [6,12,1,9,10] 1 0) (.split 9 11 d651 (.split 9 12 l32 (.dead 9)))))))))))
noncomputable def d659 : Cert := (.split 3 0 (.leaf [3,0,7,8,2] [6,12,1,9,5] 0 0) (.split 3 1 (.leaf [3,1] [6,0,7,8,2,4,5] 0 0) (.split 3 2 (.leaf [3,2] [6,0,7,8,4,5] 0 0) (.split 3 5 (.leaf [3,5,11,0,7,8,2] [6,12,1,9,4,10] 0 0) (.split 3 6 d653 (.split 3 7 (.leaf [3,7,8,2] [6,0,1,9,5] 0 0) (.split 3 8 (.leaf [3,8,2] [6,0,1,9,5] 0 0) (.split 3 10 (.leaf [3,10,5,11] [6,0,1,9,4] 1 3) (.split 3 11 (.leaf [3,11,0,7,8,2] [6,12,1,9,5] 0 0) (.split 3 12 (.leaf [3,12,1] [6,0,7,8,2,4,5] 0 0) (.dead 3)))))))))))
noncomputable def d663 : Cert := (.split 2 0 (.leaf [3,4,5,11,10] [6,0,1,2] 2 1) (.split 2 1 l44 (.split 2 5 (.leaf [3,4,9] [6,0,1,2,5] 1 0) (.split 2 6 l45 (.split 2 7 (.leaf [3,4,5,11,10] [6,0,1,2,7] 2 2) (.split 2 8 (.leaf [3,4,5,11,10] [6,0,1,2,8] 2 2) (.split 2 9 d659 (.split 2 10 l46 (.split 2 11 (.leaf [3,4,9] [6,0,1,2,11] 1 1) (.split 2 12 l47 (.dead 2)))))))))))
noncomputable def d666 : Cert := (.split 4 0 l253 (.split 4 1 l254 (.split 4 2 l255 (.split 4 3 (.leaf [3,4] [6,0,1,9,5] 0 0) (.split 4 6 l256 (.split 4 7 l257 (.split 4 8 l258 (.split 4 9 d663 (.split 4 11 (.leaf [3,4,11,0,7,8] [6,12,1,9,5] 1 0) (.split 4 12 l259 (.dead 4)))))))))))
noncomputable def d678 : Cert := (.split 5 0 (.leaf [3,4,5,0,7,8] [6,12,1,11] 1 0) (.split 5 1 l10 (.split 5 2 l49 (.split 5 3 l11 (.split 5 4 l140 (.split 5 7 (.leaf [3,4,5,7,8] [6,0,1,11] 1 1) (.split 5 8 (.leaf [3,4,5,8] [6,0,1,11] 1 1) (.split 5 9 l12 (.split 5 10 l141 (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d680 : Cert := (.split 1 0 (.leaf [3,4,5,11,10] [6,0,1] 2 1) (.split 1 4 l4 (.split 1 5 d612 (.split 1 6 l5 (.split 1 7 (.leaf [3,4,5,11,10] [6,0,1,7] 2 2) (.split 1 8 (.leaf [3,4,5,11,10] [6,0,1,8] 2 2) (.split 1 9 d666 (.split 1 10 l6 (.split 1 11 d678 (.split 1 12 l7 (.dead 1)))))))))))
noncomputable def d682 : Cert := (.split 11 1 l33 (.split 11 2 (.leaf [3,9,5,11,2] [6,0,7,8,4,10] 0 0) (.split 11 3 l34 (.split 11 4 d575 (.split 11 5 l35 (.split 11 7 d587 (.split 11 8 d598 (.split 11 9 l36 (.split 11 10 d680 (.split 11 12 l37 (.dead 11)))))))))))
noncomputable def d699 : Cert := (.split 0 2 l223 (.split 0 3 l0 (.split 0 4 l224 (.split 0 5 l1 (.split 0 6 l225 (.split 0 8 (.leaf [3,4,5,11,7,1] [6,0,8] 0 0) (.split 0 9 l2 (.split 0 10 l227 (.split 0 11 l3 (.split 0 12 l228 (.dead 0)))))))))))
noncomputable def d710 : Cert := (.split 7 0 l19 (.split 7 2 l240 (.split 7 3 l20 (.split 7 4 l241 (.split 7 5 l21 (.split 7 6 l331 (.split 7 9 l22 (.split 7 10 l332 (.split 7 11 l23 (.split 7 12 l333 (.dead 7)))))))))))
noncomputable def d714 : Cert := (.split 11 1 l33 (.split 11 2 (.leaf [3,4,5,11,2] [6,0,7,8] 0 0) (.split 11 3 l34 (.split 11 4 (.leaf [3,4,5,11] [6,0,7,8] 1 0) (.split 11 5 l35 (.split 11 7 d699 (.split 11 8 d710 (.split 11 9 l36 (.split 11 10 (.leaf [3,4,5,11,10] [6,0,7,8] 2 0) (.split 11 12 l37 (.dead 11)))))))))))
noncomputable def d732 : Cert := (.split 0 2 l223 (.split 0 3 l0 (.split 0 4 l224 (.split 0 5 l1 (.split 0 6 l225 (.split 0 8 (.leaf [3,4,5,11,7,1] [6,0,8,10] 0 0) (.split 0 9 l2 (.split 0 10 l227 (.split 0 11 l3 (.split 0 12 l228 (.dead 0)))))))))))
noncomputable def d743 : Cert := (.split 7 0 l19 (.split 7 2 l240 (.split 7 3 l20 (.split 7 4 l241 (.split 7 5 l21 (.split 7 6 l331 (.split 7 9 l22 (.split 7 10 l332 (.split 7 11 l23 (.split 7 12 l333 (.dead 7)))))))))))
noncomputable def d763 : Cert := (.split 5 0 (.leaf [3,9,5,0,7,8,10] [6,12,1,2,4,11] 2 0) (.split 5 1 l10 (.split 5 2 (.leaf [3,4,5,2] [6,0,7,8,10] 0 0) (.split 5 3 l11 (.split 5 4 (.leaf [3,4,5] [6,0,7,8,10] 1 0) (.split 5 7 (.leaf [3,9,5,7,8,10] [6,0,1,2,4,11] 2 1) (.split 5 8 (.leaf [3,9,5,8,10] [6,0,1,2,4,11] 2 1) (.split 5 9 l12 (.split 5 10 (.leaf [3,9,5,10] [6,0,1,2,4,11] 2 1) (.split 5 12 l13 (.dead 5)))))))))))
noncomputable def d765 : Cert := (.split 4 0 l253 (.split 4 1 (.leaf [3,4,1] [6,0,7,8,10] 0 0) (.split 4 2 (.leaf [3,4,2] [6,0,7,8,10] 0 0) (.split 4 3 (.leaf [3,4] [6,0,7,8,10] 0 0) (.split 4 6 (.leaf [3,9,5,11,0,7,8,10] [6,12,1,2,4] 2 0) (.split 4 7 (.leaf [3,9,5,11,10] [6,0,1,2,4,7] 2 2) (.split 4 8 (.leaf [3,9,5,11,10] [6,0,1,2,4,8] 2 2) (.split 4 9 (.leaf [3,4,9] [6,0,7,8,10] 1 0) (.split 4 11 d763 (.split 4 12 (.leaf [3,4,12,1] [6,0,7,8,10] 0 0) (.dead 4)))))))))))
noncomputable def d767 : Cert := (.split 11 1 l33 (.split 11 2 (.leaf [3,4,5,11,2] [6,0,7,8,10] 0 0) (.split 11 3 l34 (.split 11 4 (.leaf [3,4,5,11] [6,0,7,8,10] 1 0) (.split 11 5 l35 (.split 11 7 d732 (.split 11 8 d743 (.split 11 9 l36 (.split 11 10 d765 (.split 11 12 l37 (.dead 11)))))))))))
noncomputable def d784 : Cert := (.split 0 2 l223 (.split 0 3 l0 (.split 0 4 l224 (.split 0 5 l1 (.split 0 6 l225 (.split 0 8 (.leaf [3,4,5,11,7,1] [6,0,8,12] 0 1) (.split 0 9 l2 (.split 0 10 l227 (.split 0 11 l3 (.split 0 12 l228 (.dead 0)))))))))))
noncomputable def d795 : Cert := (.split 7 0 l19 (.split 7 2 l240 (.split 7 3 l20 (.split 7 4 l241 (.split 7 5 l21 (.split 7 6 l331 (.split 7 9 l22 (.split 7 10 l332 (.split 7 11 l23 (.split 7 12 l333 (.dead 7)))))))))))
noncomputable def d799 : Cert := (.split 11 1 l33 (.split 11 2 (.leaf [3,4,5,11,2] [6,0,7,8,12] 0 1) (.split 11 3 l34 (.split 11 4 (.leaf [3,4,5,11] [6,0,7,8,12] 1 1) (.split 11 5 l35 (.split 11 7 d784 (.split 11 8 d795 (.split 11 9 l36 (.split 11 10 (.leaf [3,4,5,11,10] [6,0,7,8,12] 2 1) (.split 11 12 l37 (.dead 11)))))))))))
noncomputable def d800 : Cert := (.split 8 0 (.leaf [3,9,5,11,0,7,8] [6,12,1,2,4,10] 4 0) (.split 8 3 (.leaf [3,9,5,11,0,7,8] [6,12,1,2,4,10] 0 0) (.split 8 4 d682 (.split 8 5 (.leaf [3,9,5,11,0,7,8] [6,12,1,2,4,10] 2 0) (.split 8 6 d714 (.split 8 7 (.leaf [3,9,5,11,0,7,8] [6,12,1,2,4,10] 5 0) (.split 8 9 (.leaf [3,9,5,11,0,7,8] [6,12,1,2,4,10] 1 0) (.split 8 10 d767 (.split 8 11 (.leaf [3,9,5,11,0,7,8] [6,12,1,2,4,10] 3 0) (.split 8 12 d799 (.dead 8)))))))))))
noncomputable def cert : Cert := d800

set_option maxRecDepth 100000 in
theorem ok : chkTop 13 NN 3 6 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29826_aux

theorem PEqualNP.Outside.L_lib_29826 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 9], [5, 10], [6, 11], [0, 12], [1, 8], [1, 2], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29826_aux.sound 13 PEqualNP.Outside.L_lib_29826_aux.NN 3 6 PEqualNP.Outside.L_lib_29826_aux.arcs PEqualNP.Outside.L_lib_29826_aux.cert (by decide) PEqualNP.Outside.L_lib_29826_aux.ok
