import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30067_aux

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

def NN : List (List ℕ) := [[2, 4], [8, 9, 10], [4, 5], [0, 4], [5, 11], [6, 7], [12, 13], [1, 14], [0, 3, 9, 10], [0, 3, 10], [0, 3], [5, 6], [1, 7, 13], [1, 7], [1, 3]]

def arcs : List ℕ := [2,4,40,41,42,68,69,96,100,133,139,166,167,204,205,225,238,256,259,265,266,288,291,298,320,323,357,358,385,391,397,417,423,449,451]

noncomputable def l0 : Cert := (.leaf [0,1,8] [2,4,5,7,14,3] 0 1)
noncomputable def l1 : Cert := (.leaf [0,6,12,1,8] [2,4,5,7,14,3] 0 1)
noncomputable def l2 : Cert := (.leaf [0,8] [2,4,5,7,14,3] 0 1)
noncomputable def l3 : Cert := (.leaf [0,9] [2,4,5,7,14,3] 0 1)
noncomputable def l4 : Cert := (.leaf [0,10] [2,4,5,7,14,3] 0 1)
noncomputable def l5 : Cert := (.leaf [0,11,6,12,1,8] [2,4,5,7,14,3] 0 1)
noncomputable def l6 : Cert := (.leaf [0,12,1,8] [2,4,5,7,14,3] 0 1)
noncomputable def l7 : Cert := (.leaf [0,13,1,8] [2,4,5,7,14,3] 0 1)
noncomputable def l17 : Cert := (.leaf [0,4,11,6,12,1,8] [2,5] 0 0)
noncomputable def l18 : Cert := (.leaf [0,4,11,6,12,1,8] [2,5,7] 0 0)
noncomputable def l19 : Cert := (.leaf [0,4,11,6,12,1,8] [2,5,7] 0 1)
noncomputable def l20 : Cert := (.leaf [0,4,11,6,13,1,8] [2,5,7,12] 0 2)
noncomputable def l21 : Cert := (.leaf [0,4,11,6,12,1,8] [2,5,7,13] 0 2)
noncomputable def l22 : Cert := (.leaf [0,4,11,6,12,1,8] [2,5,7,14] 0 0)
noncomputable def l23 : Cert := (.leaf [0,4,11,6,12,1,8] [2,5,7,14] 0 1)
noncomputable def l24 : Cert := (.leaf [0,4,11,6,12,1,8] [2,5,7,14] 0 2)
noncomputable def l25 : Cert := (.leaf [0,4,11,6,13,1,8] [2,5,7,14,12] 0 2)
noncomputable def l26 : Cert := (.leaf [0,4,11,6,12,1,8] [2,5,7,14,13] 0 2)
noncomputable def l42 : Cert := (.leaf [0,4,11,6,13] [2,5,7,1,8,3] 0 3)
noncomputable def l43 : Cert := (.leaf [0,4,11,6,13] [2,5,7,1,8,3] 1 3)
noncomputable def l44 : Cert := (.leaf [0,4,11,6,13] [2,5,7,1,8,3] 3 3)
noncomputable def l45 : Cert := (.leaf [0,4,11,6,13,8] [2,5,7,1,9,3] 0 3)
noncomputable def l46 : Cert := (.leaf [0,4,11,6,13,9] [2,5,7,1,8,3] 0 3)
noncomputable def l47 : Cert := (.leaf [0,4,11,6,13,10] [2,5,7,1,8,3] 0 3)
noncomputable def l48 : Cert := (.leaf [0,4,11,6,13] [2,5,7,1,8,3] 2 3)
noncomputable def l49 : Cert := (.leaf [0,4,11,6,12,13] [2,5,7,1,8,3] 4 3)
noncomputable def l58 : Cert := (.leaf [0,3] [2,5,7,1,10] 0 3)
noncomputable def l59 : Cert := (.leaf [0,3] [2,5,7,1,10] 0 0)
noncomputable def l60 : Cert := (.leaf [0,3] [2,4,5,7,1,10] 0 1)
noncomputable def l61 : Cert := (.leaf [0,3] [2,5,7,1,10] 0 1)
noncomputable def l62 : Cert := (.leaf [0,3] [2,5,6,12,1,10] 0 2)
noncomputable def l63 : Cert := (.leaf [0,3] [2,5,7,1,10] 0 2)
noncomputable def l64 : Cert := (.leaf [0,3] [2,5,7,1,8,10] 0 4)
noncomputable def l65 : Cert := (.leaf [0,3] [2,5,7,1,9,10] 0 4)
noncomputable def l66 : Cert := (.leaf [0,3] [2,5,7,1,10,11] 0 1)
noncomputable def l67 : Cert := (.leaf [0,3] [2,5,6,12,1,10] 0 3)
noncomputable def l68 : Cert := (.leaf [0,3] [2,5,6,13,1,10] 0 3)
noncomputable def l69 : Cert := (.leaf [0,3] [2,5,7,1,10,14] 0 3)
noncomputable def l105 : Cert := (.leaf [0,5,7,1,8] [2,4,11] 0 0)
noncomputable def l106 : Cert := (.leaf [0,5,7,1,8] [2,4,11,3] 0 1)
noncomputable def l107 : Cert := (.leaf [0,5,6,12,1,8] [2,4,11,7,14,3] 0 1)
noncomputable def l110 : Cert := (.leaf [0,5,7,1,8] [2,4,11,14,3] 0 1)
noncomputable def l140 : Cert := (.leaf [0,7,14,3] [2,5,6,12,1,10] 0 4)
noncomputable def l141 : Cert := (.leaf [0,7,14,3] [2,5,6,12,1,10] 0 0)
noncomputable def l142 : Cert := (.leaf [0,7,14,3] [2,4,5,6,12,1,10] 0 1)
noncomputable def l143 : Cert := (.leaf [0,7,14,3] [2,5,6,12,1,10] 0 1)
noncomputable def l144 : Cert := (.leaf [0,7,14,3] [2,5,6,12,1,10] 0 2)
noncomputable def l145 : Cert := (.leaf [0,7,14,3] [2,5,6,12,1,8,10] 0 5)
noncomputable def l146 : Cert := (.leaf [0,7,14,3] [2,5,6,12,1,9,10] 0 5)
noncomputable def l147 : Cert := (.leaf [0,7,14,3] [2,4,11,6,12,1,10] 0 2)
noncomputable def l148 : Cert := (.leaf [0,7,14,3] [2,5,6,12,1,10] 0 3)
noncomputable def l149 : Cert := (.leaf [0,7,14,3] [2,5,6,13,1,10] 0 3)
noncomputable def l153 : Cert := (.leaf [0,7,1,8] [2,5,6,13] 0 0)
noncomputable def l154 : Cert := (.leaf [0,7,1,8] [2,4,5,6,13,3] 0 1)
noncomputable def l155 : Cert := (.leaf [0,7,1,8] [2,5,6,13] 0 1)
noncomputable def l156 : Cert := (.leaf [0,7,1,8] [2,4,5,6,13,14,3] 0 1)
noncomputable def l163 : Cert := (.leaf [0,14,1,8] [2,4,5,3] 0 1)
noncomputable def l164 : Cert := (.leaf [0,14,3] [2,4,5] 0 1)
noncomputable def l165 : Cert := (.leaf [0,14,1,9] [2,4,5,8,3] 0 1)
noncomputable def l166 : Cert := (.leaf [0,14,1,8] [2,4,5,9,3] 0 1)
noncomputable def l167 : Cert := (.leaf [0,14,1,8] [2,4,5,10,3] 0 1)
noncomputable def l168 : Cert := (.leaf [0,14,3] [2,5,11] 0 1)
noncomputable def l172 : Cert := (.leaf [0,14,1,8] [2,4,5,7,3] 0 1)
noncomputable def l173 : Cert := (.leaf [0,14,3] [2,4,5,7] 0 1)
noncomputable def l174 : Cert := (.leaf [0,14,3] [2,5,6,12,7] 0 2)
noncomputable def l175 : Cert := (.leaf [0,14,1,9] [2,4,5,7,8,3] 0 1)
noncomputable def l176 : Cert := (.leaf [0,14,1,8] [2,4,5,7,9,3] 0 1)
noncomputable def l177 : Cert := (.leaf [0,14,1,8] [2,4,5,7,10,3] 0 1)
noncomputable def l178 : Cert := (.leaf [0,14,3] [2,5,7,11] 0 1)
noncomputable def l179 : Cert := (.leaf [0,14,3] [2,5,7,1,10] 0 3)
noncomputable def l180 : Cert := (.leaf [0,14,3] [2,5,7,1,10] 0 0)
noncomputable def l181 : Cert := (.leaf [0,14,3] [2,4,5,7,1,10] 0 1)
noncomputable def l182 : Cert := (.leaf [0,14,3] [2,5,7,1,10] 0 1)
noncomputable def l183 : Cert := (.leaf [0,14,3] [2,5,6,12,1,10] 0 2)
noncomputable def l184 : Cert := (.leaf [0,14,3] [2,5,7,1,10] 0 2)
noncomputable def l185 : Cert := (.leaf [0,14,3] [2,5,7,1,8,10] 0 4)
noncomputable def l186 : Cert := (.leaf [0,14,3] [2,5,7,1,9,10] 0 4)
noncomputable def l187 : Cert := (.leaf [0,14,3] [2,5,7,1,10,11] 0 1)
noncomputable def l188 : Cert := (.leaf [0,14,3] [2,5,6,12,1,10] 0 3)
noncomputable def l189 : Cert := (.leaf [0,14,3] [2,5,6,13,1,10] 0 3)
noncomputable def l192 : Cert := (.leaf [0,14,3] [2,5,6,13] 0 0)
noncomputable def l193 : Cert := (.leaf [0,14,1,8] [2,4,5,6,13,3] 0 1)
noncomputable def l194 : Cert := (.leaf [0,14,3] [2,5,6,13] 0 1)
noncomputable def l230 : Cert := (.leaf [0,4,11] [2,5,6,12,1,8,3] 0 2)
noncomputable def l231 : Cert := (.leaf [0,4,11,1,8] [2,5,6,12,7,14,3] 0 2)
noncomputable def l232 : Cert := (.leaf [0,4,11] [2,5,6,12,1,8,3] 1 2)
noncomputable def l233 : Cert := (.leaf [0,4,11,8] [2,5,6,12,1,9,3] 0 2)
noncomputable def l234 : Cert := (.leaf [0,4,11,9] [2,5,6,12,1,8,3] 0 2)
noncomputable def l235 : Cert := (.leaf [0,4,11,10] [2,5,6,12,1,8,3] 0 2)
noncomputable def l236 : Cert := (.leaf [0,4,11,12,1,8] [2,5,6,13,7,14,3] 0 2)
noncomputable def l237 : Cert := (.leaf [0,4,11,13,1,8] [2,5,6,12,7,14,3] 0 2)
noncomputable def l277 : Cert := (.leaf [0,7,1,8] [2,4,5,6,13] 0 1)
noncomputable def l278 : Cert := (.leaf [0,7,1,8] [2,5,6,13] 0 2)
noncomputable def l282 : Cert := (.leaf [0,7,1,8] [2,4,11,6,13] 0 2)
noncomputable def l283 : Cert := (.leaf [0,7,1,8] [2,5,6,12,13] 0 3)
noncomputable def l292 : Cert := (.leaf [0,4,11,6,13] [2,5,7,1,10] 0 2)
noncomputable def l293 : Cert := (.leaf [0,4,11,6,13] [2,5,7,1,10,14] 0 3)
noncomputable def l299 : Cert := (.leaf [0,14,3] [2,4,5,6,13] 0 1)
noncomputable def l300 : Cert := (.leaf [0,14,3] [2,5,6,13] 0 2)
noncomputable def l304 : Cert := (.leaf [0,14,3] [2,4,11,6,13] 0 2)
noncomputable def l305 : Cert := (.leaf [0,14,3] [2,5,6,12,13] 0 3)
noncomputable def l306 : Cert := (.leaf [0,14] [2,4,5,7,1,8,3] 0 1)
noncomputable def l307 : Cert := (.leaf [0,14,8] [2,4,5,7,1,9,3] 0 1)
noncomputable def l308 : Cert := (.leaf [0,14,9] [2,4,5,7,1,8,3] 0 1)
noncomputable def l309 : Cert := (.leaf [0,14,10] [2,4,5,7,1,8,3] 0 1)
noncomputable def l322 : Cert := (.leaf [0,4,11,6,12,7] [2,5,1,10,14] 0 2)
noncomputable def l323 : Cert := (.leaf [0,4,11,6,13,7] [2,5,12,1,10,14] 0 3)
noncomputable def l324 : Cert := (.leaf [0,4,11,6,12,7] [2,5,13,1,10,14] 0 3)
noncomputable def l325 : Cert := (.leaf [0,4,11,6,12,7] [2,5,14,1,10] 0 2)
noncomputable def l327 : Cert := (.leaf [0,4,5] [2,7,1,10,14] 0 2)
noncomputable def l330 : Cert := (.leaf [0,14,6,13] [2,4,5,7,1,8,3] 1 1)
noncomputable def l331 : Cert := (.leaf [0,4] [2,5,7,14,3,11] 0 1)
noncomputable def l332 : Cert := (.leaf [0,4,1,8] [2,5,7,14,3,11] 0 1)
noncomputable def l333 : Cert := (.leaf [0,4,6,12,1,8] [2,5,7,14,3,11] 0 1)
noncomputable def l334 : Cert := (.leaf [0,4,8] [2,5,7,14,3,11] 0 1)
noncomputable def l335 : Cert := (.leaf [0,4,9] [2,5,7,14,3,11] 0 1)
noncomputable def l336 : Cert := (.leaf [0,4,10] [2,5,7,14,3,11] 0 1)
noncomputable def l337 : Cert := (.leaf [0,4,12,1,8] [2,5,7,14,3,11] 0 1)
noncomputable def l338 : Cert := (.leaf [0,4,13,1,8] [2,5,7,14,3,11] 0 1)
noncomputable def d13 : Cert := (.split 10 1 l58 (.split 10 2 l59 (.split 10 4 l60 (.split 10 5 l61 (.split 10 6 l62 (.split 10 7 l63 (.split 10 8 l64 (.split 10 9 l65 (.split 10 11 l66 (.split 10 12 l67 (.split 10 13 l68 (.split 10 14 l69 (.dead 10)))))))))))))
noncomputable def d27 : Cert := (.split 13 0 l42 (.split 13 2 (.leaf [0,5,7,1,8] [2,4,11,6,13] 0 0) (.split 13 3 (.leaf [0,5,7,1,8] [2,4,11,6,13,3] 0 1) (.split 13 4 l43 (.split 13 5 (.leaf [0,5,6,13] [2,4,11,1,8,3] 1 3) (.split 13 6 l44 (.split 13 8 l45 (.split 13 9 l46 (.split 13 10 l47 (.split 13 11 l48 (.split 13 12 l49 (.split 13 14 (.leaf [0,5,7,1,8] [2,4,11,6,13,14,3] 0 1) (.dead 13)))))))))))))
noncomputable def d38 : Cert := (.split 11 0 (.leaf [0,4,11] [2,5,7,1,8,3] 0 3) (.split 11 1 d27 (.split 11 2 l105 (.split 11 3 l106 (.split 11 4 (.leaf [0,4,11] [2,5,7,1,8,3] 1 3) (.split 11 7 l107 (.split 11 8 (.leaf [0,4,11,8] [2,5,7,1,9,3] 0 3) (.split 11 9 (.leaf [0,4,11,9] [2,5,7,1,8,3] 0 3) (.split 11 10 (.leaf [0,4,11,10] [2,5,7,1,8,3] 0 3) (.split 11 12 (.leaf [0,5,6,13,1,8] [2,4,11,12,7,14,3] 0 1) (.split 11 13 (.leaf [0,5,6,12,1,8] [2,4,11,13,7,14,3] 0 1) (.split 11 14 l110 (.dead 11)))))))))))))
noncomputable def d52 : Cert := (.split 13 0 l42 (.split 13 2 l153 (.split 13 3 l154 (.split 13 4 l43 (.split 13 5 l155 (.split 13 6 l44 (.split 13 8 l45 (.split 13 9 l46 (.split 13 10 l47 (.split 13 11 l48 (.split 13 12 l49 (.split 13 14 l156 (.dead 13)))))))))))))
noncomputable def d93 : Cert := (.split 14 0 (.leaf [0,14] [2,5,7,1,8,3] 0 3) (.split 14 2 l22 (.split 14 4 (.leaf [0,4,11,6,13,14] [2,5,7,1,8,3] 1 3) (.split 14 5 l23 (.split 14 6 (.leaf [0,14,6,13] [2,5,7,1,8,3] 1 3) (.split 14 7 l24 (.split 14 8 (.leaf [0,14,8] [2,5,7,1,9,3] 0 3) (.split 14 9 (.leaf [0,14,9] [2,5,7,1,8,3] 0 3) (.split 14 10 (.leaf [0,14,10] [2,5,7,1,8,3] 0 3) (.split 14 11 (.leaf [0,14,11,6,13] [2,5,7,1,8,3] 1 3) (.split 14 12 l25 (.split 14 13 l26 (.dead 14)))))))))))))
noncomputable def d94 : Cert := (.split 13 0 l42 (.split 13 2 l192 (.split 13 3 l193 (.split 13 4 l43 (.split 13 5 l194 (.split 13 6 l44 (.split 13 8 l45 (.split 13 9 l46 (.split 13 10 l47 (.split 13 11 l48 (.split 13 12 l49 (.split 13 14 d93 (.dead 13)))))))))))))
noncomputable def d95 : Cert := (.split 10 1 l179 (.split 10 2 l180 (.split 10 4 l181 (.split 10 5 l182 (.split 10 6 l183 (.split 10 7 l184 (.split 10 8 l185 (.split 10 9 l186 (.split 10 11 l187 (.split 10 12 l188 (.split 10 13 l189 (.split 10 14 d94 (.dead 10)))))))))))))
noncomputable def d107 : Cert := (.split 2 0 d95 (.split 2 1 (.leaf [0,4,5,7] [2,1,8,3] 0 1) (.split 2 3 (.leaf [0,4,5,7] [2,3,1,8] 0 1) (.split 2 6 (.leaf [0,4,5,7] [2,6,12,1,8,3] 0 3) (.split 2 7 (.leaf [0,4,5] [2,7,1,8,3] 0 2) (.split 2 8 (.leaf [0,4,5,7] [2,8,3,1] 0 1) (.split 2 9 (.leaf [0,4,5,7] [2,9,3,1] 0 1) (.split 2 10 (.leaf [0,4,5,7] [2,10,3,1] 0 1) (.split 2 11 (.leaf [0,4,5,7] [2,11,6,12,1,8,3] 0 4) (.split 2 12 (.leaf [0,4,5,7] [2,12,1,8,3] 0 2) (.split 2 13 (.leaf [0,4,5,7] [2,13,1,8,3] 0 2) (.split 2 14 (.leaf [0,4,5,7] [2,14,1,8,3] 0 2) (.dead 2)))))))))))))
noncomputable def d119 : Cert := (.split 5 0 d107 (.split 5 1 (.leaf [0,4,11,6,12,7] [2,5,1,8,3] 0 2) (.split 5 2 l17 (.split 5 3 l163 (.split 5 4 l164 (.split 5 8 l165 (.split 5 9 l166 (.split 5 10 l167 (.split 5 11 l168 (.split 5 12 (.leaf [0,4,11,6,13,7] [2,5,12,1,8,3] 0 3) (.split 5 13 (.leaf [0,4,11,6,12,7] [2,5,13,1,8,3] 0 3) (.split 5 14 (.leaf [0,4,11,6,12,7] [2,5,14,1,8,3] 0 3) (.dead 5)))))))))))))
noncomputable def d131 : Cert := (.split 7 0 d119 (.split 7 2 l18 (.split 7 3 l172 (.split 7 4 l173 (.split 7 5 l19 (.split 7 6 l174 (.split 7 8 l175 (.split 7 9 l176 (.split 7 10 l177 (.split 7 11 l178 (.split 7 12 l20 (.split 7 13 l21 (.dead 7)))))))))))))
noncomputable def d132 : Cert := (.split 0 1 l0 (.split 0 3 d13 (.split 0 5 d38 (.split 0 6 l1 (.split 0 7 d52 (.split 0 8 l2 (.split 0 9 l3 (.split 0 10 l4 (.split 0 11 l5 (.split 0 12 l6 (.split 0 13 l7 (.split 0 14 d131 (.dead 0)))))))))))))
noncomputable def d148 : Cert := (.split 10 1 l58 (.split 10 2 l59 (.split 10 4 l60 (.split 10 5 l61 (.split 10 6 l62 (.split 10 7 l63 (.split 10 8 l64 (.split 10 9 l65 (.split 10 11 l66 (.split 10 12 l67 (.split 10 13 l68 (.split 10 14 l69 (.dead 10)))))))))))))
noncomputable def d161 : Cert := (.split 11 0 l230 (.split 11 1 l231 (.split 11 2 l105 (.split 11 3 l106 (.split 11 4 l232 (.split 11 7 l107 (.split 11 8 l233 (.split 11 9 l234 (.split 11 10 l235 (.split 11 12 l236 (.split 11 13 l237 (.split 11 14 l110 (.dead 11)))))))))))))
noncomputable def d180 : Cert := (.split 10 1 l140 (.split 10 2 l141 (.split 10 4 l142 (.split 10 5 l143 (.split 10 6 l144 (.split 10 7 l292 (.split 10 8 l145 (.split 10 9 l146 (.split 10 11 l147 (.split 10 12 l148 (.split 10 13 l149 (.split 10 14 l293 (.dead 10)))))))))))))
noncomputable def d192 : Cert := (.split 13 0 d180 (.split 13 2 l153 (.split 13 3 l154 (.split 13 4 l277 (.split 13 5 l155 (.split 13 6 l278 (.split 13 8 (.leaf [0,7,1,9] [2,5,6,13,8,3] 0 2) (.split 13 9 (.leaf [0,7,1,8] [2,5,6,13,9,3] 0 2) (.split 13 10 (.leaf [0,7,1,8] [2,5,6,13,10,3] 0 2) (.split 13 11 l282 (.split 13 12 l283 (.split 13 14 l156 (.dead 13)))))))))))))
noncomputable def d199 : Cert := (.split 11 0 l230 (.split 11 1 l231 (.split 11 2 (.leaf [0,7,1,8] [2,4,11] 0 0) (.split 11 3 (.leaf [0,7,1,8] [2,4,11,3] 0 1) (.split 11 4 l232 (.split 11 7 d192 (.split 11 8 l233 (.split 11 9 l234 (.split 11 10 l235 (.split 11 12 l236 (.split 11 13 l237 (.split 11 14 (.leaf [0,7,1,8] [2,4,11,14,3] 0 1) (.dead 11)))))))))))))
noncomputable def d251 : Cert := (.split 14 0 l306 (.split 14 2 l22 (.split 14 4 (.leaf [0,4,11,14] [2,5,6,12,1,8,3] 1 2) (.split 14 5 l23 (.split 14 6 l330 (.split 14 7 l24 (.split 14 8 l307 (.split 14 9 l308 (.split 14 10 l309 (.split 14 11 (.leaf [0,14,11] [2,4,5,7,1,8,3] 1 1) (.split 14 12 l25 (.split 14 13 l26 (.dead 14)))))))))))))
noncomputable def d252 : Cert := (.split 13 0 l293 (.split 13 2 l192 (.split 13 3 l193 (.split 13 4 l299 (.split 13 5 l194 (.split 13 6 l300 (.split 13 8 (.leaf [0,14,1,9] [2,5,6,13,8,3] 0 2) (.split 13 9 (.leaf [0,14,1,8] [2,5,6,13,9,3] 0 2) (.split 13 10 (.leaf [0,14,1,8] [2,5,6,13,10,3] 0 2) (.split 13 11 l304 (.split 13 12 l305 (.split 13 14 d251 (.dead 13)))))))))))))
noncomputable def d253 : Cert := (.split 11 0 l230 (.split 11 1 l231 (.split 11 2 (.leaf [0,14,3] [2,4,11] 0 0) (.split 11 3 (.leaf [0,14,1,8] [2,4,11,3] 0 1) (.split 11 4 l232 (.split 11 7 (.leaf [0,4,11,7] [2,5,6,12,1,8,3] 0 2) (.split 11 8 l233 (.split 11 9 l234 (.split 11 10 l235 (.split 11 12 l236 (.split 11 13 l237 (.split 11 14 d252 (.dead 11)))))))))))))
noncomputable def d265 : Cert := (.split 2 0 d253 (.split 2 1 (.leaf [0,4,5,7] [2,1,8,3,6,12] 0 1) (.split 2 3 (.leaf [0,4,5,7] [2,3,6,12,1,8] 0 1) (.split 2 6 (.leaf [0,4,5,7] [2,6,12,1,8,3] 0 1) (.split 2 7 l327 (.split 2 8 (.leaf [0,4,5,7] [2,8,3,6,12,1] 0 1) (.split 2 9 (.leaf [0,4,5,7] [2,9,3,6,12,1] 0 1) (.split 2 10 (.leaf [0,4,5,7] [2,10,3,6,12,1] 0 1) (.split 2 11 (.leaf [0,4,5,7] [2,11,6,12,1,8,3] 0 2) (.split 2 12 (.leaf [0,4,5,7] [2,12,1,8,3,6] 0 1) (.split 2 13 (.leaf [0,4,5,7] [2,13,1,8,3,6] 0 1) (.split 2 14 (.leaf [0,4,5,7] [2,14,1,8,3,6,12] 0 2) (.dead 2)))))))))))))
noncomputable def d277 : Cert := (.split 5 0 d265 (.split 5 1 l322 (.split 5 2 l17 (.split 5 3 l163 (.split 5 4 l164 (.split 5 8 l165 (.split 5 9 l166 (.split 5 10 l167 (.split 5 11 l168 (.split 5 12 l323 (.split 5 13 l324 (.split 5 14 l325 (.dead 5)))))))))))))
noncomputable def d278 : Cert := (.split 10 1 l179 (.split 10 2 l180 (.split 10 4 l181 (.split 10 5 l182 (.split 10 6 l183 (.split 10 7 l184 (.split 10 8 l185 (.split 10 9 l186 (.split 10 11 l187 (.split 10 12 l188 (.split 10 13 l189 (.split 10 14 d277 (.dead 10)))))))))))))
noncomputable def d290 : Cert := (.split 7 0 d278 (.split 7 2 l18 (.split 7 3 l172 (.split 7 4 l173 (.split 7 5 l19 (.split 7 6 l174 (.split 7 8 l175 (.split 7 9 l176 (.split 7 10 l177 (.split 7 11 l178 (.split 7 12 l20 (.split 7 13 l21 (.dead 7)))))))))))))
noncomputable def d291 : Cert := (.split 0 1 l0 (.split 0 3 d148 (.split 0 5 d161 (.split 0 6 l1 (.split 0 7 d199 (.split 0 8 l2 (.split 0 9 l3 (.split 0 10 l4 (.split 0 11 l5 (.split 0 12 l6 (.split 0 13 l7 (.split 0 14 d290 (.dead 0)))))))))))))
noncomputable def d309 : Cert := (.split 10 1 l58 (.split 10 2 l59 (.split 10 4 l60 (.split 10 5 l61 (.split 10 6 l62 (.split 10 7 l63 (.split 10 8 l64 (.split 10 9 l65 (.split 10 11 l66 (.split 10 12 l67 (.split 10 13 l68 (.split 10 14 l69 (.dead 10)))))))))))))
noncomputable def d322 : Cert := (.split 4 0 l331 (.split 4 1 l332 (.split 4 2 (.leaf [0,5,7,1,8] [2,4] 0 0) (.split 4 3 (.leaf [0,5,7,1,8] [2,4,3] 0 1) (.split 4 6 l333 (.split 4 7 (.leaf [0,5,6,12,1,8] [2,4,7,14,3] 0 1) (.split 4 8 l334 (.split 4 9 l335 (.split 4 10 l336 (.split 4 12 l337 (.split 4 13 l338 (.split 4 14 (.leaf [0,5,7,1,8] [2,4,14,3] 0 1) (.dead 4)))))))))))))
noncomputable def d341 : Cert := (.split 10 1 l140 (.split 10 2 l141 (.split 10 4 l142 (.split 10 5 l143 (.split 10 6 l144 (.split 10 7 l292 (.split 10 8 l145 (.split 10 9 l146 (.split 10 11 l147 (.split 10 12 l148 (.split 10 13 l149 (.split 10 14 l293 (.dead 10)))))))))))))
noncomputable def d353 : Cert := (.split 13 0 d341 (.split 13 2 l153 (.split 13 3 l154 (.split 13 4 l277 (.split 13 5 l155 (.split 13 6 l278 (.split 13 8 (.leaf [0,7,1,9] [2,4,5,6,13,8,3] 0 1) (.split 13 9 (.leaf [0,7,1,8] [2,4,5,6,13,9,3] 0 1) (.split 13 10 (.leaf [0,7,1,8] [2,4,5,6,13,10,3] 0 1) (.split 13 11 l282 (.split 13 12 l283 (.split 13 14 l156 (.dead 13)))))))))))))
noncomputable def d360 : Cert := (.split 4 0 l331 (.split 4 1 l332 (.split 4 2 (.leaf [0,7,1,8] [2,4] 0 0) (.split 4 3 (.leaf [0,7,1,8] [2,4,3] 0 1) (.split 4 6 l333 (.split 4 7 d353 (.split 4 8 l334 (.split 4 9 l335 (.split 4 10 l336 (.split 4 12 l337 (.split 4 13 l338 (.split 4 14 (.leaf [0,7,1,8] [2,4,14,3] 0 1) (.dead 4)))))))))))))
noncomputable def d412 : Cert := (.split 14 0 l306 (.split 14 2 l22 (.split 14 4 (.leaf [0,4,14] [2,5,7,1,8,3,11] 1 1) (.split 14 5 l23 (.split 14 6 l330 (.split 14 7 l24 (.split 14 8 l307 (.split 14 9 l308 (.split 14 10 l309 (.split 14 11 (.leaf [0,14,11,6,13] [2,4,5,7,1,8,3] 1 1) (.split 14 12 l25 (.split 14 13 l26 (.dead 14)))))))))))))
noncomputable def d413 : Cert := (.split 13 0 l293 (.split 13 2 l192 (.split 13 3 l193 (.split 13 4 l299 (.split 13 5 l194 (.split 13 6 l300 (.split 13 8 (.leaf [0,14,1,9] [2,4,5,6,13,8,3] 0 1) (.split 13 9 (.leaf [0,14,1,8] [2,4,5,6,13,9,3] 0 1) (.split 13 10 (.leaf [0,14,1,8] [2,4,5,6,13,10,3] 0 1) (.split 13 11 l304 (.split 13 12 l305 (.split 13 14 d412 (.dead 13)))))))))))))
noncomputable def d425 : Cert := (.split 2 0 d413 (.split 2 1 (.leaf [0,4,5,7] [2,1,8,3,11,6,12] 0 1) (.split 2 3 (.leaf [0,4,5,7] [2,3,11,6,12,1,8] 0 1) (.split 2 6 (.leaf [0,4,5,7] [2,6,12,1,8,3,11] 0 1) (.split 2 7 l327 (.split 2 8 (.leaf [0,4,5,7] [2,8,3,11,6,12,1] 0 1) (.split 2 9 (.leaf [0,4,5,7] [2,9,3,11,6,12,1] 0 1) (.split 2 10 (.leaf [0,4,5,7] [2,10,3,11,6,12,1] 0 1) (.split 2 11 (.leaf [0,4,5,7] [2,11,6,12,1,8,3] 0 1) (.split 2 12 (.leaf [0,4,5,7] [2,12,1,8,3,11,6] 0 1) (.split 2 13 (.leaf [0,4,5,7] [2,13,1,8,3,11,6] 0 1) (.split 2 14 (.leaf [0,4,5,7] [2,14,1,8,3,11,6,12] 0 2) (.dead 2)))))))))))))
noncomputable def d437 : Cert := (.split 5 0 d425 (.split 5 1 l322 (.split 5 2 l17 (.split 5 3 l163 (.split 5 4 l164 (.split 5 8 l165 (.split 5 9 l166 (.split 5 10 l167 (.split 5 11 l168 (.split 5 12 l323 (.split 5 13 l324 (.split 5 14 l325 (.dead 5)))))))))))))
noncomputable def d438 : Cert := (.split 10 1 l179 (.split 10 2 l180 (.split 10 4 l181 (.split 10 5 l182 (.split 10 6 l183 (.split 10 7 l184 (.split 10 8 l185 (.split 10 9 l186 (.split 10 11 l187 (.split 10 12 l188 (.split 10 13 l189 (.split 10 14 d437 (.dead 10)))))))))))))
noncomputable def d439 : Cert := (.split 4 0 l331 (.split 4 1 l332 (.split 4 2 (.leaf [0,14,3] [2,4] 0 0) (.split 4 3 (.leaf [0,14,1,8] [2,4,3] 0 1) (.split 4 6 l333 (.split 4 7 (.leaf [0,4,7] [2,5,6,12,1,8,3,11] 0 1) (.split 4 8 l334 (.split 4 9 l335 (.split 4 10 l336 (.split 4 12 l337 (.split 4 13 l338 (.split 4 14 d438 (.dead 4)))))))))))))
noncomputable def d451 : Cert := (.split 7 0 d439 (.split 7 2 l18 (.split 7 3 l172 (.split 7 4 l173 (.split 7 5 l19 (.split 7 6 l174 (.split 7 8 l175 (.split 7 9 l176 (.split 7 10 l177 (.split 7 11 l178 (.split 7 12 l20 (.split 7 13 l21 (.dead 7)))))))))))))
noncomputable def d452 : Cert := (.split 0 1 l0 (.split 0 3 d309 (.split 0 5 d322 (.split 0 6 l1 (.split 0 7 d360 (.split 0 8 l2 (.split 0 9 l3 (.split 0 10 l4 (.split 0 11 l5 (.split 0 12 l6 (.split 0 13 l7 (.split 0 14 d451 (.dead 0)))))))))))))
noncomputable def d456 : Cert := (.split 3 1 d132 (.split 3 2 (.leaf [0,4,11,6,12,1,8] [2,5,7,14,3] 0 0) (.split 3 5 (.leaf [0,4,11,6,12,1,8] [2,5,7,14,3] 0 1) (.split 3 6 d291 (.split 3 7 (.leaf [0,4,11,6,12,1,8] [2,5,7,14,3] 0 2) (.split 3 8 (.leaf [0,4,11,6,12,1,9] [2,5,7,14,3,8] 0 4) (.split 3 9 (.leaf [0,4,11,6,12,1,8] [2,5,7,14,3,9] 0 4) (.split 3 10 (.leaf [0,4,11,6,12,1,8] [2,5,7,14,3,10] 0 4) (.split 3 11 d452 (.split 3 12 (.leaf [0,4,11,6,13,1,8] [2,5,7,14,3,12] 0 2) (.split 3 13 (.leaf [0,4,11,6,12,1,8] [2,5,7,14,3,13] 0 2) (.split 3 14 (.leaf [0,4,11,6,12,1,8] [2,5,7,14,3] 0 3) (.dead 3)))))))))))))
noncomputable def cert : Cert := d456

set_option maxRecDepth 100000 in
theorem ok : chkTop 15 NN 0 2 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30067_aux

theorem PEqualNP.Outside.L_lib_30067 : let N : List (List ℕ) := [[2, 4], [8, 9, 10], [4, 5], [0, 4], [5, 11], [6, 7], [12, 13], [1, 14], [0, 3, 9, 10], [0, 3, 10], [0, 3], [5, 6], [1, 7, 13], [1, 7], [1, 3]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30067_aux.sound 15 PEqualNP.Outside.L_lib_30067_aux.NN 0 2 PEqualNP.Outside.L_lib_30067_aux.arcs PEqualNP.Outside.L_lib_30067_aux.cert (by decide) PEqualNP.Outside.L_lib_30067_aux.ok
