import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29749_aux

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

def NN : List (List ℕ) := [[12, 13], [6, 15], [7, 8], [4, 10], [0, 11], [1, 6], [2, 3], [3, 8, 9], [3, 4, 9], [3, 4], [0, 4], [0, 5], [5, 13, 14], [1, 5, 14], [1, 5], [2, 6]]

def arcs : List ℕ := [12,13,38,47,71,72,100,106,128,139,161,166,194,195,227,232,233,259,260,265,291,292,320,324,352,357,389,397,398,417,421,430,449,453,482,486]

noncomputable def l6 : Cert := (.leaf [0,13,5,6,3,4] [1,12,14] 0 0)
noncomputable def l7 : Cert := (.leaf [0,12,5,6,3,4] [1,13] 0 0)
noncomputable def l8 : Cert := (.leaf [0,12,5,6,3,4] [1,14] 0 0)
noncomputable def l14 : Cert := (.leaf [0,12,5,6,3,10] [1,15,2,8,4] 0 0)
noncomputable def l15 : Cert := (.leaf [0,12,5,6,3,10] [1,15,2,8,4] 0 2)
noncomputable def l16 : Cert := (.leaf [0,12,5,6,3,10] [1,15,2,7,8,4] 0 3)
noncomputable def l17 : Cert := (.leaf [0,12,5,6,3,10] [1,15,2,8,4] 0 3)
noncomputable def l18 : Cert := (.leaf [0,12,5,6,3,10] [1,15,2,7,9,4] 0 4)
noncomputable def l19 : Cert := (.leaf [0,13,5,6,3,10] [1,15,2,8,4,12,14] 0 0)
noncomputable def l20 : Cert := (.leaf [0,12,5,6,3,10] [1,15,2,8,4,13] 0 0)
noncomputable def l21 : Cert := (.leaf [0,12,5,6,3,10] [1,15,2,8,4,14] 0 0)
noncomputable def l22 : Cert := (.leaf [0,12,5,6,3,10] [1,15,2,8,4] 0 1)
noncomputable def l23 : Cert := (.leaf [0,12,5,6,3,4] [1,15,2,7,9] 0 0)
noncomputable def l24 : Cert := (.leaf [0,12,5,6,3,4] [1,15,2,7,9] 0 2)
noncomputable def l25 : Cert := (.leaf [0,12,5,6,3,4] [1,15,2,7,9] 0 3)
noncomputable def l26 : Cert := (.leaf [0,12,5,6,3,4] [1,15,2,8,9] 0 3)
noncomputable def l27 : Cert := (.leaf [0,13,5,6,3,4] [1,15,2,7,9,12,14] 0 0)
noncomputable def l28 : Cert := (.leaf [0,12,5,6,3,4] [1,15,2,7,9,13] 0 0)
noncomputable def l29 : Cert := (.leaf [0,12,5,6,3,4] [1,15,2,7,9,14] 0 0)
noncomputable def l30 : Cert := (.leaf [0,12,5,6,3,4] [1,15,2,7,9] 0 1)
noncomputable def l41 : Cert := (.leaf [0,12,14] [1,6,3,4,11,5] 0 0)
noncomputable def l42 : Cert := (.leaf [0,12,14,3,10] [1,6,2,8,4,11,5] 0 0)
noncomputable def l43 : Cert := (.leaf [0,12,14,6,3,10] [1,15,2,8,4,11,5] 0 0)
noncomputable def l44 : Cert := (.leaf [0,12,14,7,3,10] [1,6,2,8,4,11,5] 0 0)
noncomputable def l45 : Cert := (.leaf [0,12,14,8,3,10] [1,6,2,7,9,4,11,5] 0 0)
noncomputable def l46 : Cert := (.leaf [0,12,14,9,3,10] [1,6,2,8,4,11,5] 0 0)
noncomputable def l47 : Cert := (.leaf [0,12,14,10] [1,6,3,4,11,5] 0 0)
noncomputable def l48 : Cert := (.leaf [0,12,14] [1,6,3,4,11,5] 1 0)
noncomputable def l49 : Cert := (.leaf [0,13,14] [1,6,3,4,11,5] 1 0)
noncomputable def l50 : Cert := (.leaf [0,12,5,6,3,4] [1,15] 0 0)
noncomputable def l51 : Cert := (.leaf [0,13,5,6,3,4] [1,15,12,14] 0 0)
noncomputable def l52 : Cert := (.leaf [0,12,5,6,3,4] [1,15,13] 0 0)
noncomputable def l53 : Cert := (.leaf [0,12,5,6,3,4] [1,15,14] 0 0)
noncomputable def l54 : Cert := (.leaf [0,12,5] [1,6,3,4,11] 0 2)
noncomputable def l55 : Cert := (.leaf [0,12,5,10] [1,6,3,4,11] 0 2)
noncomputable def l56 : Cert := (.leaf [0,12,5] [1,6,3,4,11] 1 2)
noncomputable def l57 : Cert := (.leaf [0,13,5] [1,6,3,4,11] 1 2)
noncomputable def l58 : Cert := (.leaf [0,12,5,14] [1,6,3,4,11] 2 2)
noncomputable def l59 : Cert := (.leaf [0,12,5,6] [1,15,2,7,3,4,11] 0 4)
noncomputable def l60 : Cert := (.leaf [0,12,5,6] [1,15,2,7,3,4,11] 2 4)
noncomputable def l61 : Cert := (.leaf [0,12,5,6,10] [1,15,2,7,3,4,11] 0 4)
noncomputable def l62 : Cert := (.leaf [0,12,5,6] [1,15,2,7,3,4,11] 1 4)
noncomputable def l63 : Cert := (.leaf [0,13,5,6] [1,15,2,7,3,4,11] 1 4)
noncomputable def l64 : Cert := (.leaf [0,12,5,6,14] [1,15,2,7,3,4,11] 2 4)
noncomputable def l66 : Cert := (.leaf [0,12,5,11] [1,6,3,4] 0 2)
noncomputable def l67 : Cert := (.leaf [0,12,5,6,11] [1,15,2,7,3,4] 0 4)
noncomputable def l68 : Cert := (.leaf [0,12,14,11] [1,6,3,4] 0 2)
noncomputable def l78 : Cert := (.leaf [0,12,14,2,8,4] [1,6,3] 0 0)
noncomputable def l87 : Cert := (.leaf [0,12,14,2,8,4] [1,6,3,15] 0 1)
noncomputable def l88 : Cert := (.leaf [0,12,14,2,8,4] [1,6] 0 0)
noncomputable def l89 : Cert := (.leaf [0,12,14,2,7,3,10] [1,6,4,11,5] 0 0)
noncomputable def l90 : Cert := (.leaf [0,12,14,2,8,3,10] [1,6,7,9,4,11,5] 0 0)
noncomputable def l91 : Cert := (.leaf [0,12,14,2,7,3,10] [1,6,8,4,11,5] 0 0)
noncomputable def l92 : Cert := (.leaf [0,12,14,2,7,3,10] [1,6,9,4,11,5] 0 0)
noncomputable def l93 : Cert := (.leaf [0,12,14,2,8,4] [1,6,15] 0 1)
noncomputable def l99 : Cert := (.leaf [0,12,14,2,8,4] [1,6,3,10,5] 0 0)
noncomputable def l119 : Cert := (.leaf [0,12,14,4] [1,6,3] 0 0)
noncomputable def l129 : Cert := (.leaf [0,12,14,4] [1,6,3,15] 0 1)
noncomputable def l130 : Cert := (.leaf [0,12,14,4] [1,6] 0 0)
noncomputable def l131 : Cert := (.leaf [0,12,14,4] [1,6,15] 0 1)
noncomputable def l135 : Cert := (.leaf [0,12,14,4] [1,6,3,10] 0 0)
noncomputable def l136 : Cert := (.leaf [0,12,14,4] [1,6,2,7,3,10] 0 2)
noncomputable def l137 : Cert := (.leaf [0,12,14,4] [1,6,3,10] 0 2)
noncomputable def l138 : Cert := (.leaf [0,12,14,4] [1,6,3,10,5] 0 0)
noncomputable def l139 : Cert := (.leaf [0,12,14,4] [1,6,3,10] 0 1)
noncomputable def l140 : Cert := (.leaf [0,12,14,4] [1,6,3,10,7] 0 2)
noncomputable def l141 : Cert := (.leaf [0,12,14,4] [1,6,3,10,8] 0 2)
noncomputable def l142 : Cert := (.leaf [0,12,14,4] [1,6,3,10,9] 0 2)
noncomputable def l143 : Cert := (.leaf [0,12,14,4] [1,6,3,10,11] 0 2)
noncomputable def l144 : Cert := (.leaf [0,13,14,4] [1,6,3,10,12,5] 0 0)
noncomputable def l145 : Cert := (.leaf [0,12,14,4] [1,6,3,10,13] 0 0)
noncomputable def l146 : Cert := (.leaf [0,12,14,4] [1,6,3,10,15] 0 1)
noncomputable def l158 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,10,14] 0 0)
noncomputable def l159 : Cert := (.leaf [0,12,5,4] [1,6,3,10,14] 0 0)
noncomputable def l164 : Cert := (.leaf [0,12,5,6,4] [1,15,2,7,3,10,14] 0 0)
noncomputable def l165 : Cert := (.leaf [0,12,5,6,7,9,4] [1,15,2,8,3,10,14] 0 0)
noncomputable def l166 : Cert := (.leaf [0,12,5,6,8,4] [1,15,2,7,3,10,14] 0 0)
noncomputable def l167 : Cert := (.leaf [0,12,5,6,9,4] [1,15,2,7,3,10,14] 0 0)
noncomputable def l174 : Cert := (.leaf [0,12,14,15,6,3,10] [1,2,8,4,11,5] 0 0)
noncomputable def l175 : Cert := (.leaf [0,12,14,15,6,3,10] [1,4,11,5] 0 0)
noncomputable def l176 : Cert := (.leaf [0,12,14,15,2,8,4] [1,5] 0 0)
noncomputable def l177 : Cert := (.leaf [0,12,14,15,6,3,10] [1,7,8,4,11,5] 0 0)
noncomputable def l178 : Cert := (.leaf [0,12,14,15,6,3,10] [1,8,4,11,5] 0 0)
noncomputable def l179 : Cert := (.leaf [0,12,14,15,6,3,10] [1,9,4,11,5] 0 0)
noncomputable def l180 : Cert := (.leaf [0,12,14,15,2,8,4] [1,11,5] 0 0)
noncomputable def l184 : Cert := (.leaf [0,12,14,15,2,8,4] [1,6,3] 0 0)
noncomputable def l193 : Cert := (.leaf [0,12,14,15,2,8,4] [1,6] 0 0)
noncomputable def l194 : Cert := (.leaf [0,12,14,15,2,7,3,10] [1,6,4,11,5] 0 0)
noncomputable def l195 : Cert := (.leaf [0,12,14,15,2,8,3,10] [1,6,7,9,4,11,5] 0 0)
noncomputable def l196 : Cert := (.leaf [0,12,14,15,2,7,3,10] [1,6,8,4,11,5] 0 0)
noncomputable def l197 : Cert := (.leaf [0,12,14,15,2,7,3,10] [1,6,9,4,11,5] 0 0)
noncomputable def l203 : Cert := (.leaf [0,12,14,15,2,8,4] [1,6,3,10,5] 0 0)
noncomputable def l212 : Cert := (.leaf [0,12,14,15,3,10] [1,6,2,8,4,11,5] 0 0)
noncomputable def l213 : Cert := (.leaf [0,12,14,15,7,3,10] [1,6,2,8,4,11,5] 0 0)
noncomputable def l214 : Cert := (.leaf [0,12,14,15,8,3,10] [1,6,2,7,9,4,11,5] 0 0)
noncomputable def l215 : Cert := (.leaf [0,12,14,15,9,3,10] [1,6,2,8,4,11,5] 0 0)
noncomputable def l222 : Cert := (.leaf [0,12,5,2,8,4] [1,6,15] 0 1)
noncomputable def l223 : Cert := (.leaf [0,12,5,3,4] [1,6,15] 0 1)
noncomputable def l224 : Cert := (.leaf [0,12,5,4] [1,6,15] 0 1)
noncomputable def l225 : Cert := (.leaf [0,12,5,7,3,4] [1,6,15] 0 1)
noncomputable def l226 : Cert := (.leaf [0,12,5,8,4] [1,6,15] 0 1)
noncomputable def l227 : Cert := (.leaf [0,12,5,9,4] [1,6,15] 0 1)
noncomputable def l230 : Cert := (.leaf [0,12,5,15,2,7,9] [1,6,3,4] 2 2)
noncomputable def l231 : Cert := (.leaf [0,12,5,15] [1,6,3,4] 2 2)
noncomputable def l232 : Cert := (.leaf [0,12,5,15,4] [1,6,2,7,9] 0 1)
noncomputable def l234 : Cert := (.leaf [0,12,14,11] [1,6,3,4,5] 0 0)
noncomputable def l238 : Cert := (.leaf [0,12,14,2,8,4] [1,6,11,5] 0 0)
noncomputable def l242 : Cert := (.leaf [0,12,14,4] [1,6,11,5] 0 0)
noncomputable def l243 : Cert := (.leaf [0,12,5,11] [1,6,3,10,14] 0 0)
noncomputable def l247 : Cert := (.leaf [0,12,14,15,2,8,4] [1,6,11,5] 0 0)
noncomputable def l248 : Cert := (.leaf [0,12,14,15,2,7,9] [1,6,3,4,5] 0 0)
noncomputable def l249 : Cert := (.leaf [0,12,14,15,2,7,9,10] [1,6,3,4,5] 0 0)
noncomputable def l250 : Cert := (.leaf [0,12,14,15,2,7,9,11] [1,6,3,4,5] 0 0)
noncomputable def l251 : Cert := (.leaf [0,12,14,15] [1,6,3,4,5] 0 0)
noncomputable def l252 : Cert := (.leaf [0,12,14,15,10] [1,6,3,4,5] 0 0)
noncomputable def l253 : Cert := (.leaf [0,12,14,15,11] [1,6,3,4,5] 0 0)
noncomputable def l254 : Cert := (.leaf [0,12,5,6,15] [1,3,4,11] 3 1)
noncomputable def l258 : Cert := (.leaf [0,12,5,15,2,7,9] [1,6,3,4,11] 2 2)
noncomputable def l259 : Cert := (.leaf [0,12,5,15] [1,6,3,4,11] 2 2)
noncomputable def l265 : Cert := (.leaf [0,12,5,11] [1,6,3,4] 0 1)
noncomputable def l266 : Cert := (.leaf [0,12,14,11] [1,6,3,4] 0 1)
noncomputable def l271 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3] 0 0)
noncomputable def l272 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3] 0 1)
noncomputable def l273 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,7] 0 2)
noncomputable def l274 : Cert := (.leaf [0,12,5,2,7,9,4] [1,6,3,8] 0 2)
noncomputable def l275 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,9] 0 2)
noncomputable def l277 : Cert := (.leaf [0,13,5,2,8,4] [1,6,3,12,14] 0 0)
noncomputable def l278 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,13] 0 0)
noncomputable def l279 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,14] 0 0)
noncomputable def l280 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,15] 0 1)
noncomputable def l281 : Cert := (.leaf [0,12,5,2,8,4] [1,6] 0 0)
noncomputable def l290 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,10] 0 0)
noncomputable def l291 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,10] 0 2)
noncomputable def l292 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,10] 0 1)
noncomputable def l293 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,10,7] 0 2)
noncomputable def l294 : Cert := (.leaf [0,12,5,2,7,9,4] [1,6,3,10,8] 0 2)
noncomputable def l295 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,10,9] 0 2)
noncomputable def l297 : Cert := (.leaf [0,13,5,2,8,4] [1,6,3,10,12,14] 0 0)
noncomputable def l298 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,10,13] 0 0)
noncomputable def l299 : Cert := (.leaf [0,12,5,2,8,4] [1,6,3,10,15] 0 1)
noncomputable def l304 : Cert := (.leaf [0,12,5,6,11] [1,15,2,7,3,10] 0 2)
noncomputable def l307 : Cert := (.leaf [0,12,5,4] [1,6,2,7,3] 0 2)
noncomputable def l316 : Cert := (.leaf [0,12,5,4] [1,6,3,15] 0 1)
noncomputable def l317 : Cert := (.leaf [0,12,5,4] [1,6] 0 0)
noncomputable def l318 : Cert := (.leaf [0,12,5,4] [1,6,2,7,9] 0 1)
noncomputable def l319 : Cert := (.leaf [0,12,5,4] [1,6,3,10] 0 0)
noncomputable def l320 : Cert := (.leaf [0,12,5,4] [1,6,2,7,3,10] 0 2)
noncomputable def l321 : Cert := (.leaf [0,12,5,4] [1,6,3,10] 0 2)
noncomputable def l322 : Cert := (.leaf [0,12,5,4] [1,6,3,10] 0 1)
noncomputable def l323 : Cert := (.leaf [0,12,5,4] [1,6,3,10,7] 0 2)
noncomputable def l324 : Cert := (.leaf [0,12,5,4] [1,6,3,10,8] 0 2)
noncomputable def l325 : Cert := (.leaf [0,12,5,4] [1,6,3,10,9] 0 2)
noncomputable def l327 : Cert := (.leaf [0,13,5,4] [1,6,3,10,12,14] 0 0)
noncomputable def l328 : Cert := (.leaf [0,12,5,4] [1,6,3,10,13] 0 0)
noncomputable def l329 : Cert := (.leaf [0,12,5,4] [1,6,3,10,15] 0 1)
noncomputable def l344 : Cert := (.leaf [0,12,5,15,2,8,4] [1,6] 0 0)
noncomputable def l349 : Cert := (.leaf [0,12,5,15,2,7,9] [1,6,3,4] 0 1)
noncomputable def l350 : Cert := (.leaf [0,12,5,15,2,7,9,10] [1,6,3,4] 0 1)
noncomputable def l351 : Cert := (.leaf [0,12,5,15,2,7,9,11] [1,6,3,4] 0 1)
noncomputable def l366 : Cert := (.leaf [0,12,5,15,10] [1,6,3,4] 0 1)
noncomputable def l367 : Cert := (.leaf [0,12,5,15,11] [1,6,3,4] 0 1)
noncomputable def l376 : Cert := (.leaf [0,12,5,6,3] [1,15,2,8,4,10] 0 4)
noncomputable def l377 : Cert := (.leaf [0,12,5,6,3] [1,15,2,8,4,10] 2 4)
noncomputable def l378 : Cert := (.leaf [0,12,5,6,3] [1,15,2,8,4,10] 3 4)
noncomputable def l379 : Cert := (.leaf [0,12,5,6,3,7] [1,15,2,8,4,10] 4 4)
noncomputable def l380 : Cert := (.leaf [0,12,5,6,3,8] [1,15,2,7,9,4,10] 4 5)
noncomputable def l381 : Cert := (.leaf [0,12,5,6,3,9] [1,15,2,8,4,10] 4 4)
noncomputable def l382 : Cert := (.leaf [0,12,5,6,3,11] [1,15,2,8,4,10] 0 4)
noncomputable def l383 : Cert := (.leaf [0,12,5,6,3] [1,15,2,8,4,10] 1 4)
noncomputable def l384 : Cert := (.leaf [0,13,5,6,3] [1,15,2,8,4,10] 1 4)
noncomputable def l385 : Cert := (.leaf [0,12,5,6,3,14] [1,15,2,8,4,10] 2 4)
noncomputable def l386 : Cert := (.leaf [0,12,5,11] [1,6,3,4,10] 0 3)
noncomputable def l387 : Cert := (.leaf [0,12,5,6,11] [1,15,2,8,4,10] 0 4)
noncomputable def l388 : Cert := (.leaf [0,12,14,11] [1,6,3,4,10] 0 3)
noncomputable def l415 : Cert := (.leaf [0,12,5,7,9,4] [1,6,2,8,3] 0 2)
noncomputable def l416 : Cert := (.leaf [0,12,5,8,4] [1,6,2,7,3] 0 2)
noncomputable def l417 : Cert := (.leaf [0,12,5,9,4] [1,6,2,7,3] 0 2)
noncomputable def l418 : Cert := (.leaf [0,12,5,6,4] [1,15,2,7,3] 0 2)
noncomputable def l419 : Cert := (.leaf [0,12,5,6,7,9,4] [1,15,2,8,3] 0 2)
noncomputable def l420 : Cert := (.leaf [0,12,5,6,8,4] [1,15,2,7,3] 0 2)
noncomputable def l421 : Cert := (.leaf [0,12,5,6,9,4] [1,15,2,7,3] 0 2)
noncomputable def l422 : Cert := (.leaf [0,12,5,6,2,7,3] [1,15,4,10] 4 2)
noncomputable def l426 : Cert := (.leaf [0,12,5,6,2,7,3] [1,15,10,4] 4 2)
noncomputable def l429 : Cert := (.leaf [0,12,5,3,4] [1,6] 0 0)
noncomputable def l435 : Cert := (.leaf [0,12,5,15,2,7,9] [1,6,3,4,10] 0 3)
noncomputable def l437 : Cert := (.leaf [0,12,5,15,2,7,9,11] [1,6,3,4,10] 0 3)
noncomputable def l438 : Cert := (.leaf [0,12,5,15] [1,6,2,7,3] 0 2)
noncomputable def l439 : Cert := (.leaf [0,12,5,15,11] [1,6,2,7,3] 0 2)
noncomputable def l449 : Cert := (.leaf [0,12,5,7,8,4] [1,6,3,15] 0 1)
noncomputable def l450 : Cert := (.leaf [0,12,5,8,4] [1,6,3,15] 0 1)
noncomputable def l451 : Cert := (.leaf [0,12,5,9,4] [1,6,3,15] 0 1)
noncomputable def l452 : Cert := (.leaf [0,12,5,6,4] [1,15,2,7,3] 0 1)
noncomputable def l453 : Cert := (.leaf [0,12,5,6,7,9,4] [1,15,2,8,3] 0 1)
noncomputable def l454 : Cert := (.leaf [0,12,5,6,8,4] [1,15,2,7,3] 0 1)
noncomputable def l455 : Cert := (.leaf [0,12,5,6,9,4] [1,15,2,7,3] 0 1)
noncomputable def l456 : Cert := (.leaf [0,12,5,6,2,8,4] [1,15,3] 0 1)
noncomputable def l457 : Cert := (.leaf [0,12,5,6,2,8,4] [1,15,7,3] 0 1)
noncomputable def l458 : Cert := (.leaf [0,12,5,6,2,7,9,4] [1,15,8,3] 0 1)
noncomputable def l459 : Cert := (.leaf [0,12,5,6,2,8,4] [1,15,9,3] 0 1)
noncomputable def l466 : Cert := (.leaf [0,12,14,15,2,7,9,11] [1,6,3,4,10] 0 3)
noncomputable def l469 : Cert := (.leaf [0,12,5] [1,6,3,4,11] 0 1)
noncomputable def l470 : Cert := (.leaf [0,12,5,3,10] [1,6,2,8,4,11] 0 1)
noncomputable def l471 : Cert := (.leaf [0,12,5,7,3,10] [1,6,2,8,4,11] 0 1)
noncomputable def l472 : Cert := (.leaf [0,12,5,8,3,10] [1,6,2,7,9,4,11] 0 1)
noncomputable def l473 : Cert := (.leaf [0,12,5,9,3,10] [1,6,2,8,4,11] 0 1)
noncomputable def l474 : Cert := (.leaf [0,12,5,10] [1,6,3,4,11] 0 1)
noncomputable def l475 : Cert := (.leaf [0,12,5] [1,6,3,4,11] 1 1)
noncomputable def l476 : Cert := (.leaf [0,13,5] [1,6,3,4,11] 1 1)
noncomputable def l477 : Cert := (.leaf [0,12,5,14] [1,6,3,4,11] 2 1)
noncomputable def l478 : Cert := (.leaf [0,12,5,6] [1,15,2,7,3,4] 0 4)
noncomputable def l479 : Cert := (.leaf [0,12,5,6] [1,15,2,7,3,4] 2 4)
noncomputable def l480 : Cert := (.leaf [0,12,5,6,10] [1,15,2,7,3,4] 0 4)
noncomputable def l481 : Cert := (.leaf [0,12,5,6] [1,15,2,7,3,4] 1 4)
noncomputable def l482 : Cert := (.leaf [0,13,5,6] [1,15,2,7,3,4] 1 4)
noncomputable def l483 : Cert := (.leaf [0,12,5,6,14] [1,15,2,7,3,4] 2 4)
noncomputable def l489 : Cert := (.leaf [0,12,5,2,7,3,10] [1,6,4,11] 0 1)
noncomputable def l490 : Cert := (.leaf [0,12,5,2,8,3,10] [1,6,7,9,4,11] 0 1)
noncomputable def l491 : Cert := (.leaf [0,12,5,2,7,3,10] [1,6,8,4,11] 0 1)
noncomputable def l492 : Cert := (.leaf [0,12,5,2,7,3,10] [1,6,9,4,11] 0 1)
noncomputable def l501 : Cert := (.leaf [0,12,5,4] [1,6,3,10,11] 0 1)
noncomputable def l506 : Cert := (.leaf [0,12,5,15,2,7,3,10] [1,6,4,11] 0 1)
noncomputable def l507 : Cert := (.leaf [0,12,5,15,2,8,3,10] [1,6,7,9,4,11] 0 1)
noncomputable def l508 : Cert := (.leaf [0,12,5,15,2,7,3,10] [1,6,8,4,11] 0 1)
noncomputable def l509 : Cert := (.leaf [0,12,5,15,2,7,3,10] [1,6,9,4,11] 0 1)
noncomputable def l512 : Cert := (.leaf [0,12,5,15,2,7,9,11] [1,6,3,4] 0 2)
noncomputable def l515 : Cert := (.leaf [0,12,5,15,3,10] [1,6,2,8,4,11] 0 1)
noncomputable def l516 : Cert := (.leaf [0,12,5,15,7,3,10] [1,6,2,8,4,11] 0 1)
noncomputable def l517 : Cert := (.leaf [0,12,5,15,8,3,10] [1,6,2,7,9,4,11] 0 1)
noncomputable def l518 : Cert := (.leaf [0,12,5,15,9,3,10] [1,6,2,8,4,11] 0 1)
noncomputable def l530 : Cert := (.leaf [0,12,14,2,8,4] [1,6,3,10,11] 0 1)
noncomputable def l532 : Cert := (.leaf [0,12,5,2,7,9] [1,6,3,4,11] 2 1)
noncomputable def l533 : Cert := (.leaf [0,12,5,15,2,7,9] [1,6,3,4,11] 2 1)
noncomputable def l536 : Cert := (.leaf [0,12,5,11] [1,6,2,7,3] 0 2)
noncomputable def l539 : Cert := (.leaf [0,12,5,11] [1,6,2,7,3,10] 0 2)
noncomputable def l542 : Cert := (.leaf [0,12,5,11] [1,6,2,7,9] 0 1)
noncomputable def l546 : Cert := (.leaf [0,12,5,15] [1,6,2,7,9] 0 1)
noncomputable def l548 : Cert := (.leaf [0,12,5,2,8,4] [1,6,14] 0 0)
noncomputable def l549 : Cert := (.leaf [0,12,5,6] [1,15,2,7,3,10] 0 2)
noncomputable def l550 : Cert := (.leaf [0,12,5,2,7,3] [1,6,10,4,11] 0 1)
noncomputable def l551 : Cert := (.leaf [0,12,5,6,10] [1,15,2,7,3] 0 2)
noncomputable def l562 : Cert := (.leaf [0,12,14,15,2,8,4] [1,6,3,10,11] 0 1)
noncomputable def l565 : Cert := (.leaf [0,12,5,11] [1,6,3,15] 0 1)
noncomputable def l569 : Cert := (.leaf [0,12,14,15,4] [1,6,2,7,9] 0 1)
noncomputable def l571 : Cert := (.leaf [0,12,5,2,8,4] [1,6,11] 0 1)
noncomputable def l585 : Cert := (.leaf [0,12,5,6] [1,15,2,8,4,10] 0 4)
noncomputable def l586 : Cert := (.leaf [0,12,5,6] [1,15,2,8,4,10] 2 4)
noncomputable def l587 : Cert := (.leaf [0,12,5,6] [1,15,2,8,4,10] 1 4)
noncomputable def l588 : Cert := (.leaf [0,13,5,6] [1,15,2,8,4,10] 1 4)
noncomputable def l589 : Cert := (.leaf [0,12,5,6,14] [1,15,2,8,4,10] 2 4)
noncomputable def l600 : Cert := (.leaf [0,12,5,15] [1,6,2,7,3] 2 2)
noncomputable def l601 : Cert := (.leaf [0,12,5,6,10] [1,15,2,7,3] 0 1)
noncomputable def l616 : Cert := (.leaf [0,12,5] [1,6,3,4,11,10] 0 3)
noncomputable def l617 : Cert := (.leaf [0,12,5] [1,6,3,4,11,10] 1 3)
noncomputable def l618 : Cert := (.leaf [0,13,5] [1,6,3,4,11,10] 1 3)
noncomputable def l619 : Cert := (.leaf [0,12,5,14] [1,6,3,4,11,10] 2 3)
noncomputable def l620 : Cert := (.leaf [0,12,5,6] [1,15,2,8,4,11,10] 0 4)
noncomputable def l621 : Cert := (.leaf [0,12,5,6] [1,15,2,8,4,11,10] 2 4)
noncomputable def l622 : Cert := (.leaf [0,12,5,6] [1,15,2,8,4,11,10] 1 4)
noncomputable def l623 : Cert := (.leaf [0,13,5,6] [1,15,2,8,4,11,10] 1 4)
noncomputable def l624 : Cert := (.leaf [0,12,5,6,14] [1,15,2,8,4,11,10] 2 4)
noncomputable def l637 : Cert := (.leaf [0,12,5,10] [1,6,2,7,3] 0 2)
noncomputable def d18 : Cert := (.split 6 0 l59 (.split 6 1 l88 (.split 6 4 l89 (.split 6 5 l60 (.split 6 7 l90 (.split 6 8 l91 (.split 6 9 l92 (.split 6 10 l61 (.split 6 11 l67 (.split 6 12 l62 (.split 6 13 l63 (.split 6 14 l64 (.split 6 15 l93 (.dead 6))))))))))))))
noncomputable def d44 : Cert := (.split 6 0 l59 (.split 6 1 l130 (.split 6 4 l164 (.split 6 5 l60 (.split 6 7 l165 (.split 6 8 l166 (.split 6 9 l167 (.split 6 10 l61 (.split 6 11 l67 (.split 6 12 l62 (.split 6 13 l63 (.split 6 14 l64 (.split 6 15 l131 (.dead 6))))))))))))))
noncomputable def d46 : Cert := (.split 10 1 l135 (.split 10 2 l136 (.split 10 3 l137 (.split 10 5 l138 (.split 10 6 l139 (.split 10 7 l140 (.split 10 8 l141 (.split 10 9 l142 (.split 10 11 l143 (.split 10 12 l144 (.split 10 13 l145 (.split 10 14 d44 (.split 10 15 l146 (.dead 10))))))))))))))
noncomputable def d96 : Cert := (.split 15 0 (.leaf [0,12,14,15] [1,6,3,4] 0 2) (.split 15 1 l50 (.split 15 3 l212 (.split 15 4 l232 (.split 15 5 l231 (.split 15 7 l213 (.split 15 8 l214 (.split 15 9 l215 (.split 15 10 (.leaf [0,12,14,15,10] [1,6,3,4] 0 2) (.split 15 11 (.leaf [0,12,14,15,11] [1,6,3,4] 0 2) (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d105 : Cert := (.split 9 0 (.leaf [0,12,14,15,2,7,9] [1,6,3,4] 0 2) (.split 9 1 l23 (.split 9 2 l24 (.split 9 5 l230 (.split 9 6 d96 (.split 9 7 l25 (.split 9 8 l26 (.split 9 10 (.leaf [0,12,14,15,2,7,9,10] [1,6,3,4] 0 2) (.split 9 11 (.leaf [0,12,14,15,2,7,9,11] [1,6,3,4] 0 2) (.split 9 12 l27 (.split 9 13 l28 (.split 9 14 l29 (.split 9 15 l30 (.dead 9))))))))))))))
noncomputable def d106 : Cert := (.split 5 0 l54 (.split 5 2 l222 (.split 5 3 l223 (.split 5 4 l224 (.split 5 7 l225 (.split 5 8 l226 (.split 5 9 l227 (.split 5 10 l55 (.split 5 11 l66 (.split 5 12 l56 (.split 5 13 l57 (.split 5 14 l58 (.split 5 15 d105 (.dead 5))))))))))))))
noncomputable def d119 : Cert := (.split 1 0 d106 (.split 1 2 l174 (.split 1 3 (.leaf [0,12,5,6,15] [1,3,4] 3 1) (.split 1 4 l175 (.split 1 5 l176 (.split 1 7 l177 (.split 1 8 l178 (.split 1 9 l179 (.split 1 10 (.leaf [0,12,5,6,15] [1,10,4,3] 3 2) (.split 1 11 l180 (.split 1 12 l6 (.split 1 13 l7 (.split 1 14 l8 (.dead 1))))))))))))))
noncomputable def d120 : Cert := (.split 6 0 l59 (.split 6 1 l193 (.split 6 4 l194 (.split 6 5 l60 (.split 6 7 l195 (.split 6 8 l196 (.split 6 9 l197 (.split 6 10 l61 (.split 6 11 l67 (.split 6 12 l62 (.split 6 13 l63 (.split 6 14 l64 (.split 6 15 d119 (.dead 6))))))))))))))
noncomputable def d121 : Cert := (.split 14 0 l41 (.split 14 2 d18 (.split 14 3 l42 (.split 14 4 d46 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 l68 (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 d120 (.dead 14))))))))))))))
noncomputable def d136 : Cert := (.split 6 0 l59 (.split 6 1 l88 (.split 6 4 l89 (.split 6 5 l60 (.split 6 7 l90 (.split 6 8 l91 (.split 6 9 l92 (.split 6 10 l61 (.split 6 11 l238 (.split 6 12 l62 (.split 6 13 l63 (.split 6 14 l64 (.split 6 15 l93 (.dead 6))))))))))))))
noncomputable def d162 : Cert := (.split 6 0 l59 (.split 6 1 l130 (.split 6 4 l164 (.split 6 5 l60 (.split 6 7 l165 (.split 6 8 l166 (.split 6 9 l167 (.split 6 10 l61 (.split 6 11 l242 (.split 6 12 l62 (.split 6 13 l63 (.split 6 14 l64 (.split 6 15 l131 (.dead 6))))))))))))))
noncomputable def d164 : Cert := (.split 10 1 l135 (.split 10 2 l136 (.split 10 3 l137 (.split 10 5 l138 (.split 10 6 l139 (.split 10 7 l140 (.split 10 8 l141 (.split 10 9 l142 (.split 10 11 l143 (.split 10 12 l144 (.split 10 13 l145 (.split 10 14 d162 (.split 10 15 l146 (.dead 10))))))))))))))
noncomputable def d214 : Cert := (.split 15 0 l251 (.split 15 1 l50 (.split 15 3 l212 (.split 15 4 l232 (.split 15 5 l259 (.split 15 7 l213 (.split 15 8 l214 (.split 15 9 l215 (.split 15 10 l252 (.split 15 11 l253 (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d223 : Cert := (.split 9 0 l248 (.split 9 1 l23 (.split 9 2 l24 (.split 9 5 l258 (.split 9 6 d214 (.split 9 7 l25 (.split 9 8 l26 (.split 9 10 l249 (.split 9 11 l250 (.split 9 12 l27 (.split 9 13 l28 (.split 9 14 l29 (.split 9 15 l30 (.dead 9))))))))))))))
noncomputable def d224 : Cert := (.split 5 0 l54 (.split 5 2 l222 (.split 5 3 l223 (.split 5 4 l224 (.split 5 7 l225 (.split 5 8 l226 (.split 5 9 l227 (.split 5 10 l55 (.split 5 11 (.leaf [0,12,5,11] [1,6,15] 0 1) (.split 5 12 l56 (.split 5 13 l57 (.split 5 14 l58 (.split 5 15 d223 (.dead 5))))))))))))))
noncomputable def d237 : Cert := (.split 1 0 d224 (.split 1 2 l174 (.split 1 3 l254 (.split 1 4 l175 (.split 1 5 l176 (.split 1 7 l177 (.split 1 8 l178 (.split 1 9 l179 (.split 1 10 (.leaf [0,12,5,6,15] [1,10,4,11,3] 3 2) (.split 1 11 l180 (.split 1 12 l6 (.split 1 13 l7 (.split 1 14 l8 (.dead 1))))))))))))))
noncomputable def d238 : Cert := (.split 6 0 l59 (.split 6 1 l193 (.split 6 4 l194 (.split 6 5 l60 (.split 6 7 l195 (.split 6 8 l196 (.split 6 9 l197 (.split 6 10 l61 (.split 6 11 l247 (.split 6 12 l62 (.split 6 13 l63 (.split 6 14 l64 (.split 6 15 d237 (.dead 6))))))))))))))
noncomputable def d239 : Cert := (.split 14 0 l41 (.split 14 2 d136 (.split 14 3 l42 (.split 14 4 d164 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 l234 (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 d238 (.dead 14))))))))))))))
noncomputable def d262 : Cert := (.split 14 0 l41 (.split 14 2 l238 (.split 14 3 l42 (.split 14 4 l242 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 l266 (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 l247 (.dead 14))))))))))))))
noncomputable def d267 : Cert := (.split 6 0 l59 (.split 6 1 l281 (.split 6 4 (.leaf [0,12,5,2,7,3,10] [1,6,4] 0 1) (.split 6 5 l60 (.split 6 7 (.leaf [0,12,5,2,8,3,10] [1,6,7,9,4] 0 1) (.split 6 8 (.leaf [0,12,5,2,7,3,10] [1,6,8,4] 0 1) (.split 6 9 (.leaf [0,12,5,2,7,3,10] [1,6,9,4] 0 1) (.split 6 10 l61 (.split 6 11 d262 (.split 6 12 l62 (.split 6 13 l63 (.split 6 14 l64 (.split 6 15 l222 (.dead 6))))))))))))))
noncomputable def d285 : Cert := (.split 14 0 l41 (.split 14 2 l99 (.split 14 3 l42 (.split 14 4 l138 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 l266 (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 l203 (.dead 14))))))))))))))
noncomputable def d295 : Cert := (.split 10 1 l319 (.split 10 2 l320 (.split 10 3 l321 (.split 10 5 d285 (.split 10 6 l322 (.split 10 7 l323 (.split 10 8 l324 (.split 10 9 l325 (.split 10 11 (.leaf [0,12,5,4] [1,6,3,10,11] 0 2) (.split 10 12 l327 (.split 10 13 l328 (.split 10 14 l159 (.split 10 15 l329 (.dead 10))))))))))))))
noncomputable def d321 : Cert := (.split 15 0 (.leaf [0,12,5,15] [1,6,3,4] 0 1) (.split 15 1 l50 (.split 15 3 (.leaf [0,12,5,15,3,10] [1,6,2,8,4] 0 1) (.split 15 4 l232 (.split 15 5 l259 (.split 15 7 (.leaf [0,12,5,15,7,3,10] [1,6,2,8,4] 0 1) (.split 15 8 (.leaf [0,12,5,15,8,3,10] [1,6,2,7,9,4] 0 1) (.split 15 9 (.leaf [0,12,5,15,9,3,10] [1,6,2,8,4] 0 1) (.split 15 10 l366 (.split 15 11 l367 (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d330 : Cert := (.split 9 0 l349 (.split 9 1 l23 (.split 9 2 l24 (.split 9 5 l258 (.split 9 6 d321 (.split 9 7 l25 (.split 9 8 l26 (.split 9 10 l350 (.split 9 11 l351 (.split 9 12 l27 (.split 9 13 l28 (.split 9 14 l29 (.split 9 15 l30 (.dead 9))))))))))))))
noncomputable def d331 : Cert := (.split 5 0 l54 (.split 5 2 d267 (.split 5 3 (.leaf [0,12,5,3,10] [1,6,2,8,4] 0 1) (.split 5 4 d295 (.split 5 7 (.leaf [0,12,5,7,3,10] [1,6,2,8,4] 0 1) (.split 5 8 (.leaf [0,12,5,8,3,10] [1,6,2,7,9,4] 0 1) (.split 5 9 (.leaf [0,12,5,9,3,10] [1,6,2,8,4] 0 1) (.split 5 10 l55 (.split 5 11 l265 (.split 5 12 l56 (.split 5 13 l57 (.split 5 14 l58 (.split 5 15 d330 (.dead 5))))))))))))))
noncomputable def d349 : Cert := (.split 14 0 l41 (.split 14 2 l78 (.split 14 3 l42 (.split 14 4 l119 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 l388 (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 l184 (.dead 14))))))))))))))
noncomputable def d364 : Cert := (.split 5 0 l54 (.split 5 2 l281 (.split 5 3 l429 (.split 5 4 l317 (.split 5 7 l415 (.split 5 8 l416 (.split 5 9 l417 (.split 5 10 l55 (.split 5 11 l386 (.split 5 12 l56 (.split 5 13 l57 (.split 5 14 l58 (.split 5 15 l344 (.dead 5))))))))))))))
noncomputable def d404 : Cert := (.split 15 0 l438 (.split 15 1 l50 (.split 15 3 (.leaf [0,12,5,15,3,4] [1,6,2,7,9] 0 1) (.split 15 4 l422 (.split 15 5 l259 (.split 15 7 (.leaf [0,12,5,6,2,8,3] [1,15,7,9,4,10] 4 4) (.split 15 8 (.leaf [0,12,5,6,2,7,3] [1,15,8,4,10] 4 3) (.split 15 9 (.leaf [0,12,5,6,2,7,3] [1,15,9,4,10] 4 3) (.split 15 10 l426 (.split 15 11 l439 (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d413 : Cert := (.split 9 0 l435 (.split 9 1 l23 (.split 9 2 l24 (.split 9 5 l258 (.split 9 6 d404 (.split 9 7 l25 (.split 9 8 l26 (.split 9 10 (.leaf [0,12,5,15,2,7,9,10] [1,6,3,4,11] 0 2) (.split 9 11 l437 (.split 9 12 l27 (.split 9 13 l28 (.split 9 14 l29 (.split 9 15 l30 (.dead 9))))))))))))))
noncomputable def d414 : Cert := (.split 5 0 l54 (.split 5 2 l222 (.split 5 3 l223 (.split 5 4 l307 (.split 5 7 l415 (.split 5 8 l416 (.split 5 9 l417 (.split 5 10 l55 (.split 5 11 l386 (.split 5 12 l56 (.split 5 13 l57 (.split 5 14 l58 (.split 5 15 d413 (.dead 5))))))))))))))
noncomputable def d415 : Cert := (.split 6 0 l59 (.split 6 1 d364 (.split 6 4 l418 (.split 6 5 l60 (.split 6 7 l419 (.split 6 8 l420 (.split 6 9 l421 (.split 6 10 l61 (.split 6 11 l387 (.split 6 12 l62 (.split 6 13 l63 (.split 6 14 l64 (.split 6 15 d414 (.dead 6))))))))))))))
noncomputable def d478 : Cert := (.split 15 0 (.leaf [0,12,14,15] [1,6,3,4,10] 0 3) (.split 15 1 l50 (.split 15 3 l456 (.split 15 4 l232 (.split 15 5 l259 (.split 15 7 l457 (.split 15 8 l458 (.split 15 9 l459 (.split 15 10 (.leaf [0,12,14,15,10] [1,6,3,4,11] 0 2) (.split 15 11 (.leaf [0,12,5,6,2,8,4] [1,15,11,3] 0 1) (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d487 : Cert := (.split 9 0 (.leaf [0,12,14,15,2,7,9] [1,6,3,4,10] 0 3) (.split 9 1 l23 (.split 9 2 l24 (.split 9 5 l258 (.split 9 6 d478 (.split 9 7 l25 (.split 9 8 l26 (.split 9 10 (.leaf [0,12,14,15,2,7,9,10] [1,6,3,4,11] 0 2) (.split 9 11 l466 (.split 9 12 l27 (.split 9 13 l28 (.split 9 14 l29 (.split 9 15 l30 (.dead 9))))))))))))))
noncomputable def d488 : Cert := (.split 5 0 l54 (.split 5 2 l280 (.split 5 3 l223 (.split 5 4 l316 (.split 5 7 l449 (.split 5 8 l450 (.split 5 9 l451 (.split 5 10 l55 (.split 5 11 l386 (.split 5 12 l56 (.split 5 13 l57 (.split 5 14 l58 (.split 5 15 d487 (.dead 5))))))))))))))
noncomputable def d501 : Cert := (.split 1 0 d488 (.split 1 2 (.leaf [0,12,5,6,3,15] [1,2,8,4,10] 3 3) (.split 1 3 l254 (.split 1 4 (.leaf [0,12,5,6,3,15] [1,4,10] 3 1) (.split 1 5 l176 (.split 1 7 (.leaf [0,12,5,6,3,15] [1,7,8,4,10] 3 3) (.split 1 8 (.leaf [0,12,5,6,3,15] [1,8,4,10] 3 2) (.split 1 9 (.leaf [0,12,5,6,3,15] [1,9,4,10] 3 2) (.split 1 10 (.leaf [0,12,5,6,3,15] [1,10,4] 3 1) (.split 1 11 (.leaf [0,12,5,6,15] [1,11,3,4] 3 1) (.split 1 12 l6 (.split 1 13 l7 (.split 1 14 l8 (.dead 1))))))))))))))
noncomputable def d502 : Cert := (.split 6 0 l59 (.split 6 1 l193 (.split 6 4 l452 (.split 6 5 l60 (.split 6 7 l453 (.split 6 8 l454 (.split 6 9 l455 (.split 6 10 l61 (.split 6 11 l387 (.split 6 12 l62 (.split 6 13 l63 (.split 6 14 l64 (.split 6 15 d501 (.dead 6))))))))))))))
noncomputable def d503 : Cert := (.split 14 0 l41 (.split 14 2 l87 (.split 14 3 l42 (.split 14 4 l129 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 l388 (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 d502 (.dead 14))))))))))))))
noncomputable def d504 : Cert := (.split 3 0 l376 (.split 3 1 d349 (.split 3 2 d415 (.split 3 5 l377 (.split 3 6 l378 (.split 3 7 l379 (.split 3 8 l380 (.split 3 9 l381 (.split 3 11 l382 (.split 3 12 l383 (.split 3 13 l384 (.split 3 14 l385 (.split 3 15 d503 (.dead 3))))))))))))))
noncomputable def d509 : Cert := (.split 4 1 l14 (.split 4 2 l15 (.split 4 3 d121 (.split 4 5 d239 (.split 4 6 d331 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 d504 (.split 4 12 l19 (.split 4 13 l20 (.split 4 14 l21 (.split 4 15 l22 (.dead 4))))))))))))))
noncomputable def d527 : Cert := (.split 6 0 l478 (.split 6 1 l281 (.split 6 4 l489 (.split 6 5 l479 (.split 6 7 l490 (.split 6 8 l491 (.split 6 9 l492 (.split 6 10 l480 (.split 6 11 l67 (.split 6 12 l481 (.split 6 13 l482 (.split 6 14 l483 (.split 6 15 l222 (.dead 6))))))))))))))
noncomputable def d545 : Cert := (.split 14 0 l41 (.split 14 2 l99 (.split 14 3 l42 (.split 14 4 l138 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 l68 (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 l203 (.dead 14))))))))))))))
noncomputable def d555 : Cert := (.split 10 1 l319 (.split 10 2 l320 (.split 10 3 l321 (.split 10 5 d545 (.split 10 6 l322 (.split 10 7 l323 (.split 10 8 l324 (.split 10 9 l325 (.split 10 11 l501 (.split 10 12 l327 (.split 10 13 l328 (.split 10 14 l159 (.split 10 15 l329 (.dead 10))))))))))))))
noncomputable def d593 : Cert := (.split 15 0 (.leaf [0,12,5,15] [1,6,3,4] 0 2) (.split 15 1 l50 (.split 15 3 l515 (.split 15 4 l232 (.split 15 5 l231 (.split 15 7 l516 (.split 15 8 l517 (.split 15 9 l518 (.split 15 10 (.leaf [0,12,5,15,10] [1,6,3,4] 0 2) (.split 15 11 (.leaf [0,12,5,15,11] [1,6,3,4] 0 2) (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d602 : Cert := (.split 9 0 (.leaf [0,12,5,15,2,7,9] [1,6,3,4] 0 2) (.split 9 1 l23 (.split 9 2 l24 (.split 9 5 l230 (.split 9 6 d593 (.split 9 7 l25 (.split 9 8 l26 (.split 9 10 (.leaf [0,12,5,15,2,7,9,10] [1,6,3,4] 0 2) (.split 9 11 l512 (.split 9 12 l27 (.split 9 13 l28 (.split 9 14 l29 (.split 9 15 l30 (.dead 9))))))))))))))
noncomputable def d603 : Cert := (.split 6 0 l478 (.split 6 1 l344 (.split 6 4 l506 (.split 6 5 l479 (.split 6 7 l507 (.split 6 8 l508 (.split 6 9 l509 (.split 6 10 l480 (.split 6 11 l67 (.split 6 12 l481 (.split 6 13 l482 (.split 6 14 l483 (.split 6 15 d602 (.dead 6))))))))))))))
noncomputable def d604 : Cert := (.split 5 0 l469 (.split 5 2 d527 (.split 5 3 l470 (.split 5 4 d555 (.split 5 7 l471 (.split 5 8 l472 (.split 5 9 l473 (.split 5 10 l474 (.split 5 11 l66 (.split 5 12 l475 (.split 5 13 l476 (.split 5 14 l477 (.split 5 15 d603 (.dead 5))))))))))))))
noncomputable def d625 : Cert := (.split 10 1 l319 (.split 10 2 l320 (.split 10 3 l321 (.split 10 5 l99 (.split 10 6 l322 (.split 10 7 l323 (.split 10 8 l324 (.split 10 9 l325 (.split 10 11 l530 (.split 10 12 l327 (.split 10 13 l328 (.split 10 14 l159 (.split 10 15 l329 (.dead 10))))))))))))))
noncomputable def d643 : Cert := (.split 10 1 (.leaf [0,12,14,2,8,4] [1,6,3,10] 0 0) (.split 10 2 l539 (.split 10 3 (.leaf [0,12,14,2,8,4] [1,6,3,10] 0 2) (.split 10 5 l99 (.split 10 6 (.leaf [0,12,14,2,8,4] [1,6,3,10] 0 1) (.split 10 7 (.leaf [0,12,14,2,8,4] [1,6,3,10,7] 0 2) (.split 10 8 (.leaf [0,12,14,2,7,9,4] [1,6,3,10,8] 0 2) (.split 10 9 (.leaf [0,12,14,2,8,4] [1,6,3,10,9] 0 2) (.split 10 11 l530 (.split 10 12 (.leaf [0,13,14,2,8,4] [1,6,3,10,12,5] 0 0) (.split 10 13 (.leaf [0,12,14,2,8,4] [1,6,3,10,13] 0 0) (.split 10 14 l243 (.split 10 15 (.leaf [0,12,14,2,8,4] [1,6,3,10,15] 0 1) (.dead 10))))))))))))))
noncomputable def d648 : Cert := (.split 5 0 l469 (.split 5 2 l532 (.split 5 3 l470 (.split 5 4 d625 (.split 5 7 l471 (.split 5 8 l472 (.split 5 9 l473 (.split 5 10 l474 (.split 5 11 d643 (.split 5 12 l475 (.split 5 13 l476 (.split 5 14 l477 (.split 5 15 l533 (.dead 5))))))))))))))
noncomputable def d671 : Cert := (.split 3 0 l550 (.split 3 1 l271 (.split 3 2 l551 (.split 3 5 (.leaf [0,12,14,2,8,4] [1,6,3,5] 0 0) (.split 3 6 l272 (.split 3 7 l273 (.split 3 8 l274 (.split 3 9 l275 (.split 3 11 (.leaf [0,12,14,2,8,4] [1,6,3,11] 0 1) (.split 3 12 l277 (.split 3 13 l278 (.split 3 14 l279 (.split 3 15 l280 (.dead 3))))))))))))))
noncomputable def d677 : Cert := (.split 6 0 l549 (.split 6 1 l281 (.split 6 4 l489 (.split 6 5 (.leaf [0,12,14,2,8,4] [1,6,5] 0 0) (.split 6 7 l490 (.split 6 8 l491 (.split 6 9 l492 (.split 6 10 d671 (.split 6 11 l304 (.split 6 12 (.leaf [0,13,14,2,8,4] [1,6,12,5] 0 0) (.split 6 13 (.leaf [0,12,14,2,8,4] [1,6,13] 0 0) (.split 6 14 l548 (.split 6 15 l222 (.dead 6))))))))))))))
noncomputable def d689 : Cert := (.split 10 1 l290 (.split 10 2 d677 (.split 10 3 l291 (.split 10 5 l99 (.split 10 6 l292 (.split 10 7 l293 (.split 10 8 l294 (.split 10 9 l295 (.split 10 11 l530 (.split 10 12 l297 (.split 10 13 l298 (.split 10 14 l158 (.split 10 15 l299 (.dead 10))))))))))))))
noncomputable def d701 : Cert := (.split 5 0 l469 (.split 5 2 d689 (.split 5 3 l470 (.split 5 4 l318 (.split 5 7 l471 (.split 5 8 l472 (.split 5 9 l473 (.split 5 10 l474 (.split 5 11 l542 (.split 5 12 l475 (.split 5 13 l476 (.split 5 14 l477 (.split 5 15 l546 (.dead 5))))))))))))))
noncomputable def d714 : Cert := (.split 15 0 d701 (.split 15 1 l50 (.split 15 3 (.leaf [0,12,14,2,7,9,6] [1,15,3,4,5] 3 0) (.split 15 4 (.leaf [0,12,14,2,7,3,10] [1,15,4,11,5] 0 0) (.split 15 5 (.leaf [0,12,14,2,8,4] [1,15,5] 0 0) (.split 15 7 (.leaf [0,12,14,2,8,3,10] [1,15,7,9,4,11,5] 0 0) (.split 15 8 (.leaf [0,12,14,2,7,3,10] [1,15,8,4,11,5] 0 0) (.split 15 9 (.leaf [0,12,14,2,7,3,10] [1,15,9,4,11,5] 0 0) (.split 15 10 (.leaf [0,12,14,2,7,9,6] [1,15,10,4,5] 3 0) (.split 15 11 (.leaf [0,12,14,2,8,4] [1,15,11,5] 0 0) (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d723 : Cert := (.split 9 0 (.leaf [0,12,14,2,7,9] [1,6,3,4,5] 0 0) (.split 9 1 l23 (.split 9 2 l24 (.split 9 5 d648 (.split 9 6 d714 (.split 9 7 l25 (.split 9 8 l26 (.split 9 10 (.leaf [0,12,14,2,7,9,10] [1,6,3,4,5] 0 0) (.split 9 11 (.leaf [0,12,14,2,7,9,11] [1,6,3,4,5] 0 0) (.split 9 12 l27 (.split 9 13 l28 (.split 9 14 l29 (.split 9 15 l30 (.dead 9))))))))))))))
noncomputable def d749 : Cert := (.split 5 0 l469 (.split 5 2 l158 (.split 5 3 l470 (.split 5 4 l159 (.split 5 7 l471 (.split 5 8 l472 (.split 5 9 l473 (.split 5 10 l474 (.split 5 11 l243 (.split 5 12 l475 (.split 5 13 l476 (.split 5 14 l477 (.split 5 15 (.leaf [0,12,5,15,2,8,4] [1,6,3,10,14] 0 0) (.dead 5))))))))))))))
noncomputable def d751 : Cert := (.split 10 1 l135 (.split 10 2 l136 (.split 10 3 l137 (.split 10 5 l138 (.split 10 6 l139 (.split 10 7 l140 (.split 10 8 l141 (.split 10 9 l142 (.split 10 11 (.leaf [0,12,14,4] [1,6,3,10,11] 0 1) (.split 10 12 l144 (.split 10 13 l145 (.split 10 14 d749 (.split 10 15 l146 (.dead 10))))))))))))))
noncomputable def d783 : Cert := (.split 10 1 l319 (.split 10 2 l320 (.split 10 3 l321 (.split 10 5 l203 (.split 10 6 l322 (.split 10 7 l323 (.split 10 8 l324 (.split 10 9 l325 (.split 10 11 l562 (.split 10 12 l327 (.split 10 13 l328 (.split 10 14 l159 (.split 10 15 l329 (.dead 10))))))))))))))
noncomputable def d801 : Cert := (.split 10 1 (.leaf [0,12,14,15,2,8,4] [1,6,3,10] 0 0) (.split 10 2 l539 (.split 10 3 (.leaf [0,12,14,15,2,8,4] [1,6,3,10] 0 2) (.split 10 5 l203 (.split 10 6 (.leaf [0,12,14,15,2,8,4] [1,6,3,10] 0 1) (.split 10 7 (.leaf [0,12,14,15,2,8,4] [1,6,3,10,7] 0 2) (.split 10 8 (.leaf [0,12,14,15,2,7,9,4] [1,6,3,10,8] 0 2) (.split 10 9 (.leaf [0,12,14,15,2,8,4] [1,6,3,10,9] 0 2) (.split 10 11 l562 (.split 10 12 (.leaf [0,13,14,15,2,8,4] [1,6,3,10,12,5] 0 0) (.split 10 13 (.leaf [0,12,14,15,2,8,4] [1,6,3,10,13] 0 0) (.split 10 14 l243 (.split 10 15 (.leaf [0,12,5,11] [1,6,3,10,15] 0 1) (.dead 10))))))))))))))
noncomputable def d806 : Cert := (.split 5 0 l469 (.split 5 2 l532 (.split 5 3 l470 (.split 5 4 d783 (.split 5 7 l471 (.split 5 8 l472 (.split 5 9 l473 (.split 5 10 l474 (.split 5 11 d801 (.split 5 12 l475 (.split 5 13 l476 (.split 5 14 l477 (.split 5 15 l533 (.dead 5))))))))))))))
noncomputable def d815 : Cert := (.split 15 0 l251 (.split 15 1 l50 (.split 15 3 l212 (.split 15 4 (.leaf [0,12,14,15,4] [1,6,2,7,9,5] 0 0) (.split 15 5 d806 (.split 15 7 l213 (.split 15 8 l214 (.split 15 9 l215 (.split 15 10 l252 (.split 15 11 l253 (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d842 : Cert := (.split 3 0 l550 (.split 3 1 l271 (.split 3 2 l551 (.split 3 5 (.leaf [0,12,14,15,2,8,4] [1,6,3,5] 0 0) (.split 3 6 l272 (.split 3 7 l273 (.split 3 8 l274 (.split 3 9 l275 (.split 3 11 (.leaf [0,12,14,15,2,8,4] [1,6,3,11] 0 1) (.split 3 12 l277 (.split 3 13 l278 (.split 3 14 l279 (.split 3 15 l280 (.dead 3))))))))))))))
noncomputable def d848 : Cert := (.split 6 0 l549 (.split 6 1 l281 (.split 6 4 l489 (.split 6 5 (.leaf [0,12,14,15,2,8,4] [1,6,5] 0 0) (.split 6 7 l490 (.split 6 8 l491 (.split 6 9 l492 (.split 6 10 d842 (.split 6 11 l304 (.split 6 12 (.leaf [0,13,14,15,2,8,4] [1,6,12,5] 0 0) (.split 6 13 (.leaf [0,12,14,15,2,8,4] [1,6,13] 0 0) (.split 6 14 l548 (.split 6 15 l222 (.dead 6))))))))))))))
noncomputable def d860 : Cert := (.split 10 1 l290 (.split 10 2 d848 (.split 10 3 l291 (.split 10 5 l203 (.split 10 6 l292 (.split 10 7 l293 (.split 10 8 l294 (.split 10 9 l295 (.split 10 11 l562 (.split 10 12 l297 (.split 10 13 l298 (.split 10 14 l158 (.split 10 15 l299 (.dead 10))))))))))))))
noncomputable def d872 : Cert := (.split 5 0 l469 (.split 5 2 d860 (.split 5 3 l470 (.split 5 4 l318 (.split 5 7 l471 (.split 5 8 l472 (.split 5 9 l473 (.split 5 10 l474 (.split 5 11 l542 (.split 5 12 l475 (.split 5 13 l476 (.split 5 14 l477 (.split 5 15 (.leaf [0,12,5,15] [1,6,2,7,9] 2 1) (.dead 5))))))))))))))
noncomputable def d881 : Cert := (.split 15 0 l251 (.split 15 1 l50 (.split 15 3 l212 (.split 15 4 l569 (.split 15 5 d872 (.split 15 7 l213 (.split 15 8 l214 (.split 15 9 l215 (.split 15 10 l252 (.split 15 11 l253 (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d894 : Cert := (.split 1 0 d881 (.split 1 2 l174 (.split 1 3 (.leaf [0,12,14,15,2,7,9,6] [1,3,4,5] 4 0) (.split 1 4 l175 (.split 1 5 l176 (.split 1 7 l177 (.split 1 8 l178 (.split 1 9 l179 (.split 1 10 (.leaf [0,12,14,15,2,7,9,6] [1,10,4,5] 4 0) (.split 1 11 l180 (.split 1 12 l6 (.split 1 13 l7 (.split 1 14 l8 (.dead 1))))))))))))))
noncomputable def d903 : Cert := (.split 9 0 l248 (.split 9 1 l23 (.split 9 2 l24 (.split 9 5 d815 (.split 9 6 d894 (.split 9 7 l25 (.split 9 8 l26 (.split 9 10 l249 (.split 9 11 l250 (.split 9 12 l27 (.split 9 13 l28 (.split 9 14 l29 (.split 9 15 l30 (.dead 9))))))))))))))
noncomputable def d904 : Cert := (.split 14 0 l41 (.split 14 2 d723 (.split 14 3 l42 (.split 14 4 d751 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 l234 (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 d903 (.dead 14))))))))))))))
noncomputable def d931 : Cert := (.split 3 0 l550 (.split 3 1 l271 (.split 3 2 l551 (.split 3 5 (.leaf [0,12,5,2,7,3] [1,6,10,4] 2 1) (.split 3 6 l272 (.split 3 7 l273 (.split 3 8 l274 (.split 3 9 l275 (.split 3 11 (.leaf [0,12,5,2,8,4] [1,6,3,11] 0 1) (.split 3 12 l277 (.split 3 13 l278 (.split 3 14 l279 (.split 3 15 l280 (.dead 3))))))))))))))
noncomputable def d937 : Cert := (.split 6 0 l549 (.split 6 1 l281 (.split 6 4 l489 (.split 6 5 (.leaf [0,12,5,6] [1,15,2,7,3,10] 2 2) (.split 6 7 l490 (.split 6 8 l491 (.split 6 9 l492 (.split 6 10 d931 (.split 6 11 l571 (.split 6 12 (.leaf [0,13,5,2,8,4] [1,6,12,14] 0 0) (.split 6 13 (.leaf [0,12,5,2,8,4] [1,6,13] 0 0) (.split 6 14 l548 (.split 6 15 l222 (.dead 6))))))))))))))
noncomputable def d952 : Cert := (.split 14 0 l41 (.split 14 2 l99 (.split 14 3 l42 (.split 14 4 l138 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 l266 (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 l203 (.dead 14))))))))))))))
noncomputable def d962 : Cert := (.split 10 1 l290 (.split 10 2 d937 (.split 10 3 l291 (.split 10 5 d952 (.split 10 6 l292 (.split 10 7 l293 (.split 10 8 l294 (.split 10 9 l295 (.split 10 11 (.leaf [0,12,5,2,8,4] [1,6,3,10,11] 0 1) (.split 10 12 l297 (.split 10 13 l298 (.split 10 14 l158 (.split 10 15 l299 (.dead 10))))))))))))))
noncomputable def d971 : Cert := (.split 9 0 (.leaf [0,12,5,2,7,9] [1,6,3,4] 0 1) (.split 9 1 l23 (.split 9 2 l24 (.split 9 5 l532 (.split 9 6 d962 (.split 9 7 l25 (.split 9 8 l26 (.split 9 10 (.leaf [0,12,5,2,7,9,10] [1,6,3,4] 0 1) (.split 9 11 (.leaf [0,12,5,2,7,9,11] [1,6,3,4] 0 1) (.split 9 12 l27 (.split 9 13 l28 (.split 9 14 l29 (.split 9 15 l30 (.dead 9))))))))))))))
noncomputable def d989 : Cert := (.split 14 0 l41 (.split 14 2 l99 (.split 14 3 l42 (.split 14 4 l138 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 l266 (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 l203 (.dead 14))))))))))))))
noncomputable def d999 : Cert := (.split 10 1 l319 (.split 10 2 l320 (.split 10 3 l321 (.split 10 5 d989 (.split 10 6 l322 (.split 10 7 l323 (.split 10 8 l324 (.split 10 9 l325 (.split 10 11 l501 (.split 10 12 l327 (.split 10 13 l328 (.split 10 14 l159 (.split 10 15 l329 (.dead 10))))))))))))))
noncomputable def d1025 : Cert := (.split 15 0 l546 (.split 15 1 l50 (.split 15 3 l515 (.split 15 4 l232 (.split 15 5 (.leaf [0,12,5,15] [1,6,3,4] 2 1) (.split 15 7 l516 (.split 15 8 l517 (.split 15 9 l518 (.split 15 10 l366 (.split 15 11 l367 (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d1034 : Cert := (.split 9 0 l349 (.split 9 1 l23 (.split 9 2 l24 (.split 9 5 l533 (.split 9 6 d1025 (.split 9 7 l25 (.split 9 8 l26 (.split 9 10 l350 (.split 9 11 l351 (.split 9 12 l27 (.split 9 13 l28 (.split 9 14 l29 (.split 9 15 l30 (.dead 9))))))))))))))
noncomputable def d1035 : Cert := (.split 5 0 l469 (.split 5 2 d971 (.split 5 3 l470 (.split 5 4 d999 (.split 5 7 l471 (.split 5 8 l472 (.split 5 9 l473 (.split 5 10 l474 (.split 5 11 l265 (.split 5 12 l475 (.split 5 13 l476 (.split 5 14 l477 (.split 5 15 d1034 (.dead 5))))))))))))))
noncomputable def d1053 : Cert := (.split 5 0 l469 (.split 5 2 l271 (.split 5 3 l470 (.split 5 4 (.leaf [0,12,5,4] [1,6,3] 0 0) (.split 5 7 l471 (.split 5 8 l472 (.split 5 9 l473 (.split 5 10 l474 (.split 5 11 l386 (.split 5 12 l475 (.split 5 13 l476 (.split 5 14 l477 (.split 5 15 (.leaf [0,12,5,15,2,8,4] [1,6,3] 0 0) (.dead 5))))))))))))))
noncomputable def d1068 : Cert := (.split 6 0 l585 (.split 6 1 l281 (.split 6 4 l489 (.split 6 5 l586 (.split 6 7 l490 (.split 6 8 l491 (.split 6 9 l492 (.split 6 10 l551 (.split 6 11 l571 (.split 6 12 l587 (.split 6 13 l588 (.split 6 14 l589 (.split 6 15 l222 (.dead 6))))))))))))))
noncomputable def d1092 : Cert := (.split 15 0 l438 (.split 15 1 l50 (.split 15 3 l515 (.split 15 4 l422 (.split 15 5 l600 (.split 15 7 l516 (.split 15 8 l517 (.split 15 9 l518 (.split 15 10 l426 (.split 15 11 l439 (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d1093 : Cert := (.split 5 0 l469 (.split 5 2 d1068 (.split 5 3 l470 (.split 5 4 l307 (.split 5 7 l471 (.split 5 8 l472 (.split 5 9 l473 (.split 5 10 l474 (.split 5 11 l536 (.split 5 12 l475 (.split 5 13 l476 (.split 5 14 l477 (.split 5 15 d1092 (.dead 5))))))))))))))
noncomputable def d1144 : Cert := (.split 15 0 (.leaf [0,12,5,15] [1,6,3,4,10] 0 3) (.split 15 1 l50 (.split 15 3 l515 (.split 15 4 l232 (.split 15 5 (.leaf [0,12,5,15] [1,6,3,4,10] 2 3) (.split 15 7 l516 (.split 15 8 l517 (.split 15 9 l518 (.split 15 10 (.leaf [0,12,5,15,10] [1,6,3,4,11] 0 1) (.split 15 11 (.leaf [0,12,5,15,11] [1,6,3,4,10] 0 3) (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d1153 : Cert := (.split 9 0 l435 (.split 9 1 l23 (.split 9 2 l24 (.split 9 5 l533 (.split 9 6 d1144 (.split 9 7 l25 (.split 9 8 l26 (.split 9 10 (.leaf [0,12,5,15,2,7,9,10] [1,6,3,4,11] 0 1) (.split 9 11 l437 (.split 9 12 l27 (.split 9 13 l28 (.split 9 14 l29 (.split 9 15 l30 (.dead 9))))))))))))))
noncomputable def d1154 : Cert := (.split 6 0 l585 (.split 6 1 l344 (.split 6 4 l506 (.split 6 5 l586 (.split 6 7 l507 (.split 6 8 l508 (.split 6 9 l509 (.split 6 10 l601 (.split 6 11 (.leaf [0,12,5,15,2,8,4] [1,6,11] 0 1) (.split 6 12 l587 (.split 6 13 l588 (.split 6 14 l589 (.split 6 15 d1153 (.dead 6))))))))))))))
noncomputable def d1155 : Cert := (.split 5 0 l469 (.split 5 2 l280 (.split 5 3 l470 (.split 5 4 l316 (.split 5 7 l471 (.split 5 8 l472 (.split 5 9 l473 (.split 5 10 l474 (.split 5 11 l565 (.split 5 12 l475 (.split 5 13 l476 (.split 5 14 l477 (.split 5 15 d1154 (.dead 5))))))))))))))
noncomputable def d1156 : Cert := (.split 3 0 l376 (.split 3 1 d1053 (.split 3 2 d1093 (.split 3 5 l377 (.split 3 6 l378 (.split 3 7 l379 (.split 3 8 l380 (.split 3 9 l381 (.split 3 11 l382 (.split 3 12 l383 (.split 3 13 l384 (.split 3 14 l385 (.split 3 15 d1155 (.dead 3))))))))))))))
noncomputable def d1161 : Cert := (.split 4 1 l14 (.split 4 2 l15 (.split 4 3 d604 (.split 4 5 d904 (.split 4 6 d1035 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 d1156 (.split 4 12 l19 (.split 4 13 l20 (.split 4 14 l21 (.split 4 15 l22 (.dead 4))))))))))))))
noncomputable def d1179 : Cert := (.split 14 0 l41 (.split 14 2 l78 (.split 14 3 l42 (.split 14 4 l119 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 (.leaf [0,12,14,11] [1,6,3] 0 0) (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 l184 (.dead 14))))))))))))))
noncomputable def d1194 : Cert := (.split 5 0 l616 (.split 5 2 l281 (.split 5 3 l429 (.split 5 4 l317 (.split 5 7 l415 (.split 5 8 l416 (.split 5 9 l417 (.split 5 10 l637 (.split 5 11 l536 (.split 5 12 l617 (.split 5 13 l618 (.split 5 14 l619 (.split 5 15 l344 (.dead 5))))))))))))))
noncomputable def d1242 : Cert := (.split 15 0 l438 (.split 15 1 l50 (.split 15 3 l212 (.split 15 4 (.leaf [0,12,5,6,2,7,3] [1,15,4,11,10] 4 2) (.split 15 5 l600 (.split 15 7 (.leaf [0,12,5,6,2,8,3] [1,15,7,9,4,11,10] 4 4) (.split 15 8 (.leaf [0,12,5,6,2,7,3] [1,15,8,4,11,10] 4 3) (.split 15 9 (.leaf [0,12,5,6,2,7,3] [1,15,9,4,11,10] 4 3) (.split 15 10 (.leaf [0,12,5,6,2,7,3] [1,15,10,4,11] 4 2) (.split 15 11 (.leaf [0,12,5,6,2,7,3] [1,15,11,10,4] 4 2) (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d1243 : Cert := (.split 14 0 l41 (.split 14 2 l93 (.split 14 3 l42 (.split 14 4 l131 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 (.leaf [0,12,14,11] [1,6,2,7,3] 0 2) (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 d1242 (.dead 14))))))))))))))
noncomputable def d1244 : Cert := (.split 5 0 l616 (.split 5 2 l222 (.split 5 3 l223 (.split 5 4 l307 (.split 5 7 l415 (.split 5 8 l416 (.split 5 9 l417 (.split 5 10 l637 (.split 5 11 l536 (.split 5 12 l617 (.split 5 13 l618 (.split 5 14 l619 (.split 5 15 d1243 (.dead 5))))))))))))))
noncomputable def d1245 : Cert := (.split 6 0 l620 (.split 6 1 d1194 (.split 6 4 l418 (.split 6 5 l621 (.split 6 7 l419 (.split 6 8 l420 (.split 6 9 l421 (.split 6 10 l551 (.split 6 11 (.leaf [0,12,5,6,11] [1,15,2,7,3] 0 2) (.split 6 12 l622 (.split 6 13 l623 (.split 6 14 l624 (.split 6 15 d1244 (.dead 6))))))))))))))
noncomputable def d1273 : Cert := (.split 4 1 l14 (.split 4 2 l15 (.split 4 3 l68 (.split 4 5 l234 (.split 4 6 l266 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l388 (.split 4 12 l19 (.split 4 13 l20 (.split 4 14 l21 (.split 4 15 l22 (.dead 4))))))))))))))
noncomputable def d1277 : Cert := (.split 14 0 l41 (.split 14 2 (.leaf [0,12,14,2,8,4] [1,6,3,11,5] 0 0) (.split 14 3 l42 (.split 14 4 (.leaf [0,12,14,4] [1,6,3,11,5] 0 0) (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 d1273 (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 (.leaf [0,12,14,15,2,8,4] [1,6,3,11,5] 0 0) (.dead 14))))))))))))))
noncomputable def d1334 : Cert := (.split 15 0 (.leaf [0,12,14,15] [1,6,3,4,11,5] 0 0) (.split 15 1 l50 (.split 15 3 l456 (.split 15 4 l569 (.split 15 5 (.leaf [0,12,5,15] [1,6,3,4,11,10] 2 3) (.split 15 7 l457 (.split 15 8 l458 (.split 15 9 l459 (.split 15 10 (.leaf [0,12,14,15,10] [1,6,3,4,11,5] 0 0) (.split 15 11 (.leaf [0,12,5,15,11] [1,6,2,7,9] 0 1) (.split 15 12 l51 (.split 15 13 l52 (.split 15 14 l53 (.dead 15))))))))))))))
noncomputable def d1351 : Cert := (.split 4 1 l14 (.split 4 2 l15 (.split 4 3 l512 (.split 4 5 l250 (.split 4 6 l351 (.split 4 7 l16 (.split 4 8 l17 (.split 4 9 l18 (.split 4 10 l466 (.split 4 12 l19 (.split 4 13 l20 (.split 4 14 l21 (.split 4 15 l22 (.dead 4))))))))))))))
noncomputable def d1356 : Cert := (.split 9 0 (.leaf [0,12,14,15,2,7,9] [1,6,3,4,11,5] 0 0) (.split 9 1 l23 (.split 9 2 l24 (.split 9 5 (.leaf [0,12,5,15,2,7,9] [1,6,3,4,11,10] 2 3) (.split 9 6 d1334 (.split 9 7 l25 (.split 9 8 l26 (.split 9 10 (.leaf [0,12,14,15,2,7,9,10] [1,6,3,4,11,5] 0 0) (.split 9 11 d1351 (.split 9 12 l27 (.split 9 13 l28 (.split 9 14 l29 (.split 9 15 l30 (.dead 9))))))))))))))
noncomputable def d1357 : Cert := (.split 5 0 l616 (.split 5 2 l280 (.split 5 3 l223 (.split 5 4 l316 (.split 5 7 l449 (.split 5 8 l450 (.split 5 9 l451 (.split 5 10 (.leaf [0,12,5,10] [1,6,3,15] 0 1) (.split 5 11 l565 (.split 5 12 l617 (.split 5 13 l618 (.split 5 14 l619 (.split 5 15 d1356 (.dead 5))))))))))))))
noncomputable def d1370 : Cert := (.split 1 0 d1357 (.split 1 2 (.leaf [0,12,5,6,3,15] [1,2,8,4,11,10] 3 3) (.split 1 3 (.leaf [0,12,5,6,15] [1,3,4,11,10] 3 2) (.split 1 4 (.leaf [0,12,5,6,3,15] [1,4,11,10] 3 1) (.split 1 5 l176 (.split 1 7 (.leaf [0,12,5,6,3,15] [1,7,8,4,11,10] 3 3) (.split 1 8 (.leaf [0,12,5,6,3,15] [1,8,4,11,10] 3 2) (.split 1 9 (.leaf [0,12,5,6,3,15] [1,9,4,11,10] 3 2) (.split 1 10 (.leaf [0,12,5,6,3,15] [1,10,4,11] 3 1) (.split 1 11 (.leaf [0,12,5,6,3,15] [1,11,10,4] 3 1) (.split 1 12 l6 (.split 1 13 l7 (.split 1 14 l8 (.dead 1))))))))))))))
noncomputable def d1371 : Cert := (.split 6 0 l620 (.split 6 1 l193 (.split 6 4 l452 (.split 6 5 l621 (.split 6 7 l453 (.split 6 8 l454 (.split 6 9 l455 (.split 6 10 l601 (.split 6 11 (.leaf [0,12,5,6,11] [1,15,2,7,3] 0 1) (.split 6 12 l622 (.split 6 13 l623 (.split 6 14 l624 (.split 6 15 d1370 (.dead 6))))))))))))))
noncomputable def d1372 : Cert := (.split 14 0 l41 (.split 14 2 l87 (.split 14 3 l42 (.split 14 4 l129 (.split 14 6 l43 (.split 14 7 l44 (.split 14 8 l45 (.split 14 9 l46 (.split 14 10 l47 (.split 14 11 (.leaf [0,12,14,11] [1,6,3,15] 0 1) (.split 14 12 l48 (.split 14 13 l49 (.split 14 15 d1371 (.dead 14))))))))))))))
noncomputable def d1373 : Cert := (.split 3 0 (.leaf [0,12,5,6,3] [1,15,2,8,4,11,10] 0 4) (.split 3 1 d1179 (.split 3 2 d1245 (.split 3 5 (.leaf [0,12,5,6,3] [1,15,2,8,4,11,10] 2 4) (.split 3 6 (.leaf [0,12,5,6,3] [1,15,2,8,4,11,10] 3 4) (.split 3 7 (.leaf [0,12,5,6,3,7] [1,15,2,8,4,11,10] 4 4) (.split 3 8 (.leaf [0,12,5,6,3,8] [1,15,2,7,9,4,11,10] 4 5) (.split 3 9 (.leaf [0,12,5,6,3,9] [1,15,2,8,4,11,10] 4 4) (.split 3 11 d1277 (.split 3 12 (.leaf [0,12,5,6,3] [1,15,2,8,4,11,10] 1 4) (.split 3 13 (.leaf [0,13,5,6,3] [1,15,2,8,4,11,10] 1 4) (.split 3 14 (.leaf [0,12,5,6,3,14] [1,15,2,8,4,11,10] 2 4) (.split 3 15 d1372 (.dead 3))))))))))))))
noncomputable def d1378 : Cert := (.split 11 1 (.leaf [0,12,5,6,3,10] [1,15,2,8,4,11] 0 0) (.split 11 2 (.leaf [0,12,5,6,3,10] [1,15,2,8,4,11] 0 2) (.split 11 3 d509 (.split 11 4 (.leaf [0,12,5,6,3,10] [1,15,2,8,4,11] 0 4) (.split 11 6 d1161 (.split 11 7 (.leaf [0,12,5,6,3,10] [1,15,2,7,8,4,11] 0 3) (.split 11 8 (.leaf [0,12,5,6,3,10] [1,15,2,8,4,11] 0 3) (.split 11 9 (.leaf [0,12,5,6,3,10] [1,15,2,7,9,4,11] 0 4) (.split 11 10 d1373 (.split 11 12 (.leaf [0,13,5,6,3,10] [1,15,2,8,4,11,12,14] 0 0) (.split 11 13 (.leaf [0,12,5,6,3,10] [1,15,2,8,4,11,13] 0 0) (.split 11 14 (.leaf [0,12,5,6,3,10] [1,15,2,8,4,11,14] 0 0) (.split 11 15 (.leaf [0,12,5,6,3,10] [1,15,2,8,4,11] 0 1) (.dead 11))))))))))))))
noncomputable def cert : Cert := d1378

set_option maxRecDepth 100000 in
theorem ok : chkTop 16 NN 0 1 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_29749_aux

theorem PEqualNP.Outside.L_lib_29749 : let N : List (List ℕ) := [[12, 13], [6, 15], [7, 8], [4, 10], [0, 11], [1, 6], [2, 3], [3, 8, 9], [3, 4, 9], [3, 4], [0, 4], [0, 5], [5, 13, 14], [1, 5, 14], [1, 5], [2, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_29749_aux.sound 16 PEqualNP.Outside.L_lib_29749_aux.NN 0 1 PEqualNP.Outside.L_lib_29749_aux.arcs PEqualNP.Outside.L_lib_29749_aux.cert (by decide) PEqualNP.Outside.L_lib_29749_aux.ok
