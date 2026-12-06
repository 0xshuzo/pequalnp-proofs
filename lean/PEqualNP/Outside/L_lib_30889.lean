import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30889_aux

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

def NN : List (List ℕ) := [[1, 10], [2, 13], [3, 5], [4, 5], [6, 12], [4, 14], [7, 12], [0, 8], [0, 12], [0, 1], [1, 11], [1, 2], [0, 9], [2, 3], [4, 12]]

def arcs : List ℕ := [1,10,34,45,67,69,100,101,134,140,164,174,199,204,224,232,256,268,288,289,321,331,353,354,384,393,418,419,452,460]

noncomputable def l0 : Cert := (.leaf [4,6,7,0,3] [12,9,1,2,5,14] 0 0)
noncomputable def l1 : Cert := (.leaf [4,6,7,0] [12,9,1,2,5,14] 0 0)
noncomputable def l2 : Cert := (.leaf [4,6,7,0] [12,9,1,2,5,14] 1 0)
noncomputable def l3 : Cert := (.leaf [4,6,7,0] [12,9,1,2,5,14] 2 0)
noncomputable def l4 : Cert := (.leaf [4,6,7,0,8] [12,9,1,2,5,14] 3 0)
noncomputable def l5 : Cert := (.leaf [4,6,7,0,13,3] [12,9,1,2,5,14] 0 0)
noncomputable def l11 : Cert := (.leaf [4,6,7,0,10,11,2] [12,9,1,13,3,5,14] 3 0)
noncomputable def l12 : Cert := (.leaf [4,6,7,0,10,11,2] [12,9,1,13,3,5,14] 0 0)
noncomputable def l13 : Cert := (.leaf [4,6,7,0,10,11,2] [12,9,1,13,3,5,14] 1 0)
noncomputable def l14 : Cert := (.leaf [4,6,7,0,10,11,2] [12,9,1,13,3,5,14] 2 0)
noncomputable def l15 : Cert := (.leaf [4,6,7,0,10,11,2,8] [12,9,1,13,3,5,14] 3 0)
noncomputable def l16 : Cert := (.leaf [4,6,7,0,10,11,2] [12,9,1,13,3,5,14] 4 0)
noncomputable def l17 : Cert := (.leaf [4,6,7,0,10,11,2] [12,9,1,13,3,5,14] 5 0)
noncomputable def l39 : Cert := (.leaf [4,6,7,8,1,13,3] [12,0,10,11,2,5,14] 0 0)
noncomputable def l40 : Cert := (.leaf [4,6,7,8,3] [12,0,1,2,5,14] 0 0)
noncomputable def l41 : Cert := (.leaf [4,6,7,8] [12,0,1,2,5,14] 0 0)
noncomputable def l42 : Cert := (.leaf [4,6,7,8] [12,0,1,2,5,14] 1 0)
noncomputable def l43 : Cert := (.leaf [4,6,7,8] [12,0,1,2,5,14] 2 0)
noncomputable def l44 : Cert := (.leaf [4,6,7,8,9,1,13,3] [12,0,10,11,2,5,14] 0 0)
noncomputable def l45 : Cert := (.leaf [4,6,7,8,13,3] [12,0,1,2,5,14] 0 0)
noncomputable def l53 : Cert := (.leaf [4,6,7,0,10] [12,9,1,2,5,14] 3 0)
noncomputable def l54 : Cert := (.leaf [4,6,7,0,10,3] [12,9,1,2,5,14] 0 0)
noncomputable def l55 : Cert := (.leaf [4,6,7,0,10] [12,9,1,2,5,14] 0 0)
noncomputable def l56 : Cert := (.leaf [4,6,7,0,10] [12,9,1,2,5,14] 1 0)
noncomputable def l57 : Cert := (.leaf [4,6,7,0,10] [12,9,1,2,5,14] 2 0)
noncomputable def l58 : Cert := (.leaf [4,6,7,0,10,8] [12,9,1,2,5,14] 3 0)
noncomputable def l59 : Cert := (.leaf [4,6,7,0,10,13,3] [12,9,1,2,5,14] 0 0)
noncomputable def l105 : Cert := (.leaf [4,6,7,8,10,1,13,3] [12,0,2,5,14] 0 0)
noncomputable def l106 : Cert := (.leaf [4,6,7,8,10,1,2,3] [12,0,5,14] 0 0)
noncomputable def l107 : Cert := (.leaf [4,6,7,8,10,1,2,3] [12,0,9] 0 1)
noncomputable def l109 : Cert := (.leaf [4,6,7,8,10,1,2,3] [12,0] 0 0)
noncomputable def l110 : Cert := (.leaf [4,6,7,8,10,1,2,3] [12,0,14] 0 0)
noncomputable def l133 : Cert := (.leaf [4,6,7,8,11,1,13,3] [12,0,10,2,5,14] 0 0)
noncomputable def l135 : Cert := (.leaf [4,6,7,8,11,2,3] [12,0,10,9] 0 1)
noncomputable def l136 : Cert := (.leaf [4,6,7,8,11,2,3] [12,0,10] 0 0)
noncomputable def l137 : Cert := (.leaf [4,6,7,8,11,2,3] [12,0,10,14] 0 0)
noncomputable def d15 : Cert := (.split 2 0 l11 (.split 2 1 (.leaf [4,6,7,0,10,11,5] [12,9,1,2] 0 2) (.split 2 4 l12 (.split 2 6 l13 (.split 2 7 l14 (.split 2 8 l15 (.split 2 9 (.leaf [4,6,7,0,10,11,5] [12,9,1,2] 0 1) (.split 2 10 l16 (.split 2 11 l17 (.split 2 12 (.leaf [4,6,7,0,10,11,5] [12,9,1,2] 0 0) (.split 2 13 (.leaf [4,6,7,0,10,11,5] [12,9,1,2,13] 0 3) (.split 2 14 (.leaf [4,6,7,0,10,11,5] [12,9,1,2,14] 0 0) (.dead 2)))))))))))))
noncomputable def d39 : Cert := (.split 0 2 l105 (.split 0 3 l0 (.split 0 4 l1 (.split 0 5 l106 (.split 0 6 l2 (.split 0 7 l3 (.split 0 8 l4 (.split 0 9 l107 (.split 0 11 (.leaf [4,6,7,8,10,1,2,3] [12,0,11,9] 0 1) (.split 0 12 l109 (.split 0 13 l5 (.split 0 14 l110 (.dead 0)))))))))))))
noncomputable def d52 : Cert := (.split 9 2 (.leaf [4,6,7,0,1,13,3] [12,9,2,5,14] 0 0) (.split 9 3 (.leaf [4,6,7,8,11,9,3] [12,0,1,2,5,14] 0 0) (.split 9 4 (.leaf [4,6,7,8,11,9] [12,0,1,2,5,14] 0 0) (.split 9 5 (.leaf [4,6,7,0,1,2,3] [12,9,5,14] 0 0) (.split 9 6 (.leaf [4,6,7,8,11,9] [12,0,1,2,5,14] 1 0) (.split 9 7 (.leaf [4,6,7,8,11,9] [12,0,1,2,5,14] 2 0) (.split 9 8 (.leaf [4,6,7,0,1,2,3] [12,9,8] 0 0) (.split 9 10 (.leaf [4,6,7,0,1,13,3] [12,9,10,11,2,5,14] 0 0) (.split 9 11 (.leaf [4,6,7,0,1,13,3] [12,9,11,2,5,14] 0 0) (.split 9 12 (.leaf [4,6,7,0,1,2,3] [12,9] 0 0) (.split 9 13 (.leaf [4,6,7,8,11,9,13,3] [12,0,1,2,5,14] 0 0) (.split 9 14 (.leaf [4,6,7,0,1,2,3] [12,9,14] 0 0) (.dead 9)))))))))))))
noncomputable def d55 : Cert := (.split 8 1 l39 (.split 8 2 (.leaf [4,6,7,8,2,3] [12,0,10,11,9] 0 1) (.split 8 3 l40 (.split 8 4 l41 (.split 8 5 (.leaf [4,6,7,8,5] [12,0,10,11,9] 0 1) (.split 8 6 l42 (.split 8 7 l43 (.split 8 9 l44 (.split 8 10 d39 (.split 8 11 d52 (.split 8 13 l45 (.split 8 14 (.leaf [4,6,7,8,14] [12,0,10,11,9] 0 1) (.dead 8)))))))))))))
noncomputable def d77 : Cert := (.split 0 2 l105 (.split 0 3 l0 (.split 0 4 l1 (.split 0 5 l106 (.split 0 6 l2 (.split 0 7 l3 (.split 0 8 l4 (.split 0 9 l107 (.split 0 11 (.leaf [4,6,7,8,10,1,2,3] [12,0,11] 0 0) (.split 0 12 l109 (.split 0 13 l5 (.split 0 14 l110 (.dead 0)))))))))))))
noncomputable def d90 : Cert := (.split 10 0 l53 (.split 10 2 l133 (.split 10 3 l54 (.split 10 4 l55 (.split 10 5 (.leaf [4,6,7,8,11,2,3] [12,0,10,5,14] 0 0) (.split 10 6 l56 (.split 10 7 l57 (.split 10 8 l58 (.split 10 9 l135 (.split 10 12 l136 (.split 10 13 l59 (.split 10 14 l137 (.dead 10)))))))))))))
noncomputable def d93 : Cert := (.split 8 1 l39 (.split 8 2 (.leaf [4,6,7,8,2,3] [12,0,10,11] 0 0) (.split 8 3 l40 (.split 8 4 l41 (.split 8 5 (.leaf [4,6,7,8,5] [12,0,10,11] 0 0) (.split 8 6 l42 (.split 8 7 l43 (.split 8 9 l44 (.split 8 10 d77 (.split 8 11 d90 (.split 8 13 l45 (.split 8 14 (.leaf [4,6,7,8,14] [12,0,10,11] 0 0) (.dead 8)))))))))))))
noncomputable def d126 : Cert := (.split 0 2 l105 (.split 0 3 l0 (.split 0 4 l1 (.split 0 5 (.leaf [4,6,7,0,5] [12,9,1,2,14] 0 0) (.split 0 6 l2 (.split 0 7 l3 (.split 0 8 l4 (.split 0 9 l107 (.split 0 11 (.leaf [4,6,7,8,10,1,2,3] [12,0,11,14] 0 0) (.split 0 12 l109 (.split 0 13 l5 (.split 0 14 l110 (.dead 0)))))))))))))
noncomputable def d139 : Cert := (.split 10 0 l53 (.split 10 2 l133 (.split 10 3 l54 (.split 10 4 l55 (.split 10 5 (.leaf [4,6,7,0,10,5] [12,9,1,2,14] 0 0) (.split 10 6 l56 (.split 10 7 l57 (.split 10 8 l58 (.split 10 9 l135 (.split 10 12 l136 (.split 10 13 l59 (.split 10 14 l137 (.dead 10)))))))))))))
noncomputable def d156 : Cert := (.split 4 0 (.leaf [4,0,10,11,14] [12,9,1,2,3,6] 0 0) (.split 4 1 (.leaf [4,1,13,3] [12,0,10,11,2,5,14] 0 0) (.split 4 2 (.leaf [4,2,3] [12,0,10,11,14] 0 0) (.split 4 3 (.leaf [4,3] [12,0,1,2,5,14] 0 0) (.split 4 5 (.leaf [4,5] [12,0,10,11,14] 0 0) (.split 4 7 (.leaf [4,7,8,14] [12,0,1,2,3,6] 0 0) (.split 4 8 (.leaf [4,8,14] [12,0,1,2,3,6] 0 0) (.split 4 9 (.leaf [4,9,1,13,3] [12,0,10,11,2,5,14] 0 0) (.split 4 10 (.leaf [4,10,11,14] [12,0,1,2,3,6] 0 0) (.split 4 11 (.leaf [4,11,14] [12,0,1,2,3,6] 0 0) (.split 4 13 (.leaf [4,13,3] [12,0,1,2,5,14] 0 0) (.split 4 14 (.leaf [4,14] [12,0,1,2,3,6] 0 0) (.dead 4)))))))))))))
noncomputable def d169 : Cert := (.split 6 0 (.leaf [4,6,0,10,11,14] [12,9,1,2,3,7,8] 0 0) (.split 6 1 (.leaf [4,6,1,13,3] [12,0,10,11,2,5,14] 0 0) (.split 6 2 (.leaf [4,6,2,3] [12,0,10,11,14] 0 0) (.split 6 3 (.leaf [4,6,3] [12,0,1,2,5,14] 0 0) (.split 6 4 (.leaf [4,6] [12,0,1,2,5,14] 0 0) (.split 6 5 (.leaf [4,6,5] [12,0,10,11,14] 0 0) (.split 6 8 (.leaf [4,6,8,14] [12,0,1,2,3,7] 0 1) (.split 6 9 (.leaf [4,6,9,1,13,3] [12,0,10,11,2,5,14] 0 0) (.split 6 10 (.leaf [4,6,10,11,14] [12,0,1,2,3,7] 0 1) (.split 6 11 (.leaf [4,6,11,14] [12,0,1,2,3,7] 0 1) (.split 6 13 (.leaf [4,6,13,3] [12,0,1,2,5,14] 0 0) (.split 6 14 (.leaf [4,6,14] [12,0,1,2,3,7] 0 1) (.dead 6)))))))))))))
noncomputable def d177 : Cert := (.split 3 0 (.leaf [4,6,7,8,14] [12,0,1,2,3] 0 1) (.split 3 1 (.leaf [4,6,7,0,10,11,2,5] [12,9,1,13,3] 0 2) (.split 3 2 (.leaf [4,6,7,0,10,11,14] [12,9,1,2,3] 0 3) (.split 3 6 d156 (.split 3 7 d169 (.split 3 8 (.leaf [4,6,7,0,10,11,2,5] [12,9,1,13,3,8] 0 0) (.split 3 9 (.leaf [4,6,7,0,10,11,2,5] [12,9,1,13,3] 0 1) (.split 3 10 (.leaf [4,6,7,8,14] [12,0,1,2,3,10] 0 2) (.split 3 11 (.leaf [4,6,7,8,14] [12,0,1,2,3,11] 0 2) (.split 3 12 (.leaf [4,6,7,0,10,11,2,5] [12,9,1,13,3] 0 0) (.split 3 13 (.leaf [4,6,7,0,10,11,2,5] [12,9,1,13,3] 0 3) (.split 3 14 (.leaf [4,6,7,0,10,11,2,5] [12,9,1,13,3,14] 0 0) (.dead 3)))))))))))))
noncomputable def d178 : Cert := (.split 8 1 l39 (.split 8 2 (.leaf [4,6,7,8,2,3] [12,0,10,11,14] 0 0) (.split 8 3 l40 (.split 8 4 l41 (.split 8 5 (.leaf [4,6,7,8,5] [12,0,10,11,14] 0 0) (.split 8 6 l42 (.split 8 7 l43 (.split 8 9 l44 (.split 8 10 d126 (.split 8 11 d139 (.split 8 13 l45 (.split 8 14 d177 (.dead 8)))))))))))))
noncomputable def d179 : Cert := (.split 2 0 l11 (.split 2 1 (.leaf [4,6,7,0,10,11,14] [12,9,1,2] 0 2) (.split 2 4 l12 (.split 2 6 l13 (.split 2 7 l14 (.split 2 8 l15 (.split 2 9 (.leaf [4,6,7,0,10,11,14] [12,9,1,2] 0 1) (.split 2 10 l16 (.split 2 11 l17 (.split 2 12 (.leaf [4,6,7,0,10,11,14] [12,9,1,2] 0 0) (.split 2 13 (.leaf [4,6,7,0,10,11,14] [12,9,1,2,13] 0 3) (.split 2 14 d178 (.dead 2)))))))))))))
noncomputable def d180 : Cert := (.split 11 0 (.leaf [4,6,7,0,10,11] [12,9,1,2,5,14] 3 0) (.split 11 3 (.leaf [4,6,7,0,10,11,3] [12,9,1,2,5,14] 0 0) (.split 11 4 (.leaf [4,6,7,0,10,11] [12,9,1,2,5,14] 0 0) (.split 11 5 d15 (.split 11 6 (.leaf [4,6,7,0,10,11] [12,9,1,2,5,14] 1 0) (.split 11 7 (.leaf [4,6,7,0,10,11] [12,9,1,2,5,14] 2 0) (.split 11 8 (.leaf [4,6,7,0,10,11,8] [12,9,1,2,5,14] 3 0) (.split 11 9 d55 (.split 11 10 (.leaf [4,6,7,0,10,11] [12,9,1,2,5,14] 4 0) (.split 11 12 d93 (.split 11 13 (.leaf [4,6,7,0,10,11,13,3] [12,9,1,2,5,14] 0 0) (.split 11 14 d179 (.dead 11)))))))))))))
noncomputable def cert : Cert := d180

set_option maxRecDepth 100000 in
theorem ok : chkTop 15 NN 4 12 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30889_aux

theorem PEqualNP.Outside.L_lib_30889 : let N : List (List ℕ) := [[1, 10], [2, 13], [3, 5], [4, 5], [6, 12], [4, 14], [7, 12], [0, 8], [0, 12], [0, 1], [1, 11], [1, 2], [0, 9], [2, 3], [4, 12]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30889_aux.sound 15 PEqualNP.Outside.L_lib_30889_aux.NN 4 12 PEqualNP.Outside.L_lib_30889_aux.arcs PEqualNP.Outside.L_lib_30889_aux.cert (by decide) PEqualNP.Outside.L_lib_30889_aux.ok
