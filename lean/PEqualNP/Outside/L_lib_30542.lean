import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30542_aux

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

def NN : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [4, 5], [14, 15], [6, 7], [7, 16], [0, 8], [0, 17], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [5, 6, 15], [5, 6], [7, 8], [0, 1]]

def arcs : List ℕ := [9,10,43,44,67,77,100,101,142,143,166,167,199,208,224,232,256,273,289,290,298,321,322,354,355,364,386,387,419,420,453,454,463,485,486,519,520,544,545]

noncomputable def d15 : Cert := (.split 7 1 (.leaf [14,5,7,1,11,3] [17,0,9,2,13,4,15,6,16,8] 1 1) (.split 7 2 (.leaf [14,6,7,2,13,4] [17,0,9,1,11,3,5] 0 1) (.split 7 3 (.leaf [14,5,7,3] [17,0,9,2,13,4,15,6,16,8] 1 1) (.split 7 4 (.leaf [14,6,7,4] [17,0,9,2,3,5] 0 1) (.split 7 5 (.leaf [14,5,7] [17,1,11,3,4,15,6,16,8] 1 0) (.split 7 6 (.leaf [14,6,7] [17,0,9,2,3,5] 1 1) (.split 7 9 (.leaf [14,5,7,9,1,11,3] [17,0,10,2,13,4,15,6,16,8] 1 1) (.split 7 10 (.leaf [14,5,7,10,1,11,3] [17,0,9,2,13,4,15,6,16,8] 1 1) (.split 7 11 (.leaf [14,5,7,11,3] [17,0,9,2,13,4,15,6,16,8] 1 1) (.split 7 12 (.leaf [14,5,7,12,3] [17,0,9,2,13,4,15,6,16,8] 1 1) (.split 7 13 (.leaf [14,6,7,13,4] [17,0,9,2,3,5] 0 1) (.split 7 14 (.leaf [14,5,7] [17,1,11,3,4,15,6,16,8] 0 0) (.split 7 15 (.leaf [14,6,16,8,0,9,2,13,4] [17,1,11,3,5,7,15] 0 4) (.split 7 16 (.leaf [14,6,7,16] [17,0,9,2,3,5] 2 1) (.split 7 17 (.leaf [14,6,16,8,0,9,2,13,4] [17,1,11,3,5,7] 0 0) (.dead 7))))))))))))))))
noncomputable def d32 : Cert := (.split 10 0 (.leaf [14,5,7,0,10] [17,1,11,3,4,15,6,16,8] 3 0) (.split 10 3 (.leaf [14,5,7,0,10,3] [17,1,11,2,13,4,15,6,16,8] 1 0) (.split 10 4 (.leaf [14,5,2,3] [17,0,10,4,15,6,7] 1 1) (.split 10 5 (.leaf [14,5,7,0,10] [17,1,11,3,4,15,6,16,8] 1 0) (.split 10 6 (.leaf [14,5,2,3] [17,0,10,6,7] 1 1) (.split 10 7 (.leaf [14,5,7,0,10] [17,1,11,3,4,15,6,16,8] 2 0) (.split 10 8 (.leaf [14,5,2,3] [17,0,10,8] 1 1) (.split 10 9 (.leaf [14,5,7,0,9,10] [17,1,11,3,4,15,6,16,8] 4 0) (.split 10 11 (.leaf [14,5,7,0,10,11,3] [17,1,12,2,13,4,15,6,16,8] 1 0) (.split 10 12 (.leaf [14,5,7,0,10,12,3] [17,1,11,2,13,4,15,6,16,8] 1 0) (.split 10 13 (.leaf [14,5,2,3] [17,0,10,13,4,15,6,7] 1 1) (.split 10 14 (.leaf [14,5,7,0,10] [17,1,11,3,4,15,6,16,8] 0 0) (.split 10 15 (.leaf [14,5,2,3] [17,0,10,15,6,7] 1 1) (.split 10 16 (.leaf [14,5,2,3] [17,0,10,16,7] 1 1) (.split 10 17 (.leaf [14,5,2,3] [17,0,10] 1 0) (.dead 10))))))))))))))))
noncomputable def d49 : Cert := (.split 13 0 (.leaf [14,5,7,0,9,2,13] [17,1,11,3,4,15,6,16,8] 3 0) (.split 13 1 (.leaf [14,5,4] [17,1,11,2,13] 0 1) (.split 13 2 (.leaf [14,5,7,0,9,2,13] [17,1,11,3,4,15,6,16,8] 5 0) (.split 13 5 (.leaf [14,5,7,0,9,2,13] [17,1,11,3,4,15,6,16,8] 1 0) (.split 13 6 (.leaf [14,5,4] [17,0,9,2,13,6,7] 0 1) (.split 13 7 (.leaf [14,5,7,0,9,2,13] [17,1,11,3,4,15,6,16,8] 2 0) (.split 13 8 (.leaf [14,5,4] [17,0,9,2,13,8] 0 1) (.split 13 9 (.leaf [14,5,7,0,9,2,13] [17,1,11,3,4,15,6,16,8] 4 0) (.split 13 10 (.leaf [14,5,7,0,10,2,13] [17,1,11,3,4,15,6,16,8] 4 0) (.split 13 11 (.leaf [14,5,7,0,9,2,13,11] [17,1,12,3,4,15,6,16,8] 5 0) (.split 13 12 (.leaf [14,5,7,0,9,2,13,12] [17,1,11,3,4,15,6,16,8] 5 0) (.split 13 14 (.leaf [14,5,7,0,9,2,13] [17,1,11,3,4,15,6,16,8] 0 0) (.split 13 15 (.leaf [14,5,4] [17,0,9,2,13,15,6,7] 0 1) (.split 13 16 (.leaf [14,5,4] [17,0,9,2,13,16,7] 0 1) (.split 13 17 (.leaf [14,5,4] [17,0,9,2,13] 0 0) (.dead 13))))))))))))))))
noncomputable def d70 : Cert := (.split 2 0 (.leaf [14,5,7,0,9,2] [17,1,11,3,4,15,6,16,8] 3 0) (.split 2 1 (.leaf [14,5,13,3] [17,1,11,2] 1 1) (.split 2 4 (.leaf [14,5,13,3] [17,0,9,2,4,15,6,7] 1 1) (.split 2 5 (.leaf [14,5,7,0,9,2] [17,1,11,3,4,15,6,16,8] 1 0) (.split 2 6 (.leaf [14,5,13,3] [17,0,9,2,6,7] 1 1) (.split 2 7 (.leaf [14,5,7,0,9,2] [17,1,11,3,4,15,6,16,8] 2 0) (.split 2 8 (.leaf [14,5,13,3] [17,0,9,2,8] 1 1) (.split 2 9 (.leaf [14,5,7,0,9,2] [17,1,11,3,4,15,6,16,8] 4 0) (.split 2 10 (.leaf [14,5,7,0,10,2] [17,1,11,3,4,15,6,16,8] 4 0) (.split 2 11 (.leaf [14,5,7,0,9,2,11] [17,1,12,3,4,15,6,16,8] 5 0) (.split 2 12 (.leaf [14,5,7,0,9,2,12] [17,1,11,3,4,15,6,16,8] 5 0) (.split 2 14 (.leaf [14,5,7,0,9,2] [17,1,11,3,4,15,6,16,8] 0 0) (.split 2 15 (.leaf [14,5,13,3] [17,0,9,2,15,6,7] 1 1) (.split 2 16 (.leaf [14,5,13,3] [17,0,9,2,16,7] 1 1) (.split 2 17 (.leaf [14,5,13,3] [17,0,9,2] 1 0) (.dead 2))))))))))))))))
noncomputable def d75 : Cert := (.split 5 0 d15 (.split 5 1 (.leaf [14,5,1,11,3] [17,0,9,2,13,4,15,6,7] 1 1) (.split 5 2 d32 (.split 5 3 (.leaf [14,5,3] [17,0,9,2,13,4,15,6,7] 1 1) (.split 5 4 d49 (.split 5 8 (.leaf [14,6,7,0,9,2,13,4] [17,1,11,3,5,8] 0 0) (.split 5 9 (.leaf [14,5,9,1,11,3] [17,0,10,2,13,4,15,6,7] 1 1) (.split 5 10 (.leaf [14,5,10,1,11,3] [17,0,9,2,13,4,15,6,7] 1 1) (.split 5 11 (.leaf [14,5,11,3] [17,0,9,2,13,4,15,6,7] 1 1) (.split 5 12 (.leaf [14,5,12,3] [17,0,9,2,13,4,15,6,7] 1 1) (.split 5 13 d70 (.split 5 14 (.leaf [14,5] [17,0,9,2,3,4,15,6,7] 0 1) (.split 5 15 (.leaf [14,6,7,0,9,2,13,4] [17,1,11,3,5,15] 0 4) (.split 5 16 (.leaf [14,6,7,0,9,2,13,4] [17,1,11,3,5,16,8] 0 0) (.split 5 17 (.leaf [14,6,7,0,9,2,13,4] [17,1,11,3,5] 0 0) (.dead 5))))))))))))))))
noncomputable def cert : Cert := d75

set_option maxRecDepth 100000 in
theorem ok : chkTop 18 NN 14 17 arcs cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30542_aux

theorem PEqualNP.Outside.L_lib_30542 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [4, 5], [14, 15], [6, 7], [7, 16], [0, 8], [0, 17], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [5, 6, 15], [5, 6], [7, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  exact PEqualNP.Outside.L_lib_30542_aux.sound 18 PEqualNP.Outside.L_lib_30542_aux.NN 14 17 PEqualNP.Outside.L_lib_30542_aux.arcs PEqualNP.Outside.L_lib_30542_aux.cert (by decide) PEqualNP.Outside.L_lib_30542_aux.ok
