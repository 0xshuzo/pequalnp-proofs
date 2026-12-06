import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27370

def lk : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (w, c) :: ρ, v => if w = v then some c else lk ρ v

def blk (E : List (List ℕ)) (ρ : List (ℕ × ℕ)) (v c : ℕ) : Bool :=
  decide (v < E.length) && (E.getD v []).any (fun u => lk ρ u == some c)

def chk (E : List (List ℕ)) : ℕ → List ℕ → List (ℕ × ℕ) → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | n + 1, v :: t, ρ =>
    (if blk E ρ v 0 = true then some t else chk E n t ((v, 0) :: ρ)).bind (fun t1 =>
      (if blk E ρ v 1 = true then some t1 else chk E n t1 ((v, 1) :: ρ)).bind (fun t2 =>
        if blk E ρ v 2 = true then some t2 else chk E n t2 ((v, 2) :: ρ)))

def Ag (A : ℕ → ℕ) (ρ : List (ℕ × ℕ)) : Prop := ∀ p ∈ ρ, A p.1 = p.2

def Pr (E : List (ℕ × ℕ)) (A : ℕ → ℕ) : Prop := ∀ e ∈ E, A e.1 ≠ A e.2

def NbOK (E : List (ℕ × ℕ)) (nb : List (List ℕ)) : Prop :=
  ∀ v ∈ List.range nb.length, ∀ u ∈ nb.getD v [], (v, u) ∈ E ∨ (u, v) ∈ E

theorem lk_mem : ∀ (ρ : List (ℕ × ℕ)) (v c : ℕ), lk ρ v = some c → (v, c) ∈ ρ
  | [], _, _, h => by simp [lk] at h
  | (w, a) :: ρ, v, c, h => by
    unfold lk at h
    by_cases hw : w = v
    · rw [if_pos hw] at h
      cases h
      subst hw
      exact List.Mem.head _
    · rw [if_neg hw] at h
      exact List.Mem.tail _ (lk_mem ρ v c h)

theorem blk_ok (G : List (ℕ × ℕ)) (E : List (List ℕ)) (hN : NbOK G E) (A : ℕ → ℕ) (ρ : List (ℕ × ℕ))
    (hA : Ag A ρ) (hP : Pr G A) (v c : ℕ) (h : blk E ρ v c = true) : A v ≠ c := by
  unfold blk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hvl, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨u, hu, h⟩ := h
  simp only [beq_iff_eq] at h
  have h3 : A u = c := hA _ (lk_mem ρ _ _ h)
  intro hvc
  rcases hN v (List.mem_range.mpr hvl) u hu with e | e
  · exact hP _ e (show A v = A u by rw [hvc, h3])
  · exact hP _ e (show A u = A v by rw [hvc, h3])

theorem stp_ok (G : List (ℕ × ℕ)) (E : List (List ℕ)) (hN : NbOK G E) (A : ℕ → ℕ) (ρ : List (ℕ × ℕ))
    (hA : Ag A ρ) (hP : Pr G A) (v c n : ℕ) (t r : List ℕ)
    (ih : ∀ (t : List ℕ) (ρ : List (ℕ × ℕ)) (r : List ℕ), chk E n t ρ = some r → Ag A ρ → False)
    (h : (if blk E ρ v c = true then some t else chk E n t ((v, c) :: ρ)) = some r) (hv : A v = c) :
    False := by
  by_cases hb : blk E ρ v c = true
  · exact blk_ok G E hN A ρ hA hP v c hb hv
  · rw [if_neg hb] at h
    apply ih t _ r h
    intro p hp
    rcases List.mem_cons.mp hp with e | e
    · rw [e]; exact hv
    · exact hA p e

theorem chk_sound (G : List (ℕ × ℕ)) (E : List (List ℕ)) (hN : NbOK G E) (A : ℕ → ℕ) (h3 : ∀ v, A v < 3)
    (hP : Pr G A) :
    ∀ (n : ℕ) (t : List ℕ) (ρ : List (ℕ × ℕ)) (r : List ℕ), chk E n t ρ = some r → Ag A ρ → False := by
  intro n
  induction n with
  | zero => intro t ρ r h; simp [chk] at h
  | succ n ih =>
    intro t ρ r h hA
    cases t with
    | nil => simp [chk] at h
    | cons v t =>
      unfold chk at h
      have hv3 := h3 v
      cases h1 : (if blk E ρ v 0 = true then some t else chk E n t ((v, 0) :: ρ)) with
      | none => rw [h1] at h; cases h
      | some t1 =>
        rw [h1] at h
        dsimp only [Option.bind] at h
        cases h2 : (if blk E ρ v 1 = true then some t1 else chk E n t1 ((v, 1) :: ρ)) with
        | none => rw [h2] at h; cases h
        | some t2 =>
          rw [h2] at h
          dsimp only [Option.bind] at h
          have : A v = 0 ∨ A v = 1 ∨ A v = 2 := by omega
          rcases this with e | e | e
          · exact stp_ok G E hN A ρ hA hP v 0 n t t1 ih h1 e
          · exact stp_ok G E hN A ρ hA hP v 1 n t1 t2 ih h2 e
          · exact stp_ok G E hN A ρ hA hP v 2 n t2 r ih h e

def fp (a b x : ℕ) : ℕ := if x = a then 0 else if x = b then 1 else 2

theorem fp_lt (a b x : ℕ) : fp a b x < 3 := by
  unfold fp; split_ifs <;> omega

theorem fp_ok (a b x y : ℕ) (ha : a < 3) (hb : b < 3) (hx : x < 3) (hy : y < 3) (hab : a ≠ b) (hxy : x ≠ y) :
    fp a b x ≠ fp a b y := by
  unfold fp; split_ifs <;> omega

theorem no3s (G : List (ℕ × ℕ)) (E : List (List ℕ)) (hN : NbOK G E) (u w n : ℕ) (t : List ℕ)
    (huw : (u, w) ∈ G) (h : (chk E n t [(w, 1), (u, 0)]).isSome = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ G, col e.1 ≠ col e.2 := by
  rintro ⟨col, hc⟩
  have hne : (col u).val ≠ (col w).val := fun hv => hc (u, w) huw (Fin.ext hv)
  cases e : chk E n t [(w, 1), (u, 0)] with
  | none => rw [e] at h; cases h
  | some r =>
    refine chk_sound G E hN (fun v => fp (col u).val (col w).val (col v).val) (fun v => fp_lt _ _ _) ?_ n t _ r
      e ?_
    · intro x hx hv
      exact fp_ok _ _ _ _ (col u).isLt (col w).isLt (col x.1).isLt (col x.2).isLt hne
        (fun h' => hc x hx (Fin.ext h')) hv
    · intro p hp
      rcases List.mem_cons.mp hp with e1 | hp
      · subst e1
        show fp (col u).val (col w).val (col w).val = 1
        unfold fp
        rw [if_neg (Ne.symm hne), if_pos rfl]
      rcases List.mem_cons.mp hp with e1 | hp
      · subst e1
        show fp (col u).val (col w).val (col u).val = 0
        unfold fp
        rw [if_pos rfl]
      · cases hp

def eg : List (ℕ × ℕ) := [(0, 6), (0, 8), (0, 9), (0, 14), (1, 15), (1, 18), (1, 28), (2, 18), (2, 24), (2, 28), (2, 30), (3, 6), (3, 10), (3, 24), (3, 25), (4, 17), (4, 20), (4, 22), (4, 30), (5, 11), (5, 12), (5, 16), (5, 26), (5, 29), (6, 19), (6, 21), (7, 8), (7, 11), (7, 16), (7, 19), (8, 21), (8, 27), (9, 12), (9, 26), (9, 27), (10, 15), (10, 28), (11, 14), (12, 23), (13, 17), (13, 23), (13, 24), (13, 30), (14, 19), (14, 26), (15, 17), (15, 20), (15, 23), (16, 21), (18, 20), (18, 22), (19, 27), (21, 29), (22, 24), (22, 25), (23, 27), (23, 29), (25, 28), (25, 30)]

set_option maxRecDepth 100000 in
def tk : List ℕ := [4, 25, 24, 13, 17, 30, 2, 28, 1, 10, 3, 5, 12, 29, 0, 6, 9, 26, 14, 11, 19, 7, 8, 27, 9, 27, 8, 21, 16, 7, 11, 14, 19, 6, 21, 8, 16, 7, 11, 19, 27, 9, 12, 26, 27, 0, 8, 14, 11, 7, 19, 6, 19, 14, 11, 7, 8, 16, 21, 8, 0, 6, 27, 19, 7, 11, 14, 0, 6, 21, 16, 7, 11, 14, 19, 6, 21, 16, 7, 11, 14, 19, 0, 6, 27, 19, 7, 11, 14, 12, 26, 27, 0, 6, 19, 14, 11, 7, 8, 16, 21, 8, 14, 11, 7, 19, 12, 29, 0, 6, 21, 8, 16, 7, 11, 19, 27, 9, 27, 8, 21, 16, 7, 11, 14, 19, 6, 9, 26, 14, 11, 19, 7, 8, 27, 3, 10, 22, 28, 1, 2, 18, 3, 10, 13, 22, 28, 1, 2, 18, 22, 30, 13, 24, 2, 18, 1, 28, 22, 30, 2, 18, 1, 28, 18, 24, 3, 10, 13, 17, 5, 12, 29, 0, 6, 9, 26, 14, 11, 19, 7, 8, 27, 9, 27, 8, 21, 16, 7, 11, 14, 19, 6, 21, 8, 16, 7, 11, 19, 27, 9, 12, 26, 27, 0, 8, 14, 11, 7, 19, 6, 19, 14, 11, 7, 8, 16, 21, 8, 0, 6, 27, 19, 7, 11, 14, 0, 6, 21, 16, 7, 11, 14, 19, 6, 21, 16, 7, 11, 14, 19, 0, 6, 27, 19, 7, 11, 14, 12, 26, 27, 0, 6, 19, 14, 11, 7, 8, 16, 21, 8, 14, 11, 7, 19, 12, 29, 0, 6, 21, 8, 16, 7, 11, 19, 27, 9, 27, 8, 21, 16, 7, 11, 14, 19, 6, 9, 26, 14, 11, 19, 7, 8, 27, 17, 13, 20, 30, 2, 18, 1, 28, 10, 25, 3, 22, 24, 18, 22, 24, 17, 20, 24, 13, 22, 3, 10, 18, 25, 28, 1, 2, 30, 5, 12, 29, 0, 6, 9, 26, 14, 11, 19, 7, 8, 27, 9, 27, 8, 21, 16, 7, 11, 14, 19, 6, 21, 8, 16, 7, 11, 19, 27, 9, 12, 26, 27, 0, 8, 14, 11, 7, 19, 6, 19, 14, 11, 7, 8, 16, 21, 8, 0, 6, 27, 19, 7, 11, 14, 0, 6, 21, 16, 7, 11, 14, 19, 6, 21, 16, 7, 11, 14, 19, 0, 6, 27, 19, 7, 11, 14, 12, 26, 27, 0, 6, 19, 14, 11, 7, 8, 16, 21, 8, 14, 11, 7, 19, 12, 29, 0, 6, 21, 8, 16, 7, 11, 19, 27, 9, 27, 8, 21, 16, 7, 11, 14, 19, 6, 9, 26, 14, 11, 19, 7, 8, 27, 5, 12, 29, 0, 6, 9, 26, 14, 11, 19, 7, 8, 27, 9, 27, 8, 21, 16, 7, 11, 14, 19, 6, 21, 8, 16, 7, 11, 19, 27, 9, 12, 26, 27, 0, 8, 14, 11, 7, 19, 6, 19, 14, 11, 7, 8, 16, 21, 8, 0, 6, 27, 19, 7, 11, 14, 0, 6, 21, 16, 7, 11, 14, 19, 6, 21, 16, 7, 11, 14, 19, 0, 6, 27, 19, 7, 11, 14, 12, 26, 27, 0, 6, 19, 14, 11, 7, 8, 16, 21, 8, 14, 11, 7, 19, 12, 29, 0, 6, 21, 8, 16, 7, 11, 19, 27, 9, 27, 8, 21, 16, 7, 11, 14, 19, 6, 9, 26, 14, 11, 19, 7, 8, 27, 1, 2, 28, 25, 30, 5, 12, 29, 0, 6, 9, 26, 14, 11, 19, 7, 8, 27, 9, 27, 8, 21, 16, 7, 11, 14, 19, 6, 21, 8, 16, 7, 11, 19, 27, 9, 12, 26, 27, 0, 8, 14, 11, 7, 19, 6, 19, 14, 11, 7, 8, 16, 21, 8, 0, 6, 27, 19, 7, 11, 14, 0, 6, 21, 16, 7, 11, 14, 19, 6, 21, 16, 7, 11, 14, 19, 0, 6, 27, 19, 7, 11, 14, 12, 26, 27, 0, 6, 19, 14, 11, 7, 8, 16, 21, 8, 14, 11, 7, 19, 12, 29, 0, 6, 21, 8, 16, 7, 11, 19, 27, 9, 27, 8, 21, 16, 7, 11, 14, 19, 6, 9, 26, 14, 11, 19, 7, 8, 27, 10, 25, 28, 1, 2, 30, 22, 18, 1, 2, 28, 10, 25, 30, 13, 30, 2, 18, 1, 28, 10, 3, 25]

def nb : List (List ℕ) := [[6, 8, 9, 14], [15, 18, 28], [18, 24, 28, 30], [6, 10, 24, 25], [17, 20, 22, 30], [11, 12, 16, 26, 29], [0, 3, 19, 21], [8, 11, 16, 19], [0, 7, 21, 27], [0, 12, 26, 27], [3, 15, 28], [5, 7, 14], [5, 9, 23], [17, 23, 24, 30], [0, 11, 19, 26], [1, 10, 17, 20, 23], [5, 7, 21], [4, 13, 15], [1, 2, 20, 22], [6, 7, 14, 27], [4, 15, 18], [6, 8, 16, 29], [4, 18, 24, 25], [12, 13, 15, 27, 29], [2, 3, 13, 22], [3, 22, 28, 30], [5, 9, 14], [8, 9, 19, 23], [1, 2, 10, 25], [5, 21, 23], [2, 4, 13, 25]]

theorem nbOK : NbOK eg nb := by
  unfold NbOK
  decide +kernel

theorem uwE : ((15, 23) : ℕ × ℕ) ∈ eg := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tkOK : (chk nb 29 tk [(23, 1), (15, 0)]).isSome = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27370

theorem PEqualNP.Outside.L_lib_27370 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 8), (0, 9), (0, 14), (1, 15), (1, 18), (1, 28), (2, 18), (2, 24), (2, 28), (2, 30), (3, 6), (3, 10), (3, 24), (3, 25), (4, 17), (4, 20), (4, 22), (4, 30), (5, 11), (5, 12), (5, 16), (5, 26), (5, 29), (6, 19), (6, 21), (7, 8), (7, 11), (7, 16), (7, 19), (8, 21), (8, 27), (9, 12), (9, 26), (9, 27), (10, 15), (10, 28), (11, 14), (12, 23), (13, 17), (13, 23), (13, 24), (13, 30), (14, 19), (14, 26), (15, 17), (15, 20), (15, 23), (16, 21), (18, 20), (18, 22), (19, 27), (21, 29), (22, 24), (22, 25), (23, 27), (23, 29), (25, 28), (25, 30)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27370.no3s PEqualNP.Outside.L_lib_27370.eg PEqualNP.Outside.L_lib_27370.nb PEqualNP.Outside.L_lib_27370.nbOK 15 23 29 PEqualNP.Outside.L_lib_27370.tk PEqualNP.Outside.L_lib_27370.uwE PEqualNP.Outside.L_lib_27370.tkOK
