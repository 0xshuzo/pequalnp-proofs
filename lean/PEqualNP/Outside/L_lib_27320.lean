import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27320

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

def eg : List (ℕ × ℕ) := [(0, 4), (0, 15), (0, 20), (0, 27), (1, 7), (1, 11), (2, 20), (2, 21), (2, 25), (2, 27), (3, 14), (3, 17), (3, 25), (3, 27), (4, 5), (4, 17), (4, 25), (5, 9), (5, 14), (5, 27), (6, 12), (6, 13), (6, 14), (6, 17), (7, 11), (7, 13), (7, 19), (7, 24), (8, 10), (8, 15), (8, 20), (8, 26), (9, 21), (9, 22), (9, 25), (10, 12), (10, 19), (12, 15), (12, 23), (13, 22), (13, 23), (14, 22), (15, 17), (16, 18), (16, 19), (16, 24), (18, 20), (18, 21), (18, 26), (19, 23), (19, 26), (21, 24), (22, 24)]

set_option maxRecDepth 100000 in
def tk : List ℕ := [6, 21, 2, 9, 27, 5, 4, 0, 17, 15, 12, 20, 8, 10, 18, 26, 19, 16, 23, 13, 7, 24, 15, 20, 2, 18, 27, 0, 4, 5, 9, 14, 22, 13, 24, 7, 16, 19, 23, 12, 10, 8, 26, 0, 4, 8, 27, 5, 9, 14, 22, 13, 24, 7, 19, 10, 12, 23, 10, 16, 18, 26, 0, 2, 8, 18, 26, 27, 19, 10, 12, 23, 13, 7, 24, 22, 9, 5, 14, 16, 24, 7, 13, 22, 9, 5, 14, 12, 17, 4, 0, 27, 5, 9, 14, 22, 13, 23, 24, 7, 19, 10, 8, 16, 18, 26, 12, 17, 7, 24, 19, 16, 18, 26, 8, 20, 0, 2, 27, 10, 8, 23, 26, 18, 20, 0, 2, 27, 13, 23, 19, 10, 8, 26, 18, 20, 0, 2, 27, 13, 24, 22, 9, 14, 5, 4, 0, 27, 2, 9, 0, 4, 5, 14, 17, 15, 12, 22, 13, 23, 24, 7, 19, 10, 8, 16, 18, 26, 20, 27, 5, 14, 22, 13, 24, 7, 19, 23, 12, 10, 8, 15, 16, 18, 26, 8, 10, 12, 15, 4, 20, 18, 27, 5, 14, 22, 13, 19, 7, 23, 12, 10, 8, 15, 16, 26, 8, 10, 12, 15, 7, 16, 24, 14, 17, 4, 5, 27, 0, 2, 15, 12, 20, 8, 10, 18, 26, 19, 16, 23, 13, 7, 24, 21, 9, 22, 21, 9, 22, 24, 16, 19, 7, 13, 23, 14, 17, 0, 4, 5, 9, 15, 22, 13, 18, 21, 24, 7, 16, 19, 23, 12, 10, 8, 26, 20, 2, 21, 20, 8, 26, 7, 19, 10, 12, 23, 19, 16, 24, 27, 2, 5, 4, 9, 20, 21, 18, 22, 13, 24, 7, 16, 19, 23, 12, 10, 8, 26, 4, 5, 9, 15, 12, 22, 27, 18, 20, 8, 10, 26, 19, 16, 23, 13, 7, 24, 20, 2, 21, 21, 24, 16, 7, 13, 23, 19, 10, 8, 26, 19, 10, 8, 26]

def nb : List (List ℕ) := [[4, 15, 20, 27], [7, 11], [20, 21, 25, 27], [14, 17, 25, 27], [0, 5, 17, 25], [4, 9, 14, 27], [12, 13, 14, 17], [1, 11, 13, 19, 24], [10, 15, 20, 26], [5, 21, 22, 25], [8, 12, 19], [1, 7], [6, 10, 15, 23], [6, 7, 22, 23], [3, 5, 6, 22], [0, 8, 12, 17], [18, 19, 24], [3, 4, 6, 15], [16, 20, 21, 26], [7, 10, 16, 23, 26], [0, 2, 8, 18], [2, 9, 18, 24], [9, 13, 14, 24], [12, 13, 19], [7, 16, 21, 22], [2, 3, 4, 9], [8, 18, 19], [0, 2, 3, 5]]

theorem nbOK : NbOK eg nb := by
  unfold NbOK
  decide +kernel

theorem uwE : ((3, 25) : ℕ × ℕ) ∈ eg := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tkOK : (chk nb 25 tk [(25, 1), (3, 0)]).isSome = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_27320

theorem PEqualNP.Outside.L_lib_27320 :
    ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 15), (0, 20), (0, 27), (1, 7), (1, 11), (2, 20), (2, 21), (2, 25), (2, 27), (3, 14), (3, 17), (3, 25), (3, 27), (4, 5), (4, 17), (4, 25), (5, 9), (5, 14), (5, 27), (6, 12), (6, 13), (6, 14), (6, 17), (7, 11), (7, 13), (7, 19), (7, 24), (8, 10), (8, 15), (8, 20), (8, 26), (9, 21), (9, 22), (9, 25), (10, 12), (10, 19), (12, 15), (12, 23), (13, 22), (13, 23), (14, 22), (15, 17), (16, 18), (16, 19), (16, 24), (18, 20), (18, 21), (18, 26), (19, 23), (19, 26), (21, 24), (22, 24)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27320.no3s PEqualNP.Outside.L_lib_27320.eg PEqualNP.Outside.L_lib_27320.nb PEqualNP.Outside.L_lib_27320.nbOK 3 25 25 PEqualNP.Outside.L_lib_27320.tk PEqualNP.Outside.L_lib_27320.uwE PEqualNP.Outside.L_lib_27320.tkOK
