import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27770

abbrev Lit := ℕ × Bool
abbrev Clause := List Lit

def opposite (l : Lit) : Lit := (l.1, !l.2)
private def sat (A : ℕ → Bool) (cl : Clause) : Prop :=
  ∃ l ∈ cl, A l.1 = l.2

private def agrees (A : ℕ → Bool) (env : List Lit) : Prop :=
  ∀ v b, (v, b) ∈ env → A v = b

private def unit (env : List Lit) (cl : Clause) (forced : Lit) : Bool :=
  decide (forced ∈ cl ∧ ∀ l ∈ cl, l ≠ forced → opposite l ∈ env)

private def conflict (env : List Lit) (cl : Clause) : Bool :=
  decide (∀ l ∈ cl, opposite l ∈ env)

private theorem unit_sound {A : ℕ → Bool} {env : List Lit} {cl : Clause}
    {forced : Lit} (henv : agrees A env) (hsat : sat A cl)
    (hu : unit env cl forced = true) : A forced.1 = forced.2 := by
  have hunit := of_decide_eq_true hu
  obtain ⟨l, hl, hval⟩ := hsat
  by_cases he : l = forced
  · simpa [he] using hval
  · have hfalse := henv l.1 (!l.2) (hunit.2 l hl he)
    cases l with
    | mk v b => cases b <;> simp_all

private theorem conflict_sound {A : ℕ → Bool} {env : List Lit} {cl : Clause}
    (henv : agrees A env) (hsat : sat A cl)
    (hbad : conflict env cl = true) : False := by
  have hfalse := of_decide_eq_true hbad
  obtain ⟨l, hl, hval⟩ := hsat
  have hneg := henv l.1 (!l.2) (hfalse l hl)
  cases l with
  | mk v b => cases b <;> simp_all

def run (db : List Clause) (env : List Lit) : List (ℕ × Lit) → ℕ → Bool
  | [], last => decide (last < db.length) && conflict env (db.getD last [])
  | (i, forced) :: hints, last =>
      decide (i < db.length) && unit env (db.getD i []) forced &&
        run db (forced :: env) hints last

private theorem db_get_mem {db : List Clause} {i : ℕ} (hi : i < db.length) :
    db.getD i [] ∈ db := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

private theorem run_sound {db : List Clause} {A : ℕ → Bool}
    (hdb : ∀ cl ∈ db, sat A cl) :
    ∀ (env : List Lit) (hints : List (ℕ × Lit)) (last : ℕ),
      agrees A env → run db env hints last = true → False := by
  intro env hints
  induction hints generalizing env with
  | nil =>
      intro last henv hrun
      change decide (last < db.length) && conflict env (db.getD last []) = true at hrun
      have hi : last < db.length := of_decide_eq_true (Bool.and_eq_true_iff.mp hrun).1
      exact conflict_sound henv (hdb _ (db_get_mem hi)) (Bool.and_eq_true_iff.mp hrun).2
  | cons pair hints ih =>
      obtain ⟨i, forced⟩ := pair
      intro last henv hrun
      change decide (i < db.length) && unit env (db.getD i []) forced &&
        run db (forced :: env) hints last = true at hrun
      have hi : i < db.length :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hrun).1).1
      have hu : unit env (db.getD i []) forced = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hrun).1).2
      have hnext : run db (forced :: env) hints last = true :=
        (Bool.and_eq_true_iff.mp hrun).2
      have hforced := unit_sound henv (hdb _ (db_get_mem hi)) hu
      apply ih (forced :: env) last
      · intro w b hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | hmem
        · exact hforced
        · exact henv w b hmem
      · exact hnext

abbrev Step := Clause × List (ℕ × Lit) × ℕ

def check (db : List Clause) : List Step → Bool
  | [] => decide (([] : Clause) ∈ db)
  | (row, hints, last) :: steps =>
      run db (row.map opposite) hints last && check (db ++ [row]) steps

private theorem check_sound {A : ℕ → Bool} :
    ∀ (steps : List Step) (db : List Clause),
      (∀ cl ∈ db, sat A cl) → check db steps = true → False := by
  intro steps
  induction steps with
  | nil =>
      intro db hdb hcheck
      have he : ([] : Clause) ∈ db := of_decide_eq_true hcheck
      obtain ⟨l, hl, _⟩ := hdb [] he
      cases hl
  | cons step steps ih =>
      obtain ⟨row, hints, last⟩ := step
      intro db hdb hcheck
      change run db (row.map opposite) hints last &&
          check (db ++ [row]) steps = true at hcheck
      obtain ⟨hrun, htail⟩ := Bool.and_eq_true_iff.mp hcheck
      have hrow : sat A row := by
        by_contra hnot
        have henv : agrees A (row.map opposite) := by
          intro v b hmem
          obtain ⟨lit, hlit, hpair⟩ := List.mem_map.mp hmem
          have hneq : A lit.1 ≠ lit.2 := by
            intro heq
            exact hnot ⟨lit, hlit, heq⟩
          cases lit with
          | mk w t =>
              dsimp [opposite] at hpair
              cases t <;> cases hv : A w <;> simp_all
        exact run_sound hdb _ hints last henv hrun
      apply ih (db ++ [row])
      · intro cl hcl
        rcases List.mem_append.mp hcl with hcl | hcl
        · exact hdb cl hcl
        · have hEq : cl = row := by simpa using hcl
          subst cl
          exact hrow
      · exact htail

def extend (db : List Clause) (steps : List Step) : List Clause :=
  db ++ steps.map (fun s => s.1)

def prefixOK (db : List Clause) : List Step → Bool
  | [] => true
  | (row, hints, last) :: steps =>
      run db (row.map opposite) hints last && prefixOK (db ++ [row]) steps

theorem append_checked (db : List Clause) (first rest : List Step)
    (h : prefixOK db first = true) (ht : check (extend db first) rest = true) :
    check db (first ++ rest) = true := by
  induction first generalizing db with
  | nil => simpa [extend] using ht
  | cons step first ih =>
    rcases step with ⟨row, hints, last⟩
    simp only [prefixOK, Bool.and_eq_true] at h
    simp only [List.cons_append, check, Bool.and_eq_true]
    refine ⟨h.1, ih (db ++ [row]) h.2 ?_⟩
    simpa [extend, List.append_assoc] using ht

private def assign (col : ℕ → Fin 3) (v : ℕ) : Bool :=
  decide (col (v / 3) = (⟨v % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))

private theorem assign_var (col : ℕ → Fin 3) (v : ℕ) (c : Fin 3) :
    assign col (3 * v + c.val) = decide (col v = c) := by
  have hc := c.isLt
  have hdiv : (3 * v + c.val) / 3 = v := by omega
  have hmod : (3 * v + c.val) % 3 = c.val := by omega
  simp only [assign, hdiv, hmod]

private def positive (v : ℕ) : Clause :=
  (List.finRange 3).map (fun c => (3 * v + c.val, true))

private def edgeClauses (e : ℕ × ℕ) : List Clause :=
  (List.finRange 3).map (fun c => [(3 * e.1 + c.val, false), (3 * e.2 + c.val, false)])

private def encode (vertices : List ℕ) (edges : List (ℕ × ℕ)) : List Clause :=
  vertices.map positive ++ edges.flatMap edgeClauses

private theorem encode_sat (vertices : List ℕ) (edges : List (ℕ × ℕ))
    (col : ℕ → Fin 3) (proper : ∀ e ∈ edges, col e.1 ≠ col e.2) :
    ∀ cl ∈ encode vertices edges, sat (assign col) cl := by
  intro cl hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
    let c := col v
    refine ⟨(3 * v + c.val, true), List.mem_map.mpr ⟨c, by simp, rfl⟩, ?_⟩
    change assign col (3 * v + c.val) = true
    rw [assign_var]
    simp [c]
  · obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc
    by_cases h : col e.1 = c
    · have h' : col e.2 ≠ c := fun h' => proper e he (h.trans h'.symm)
      refine ⟨(3 * e.2 + c.val, false), by simp, ?_⟩
      change assign col (3 * e.2 + c.val) = false
      rw [assign_var]
      simp [h']
    · refine ⟨(3 * e.1 + c.val, false), by simp, ?_⟩
      change assign col (3 * e.1 + c.val) = false
      rw [assign_var]
      simp [h]

private def anchor (e : ℕ × ℕ) : List Clause :=
  [[(3 * e.1, true)], [(3 * e.2 + 1, true)]]

private theorem normalized (edges : List (ℕ × ℕ)) (e : ℕ × ℕ) (he : e ∈ edges)
    (col : ℕ → Fin 3) (proper : ∀ e ∈ edges, col e.1 ≠ col e.2) :
    ∃ c : ℕ → Fin 3, (∀ e ∈ edges, c e.1 ≠ c e.2) ∧ c e.1 = 0 ∧ c e.2 = 1 := by
  let p := Equiv.swap (col e.1) (0 : Fin 3)
  have hp : p (col e.1) = 0 := Equiv.swap_apply_left _ _
  have hn : p (col e.2) ≠ 0 := fun h => proper e he (p.injective (hp.trans h.symm))
  let q := Equiv.swap (p (col e.2)) (1 : Fin 3)
  refine ⟨fun v => q (p (col v)), ?_, ?_, ?_⟩
  · exact fun x hx h => proper x hx (p.injective (q.injective h))
  · change q (p (col e.1)) = 0
    rw [hp]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hn) (by decide)
  · exact Equiv.swap_apply_left _ _

private theorem not_colorable (vertices : List ℕ) (edges : List (ℕ × ℕ))
    (e : ℕ × ℕ) (he : e ∈ edges)
    (db : List Clause) (steps : List Step) (hdb : db = encode vertices edges ++ anchor e)
    (hcheck : check db steps = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ edges, col e.1 ≠ col e.2 := by
  rintro ⟨col, proper⟩
  obtain ⟨c, hc, h0, h1⟩ := normalized edges e he col proper
  refine check_sound (A := assign c) steps db ?_ hcheck
  intro cl hm
  rw [hdb] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact encode_sat vertices edges c hc _ hm
  · simp only [anchor, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · refine ⟨(3 * e.1, true), by simp, ?_⟩
      change assign c (3 * e.1 + (0 : Fin 3).val) = true
      rw [assign_var, h0]
      rfl
    · refine ⟨(3 * e.2 + 1, true), by simp, ?_⟩
      change assign c (3 * e.2 + (1 : Fin 3).val) = true
      rw [assign_var, h1]
      rfl

private def db0 : List Clause := [
  [(15, true), (16, true), (17, true)],
  [(57, true), (58, true), (59, true)],
  [(42, true), (43, true), (44, true)],
  [(24, true), (25, true), (26, true)],
  [(96, true), (97, true), (98, true)],
  [(108, true), (109, true), (110, true)],
  [(81, true), (82, true), (83, true)],
  [(36, true), (37, true), (38, true)],
  [(78, true), (79, true), (80, true)],
  [(90, true), (91, true), (92, true)],
  [(0, true), (1, true), (2, true)],
  [(105, true), (106, true), (107, true)],
  [(87, true), (88, true), (89, true)],
  [(30, true), (31, true), (32, true)],
  [(45, true), (46, true), (47, true)],
  [(99, true), (100, true), (101, true)],
  [(102, true), (103, true), (104, true)],
  [(66, true), (67, true), (68, true)],
  [(51, true), (52, true), (53, true)],
  [(63, true), (64, true), (65, true)],
  [(21, true), (22, true), (23, true)],
  [(72, true), (73, true), (74, true)],
  [(69, true), (70, true), (71, true)],
  [(39, true), (40, true), (41, true)],
  [(6, true), (7, true), (8, true)],
  [(84, true), (85, true), (86, true)],
  [(93, true), (94, true), (95, true)],
  [(48, true), (49, true), (50, true)],
  [(3, true), (4, true), (5, true)],
  [(54, true), (55, true), (56, true)],
  [(33, true), (34, true), (35, true)],
  [(18, true), (19, true), (20, true)],
  [(12, true), (13, true), (14, true)],
  [(9, true), (10, true), (11, true)],
  [(75, true), (76, true), (77, true)],
  [(27, true), (28, true), (29, true)],
  [(60, true), (61, true), (62, true)],
  [(0, false), (36, false)],
  [(1, false), (37, false)],
  [(2, false), (38, false)],
  [(0, false), (54, false)],
  [(1, false), (55, false)],
  [(2, false), (56, false)],
  [(0, false), (84, false)],
  [(1, false), (85, false)],
  [(2, false), (86, false)],
  [(3, false), (6, false)],
  [(4, false), (7, false)],
  [(5, false), (8, false)],
  [(3, false), (24, false)],
  [(4, false), (25, false)],
  [(5, false), (26, false)],
  [(3, false), (75, false)],
  [(4, false), (76, false)],
  [(5, false), (77, false)],
  [(3, false), (102, false)],
  [(4, false), (103, false)],
  [(5, false), (104, false)],
  [(6, false), (45, false)],
  [(7, false), (46, false)],
  [(8, false), (47, false)],
  [(6, false), (78, false)],
  [(7, false), (79, false)],
  [(8, false), (80, false)],
  [(6, false), (108, false)],
  [(7, false), (109, false)],
  [(8, false), (110, false)],
  [(9, false), (18, false)],
  [(10, false), (19, false)],
  [(11, false), (20, false)],
  [(9, false), (39, false)],
  [(10, false), (40, false)],
  [(11, false), (41, false)],
  [(9, false), (48, false)],
  [(10, false), (49, false)],
  [(11, false), (50, false)],
  [(9, false), (78, false)],
  [(10, false), (79, false)],
  [(11, false), (80, false)],
  [(12, false), (60, false)],
  [(13, false), (61, false)],
  [(14, false), (62, false)],
  [(12, false), (66, false)],
  [(13, false), (67, false)],
  [(14, false), (68, false)],
  [(12, false), (72, false)],
  [(13, false), (73, false)],
  [(14, false), (74, false)],
  [(12, false), (108, false)],
  [(13, false), (109, false)],
  [(14, false), (110, false)],
  [(15, false), (27, false)],
  [(16, false), (28, false)],
  [(17, false), (29, false)],
  [(15, false), (57, false)],
  [(16, false), (58, false)],
  [(17, false), (59, false)],
  [(15, false), (60, false)],
  [(16, false), (61, false)],
  [(17, false), (62, false)],
  [(15, false), (72, false)],
  [(16, false), (73, false)],
  [(17, false), (74, false)],
  [(18, false), (21, false)],
  [(19, false), (22, false)],
  [(20, false), (23, false)],
  [(18, false), (96, false)],
  [(19, false), (97, false)],
  [(20, false), (98, false)],
  [(18, false), (105, false)],
  [(19, false), (106, false)],
  [(20, false), (107, false)],
  [(21, false), (39, false)],
  [(22, false), (40, false)],
  [(23, false), (41, false)],
  [(21, false), (54, false)],
  [(22, false), (55, false)],
  [(23, false), (56, false)],
  [(21, false), (69, false)],
  [(22, false), (70, false)],
  [(23, false), (71, false)],
  [(24, false), (45, false)],
  [(25, false), (46, false)],
  [(26, false), (47, false)],
  [(24, false), (96, false)],
  [(25, false), (97, false)],
  [(26, false), (98, false)],
  [(24, false), (105, false)],
  [(25, false), (106, false)],
  [(26, false), (107, false)],
  [(27, false), (42, false)],
  [(28, false), (43, false)],
  [(29, false), (44, false)],
  [(27, false), (63, false)],
  [(28, false), (64, false)],
  [(29, false), (65, false)],
  [(27, false), (84, false)],
  [(28, false), (85, false)],
  [(29, false), (86, false)],
  [(30, false), (42, false)],
  [(31, false), (43, false)],
  [(32, false), (44, false)],
  [(30, false), (45, false)],
  [(31, false), (46, false)],
  [(32, false), (47, false)],
  [(30, false), (63, false)],
  [(31, false), (64, false)],
  [(32, false), (65, false)],
  [(30, false), (96, false)],
  [(31, false), (97, false)],
  [(32, false), (98, false)],
  [(33, false), (39, false)],
  [(34, false), (40, false)],
  [(35, false), (41, false)],
  [(33, false), (54, false)],
  [(34, false), (55, false)],
  [(35, false), (56, false)],
  [(33, false), (63, false)],
  [(34, false), (64, false)],
  [(35, false), (65, false)],
  [(33, false), (84, false)],
  [(34, false), (85, false)],
  [(35, false), (86, false)],
  [(36, false), (51, false)],
  [(37, false), (52, false)],
  [(38, false), (53, false)],
  [(36, false), (57, false)],
  [(37, false), (58, false)],
  [(38, false), (59, false)],
  [(36, false), (66, false)],
  [(37, false), (67, false)],
  [(38, false), (68, false)],
  [(36, false), (72, false)],
  [(37, false), (73, false)],
  [(38, false), (74, false)],
  [(36, false), (81, false)],
  [(37, false), (82, false)],
  [(38, false), (83, false)],
  [(36, false), (93, false)],
  [(37, false), (94, false)],
  [(38, false), (95, false)],
  [(39, false), (87, false)],
  [(40, false), (88, false)],
  [(41, false), (89, false)],
  [(42, false), (48, false)],
  [(43, false), (49, false)],
  [(44, false), (50, false)],
  [(42, false), (60, false)],
  [(43, false), (61, false)],
  [(44, false), (62, false)],
  [(45, false), (87, false)],
  [(46, false), (88, false)],
  [(47, false), (89, false)],
  [(48, false), (90, false)],
  [(49, false), (91, false)],
  [(50, false), (92, false)],
  [(48, false), (96, false)],
  [(49, false), (97, false)],
  [(50, false), (98, false)],
  [(51, false), (75, false)],
  [(52, false), (76, false)],
  [(53, false), (77, false)],
  [(51, false), (99, false)],
  [(52, false), (100, false)],
  [(53, false), (101, false)],
  [(51, false), (102, false)],
  [(52, false), (103, false)],
  [(53, false), (104, false)],
  [(54, false), (93, false)],
  [(55, false), (94, false)],
  [(56, false), (95, false)],
  [(57, false), (84, false)],
  [(58, false), (85, false)],
  [(59, false), (86, false)],
  [(60, false), (90, false)],
  [(61, false), (91, false)],
  [(62, false), (92, false)],
  [(63, false), (87, false)],
  [(64, false), (88, false)],
  [(65, false), (89, false)],
  [(66, false), (102, false)],
  [(67, false), (103, false)],
  [(68, false), (104, false)],
  [(69, false), (81, false)],
  [(70, false), (82, false)],
  [(71, false), (83, false)],
  [(69, false), (93, false)],
  [(70, false), (94, false)],
  [(71, false), (95, false)],
  [(69, false), (105, false)],
  [(70, false), (106, false)],
  [(71, false), (107, false)],
  [(75, false), (81, false)],
  [(76, false), (82, false)],
  [(77, false), (83, false)],
  [(75, false), (105, false)],
  [(76, false), (106, false)],
  [(77, false), (107, false)],
  [(78, false), (87, false)],
  [(79, false), (88, false)],
  [(80, false), (89, false)],
  [(78, false), (90, false)],
  [(79, false), (91, false)],
  [(80, false), (92, false)],
  [(90, false), (108, false)],
  [(91, false), (109, false)],
  [(92, false), (110, false)],
  [(96, false), (99, false)],
  [(97, false), (100, false)],
  [(98, false), (101, false)],
  [(99, false), (105, false)],
  [(100, false), (106, false)],
  [(101, false), (107, false)],
  [(102, false), (108, false)],
  [(103, false), (109, false)],
  [(104, false), (110, false)],
  [(36, true)],
  [(52, true)]
]

private def steps0 : List Step := [
  ([(19, false), (98, true), (105, true)], [(107, (97, false)), (4, (96, true)), (110, (106, false)), (11, (107, true)), (247, (99, false)), (252, (101, false)), (15, (100, true)), (203, (52, false))], 257),
  ([(54, false), (34, true), (39, true), (23, true)], [(115, (21, false)), (20, (22, true)), (113, (40, false)), (23, (41, true)), (153, (35, false)), (30, (33, true))], 154),
  ([(13, false), (39, true), (105, true), (18, true), (48, true), (84, true), (90, true), (15, true)], [(83, (67, false)), (86, (73, false)), (89, (109, false)), (256, (36, true)), (37, (0, false)), (166, (57, false)), (169, (66, false)), (17, (68, true)), (172, (72, false)), (21, (74, true)), (102, (17, false)), (0, (16, true)), (95, (58, false)), (1, (59, true)), (178, (93, false)), (213, (86, false)), (25, (85, true)), (44, (1, false)), (10, (2, true)), (42, (56, false)), (161, (34, false)), (222, (104, false)), (257, (52, true)), (206, (103, false)), (16, (102, true)), (253, (108, false)), (5, (110, true)), (246, (92, false)), (9, (91, true)), (194, (49, false)), (27, (50, true)), (198, (98, false)), (258, (19, false)), (31, (20, true)), (105, (23, false)), (111, (107, false)), (11, (106, true)), (230, (70, false)), (259, (54, false)), (29, (55, true)), (116, (22, false)), (20, (21, true)), (118, (69, false)), (22, (71, true)), (209, (94, false)), (26, (95, true))], 228),
  ([(92, false), (25, true), (63, true), (98, true), (42, true), (78, true), (48, true)], [(195, (50, false)), (27, (49, true)), (185, (43, false)), (2, (44, true)), (141, (32, false)), (197, (97, false)), (4, (96, true)), (124, (24, false)), (3, (26, true)), (123, (47, false)), (148, (30, false)), (13, (31, true)), (143, (46, false)), (14, (45, true)), (146, (64, false)), (19, (65, true)), (190, (87, false)), (219, (89, false)), (12, (88, true)), (239, (79, false)), (8, (80, true))], 243)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(91, false), (110, true), (3, true), (78, true)], [(242, (79, false)), (8, (80, true)), (63, (8, false)), (245, (109, false)), (5, (108, true)), (64, (6, false)), (24, (7, true)), (47, (4, false)), (28, (5, true)), (57, (104, false)), (253, (102, false)), (16, (103, true)), (206, (52, false))], 257),
  ([(98, true), (18, true), (105, true), (63, true), (92, false), (42, true), (78, true), (48, true)], [(195, (50, false)), (27, (49, true)), (185, (43, false)), (2, (44, true)), (141, (32, false)), (197, (97, false)), (4, (96, true)), (124, (24, false)), (148, (30, false)), (13, (31, true)), (143, (46, false)), (146, (64, false)), (19, (65, true)), (219, (89, false)), (243, (80, false)), (8, (79, true)), (239, (88, false)), (12, (87, true)), (190, (45, false)), (14, (47, true)), (123, (26, false)), (3, (25, true)), (128, (106, false)), (11, (107, true)), (247, (99, false)), (252, (101, false)), (15, (100, true)), (203, (52, false))], 257),
  ([(56, false), (71, true), (22, true)], [(117, (23, false)), (20, (21, true)), (118, (69, false)), (22, (70, true)), (210, (95, false)), (227, (94, false)), (26, (93, true)), (178, (36, false))], 256),
  ([(9, false), (105, true), (63, true), (42, true), (90, true), (3, true), (84, true), (15, true), (12, true)], [(67, (18, false)), (70, (39, false)), (73, (48, false)), (76, (78, false)), (256, (36, true)), (37, (0, false)), (166, (57, false)), (172, (72, false)), (260, (13, false)), (32, (14, true)), (87, (74, false)), (21, (73, true)), (90, (110, false)), (101, (16, false)), (0, (17, true)), (96, (59, false)), (1, (58, true)), (212, (85, false)), (25, (86, true)), (45, (2, false)), (10, (1, true)), (41, (55, false)), (162, (35, false)), (262, (91, false)), (9, (92, true)), (263, (98, true)), (108, (20, false)), (31, (19, true)), (104, (22, false)), (110, (106, false)), (11, (107, true)), (231, (71, false)), (264, (56, false)), (29, (54, true)), (115, (21, false)), (20, (23, true)), (114, (41, false)), (23, (40, true)), (152, (34, false)), (30, (33, true))], 154)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(34, false), (88, true), (63, true), (41, true)], [(152, (40, false)), (23, (39, true)), (158, (64, false)), (19, (65, true)), (181, (87, false)), (12, (89, true))], 219),
  ([(13, false), (110, true)], [(83, (67, false)), (89, (109, false)), (5, (108, true)), (253, (102, false)), (256, (36, true)), (169, (66, false)), (17, (68, true)), (222, (104, false)), (16, (103, true)), (206, (52, false))], 257),
  ([(4, false), (46, true), (26, true), (6, true)], [(47, (7, false)), (24, (8, true)), (50, (25, false)), (3, (24, true)), (60, (47, false)), (14, (45, true))], 121),
  ([(110, true), (26, true), (3, true), (80, true), (63, true), (41, true), (56, true), (84, true), (15, true), (12, true)], [(256, (36, true)), (37, (0, false)), (166, (57, false)), (172, (72, false)), (257, (52, true)), (206, (103, false)), (267, (13, false)), (32, (14, true)), (87, (74, false)), (21, (73, true)), (101, (16, false)), (0, (17, true)), (96, (59, false)), (1, (58, true)), (212, (85, false)), (25, (86, true)), (45, (2, false)), (10, (1, true)), (41, (55, false)), (29, (54, true)), (154, (33, false)), (162, (35, false)), (30, (34, true)), (152, (40, false)), (23, (39, true)), (158, (64, false)), (19, (65, true)), (181, (87, false)), (219, (89, false)), (12, (88, true)), (191, (46, false)), (239, (79, false)), (8, (78, true)), (61, (6, false)), (268, (4, false)), (28, (5, true)), (48, (8, false)), (24, (7, true)), (57, (104, false)), (16, (102, true)), (65, (109, false)), (5, (108, true))], 253)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(88, false), (34, true), (63, true), (41, true)], [(182, (40, false)), (23, (39, true)), (151, (33, false)), (30, (35, true)), (159, (65, false)), (19, (64, true))], 218),
  ([(19, false), (3, true), (84, true), (15, true), (90, true), (12, true), (63, true), (105, true), (9, true)], [(68, (10, false)), (33, (11, true)), (72, (41, false)), (78, (80, false)), (104, (22, false)), (107, (97, false)), (110, (106, false)), (11, (107, true)), (129, (26, false)), (231, (71, false)), (252, (101, false)), (256, (36, true)), (166, (57, false)), (172, (72, false)), (257, (52, true)), (203, (100, false)), (15, (99, true)), (247, (96, false)), (4, (98, true)), (150, (32, false)), (264, (56, false)), (269, (110, true)), (66, (8, false)), (90, (14, false)), (32, (13, true)), (86, (73, false)), (21, (74, true)), (102, (17, false)), (0, (16, true)), (95, (58, false)), (1, (59, true)), (213, (86, false)), (25, (85, true)), (161, (34, false)), (246, (92, false)), (9, (91, true)), (242, (79, false)), (8, (78, true)), (61, (6, false)), (24, (7, true)), (59, (46, false)), (238, (87, false)), (270, (88, false)), (12, (89, true)), (192, (47, false)), (14, (45, true)), (142, (30, false)), (13, (31, true)), (146, (64, false)), (19, (65, true))], 219),
  ([(80, false), (41, true), (88, true), (9, true)], [(78, (11, false)), (33, (10, true)), (71, (40, false)), (23, (39, true)), (181, (87, false)), (12, (89, true))], 240),
  ([(86, false), (34, true), (56, true)], [(45, (2, false)), (162, (35, false)), (30, (33, true)), (154, (54, false)), (29, (55, true)), (41, (1, false)), (10, (0, true)), (37, (36, false))], 256)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(78, false), (8, true), (105, true), (3, true), (19, true), (63, true), (88, true)], [(61, (6, false)), (24, (7, true)), (47, (4, false)), (28, (5, true)), (51, (26, false)), (59, (46, false)), (238, (87, false)), (12, (89, true)), (192, (47, false)), (14, (45, true)), (121, (24, false)), (3, (25, true)), (125, (97, false)), (128, (106, false)), (11, (107, true)), (111, (20, false)), (31, (18, true)), (106, (96, false)), (4, (98, true)), (142, (30, false)), (150, (32, false)), (13, (31, true)), (146, (64, false)), (19, (65, true))], 219),
  ([(34, true), (56, true), (105, true), (88, true), (9, true), (3, true), (63, true), (90, true), (12, true), (15, true), (84, true)], [(256, (36, true)), (166, (57, false)), (169, (66, false)), (172, (72, false)), (178, (93, false)), (257, (52, true)), (206, (103, false)), (271, (19, false)), (273, (86, false)), (25, (85, true)), (212, (58, false)), (1, (59, true)), (96, (17, false)), (0, (16, true)), (101, (73, false)), (21, (74, true)), (87, (14, false)), (32, (13, true)), (83, (67, false)), (17, (68, true)), (89, (109, false)), (222, (104, false)), (16, (102, true)), (253, (108, false)), (5, (110, true)), (66, (8, false)), (246, (92, false)), (9, (91, true)), (242, (79, false)), (274, (78, false)), (8, (80, true)), (78, (11, false)), (33, (10, true)), (71, (40, false)), (240, (89, false)), (12, (87, true)), (181, (39, false)), (23, (41, true)), (114, (23, false)), (153, (35, false)), (30, (33, true)), (154, (54, false)), (29, (55, true)), (116, (22, false)), (20, (21, true)), (103, (18, false)), (31, (20, true)), (111, (107, false)), (11, (106, true)), (118, (69, false)), (209, (94, false)), (26, (95, true)), (228, (71, false)), (22, (70, true))], 230),
  ([(34, false), (88, true), (3, true), (90, true), (15, true), (12, true), (9, true), (84, true), (63, true)], [(152, (40, false)), (158, (64, false)), (19, (65, true)), (161, (85, false)), (25, (86, true)), (213, (59, false)), (219, (89, false)), (12, (87, true)), (181, (39, false)), (23, (41, true)), (72, (11, false)), (33, (10, true)), (77, (79, false)), (238, (78, false)), (8, (80, true)), (63, (8, false)), (243, (92, false)), (9, (91, true)), (245, (109, false)), (256, (36, true)), (166, (57, false)), (1, (58, true)), (95, (16, false)), (0, (17, true)), (102, (74, false)), (169, (66, false)), (172, (72, false)), (21, (73, true)), (86, (13, false)), (32, (14, true)), (84, (68, false)), (17, (67, true)), (90, (110, false)), (5, (108, true)), (64, (6, false)), (24, (7, true)), (47, (4, false)), (28, (5, true)), (57, (104, false)), (221, (103, false)), (16, (102, true))], 253),
  ([(41, false), (110, true), (3, true), (90, true), (88, true), (9, true)], [(72, (11, false)), (33, (10, true)), (77, (79, false)), (183, (89, false)), (12, (87, true)), (238, (78, false)), (8, (80, true)), (63, (8, false)), (243, (92, false)), (9, (91, true)), (245, (109, false)), (5, (108, true)), (64, (6, false)), (24, (7, true)), (47, (4, false)), (28, (5, true)), (57, (104, false)), (253, (102, false)), (16, (103, true)), (206, (52, false))], 257)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(88, true), (9, true), (3, true), (90, true), (12, true), (15, true), (84, true), (105, true), (63, true)], [(256, (36, true)), (37, (0, false)), (166, (57, false)), (172, (72, false)), (271, (19, false)), (276, (34, false)), (275, (56, true)), (42, (2, false)), (10, (1, true)), (44, (85, false)), (25, (86, true)), (117, (23, false)), (156, (35, false)), (30, (33, true)), (151, (39, false)), (213, (59, false)), (1, (58, true)), (95, (16, false)), (0, (17, true)), (102, (74, false)), (21, (73, true)), (86, (13, false)), (32, (14, true)), (90, (110, false)), (277, (41, false)), (23, (40, true)), (71, (10, false)), (33, (11, true)), (69, (20, false)), (31, (18, true)), (103, (21, false)), (20, (22, true))], 113),
  ([(78, true), (110, true), (3, true), (90, true), (79, true)], [(8, (80, true)), (63, (8, false)), (243, (92, false)), (9, (91, true)), (245, (109, false)), (5, (108, true)), (64, (6, false)), (24, (7, true)), (47, (4, false)), (28, (5, true)), (57, (104, false)), (253, (102, false)), (16, (103, true)), (206, (52, false))], 257),
  ([(47, false), (110, true), (3, true), (46, true), (6, true)], [(60, (8, false)), (24, (7, true)), (47, (4, false)), (28, (5, true)), (57, (104, false)), (65, (109, false)), (5, (108, true)), (253, (102, false)), (16, (103, true)), (206, (52, false))], 257),
  ([(7, false), (110, true), (3, true)], [(47, (4, false)), (28, (5, true)), (57, (104, false)), (65, (109, false)), (5, (108, true)), (253, (102, false)), (16, (103, true)), (206, (52, false))], 257)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(110, true), (9, true), (19, true), (46, true), (3, true), (42, true), (32, true), (90, true), (79, true)], [(279, (78, true)), (61, (6, false)), (280, (47, false)), (14, (45, true)), (121, (24, false)), (142, (30, false)), (13, (31, true)), (140, (43, false)), (2, (44, true)), (149, (97, false)), (186, (50, false)), (281, (7, false)), (24, (8, true)), (48, (5, false)), (28, (4, true)), (50, (25, false)), (3, (26, true)), (126, (98, false)), (4, (96, true)), (106, (18, false)), (31, (20, true)), (69, (11, false)), (33, (10, true)), (74, (49, false)), (27, (48, true))], 196),
  ([(75, false), (63, true), (84, true), (15, true), (12, true), (42, true), (90, true)], [(52, (3, false)), (235, (105, false)), (256, (36, true)), (37, (0, false)), (166, (57, false)), (172, (72, false)), (178, (93, false)), (265, (9, false)), (271, (19, false)), (278, (88, true)), (182, (40, false)), (191, (46, false)), (218, (64, false)), (19, (65, true)), (147, (32, false)), (159, (35, false)), (239, (79, false)), (282, (110, true)), (90, (14, false)), (32, (13, true)), (86, (73, false)), (21, (74, true)), (102, (17, false)), (0, (16, true)), (95, (58, false)), (1, (59, true)), (213, (86, false)), (25, (85, true)), (44, (1, false)), (10, (2, true)), (42, (56, false)), (161, (34, false)), (30, (33, true)), (151, (39, false)), (23, (41, true)), (114, (23, false)), (154, (54, false)), (29, (55, true)), (116, (22, false)), (20, (21, true)), (103, (18, false)), (31, (20, true)), (111, (107, false)), (11, (106, true)), (118, (69, false)), (209, (94, false)), (26, (95, true)), (228, (71, false)), (22, (70, true))], 230),
  ([(41, false), (56, true), (70, true), (34, true)], [(114, (23, false)), (153, (35, false)), (30, (33, true)), (154, (54, false)), (29, (55, true)), (116, (22, false)), (20, (21, true)), (118, (69, false)), (22, (71, true)), (209, (94, false)), (228, (95, false)), (26, (93, true)), (178, (36, false))], 256),
  ([(110, false), (63, true), (42, true), (90, true), (84, true), (15, true), (12, true)], [(66, (8, false)), (90, (14, false)), (32, (13, true)), (86, (73, false)), (246, (92, false)), (9, (91, true)), (242, (79, false)), (255, (104, false)), (256, (36, true)), (37, (0, false)), (166, (57, false)), (172, (72, false)), (21, (74, true)), (102, (17, false)), (0, (16, true)), (95, (58, false)), (1, (59, true)), (175, (81, false)), (178, (93, false)), (213, (86, false)), (25, (85, true)), (44, (1, false)), (10, (2, true)), (42, (56, false)), (161, (34, false)), (257, (52, true)), (200, (76, false)), (206, (103, false)), (16, (102, true)), (55, (3, false)), (283, (75, false)), (34, (77, true)), (54, (5, false)), (28, (4, true)), (47, (7, false)), (24, (6, true)), (61, (78, false)), (8, (80, true)), (78, (11, false)), (234, (83, false)), (6, (82, true)), (224, (70, false)), (240, (89, false)), (284, (41, false)), (270, (88, false)), (12, (87, true)), (181, (39, false)), (23, (40, true)), (71, (10, false)), (33, (9, true)), (67, (18, false)), (73, (48, false)), (113, (22, false)), (260, (105, true)), (229, (69, false)), (22, (71, true)), (120, (23, false)), (20, (21, true)), (115, (54, false)), (29, (55, true)), (209, (94, false)), (26, (95, true))], 228)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(9, false), (3, true), (42, true), (90, true), (63, true), (84, true), (15, true), (12, true)], [(70, (39, false)), (73, (48, false)), (76, (78, false)), (256, (36, true)), (37, (0, false)), (166, (57, false)), (172, (72, false)), (175, (81, false)), (178, (93, false)), (257, (52, true)), (200, (76, false)), (265, (105, true)), (127, (24, false)), (229, (69, false)), (235, (75, false)), (34, (77, true)), (54, (5, false)), (28, (4, true)), (47, (7, false)), (50, (25, false)), (3, (26, true)), (126, (98, false)), (234, (83, false)), (6, (82, true)), (224, (70, false)), (22, (71, true)), (120, (23, false)), (228, (95, false)), (26, (94, true)), (209, (55, false)), (261, (92, false)), (9, (91, true)), (242, (79, false)), (8, (80, true)), (63, (8, false)), (24, (6, true)), (64, (108, false)), (245, (109, false)), (5, (110, true)), (90, (14, false)), (32, (13, true)), (86, (73, false)), (21, (74, true)), (102, (17, false)), (0, (16, true)), (95, (58, false)), (1, (59, true)), (213, (86, false)), (25, (85, true)), (44, (1, false)), (10, (2, true)), (42, (56, false)), (29, (54, true)), (115, (21, false)), (20, (22, true)), (113, (40, false)), (23, (41, true)), (153, (35, false)), (154, (33, false)), (30, (34, true))], 161),
  ([(78, true), (92, false), (42, true), (63, true), (3, true), (90, true), (12, true), (15, true), (84, true)], [(195, (50, false)), (243, (80, false)), (8, (79, true)), (77, (10, false)), (239, (88, false)), (246, (110, false)), (256, (36, true)), (37, (0, false)), (166, (57, false)), (172, (72, false)), (257, (52, true)), (200, (76, false)), (267, (13, false)), (32, (14, true)), (87, (74, false)), (21, (73, true)), (101, (16, false)), (0, (17, true)), (96, (59, false)), (1, (58, true)), (212, (85, false)), (25, (86, true)), (45, (2, false)), (10, (1, true)), (41, (55, false)), (162, (35, false)), (283, (75, false)), (34, (77, true)), (54, (5, false)), (28, (4, true)), (50, (25, false)), (237, (107, false)), (286, (9, false)), (33, (11, true)), (69, (20, false)), (72, (41, false)), (266, (34, false)), (30, (33, true)), (151, (39, false)), (23, (40, true)), (113, (22, false)), (154, (54, false)), (29, (56, true)), (117, (23, false)), (20, (21, true)), (103, (18, false)), (31, (19, true)), (107, (97, false)), (110, (106, false)), (11, (105, true)), (127, (24, false)), (3, (26, true)), (123, (47, false)), (126, (98, false)), (4, (96, true)), (148, (30, false)), (196, (48, false)), (27, (49, true)), (185, (43, false)), (2, (44, true)), (141, (32, false)), (13, (31, true)), (143, (46, false)), (14, (45, true)), (146, (64, false)), (19, (65, true)), (190, (87, false)), (12, (89, true))], 219),
  ([(105, true), (3, true), (63, true), (42, true), (90, true), (12, true), (15, true), (84, true)], [(256, (36, true)), (37, (0, false)), (166, (57, false)), (172, (72, false)), (178, (93, false)), (265, (9, false)), (271, (19, false)), (278, (88, true)), (182, (40, false)), (191, (46, false)), (218, (64, false)), (19, (65, true)), (147, (32, false)), (159, (35, false)), (239, (79, false)), (282, (110, true)), (90, (14, false)), (32, (13, true)), (86, (73, false)), (21, (74, true)), (102, (17, false)), (0, (16, true)), (95, (58, false)), (1, (59, true)), (213, (86, false)), (25, (85, true)), (44, (1, false)), (10, (2, true)), (42, (56, false)), (161, (34, false)), (30, (33, true)), (151, (39, false)), (23, (41, true)), (114, (23, false)), (154, (54, false)), (29, (55, true)), (116, (22, false)), (20, (21, true)), (103, (18, false)), (31, (20, true)), (111, (107, false)), (11, (106, true)), (118, (69, false)), (209, (94, false)), (26, (95, true)), (228, (71, false)), (22, (70, true))], 230),
  ([(64, false), (40, true), (110, true), (90, true), (3, true), (9, true), (35, true)], [(158, (34, false)), (30, (33, true)), (151, (39, false)), (23, (41, true)), (72, (11, false)), (33, (10, true)), (77, (79, false)), (183, (89, false)), (218, (88, false)), (12, (87, true)), (238, (78, false)), (8, (80, true)), (63, (8, false)), (243, (92, false)), (9, (91, true)), (245, (109, false)), (5, (108, true)), (64, (6, false)), (24, (7, true)), (47, (4, false)), (28, (5, true)), (57, (104, false)), (253, (102, false)), (16, (103, true)), (206, (52, false))], 257)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(19, true), (9, true), (110, true), (3, true), (42, true), (90, true), (63, true), (35, true), (18, true)], [(31, (20, true)), (69, (11, false)), (33, (10, true)), (71, (40, false)), (74, (49, false)), (77, (79, false)), (108, (98, false)), (279, (78, true)), (61, (6, false)), (238, (87, false)), (281, (7, false)), (24, (8, true)), (60, (47, false)), (289, (64, false)), (19, (65, true)), (147, (32, false)), (219, (89, false)), (12, (88, true)), (191, (46, false)), (14, (45, true)), (142, (30, false)), (13, (31, true)), (140, (43, false)), (2, (44, true)), (149, (97, false)), (4, (96, true)), (186, (50, false)), (27, (48, true))], 196),
  ([(3, true), (63, true), (42, true), (90, true), (12, true), (15, true), (84, true)], [(256, (36, true)), (166, (57, false)), (172, (72, false)), (175, (81, false)), (257, (52, true)), (200, (76, false)), (283, (75, false)), (34, (77, true)), (54, (5, false)), (28, (4, true)), (50, (25, false)), (234, (83, false)), (6, (82, true)), (224, (70, false)), (285, (110, false)), (267, (13, false)), (32, (14, true)), (87, (74, false)), (21, (73, true)), (101, (16, false)), (0, (17, true)), (96, (59, false)), (1, (58, true)), (212, (85, false)), (25, (86, true)), (162, (35, false)), (286, (9, false)), (288, (105, true)), (109, (18, false)), (127, (24, false)), (3, (26, true)), (123, (47, false)), (126, (98, false)), (229, (69, false)), (22, (71, true)), (120, (23, false)), (290, (19, true)), (68, (10, false)), (33, (11, true)), (72, (41, false)), (75, (50, false)), (104, (22, false)), (20, (21, true)), (107, (97, false)), (4, (96, true)), (112, (39, false)), (23, (40, true)), (148, (30, false)), (182, (88, false)), (196, (48, false)), (27, (49, true)), (185, (43, false)), (2, (44, true)), (141, (32, false)), (13, (31, true)), (143, (46, false)), (14, (45, true)), (146, (64, false)), (19, (65, true)), (190, (87, false)), (12, (89, true))], 219),
  ([(19, false), (9, true), (63, true), (42, true), (70, true), (107, true), (6, true)], [(68, (10, false)), (33, (11, true)), (72, (41, false)), (75, (50, false)), (78, (80, false)), (104, (22, false)), (107, (97, false)), (110, (106, false)), (11, (105, true)), (229, (69, false)), (22, (71, true)), (120, (23, false)), (20, (21, true)), (112, (39, false)), (23, (40, true)), (182, (88, false)), (225, (83, false)), (235, (75, false)), (250, (99, false)), (256, (36, true)), (163, (51, false)), (175, (81, false)), (6, (82, true)), (233, (76, false)), (34, (77, true)), (201, (53, false)), (18, (52, true)), (203, (100, false)), (15, (101, true)), (249, (98, false)), (4, (96, true)), (148, (30, false)), (196, (48, false)), (27, (49, true)), (185, (43, false)), (2, (44, true)), (141, (32, false)), (13, (31, true)), (143, (46, false)), (146, (64, false)), (19, (65, true)), (219, (89, false)), (12, (87, true)), (190, (45, false)), (14, (47, true)), (60, (8, false)), (24, (7, true)), (62, (79, false)), (8, (78, true))], 238),
  ([(11, false), (88, true), (63, true), (86, false), (19, true)], [(45, (2, false)), (69, (20, false)), (31, (18, true)), (72, (41, false)), (103, (21, false)), (162, (35, false)), (256, (36, true)), (37, (0, false)), (10, (1, true)), (41, (55, false)), (266, (34, false)), (30, (33, true)), (151, (39, false)), (23, (40, true)), (113, (22, false)), (20, (23, true)), (117, (56, false)), (29, (54, true))], 154)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(41, true), (40, true), (35, true), (63, true), (88, true)], [(23, (39, true)), (151, (33, false)), (30, (34, true)), (158, (64, false)), (19, (65, true)), (181, (87, false)), (12, (89, true))], 219),
  ([(88, true), (19, true), (42, true), (107, true), (24, true), (6, true), (63, true), (9, true), (86, false)], [(162, (35, false)), (293, (11, false)), (33, (10, true)), (71, (40, false)), (74, (49, false)), (77, (79, false)), (294, (41, true)), (183, (89, false)), (12, (87, true)), (190, (45, false)), (238, (78, false)), (8, (80, true)), (63, (8, false)), (24, (7, true)), (59, (46, false)), (14, (47, true)), (123, (26, false)), (3, (25, true)), (125, (97, false)), (128, (106, false)), (11, (105, true)), (109, (18, false)), (31, (20, true)), (108, (98, false)), (4, (96, true)), (144, (32, false)), (148, (30, false)), (13, (31, true)), (140, (43, false)), (2, (44, true)), (186, (50, false)), (27, (48, true))], 196),
  ([(50, false), (96, true), (24, true), (32, true), (46, true), (42, true)], [(186, (44, false)), (2, (43, true)), (140, (31, false)), (13, (30, true)), (142, (45, false)), (14, (47, true)), (123, (26, false)), (3, (25, true)), (125, (97, false)), (4, (98, true))], 198),
  ([(25, false), (96, true), (107, true), (19, true)], [(125, (97, false)), (4, (98, true)), (108, (20, false)), (31, (18, true)), (109, (105, false)), (11, (106, true))], 128)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(96, true), (32, true), (46, true), (24, true), (107, true), (19, true)], [(297, (25, false)), (3, (26, true)), (123, (47, false)), (14, (45, true)), (126, (98, false)), (4, (97, true)), (142, (30, false)), (13, (31, true))], 149),
  ([(9, true), (24, true), (42, true), (107, true), (63, true), (6, true), (86, false), (70, true)], [(292, (19, false)), (295, (88, true)), (191, (46, false)), (218, (64, false)), (19, (65, true)), (147, (32, false)), (298, (96, true)), (106, (18, false)), (31, (20, true)), (69, (11, false)), (33, (10, true)), (74, (49, false)), (148, (30, false)), (13, (31, true)), (140, (43, false)), (2, (44, true)), (186, (50, false)), (27, (48, true))], 196),
  ([(32, true), (96, false), (78, true), (63, true), (90, true), (42, true), (6, true)], [(148, (30, false)), (13, (31, true)), (140, (43, false)), (2, (44, true)), (143, (46, false)), (146, (64, false)), (19, (65, true)), (186, (50, false)), (196, (48, false)), (27, (49, true)), (194, (91, false)), (9, (92, true)), (219, (89, false)), (243, (80, false)), (8, (79, true)), (62, (7, false)), (24, (8, true)), (60, (47, false)), (14, (45, true)), (190, (87, false)), (12, (88, true))], 239),
  ([(32, false), (6, true), (78, true), (90, true), (48, true), (63, true), (42, true)], [(141, (44, false)), (2, (43, true)), (144, (47, false)), (147, (65, false)), (19, (64, true)), (185, (49, false)), (27, (50, true)), (195, (92, false)), (9, (91, true)), (218, (88, false)), (242, (79, false)), (8, (80, true)), (63, (8, false)), (24, (7, true)), (59, (46, false)), (14, (45, true)), (190, (87, false)), (12, (89, true))], 240)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(50, false), (78, true), (6, true), (90, true), (24, true), (32, true), (96, true), (42, true)], [(186, (44, false)), (2, (43, true)), (140, (31, false)), (13, (30, true)), (142, (45, false)), (195, (92, false)), (9, (91, true)), (198, (98, false)), (4, (97, true)), (125, (25, false)), (3, (26, true)), (123, (47, false)), (14, (46, true)), (59, (7, false)), (24, (8, true)), (63, (80, false)), (8, (79, true))], 242),
  ([(27, false), (90, true), (12, true)], [(91, (15, false)), (130, (42, false)), (133, (63, false)), (136, (84, false)), (256, (36, true)), (166, (57, false)), (172, (72, false)), (175, (81, false)), (257, (52, true)), (200, (76, false)), (283, (75, false)), (34, (77, true)), (234, (83, false)), (6, (82, true)), (224, (70, false)), (237, (107, false)), (285, (110, false)), (267, (13, false)), (32, (14, true)), (87, (74, false)), (21, (73, true)), (101, (16, false)), (0, (17, true)), (96, (59, false)), (1, (58, true)), (212, (85, false)), (25, (86, true)), (291, (3, true)), (46, (6, false)), (49, (24, false)), (299, (9, true)), (73, (48, false)), (76, (78, false)), (301, (32, false)), (300, (96, false)), (302, (50, false)), (27, (49, true)), (194, (91, false)), (9, (92, true)), (197, (97, false)), (4, (98, true)), (126, (26, false)), (3, (25, true)), (122, (46, false)), (243, (80, false)), (8, (79, true)), (62, (7, false)), (24, (8, true)), (60, (47, false)), (14, (45, true)), (142, (30, false)), (13, (31, true)), (146, (64, false)), (19, (65, true)), (190, (87, false)), (219, (89, false)), (12, (88, true))], 239),
  ([(46, true), (5, true), (26, true), (105, true), (6, true), (47, true)], [(14, (45, true)), (121, (24, false)), (3, (25, true)), (50, (4, false)), (28, (3, true)), (52, (75, false)), (128, (106, false)), (11, (107, true)), (237, (77, false)), (34, (76, true)), (200, (52, false))], 257),
  ([(79, false), (6, true), (20, true), (110, true), (90, true), (64, true), (42, true), (12, true), (15, true), (32, true), (26, true), (105, true)], [(62, (7, false)), (24, (8, true)), (48, (5, false)), (60, (47, false)), (77, (10, false)), (239, (88, false)), (242, (91, false)), (9, (92, true)), (256, (36, true)), (178, (93, false)), (304, (46, true)), (122, (25, false)), (3, (24, true)), (49, (3, false)), (143, (31, false)), (13, (30, true)), (145, (63, false)), (19, (65, true)), (159, (35, false)), (219, (89, false)), (12, (87, true)), (181, (39, false)), (238, (78, false)), (287, (84, true)), (160, (33, false)), (30, (34, true)), (152, (40, false)), (23, (41, true)), (72, (11, false)), (33, (9, true)), (67, (18, false)), (31, (19, true)), (104, (22, false)), (110, (106, false)), (11, (107, true)), (114, (23, false)), (20, (21, true)), (115, (54, false)), (118, (69, false)), (155, (55, false)), (29, (56, true)), (210, (95, false)), (26, (94, true)), (227, (70, false)), (22, (71, true))], 231)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([(46, false), (87, true), (64, true), (32, true)], [(143, (31, false)), (13, (30, true)), (145, (63, false)), (19, (65, true)), (191, (88, false)), (12, (89, true))], 219),
  ([(24, false), (46, true), (110, true), (6, true)], [(49, (3, false)), (121, (45, false)), (14, (47, true)), (60, (8, false)), (24, (7, true)), (47, (4, false)), (28, (5, true)), (57, (104, false)), (65, (109, false)), (5, (108, true)), (253, (102, false)), (16, (103, true)), (206, (52, false))], 257),
  ([(6, true), (110, true), (105, true), (26, true), (64, true), (32, true), (80, true), (20, true), (90, true), (42, true), (12, true), (15, true)], [(257, (52, true)), (200, (76, false)), (206, (103, false)), (305, (79, false)), (8, (78, true)), (238, (87, false)), (306, (46, false)), (268, (4, false)), (307, (24, false)), (3, (25, true)), (128, (106, false)), (11, (107, true)), (237, (77, false)), (34, (75, true)), (52, (3, false)), (28, (5, true)), (48, (8, false)), (24, (7, true)), (57, (104, false)), (16, (102, true)), (65, (109, false)), (5, (108, true))], 253),
  ([(63, true), (105, true), (20, true), (110, true), (90, true), (88, true), (3, true), (42, true), (12, true), (15, true), (64, true)], [(19, (65, true)), (159, (35, false)), (219, (89, false)), (12, (87, true)), (181, (39, false)), (238, (78, false)), (256, (36, true)), (178, (93, false)), (262, (91, false)), (9, (92, true)), (243, (80, false)), (8, (79, true)), (77, (10, false)), (287, (84, true)), (160, (33, false)), (30, (34, true)), (152, (40, false)), (23, (41, true)), (72, (11, false)), (33, (9, true)), (67, (18, false)), (31, (19, true)), (104, (22, false)), (110, (106, false)), (11, (107, true)), (114, (23, false)), (20, (21, true)), (115, (54, false)), (118, (69, false)), (155, (55, false)), (29, (56, true)), (210, (95, false)), (26, (94, true)), (227, (70, false)), (22, (71, true))], 231)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : prefixOK db12 steps12 = true := by decide +kernel

private def db13 : List Clause := extend db12 steps12

private def steps13 : List Step := [
  ([(49, false), (96, true), (90, true), (42, true), (12, true), (15, true), (32, true)], [(185, (43, false)), (2, (44, true)), (132, (29, false)), (194, (91, false)), (9, (92, true)), (197, (97, false)), (4, (98, true)), (108, (20, false)), (126, (26, false)), (243, (80, false)), (246, (110, false)), (249, (101, false)), (257, (52, true)), (203, (100, false)), (15, (99, true)), (250, (105, false)), (303, (27, false)), (35, (28, true)), (134, (64, false)), (308, (6, true)), (46, (3, false)), (58, (45, false)), (61, (78, false)), (8, (79, true)), (239, (88, false)), (309, (63, true)), (145, (30, false)), (13, (31, true)), (143, (46, false)), (14, (47, true)), (192, (89, false)), (12, (87, true))], 217),
  ([(6, false), (87, true), (110, true), (90, true), (46, true)], [(58, (45, false)), (14, (47, true)), (61, (78, false)), (64, (108, false)), (5, (109, true)), (192, (89, false)), (12, (88, true)), (239, (79, false)), (8, (80, true)), (243, (92, false)), (9, (91, true))], 245),
  ([(63, false), (46, true), (32, true), (90, true), (42, true), (12, true), (15, true), (96, true)], [(133, (27, false)), (145, (30, false)), (13, (31, true)), (140, (43, false)), (2, (44, true)), (132, (29, false)), (35, (28, true)), (92, (16, false)), (0, (17, true)), (102, (74, false)), (149, (97, false)), (4, (98, true)), (126, (26, false)), (217, (87, false)), (249, (101, false)), (256, (36, true)), (169, (66, false)), (172, (72, false)), (21, (73, true)), (86, (13, false)), (32, (14, true)), (84, (68, false)), (17, (67, true)), (90, (110, false)), (221, (103, false)), (257, (52, true)), (200, (76, false)), (203, (100, false)), (15, (99, true)), (250, (105, false)), (311, (6, false)), (268, (4, false)), (307, (24, false)), (3, (25, true)), (128, (106, false)), (11, (107, true)), (237, (77, false)), (34, (75, true)), (52, (3, false)), (28, (5, true)), (48, (8, false)), (24, (7, true)), (57, (104, false)), (16, (102, true)), (65, (109, false)), (5, (108, true))], 253),
  ([(3, false), (63, true), (42, true), (32, true), (46, true), (96, true), (49, true)], [(46, (6, false)), (49, (24, false)), (52, (75, false)), (256, (36, true)), (175, (81, false)), (257, (52, true)), (200, (76, false)), (34, (77, true)), (234, (83, false)), (6, (82, true)), (224, (70, false)), (237, (107, false)), (296, (50, false)), (27, (48, true)), (73, (9, false)), (292, (19, false)), (297, (25, false)), (3, (26, true)), (123, (47, false)), (14, (45, true)), (126, (98, false)), (4, (97, true)), (142, (30, false)), (13, (31, true))], 149)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass13 : prefixOK db13 steps13 = true := by decide +kernel

private def db14 : List Clause := extend db13 steps13

private def steps14 : List Step := [
  ([(110, true), (6, true), (96, true), (46, true), (32, true), (3, true)], [(257, (52, true)), (206, (103, false)), (280, (47, false)), (14, (45, true)), (121, (24, false)), (142, (30, false)), (13, (31, true)), (149, (97, false)), (4, (98, true)), (126, (26, false)), (3, (25, true)), (50, (4, false)), (28, (5, true)), (48, (8, false)), (24, (7, true)), (57, (104, false)), (16, (102, true)), (65, (109, false)), (5, (108, true))], 253),
  ([(6, true), (63, true), (49, true), (32, true), (33, true), (27, true), (15, true), (3, true), (12, true), (96, true), (46, true)], [(256, (36, true)), (172, (72, false)), (178, (93, false)), (257, (52, true)), (200, (76, false)), (314, (110, true)), (66, (8, false)), (24, (7, true)), (47, (4, false)), (28, (5, true)), (54, (77, false)), (34, (75, true)), (62, (79, false)), (90, (14, false)), (32, (13, true)), (86, (73, false)), (21, (74, true)), (102, (17, false)), (0, (16, true)), (92, (28, false)), (35, (29, true)), (135, (65, false)), (19, (64, true)), (146, (31, false)), (13, (30, true)), (142, (45, false)), (14, (47, true)), (158, (34, false)), (30, (35, true)), (153, (41, false)), (156, (56, false)), (192, (89, false)), (218, (88, false)), (12, (87, true)), (181, (39, false)), (23, (40, true)), (71, (10, false)), (113, (22, false)), (235, (105, false)), (238, (78, false)), (8, (80, true)), (78, (11, false)), (33, (9, true)), (67, (18, false)), (73, (48, false)), (27, (50, true)), (198, (98, false)), (4, (97, true)), (107, (19, false)), (31, (20, true)), (105, (23, false)), (20, (21, true)), (111, (107, false)), (11, (106, true)), (115, (54, false)), (29, (55, true)), (118, (69, false)), (209, (94, false)), (26, (95, true)), (228, (71, false)), (22, (70, true))], 230),
  ([(110, false), (46, true), (96, true), (32, true), (42, true), (15, true), (90, true), (12, true)], [(90, (14, false)), (32, (13, true)), (86, (73, false)), (246, (92, false)), (9, (91, true)), (194, (49, false)), (242, (79, false)), (256, (36, true)), (172, (72, false)), (21, (74, true)), (102, (17, false)), (0, (16, true)), (92, (28, false)), (178, (93, false)), (303, (27, false)), (35, (29, true)), (132, (44, false)), (2, (43, true)), (135, (65, false)), (140, (31, false)), (13, (30, true)), (142, (45, false)), (14, (47, true)), (123, (26, false)), (145, (63, false)), (19, (64, true)), (158, (34, false)), (192, (89, false)), (218, (88, false)), (12, (87, true)), (181, (39, false)), (238, (78, false)), (8, (80, true)), (78, (11, false)), (285, (84, true)), (160, (33, false)), (30, (35, true)), (153, (41, false)), (23, (40, true)), (71, (10, false)), (33, (9, true)), (67, (18, false)), (73, (48, false)), (27, (50, true)), (113, (22, false)), (156, (56, false)), (198, (98, false)), (4, (97, true)), (107, (19, false)), (31, (20, true)), (105, (23, false)), (20, (21, true)), (111, (107, false)), (115, (54, false)), (29, (55, true)), (118, (69, false)), (125, (25, false)), (3, (24, true)), (127, (105, false)), (11, (106, true)), (209, (94, false)), (26, (95, true)), (228, (71, false)), (22, (70, true))], 230),
  ([(46, true), (96, true), (15, true), (12, true), (90, true), (32, true), (42, true)], [(256, (36, true)), (172, (72, false)), (303, (27, false)), (310, (49, false)), (312, (63, false)), (313, (3, false)), (291, (84, true)), (160, (33, false)), (315, (6, true)), (58, (45, false)), (14, (47, true)), (61, (78, false)), (64, (108, false)), (192, (89, false)), (316, (110, false)), (5, (109, true)), (89, (13, false)), (32, (14, true)), (87, (74, false)), (21, (73, true)), (101, (16, false)), (0, (17, true)), (93, (29, false)), (35, (28, true)), (131, (43, false)), (2, (44, true)), (134, (64, false)), (19, (65, true)), (159, (35, false)), (30, (34, true)), (152, (40, false)), (186, (50, false)), (27, (48, true)), (73, (9, false)), (245, (91, false)), (9, (92, true)), (243, (80, false)), (8, (79, true)), (77, (10, false)), (33, (11, true)), (72, (41, false)), (23, (39, true)), (181, (87, false)), (12, (88, true))], 239)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass14 : prefixOK db14 steps14 = true := by decide +kernel

private def db15 : List Clause := extend db14 steps14

private def steps15 : List Step := [
  ([(3, true), (110, true), (63, true), (90, true), (9, true), (88, true), (42, true), (12, true), (15, true)], [(256, (36, true)), (172, (72, false)), (267, (13, false)), (32, (14, true)), (87, (74, false)), (21, (73, true)), (101, (16, false)), (0, (17, true)), (93, (29, false)), (277, (41, false)), (266, (34, false)), (291, (84, true)), (136, (27, false)), (35, (28, true)), (134, (64, false)), (19, (65, true)), (159, (35, false)), (30, (33, true))], 160),
  ([(110, true), (9, true), (96, true), (90, true), (42, true), (12, true), (15, true), (32, true)], [(256, (36, true)), (37, (0, false)), (166, (57, false)), (172, (72, false)), (267, (13, false)), (32, (14, true)), (87, (74, false)), (21, (73, true)), (101, (16, false)), (0, (17, true)), (93, (29, false)), (96, (59, false)), (1, (58, true)), (212, (85, false)), (303, (27, false)), (35, (28, true)), (134, (64, false)), (317, (46, true)), (59, (7, false)), (122, (25, false)), (143, (31, false)), (13, (30, true)), (145, (63, false)), (19, (65, true)), (159, (35, false)), (191, (88, false)), (219, (89, false)), (12, (87, true)), (181, (39, false)), (238, (78, false)), (318, (3, true)), (46, (6, false)), (24, (8, true)), (49, (24, false)), (3, (26, true)), (63, (80, false)), (8, (79, true)), (77, (10, false)), (33, (11, true)), (69, (20, false)), (72, (41, false)), (23, (40, true)), (113, (22, false)), (126, (98, false)), (4, (97, true)), (107, (19, false)), (31, (18, true)), (103, (21, false)), (20, (23, true)), (117, (56, false)), (152, (34, false)), (30, (33, true)), (154, (54, false)), (29, (55, true)), (41, (1, false)), (10, (2, true)), (45, (86, false)), (25, (84, true))], 160),
  ([(9, true), (96, true), (90, true), (12, true), (32, true), (42, true), (15, true)], [(256, (36, true)), (37, (0, false)), (172, (72, false)), (175, (81, false)), (178, (93, false)), (257, (52, true)), (200, (76, false)), (303, (27, false)), (317, (46, true)), (59, (7, false)), (143, (31, false)), (13, (30, true)), (145, (63, false)), (191, (88, false)), (319, (110, true)), (66, (8, false)), (24, (6, true)), (61, (78, false)), (90, (14, false)), (32, (13, true)), (86, (73, false)), (21, (74, true)), (102, (17, false)), (0, (16, true)), (92, (28, false)), (35, (29, true)), (135, (65, false)), (19, (64, true)), (138, (86, false)), (158, (34, false)), (246, (92, false)), (9, (91, true)), (242, (79, false)), (8, (80, true)), (78, (11, false)), (33, (10, true)), (68, (19, false)), (71, (40, false)), (240, (89, false)), (12, (87, true)), (181, (39, false)), (23, (41, true)), (114, (23, false)), (153, (35, false)), (30, (33, true)), (154, (54, false)), (160, (84, false)), (25, (85, true)), (44, (1, false)), (10, (2, true)), (42, (56, false)), (29, (55, true)), (116, (22, false)), (20, (21, true)), (103, (18, false)), (31, (20, true)), (111, (107, false)), (118, (69, false)), (209, (94, false)), (26, (95, true)), (228, (71, false)), (22, (70, true)), (224, (82, false)), (6, (83, true)), (230, (106, false)), (11, (105, true)), (234, (77, false)), (34, (75, true))], 235),
  ([(96, true), (32, true), (90, true), (12, true), (15, true), (42, true)], [(256, (36, true)), (172, (72, false)), (175, (81, false)), (178, (93, false)), (257, (52, true)), (200, (76, false)), (303, (27, false)), (310, (49, false)), (317, (46, true)), (59, (7, false)), (143, (31, false)), (13, (30, true)), (145, (63, false)), (320, (9, true)), (67, (18, false)), (70, (39, false)), (73, (48, false)), (27, (50, true)), (76, (78, false)), (186, (44, false)), (2, (43, true)), (131, (28, false)), (35, (29, true)), (93, (17, false)), (0, (16, true)), (101, (73, false)), (21, (74, true)), (87, (14, false)), (32, (13, true)), (89, (109, false)), (135, (65, false)), (19, (64, true)), (158, (34, false)), (195, (92, false)), (9, (91, true)), (198, (98, false)), (4, (97, true)), (107, (19, false)), (31, (20, true)), (105, (23, false)), (111, (107, false)), (242, (79, false)), (8, (80, true)), (63, (8, false)), (24, (6, true)), (64, (108, false)), (5, (110, true)), (259, (54, false)), (285, (84, true)), (160, (33, false)), (30, (35, true)), (153, (41, false)), (23, (40, true)), (113, (22, false)), (20, (21, true)), (118, (69, false)), (156, (56, false)), (29, (55, true)), (209, (94, false)), (26, (95, true)), (228, (71, false)), (22, (70, true)), (224, (82, false)), (6, (83, true)), (230, (106, false)), (11, (105, true)), (234, (77, false)), (34, (75, true))], 235)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass15 : prefixOK db15 steps15 = true := by decide +kernel

private def db16 : List Clause := extend db15 steps15

private def steps16 : List Step := [
  ([(70, false), (107, true)], [(224, (82, false)), (230, (106, false)), (11, (105, true)), (235, (75, false)), (256, (36, true)), (175, (81, false)), (6, (83, true)), (234, (77, false)), (34, (76, true)), (200, (52, false))], 257),
  ([(69, false), (22, true), (98, true), (18, true)], [(118, (21, false)), (20, (23, true)), (105, (20, false)), (31, (19, true)), (107, (97, false)), (4, (96, true)), (110, (106, false)), (229, (105, false)), (11, (107, true)), (247, (99, false)), (252, (101, false)), (15, (100, true)), (203, (52, false))], 257),
  ([(39, true), (56, true), (34, true), (70, true), (98, true), (18, true), (41, true)], [(23, (40, true)), (113, (22, false)), (256, (36, true)), (178, (93, false)), (323, (69, false)), (22, (71, true)), (120, (23, false)), (20, (21, true)), (115, (54, false)), (29, (55, true)), (209, (94, false)), (26, (95, true))], 228),
  ([(39, false), (70, true), (98, true), (18, true), (10, true)], [(70, (9, false)), (33, (11, true)), (69, (20, false)), (31, (19, true)), (104, (22, false)), (107, (97, false)), (4, (96, true)), (110, (106, false)), (112, (21, false)), (20, (23, true)), (120, (71, false)), (22, (69, true)), (229, (105, false)), (11, (107, true)), (247, (99, false)), (252, (101, false)), (15, (100, true)), (203, (52, false))], 257)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass16 : prefixOK db16 steps16 = true := by decide +kernel

private def db17 : List Clause := extend db16 steps16

private def steps17 : List Step := [
  ([(6, false), (98, true), (92, false), (42, true), (46, true), (48, true), (18, true), (90, true)], [(46, (3, false)), (58, (45, false)), (14, (47, true)), (123, (26, false)), (195, (50, false)), (27, (49, true)), (197, (97, false)), (4, (96, true)), (124, (24, false)), (3, (25, true)), (50, (4, false)), (28, (5, true)), (54, (77, false)), (128, (106, false)), (247, (99, false)), (257, (52, true)), (200, (76, false)), (34, (75, true)), (203, (100, false)), (15, (101, true)), (235, (105, false)), (11, (107, true))], 252),
  ([(41, true), (32, true), (42, true), (12, true), (15, true), (90, true)], [(256, (36, true)), (178, (93, false)), (257, (52, true)), (200, (76, false)), (203, (100, false)), (303, (27, false)), (321, (96, true)), (106, (18, false)), (124, (24, false)), (148, (30, false)), (13, (31, true)), (140, (43, false)), (2, (44, true)), (132, (29, false)), (35, (28, true)), (134, (64, false)), (143, (46, false)), (186, (50, false)), (196, (48, false)), (27, (49, true)), (74, (10, false)), (194, (91, false)), (9, (92, true)), (243, (80, false)), (247, (99, false)), (15, (101, true)), (249, (98, false)), (252, (107, false)), (322, (70, false)), (325, (39, false)), (23, (40, true)), (113, (22, false)), (152, (34, false)), (182, (88, false)), (323, (69, false)), (22, (71, true)), (120, (23, false)), (20, (21, true)), (115, (54, false)), (228, (95, false)), (26, (94, true)), (209, (55, false)), (29, (56, true)), (156, (35, false)), (30, (33, true)), (157, (63, false)), (19, (65, true)), (219, (89, false)), (12, (87, true)), (190, (45, false)), (14, (47, true)), (60, (8, false)), (123, (26, false)), (3, (25, true)), (50, (4, false)), (128, (106, false)), (11, (105, true)), (235, (75, false)), (34, (77, true)), (54, (5, false)), (28, (3, true)), (46, (6, false)), (24, (7, true)), (62, (79, false)), (8, (78, true))], 238),
  ([(32, true), (90, true), (42, true), (12, true), (15, true)], [(257, (52, true)), (203, (100, false)), (321, (96, true)), (106, (18, false)), (148, (30, false)), (13, (31, true)), (140, (43, false)), (2, (44, true)), (143, (46, false)), (186, (50, false)), (196, (48, false)), (27, (49, true)), (74, (10, false)), (194, (91, false)), (9, (92, true)), (243, (80, false)), (247, (99, false)), (15, (101, true)), (249, (98, false)), (326, (6, false)), (327, (41, true)), (72, (11, false)), (33, (9, true)), (76, (78, false)), (8, (79, true)), (62, (7, false)), (24, (8, true)), (60, (47, false)), (14, (45, true)), (183, (89, false)), (190, (87, false)), (12, (88, true))], 239),
  ([(7, false), (98, true), (47, true), (3, true)], [(47, (4, false)), (28, (5, true)), (51, (26, false)), (54, (77, false)), (59, (46, false)), (14, (45, true)), (121, (24, false)), (3, (25, true)), (125, (97, false)), (4, (96, true)), (128, (106, false)), (247, (99, false)), (257, (52, true)), (200, (76, false)), (34, (75, true)), (203, (100, false)), (15, (101, true)), (235, (105, false)), (11, (107, true))], 252)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass17 : prefixOK db17 steps17 = true := by decide +kernel

private def db18 : List Clause := extend db17 steps17

private def steps18 : List Step := [
  ([(60, false)], [(79, (12, false)), (97, (15, false)), (187, (42, false)), (214, (90, false)), (256, (36, true)), (169, (66, false)), (172, (72, false)), (175, (81, false)), (257, (52, true)), (200, (76, false)), (206, (103, false)), (303, (27, false)), (328, (32, true)), (141, (44, false)), (2, (43, true)), (131, (28, false)), (35, (29, true)), (93, (17, false)), (0, (16, true)), (101, (73, false)), (21, (74, true)), (87, (14, false)), (32, (13, true)), (83, (67, false)), (17, (68, true)), (89, (109, false)), (135, (65, false)), (144, (47, false)), (150, (98, false)), (222, (104, false)), (16, (102, true)), (55, (3, false)), (253, (108, false)), (5, (110, true)), (66, (8, false)), (246, (92, false)), (9, (91, true)), (242, (79, false)), (329, (7, false)), (24, (6, true)), (58, (45, false)), (14, (46, true)), (61, (78, false)), (8, (80, true)), (78, (11, false)), (122, (25, false)), (191, (88, false)), (240, (89, false)), (12, (87, true)), (181, (39, false)), (217, (63, false)), (19, (64, true)), (158, (34, false)), (285, (84, true)), (160, (33, false)), (30, (35, true)), (153, (41, false)), (23, (40, true)), (71, (10, false)), (33, (9, true)), (67, (18, false)), (156, (56, false)), (324, (70, true)), (224, (82, false)), (6, (83, true)), (230, (106, false)), (234, (77, false)), (34, (75, true)), (235, (105, false)), (11, (107, true)), (111, (20, false)), (31, (19, true)), (107, (97, false)), (4, (96, true)), (124, (24, false)), (3, (26, true))], 129),
  ([(78, false), (42, true), (39, true), (19, false), (35, true), (107, true)], [(68, (10, false)), (76, (9, false)), (33, (11, true)), (72, (41, false)), (23, (40, true)), (75, (50, false)), (107, (97, false)), (110, (106, false)), (11, (105, true)), (152, (34, false)), (30, (33, true)), (157, (63, false)), (182, (88, false)), (238, (87, false)), (12, (89, true)), (219, (65, false)), (19, (64, true)), (146, (31, false)), (250, (99, false)), (257, (52, true)), (203, (100, false)), (15, (101, true)), (249, (98, false)), (4, (96, true)), (148, (30, false)), (13, (32, true)), (141, (44, false)), (2, (43, true)), (185, (49, false)), (27, (48, true))], 196),
  ([(7, false), (92, true), (5, true)], [(47, (4, false)), (28, (3, true)), (49, (24, false)), (52, (75, false)), (55, (102, false)), (59, (46, false)), (62, (79, false)), (65, (109, false)), (256, (36, true)), (169, (66, false)), (172, (72, false)), (175, (81, false)), (178, (93, false)), (257, (52, true)), (200, (76, false)), (34, (77, true)), (206, (103, false)), (16, (104, true)), (222, (68, false)), (17, (67, true)), (83, (13, false)), (234, (83, false)), (6, (82, true)), (224, (70, false)), (237, (107, false)), (255, (110, false)), (5, (108, true)), (88, (12, false)), (32, (14, true)), (81, (62, false)), (87, (74, false)), (21, (73, true)), (101, (16, false)), (244, (90, false)), (9, (91, true)), (194, (49, false)), (215, (61, false)), (36, (60, true)), (97, (15, false)), (0, (17, true)), (93, (29, false)), (187, (42, false)), (303, (27, false)), (35, (28, true)), (131, (43, false)), (2, (44, true)), (134, (64, false)), (141, (32, false)), (186, (50, false)), (27, (48, true)), (73, (9, false)), (196, (96, false)), (298, (19, true)), (68, (10, false)), (33, (11, true)), (72, (41, false)), (78, (80, false)), (8, (78, true)), (104, (22, false)), (110, (106, false)), (11, (105, true)), (229, (69, false)), (22, (71, true)), (120, (23, false)), (20, (21, true)), (112, (39, false)), (23, (40, true)), (115, (54, false)), (152, (34, false)), (182, (88, false)), (228, (95, false)), (26, (94, true)), (209, (55, false)), (29, (56, true)), (156, (35, false)), (30, (33, true)), (157, (63, false)), (19, (65, true)), (219, (89, false)), (12, (87, true))], 238),
  ([(88, false), (78, true), (5, true), (24, true)], [(191, (46, false)), (239, (79, false)), (8, (80, true)), (63, (8, false)), (243, (92, false)), (332, (7, false)), (24, (6, true)), (46, (3, false)), (28, (4, true)), (50, (25, false)), (3, (26, true)), (58, (45, false)), (14, (47, true))], 123)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass18 : prefixOK db18 steps18 = true := by decide +kernel

private def db19 : List Clause := extend db18 steps18

private def steps19 : List Step := [
  ([(89, false), (42, true), (30, true), (85, true), (35, true), (39, true)], [(183, (41, false)), (23, (40, true)), (113, (22, false)), (152, (34, false)), (30, (33, true)), (154, (54, false)), (157, (63, false)), (160, (84, false)), (25, (86, true)), (45, (2, false)), (138, (29, false)), (213, (59, false)), (219, (65, false)), (19, (64, true)), (134, (28, false)), (35, (27, true)), (91, (15, false)), (146, (31, false)), (13, (32, true)), (141, (44, false)), (2, (43, true)), (185, (49, false)), (188, (61, false)), (240, (80, false)), (256, (36, true)), (37, (0, false)), (10, (1, true)), (41, (55, false)), (29, (56, true)), (117, (23, false)), (20, (21, true)), (118, (69, false)), (166, (57, false)), (1, (58, true)), (95, (16, false)), (0, (17, true)), (99, (62, false)), (36, (60, true)), (79, (12, false)), (178, (93, false)), (210, (95, false)), (26, (94, true)), (214, (90, false)), (227, (70, false)), (22, (71, true)), (231, (107, false)), (291, (3, true)), (46, (6, false)), (49, (24, false)), (299, (9, true)), (73, (48, false)), (27, (50, true)), (76, (78, false)), (8, (79, true)), (195, (92, false)), (9, (91, true))], 242),
  ([(47, false), (7, true), (24, true), (5, true)], [(60, (8, false)), (24, (6, true)), (46, (3, false)), (28, (4, true)), (50, (25, false)), (3, (26, true))], 123),
  ([(43, false), (16, true), (29, true)], [(131, (28, false)), (35, (27, true)), (91, (15, false)), (0, (17, true)), (96, (59, false)), (99, (62, false)), (130, (42, false)), (133, (63, false)), (136, (84, false)), (140, (31, false)), (185, (49, false)), (188, (61, false)), (36, (60, true)), (79, (12, false)), (214, (90, false)), (256, (36, true)), (166, (57, false)), (1, (58, true)), (175, (81, false)), (212, (85, false)), (25, (86, true)), (257, (52, true)), (200, (76, false)), (283, (75, false)), (34, (77, true)), (234, (83, false)), (6, (82, true)), (224, (70, false)), (237, (107, false)), (291, (3, true)), (46, (6, false)), (49, (24, false)), (299, (9, true)), (73, (48, false)), (27, (50, true)), (76, (78, false)), (195, (92, false)), (9, (91, true)), (198, (98, false)), (242, (79, false)), (8, (80, true)), (63, (8, false)), (24, (7, true)), (59, (46, false)), (301, (32, false)), (13, (30, true)), (142, (45, false)), (14, (47, true)), (123, (26, false)), (3, (25, true)), (125, (97, false)), (4, (96, true))], 148),
  ([(7, false), (78, true), (5, true)], [(47, (4, false)), (28, (3, true)), (49, (24, false)), (52, (75, false)), (55, (102, false)), (59, (46, false)), (62, (79, false)), (8, (80, true)), (65, (109, false)), (78, (11, false)), (243, (92, false)), (256, (36, true)), (169, (66, false)), (172, (72, false)), (257, (52, true)), (200, (76, false)), (34, (77, true)), (206, (103, false)), (16, (104, true)), (222, (68, false)), (17, (67, true)), (83, (13, false)), (237, (107, false)), (255, (110, false)), (5, (108, true)), (88, (12, false)), (32, (14, true)), (81, (62, false)), (87, (74, false)), (21, (73, true)), (101, (16, false)), (244, (90, false)), (9, (91, true)), (194, (49, false)), (215, (61, false)), (36, (60, true)), (97, (15, false)), (0, (17, true)), (93, (29, false)), (187, (42, false)), (303, (27, false)), (35, (28, true)), (131, (43, false)), (2, (44, true)), (141, (32, false)), (186, (50, false)), (27, (48, true)), (73, (9, false)), (33, (10, true)), (68, (19, false)), (196, (96, false)), (297, (25, false)), (3, (26, true)), (123, (47, false)), (14, (45, true)), (126, (98, false)), (4, (97, true)), (142, (30, false)), (13, (31, true))], 149)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass19 : prefixOK db19 steps19 = true := by decide +kernel

private def db20 : List Clause := extend db19 steps19

private def steps20 : List Step := [
  ([(42, true), (85, true), (35, true), (30, true), (24, true), (5, true), (39, true), (19, false), (107, true)], [(256, (36, true)), (166, (57, false)), (330, (60, false)), (331, (78, false)), (333, (88, false)), (334, (89, false)), (12, (87, true)), (190, (45, false)), (217, (63, false)), (337, (7, false)), (335, (47, false)), (14, (46, true)), (143, (31, false)), (13, (32, true)), (141, (44, false)), (2, (43, true)), (131, (28, false)), (147, (65, false)), (19, (64, true)), (158, (34, false)), (30, (33, true)), (160, (84, false)), (25, (86, true)), (138, (29, false)), (35, (27, true)), (91, (15, false)), (188, (61, false)), (36, (62, true)), (99, (17, false)), (0, (16, true)), (95, (58, false)), (1, (59, true))], 213),
  ([(65, false), (88, true), (47, true), (30, true)], [(147, (32, false)), (13, (31, true)), (143, (46, false)), (14, (45, true)), (190, (87, false)), (12, (89, true))], 219),
  ([(33, false), (65, true), (85, true), (27, true)], [(157, (63, false)), (19, (64, true)), (134, (28, false)), (35, (29, true)), (138, (86, false)), (25, (84, true))], 160),
  ([(88, true), (47, true), (35, true), (85, true), (27, true), (39, true), (30, true)], [(339, (65, false)), (340, (33, false)), (30, (34, true)), (152, (40, false)), (23, (41, true)), (158, (64, false)), (19, (63, true)), (183, (89, false)), (12, (87, true))], 217)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass20 : prefixOK db20 steps20 = true := by decide +kernel

private def db21 : List Clause := extend db20 steps20

private def steps21 : List Step := [
  ([(88, false), (10, true), (39, true), (5, true), (24, true)], [(182, (40, false)), (23, (41, true)), (72, (11, false)), (33, (9, true)), (76, (78, false)), (191, (46, false)), (239, (79, false)), (8, (80, true)), (63, (8, false)), (243, (92, false)), (332, (7, false)), (24, (6, true)), (46, (3, false)), (28, (4, true)), (50, (25, false)), (3, (26, true)), (58, (45, false)), (14, (47, true))], 123),
  ([(19, false), (18, true), (98, true)], [(68, (10, false)), (104, (22, false)), (107, (97, false)), (4, (96, true)), (110, (106, false)), (124, (24, false)), (148, (30, false)), (247, (99, false)), (256, (36, true)), (37, (0, false)), (169, (66, false)), (175, (81, false)), (178, (93, false)), (257, (52, true)), (200, (76, false)), (203, (100, false)), (15, (101, true)), (206, (103, false)), (252, (107, false)), (11, (105, true)), (229, (69, false)), (235, (75, false)), (34, (77, true)), (54, (5, false)), (234, (83, false)), (6, (82, true)), (224, (70, false)), (22, (71, true)), (120, (23, false)), (20, (21, true)), (112, (39, false)), (115, (54, false)), (228, (95, false)), (26, (94, true)), (209, (55, false)), (29, (56, true)), (42, (2, false)), (10, (1, true)), (44, (85, false)), (156, (35, false)), (330, (60, false)), (338, (42, true)), (130, (27, false)), (342, (88, false)), (341, (47, true)), (60, (8, false)), (123, (26, false)), (3, (25, true)), (50, (4, false)), (28, (3, true)), (46, (6, false)), (24, (7, true)), (55, (102, false)), (16, (104, true)), (62, (79, false)), (65, (109, false)), (192, (89, false)), (12, (87, true)), (222, (68, false)), (17, (67, true)), (83, (13, false)), (238, (78, false)), (8, (80, true)), (243, (92, false)), (255, (110, false)), (5, (108, true)), (88, (12, false)), (32, (14, true)), (81, (62, false)), (36, (61, true)), (215, (91, false)), (9, (90, true))], 244),
  ([(78, false), (39, true), (88, true), (11, true)], [(76, (9, false)), (33, (10, true)), (71, (40, false)), (23, (41, true)), (183, (89, false)), (12, (87, true))], 238),
  ([(89, false), (39, true), (98, true), (18, true)], [(183, (41, false)), (23, (40, true)), (71, (10, false)), (113, (22, false)), (152, (34, false)), (219, (65, false)), (256, (36, true)), (37, (0, false)), (166, (57, false)), (178, (93, false)), (323, (69, false)), (330, (60, false)), (343, (19, false)), (31, (20, true)), (69, (11, false)), (33, (9, true)), (73, (48, false)), (105, (23, false)), (20, (21, true)), (111, (107, false)), (115, (54, false)), (322, (70, false)), (22, (71, true)), (228, (95, false)), (26, (94, true)), (209, (55, false)), (29, (56, true)), (42, (2, false)), (10, (1, true)), (44, (85, false)), (156, (35, false)), (30, (33, true)), (157, (63, false)), (19, (64, true)), (134, (28, false)), (146, (31, false)), (160, (84, false)), (25, (86, true)), (138, (29, false)), (35, (27, true)), (91, (15, false)), (130, (42, false)), (213, (59, false)), (1, (58, true)), (95, (16, false)), (0, (17, true)), (99, (62, false)), (36, (61, true)), (188, (43, false)), (2, (44, true)), (141, (32, false)), (13, (30, true)), (148, (96, false)), (4, (97, true)), (186, (50, false)), (27, (49, true))], 197)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass21 : prefixOK db21 steps21 = true := by decide +kernel

private def db22 : List Clause := extend db21 steps21

private def steps22 : List Step := [
  ([(85, false), (39, true), (98, true), (18, true)], [(44, (1, false)), (161, (34, false)), (256, (36, true)), (37, (0, false)), (10, (2, true)), (42, (56, false)), (175, (81, false)), (178, (93, false)), (257, (52, true)), (200, (76, false)), (343, (19, false)), (31, (20, true)), (105, (23, false)), (111, (107, false)), (259, (54, false)), (29, (55, true)), (116, (22, false)), (20, (21, true)), (118, (69, false)), (209, (94, false)), (26, (95, true)), (228, (71, false)), (22, (70, true)), (224, (82, false)), (6, (83, true)), (230, (106, false)), (11, (105, true)), (234, (77, false)), (34, (75, true))], 235),
  ([(30, false), (48, true), (98, true), (43, true)], [(139, (42, false)), (2, (44, true)), (148, (96, false)), (4, (97, true)), (186, (50, false)), (27, (49, true))], 197),
  ([(31, false), (78, true), (107, true), (98, true), (45, true)], [(140, (43, false)), (143, (46, false)), (14, (47, true)), (60, (8, false)), (123, (26, false)), (149, (97, false)), (4, (96, true)), (124, (24, false)), (3, (25, true)), (50, (4, false)), (128, (106, false)), (11, (105, true)), (196, (48, false)), (235, (75, false)), (256, (36, true)), (169, (66, false)), (257, (52, true)), (200, (76, false)), (34, (77, true)), (54, (5, false)), (28, (3, true)), (46, (6, false)), (24, (7, true)), (55, (102, false)), (62, (79, false)), (8, (80, true)), (65, (109, false)), (206, (103, false)), (16, (104, true)), (222, (68, false)), (17, (67, true)), (83, (13, false)), (243, (92, false)), (255, (110, false)), (5, (108, true)), (88, (12, false)), (32, (14, true)), (81, (62, false)), (244, (90, false)), (9, (91, true)), (194, (49, false)), (27, (50, true)), (186, (44, false)), (2, (42, true)), (187, (60, false)), (36, (61, true))], 215),
  ([(41, true), (39, true), (88, true), (98, true), (18, true)], [(23, (40, true)), (71, (10, false)), (113, (22, false)), (152, (34, false)), (256, (36, true)), (37, (0, false)), (166, (57, false)), (178, (93, false)), (323, (69, false)), (343, (19, false)), (31, (20, true)), (69, (11, false)), (33, (9, true)), (73, (48, false)), (76, (78, false)), (105, (23, false)), (20, (21, true)), (111, (107, false)), (115, (54, false)), (322, (70, false)), (22, (71, true)), (228, (95, false)), (26, (94, true)), (209, (55, false)), (29, (56, true)), (42, (2, false)), (10, (1, true)), (44, (85, false)), (156, (35, false)), (30, (33, true)), (157, (63, false)), (160, (84, false)), (25, (86, true)), (138, (29, false)), (213, (59, false)), (1, (58, true)), (95, (16, false)), (336, (43, false)), (345, (89, false)), (12, (87, true)), (190, (45, false)), (347, (30, false)), (348, (31, false)), (13, (32, true)), (141, (44, false)), (2, (42, true)), (130, (27, false)), (35, (28, true)), (134, (64, false)), (19, (65, true))], 147)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass22 : prefixOK db22 steps22 = true := by decide +kernel

private def db23 : List Clause := extend db22 steps22

private def steps23 : List Step := [
  ([(30, true), (85, true), (88, true), (35, true), (39, true), (31, true)], [(13, (32, true)), (141, (44, false)), (144, (47, false)), (256, (36, true)), (166, (57, false)), (330, (60, false)), (341, (27, true)), (91, (15, false)), (130, (42, false)), (2, (43, true)), (136, (84, false)), (25, (86, true)), (188, (61, false)), (36, (62, true)), (99, (17, false)), (0, (16, true)), (95, (58, false)), (1, (59, true))], 213),
  ([(27, false), (78, true), (11, true), (98, true), (30, false), (85, true)], [(91, (15, false)), (130, (42, false)), (136, (84, false)), (25, (86, true)), (148, (96, false)), (4, (97, true)), (197, (49, false)), (213, (59, false)), (256, (36, true)), (166, (57, false)), (1, (58, true)), (95, (16, false)), (0, (17, true)), (99, (62, false)), (330, (60, false)), (36, (61, true)), (188, (43, false)), (2, (44, true)), (186, (50, false)), (27, (48, true)), (73, (9, false)), (33, (10, true)), (77, (79, false)), (8, (80, true)), (193, (90, false)), (215, (91, false)), (9, (92, true))], 243),
  ([(43, true), (78, true), (11, true), (98, true), (30, false)], [(139, (42, false)), (2, (44, true)), (132, (29, false)), (142, (45, false)), (148, (96, false)), (4, (97, true)), (125, (25, false)), (186, (50, false)), (189, (62, false)), (197, (49, false)), (27, (48, true)), (73, (9, false)), (33, (10, true)), (77, (79, false)), (8, (80, true)), (63, (8, false)), (193, (90, false)), (243, (92, false)), (9, (91, true)), (215, (61, false)), (36, (60, true)), (79, (12, false)), (97, (15, false)), (245, (109, false)), (256, (36, true)), (172, (72, false)), (257, (52, true)), (206, (103, false)), (303, (27, false)), (35, (28, true)), (92, (16, false)), (0, (17, true)), (102, (74, false)), (21, (73, true)), (86, (13, false)), (32, (14, true)), (90, (110, false)), (5, (108, true)), (64, (6, false)), (24, (7, true)), (47, (4, false)), (59, (46, false)), (14, (47, true)), (123, (26, false)), (3, (24, true)), (49, (3, false)), (28, (5, true)), (57, (104, false)), (16, (102, true))], 253),
  ([(39, true), (88, true), (98, true), (18, true)], [(343, (19, false)), (31, (20, true)), (69, (11, false)), (111, (107, false)), (344, (78, false)), (345, (89, false)), (12, (87, true)), (190, (45, false)), (217, (63, false)), (346, (85, false)), (348, (31, false)), (349, (41, true)), (153, (35, false)), (350, (30, true)), (351, (27, false)), (352, (43, true)), (131, (28, false)), (35, (29, true)), (135, (65, false)), (19, (64, true)), (138, (86, false)), (25, (84, true)), (158, (34, false)), (30, (33, true))], 160)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass23 : prefixOK db23 steps23 = true := by decide +kernel

private def db24 : List Clause := extend db23 steps23

private def steps24 : List Step := [
  ([(62, false), (110, true), (90, true)], [(81, (14, false)), (216, (92, false)), (9, (91, true)), (245, (109, false)), (5, (108, true)), (88, (12, false)), (32, (13, true)), (83, (67, false)), (253, (102, false)), (256, (36, true)), (169, (66, false)), (17, (68, true)), (222, (104, false)), (16, (103, true)), (206, (52, false))], 257),
  ([(30, false), (90, true), (6, true), (65, true), (88, true), (40, true), (41, true), (47, true)], [(23, (39, true)), (139, (42, false)), (142, (45, false)), (14, (46, true)), (59, (7, false)), (24, (8, true)), (66, (110, false)), (145, (63, false)), (19, (64, true)), (134, (28, false)), (151, (33, false)), (158, (34, false)), (30, (35, true)), (162, (86, false)), (256, (36, true)), (166, (57, false)), (330, (60, false)), (354, (62, false)), (36, (61, true)), (98, (16, false)), (188, (43, false)), (2, (44, true)), (132, (29, false)), (35, (27, true)), (91, (15, false)), (0, (17, true)), (96, (59, false)), (1, (58, true)), (136, (84, false)), (25, (85, true))], 212),
  ([(110, false), (47, true), (98, true), (6, true)], [(66, (8, false)), (24, (7, true)), (47, (4, false)), (59, (46, false)), (14, (45, true)), (121, (24, false)), (255, (104, false)), (257, (52, true)), (200, (76, false)), (203, (100, false)), (206, (103, false)), (16, (102, true)), (55, (3, false)), (28, (5, true)), (51, (26, false)), (3, (25, true)), (54, (77, false)), (34, (75, true)), (125, (97, false)), (4, (96, true)), (128, (106, false)), (235, (105, false)), (11, (107, true)), (247, (99, false)), (15, (101, true))], 252),
  ([(88, true), (18, true), (98, true)], [(330, (60, false)), (343, (19, false)), (31, (20, true)), (69, (11, false)), (353, (39, true)), (70, (9, false)), (33, (10, true)), (71, (40, false)), (74, (49, false)), (77, (79, false)), (181, (87, false)), (12, (89, true)), (183, (41, false)), (192, (47, false)), (219, (65, false)), (240, (80, false)), (8, (78, true)), (61, (6, false)), (241, (90, false)), (355, (30, false)), (356, (110, false)), (354, (62, false)), (36, (61, true)), (188, (43, false)), (215, (91, false)), (9, (92, true)), (195, (50, false)), (27, (48, true)), (184, (42, false)), (2, (44, true)), (141, (32, false)), (13, (31, true)), (149, (97, false)), (4, (96, true))], 196)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass24 : prefixOK db24 steps24 = true := by decide +kernel

private def db25 : List Clause := extend db24 steps24

private def steps25 : List Step := [
  ([(78, false), (92, true), (98, true), (30, true), (107, true)], [(61, (6, false)), (241, (90, false)), (9, (91, true)), (215, (61, false)), (257, (52, true)), (200, (76, false)), (206, (103, false)), (330, (60, false)), (36, (62, true)), (354, (110, true)), (66, (8, false)), (24, (7, true)), (47, (4, false)), (59, (46, false)), (255, (104, false)), (16, (102, true)), (55, (3, false)), (28, (5, true)), (51, (26, false)), (54, (77, false)), (34, (75, true)), (235, (105, false)), (11, (106, true)), (128, (25, false)), (3, (24, true)), (121, (45, false)), (14, (47, true)), (124, (96, false)), (4, (97, true)), (144, (32, false)), (13, (31, true))], 149),
  ([(47, false), (78, true), (88, false), (107, true), (98, true), (30, true)], [(60, (8, false)), (123, (26, false)), (144, (32, false)), (13, (31, true)), (140, (43, false)), (149, (97, false)), (4, (96, true)), (124, (24, false)), (3, (25, true)), (50, (4, false)), (128, (106, false)), (11, (105, true)), (196, (48, false)), (235, (75, false)), (239, (79, false)), (8, (80, true)), (243, (92, false)), (256, (36, true)), (169, (66, false)), (257, (52, true)), (200, (76, false)), (34, (77, true)), (54, (5, false)), (28, (3, true)), (46, (6, false)), (24, (7, true)), (55, (102, false)), (65, (109, false)), (206, (103, false)), (16, (104, true)), (222, (68, false)), (17, (67, true)), (83, (13, false)), (255, (110, false)), (5, (108, true)), (88, (12, false)), (32, (14, true)), (81, (62, false)), (244, (90, false)), (9, (91, true)), (194, (49, false)), (27, (50, true)), (186, (44, false)), (2, (42, true)), (187, (60, false)), (36, (61, true))], 215),
  ([(78, true), (30, true), (88, false), (107, true), (98, true)], [(191, (46, false)), (239, (79, false)), (8, (80, true)), (63, (8, false)), (243, (92, false)), (256, (36, true)), (169, (66, false)), (257, (52, true)), (206, (103, false)), (330, (60, false)), (359, (47, false)), (14, (45, true)), (58, (6, false)), (24, (7, true)), (65, (109, false)), (329, (3, true)), (55, (102, false)), (16, (104, true)), (222, (68, false)), (17, (67, true)), (83, (13, false)), (255, (110, false)), (5, (108, true)), (88, (12, false)), (32, (14, true)), (81, (62, false)), (36, (61, true)), (215, (91, false)), (9, (90, true))], 244),
  ([(30, true), (11, true), (98, true), (107, true), (88, false)], [(330, (60, false)), (360, (78, true)), (76, (9, false)), (33, (10, true)), (74, (49, false)), (358, (92, true)), (195, (50, false)), (27, (48, true)), (184, (42, false)), (196, (96, false)), (4, (97, true)), (149, (31, false)), (13, (32, true)), (141, (44, false)), (2, (43, true)), (188, (61, false)), (36, (62, true))], 216)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass25 : prefixOK db25 steps25 = true := by decide +kernel

private def db26 : List Clause := extend db25 steps25

private def steps26 : List Step := [
  ([(85, false), (18, true), (98, true)], [(44, (1, false)), (137, (28, false)), (161, (34, false)), (256, (36, true)), (37, (0, false)), (10, (2, true)), (42, (56, false)), (330, (60, false)), (343, (19, false)), (31, (20, true)), (69, (11, false)), (111, (107, false)), (322, (70, false)), (284, (41, false)), (324, (39, true)), (70, (9, false)), (33, (10, true)), (74, (49, false)), (151, (33, false)), (30, (35, true)), (159, (65, false)), (357, (88, true)), (218, (64, false)), (19, (63, true)), (133, (27, false)), (35, (29, true)), (132, (44, false)), (145, (30, false)), (360, (78, true)), (358, (92, true)), (195, (50, false)), (27, (48, true)), (184, (42, false)), (2, (43, true)), (188, (61, false)), (36, (62, true))], 216),
  ([(43, false), (85, true), (29, true)], [(131, (28, false)), (35, (27, true)), (91, (15, false)), (130, (42, false)), (133, (63, false)), (136, (84, false)), (25, (86, true)), (140, (31, false)), (185, (49, false)), (188, (61, false)), (213, (59, false)), (256, (36, true)), (166, (57, false)), (1, (58, true)), (95, (16, false)), (0, (17, true)), (99, (62, false)), (36, (60, true)), (79, (12, false)), (175, (81, false)), (214, (90, false)), (257, (52, true)), (200, (76, false)), (283, (75, false)), (34, (77, true)), (234, (83, false)), (6, (82, true)), (224, (70, false)), (237, (107, false)), (291, (3, true)), (46, (6, false)), (49, (24, false)), (299, (9, true)), (73, (48, false)), (27, (50, true)), (76, (78, false)), (195, (92, false)), (9, (91, true)), (198, (98, false)), (242, (79, false)), (8, (80, true)), (63, (8, false)), (24, (7, true)), (59, (46, false)), (301, (32, false)), (13, (30, true)), (142, (45, false)), (14, (47, true)), (123, (26, false)), (3, (25, true)), (125, (97, false)), (4, (96, true))], 148),
  ([(18, true), (98, true)], [(257, (52, true)), (206, (103, false)), (330, (60, false)), (343, (19, false)), (31, (20, true)), (69, (11, false)), (111, (107, false)), (357, (88, true)), (191, (46, false)), (218, (64, false)), (239, (79, false)), (361, (30, true)), (139, (42, false)), (142, (45, false)), (14, (47, true)), (60, (8, false)), (123, (26, false)), (145, (63, false)), (19, (65, true)), (135, (29, false)), (148, (96, false)), (4, (97, true)), (125, (25, false)), (3, (24, true)), (49, (3, false)), (197, (49, false)), (362, (85, false)), (363, (43, false)), (2, (44, true)), (186, (50, false)), (27, (48, true)), (189, (62, false)), (36, (61, true)), (193, (90, false)), (215, (91, false)), (9, (92, true)), (243, (80, false)), (8, (78, true)), (61, (6, false)), (24, (7, true)), (47, (4, false)), (28, (5, true)), (57, (104, false)), (16, (102, true)), (65, (109, false)), (246, (110, false)), (5, (108, true))], 253),
  ([(43, true), (92, true), (98, true), (30, false)], [(139, (42, false)), (2, (44, true)), (132, (29, false)), (141, (32, false)), (145, (63, false)), (148, (96, false)), (4, (97, true)), (186, (50, false)), (189, (62, false)), (197, (49, false)), (27, (48, true)), (193, (90, false)), (9, (91, true)), (215, (61, false)), (36, (60, true)), (79, (12, false)), (97, (15, false)), (242, (79, false)), (245, (109, false)), (256, (36, true)), (172, (72, false)), (303, (27, false)), (35, (28, true)), (92, (16, false)), (0, (17, true)), (102, (74, false)), (21, (73, true)), (86, (13, false)), (32, (14, true)), (90, (110, false)), (5, (108, true)), (64, (6, false)), (134, (64, false)), (19, (65, true)), (219, (89, false)), (317, (46, true)), (59, (7, false)), (24, (8, true)), (63, (80, false)), (8, (78, true)), (191, (88, false)), (12, (87, true))], 238)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass26 : prefixOK db26 steps26 = true := by decide +kernel

private def db27 : List Clause := extend db26 steps26

private def steps27 : List Step := [
  ([(88, false), (43, false), (63, true), (21, true)], [(131, (28, false)), (182, (40, false)), (188, (61, false)), (218, (64, false)), (19, (65, true)), (135, (29, false)), (35, (27, true)), (91, (15, false)), (136, (84, false)), (159, (35, false)), (256, (36, true)), (37, (0, false)), (166, (57, false)), (330, (60, false)), (36, (62, true)), (99, (17, false)), (0, (16, true)), (95, (58, false)), (1, (59, true)), (213, (86, false)), (25, (85, true)), (44, (1, false)), (10, (2, true)), (42, (56, false)), (161, (34, false)), (30, (33, true)), (151, (39, false)), (23, (41, true)), (114, (23, false)), (20, (22, true)), (116, (55, false)), (29, (54, true))], 154),
  ([(79, false), (92, true), (49, true), (9, true)], [(77, (10, false)), (33, (11, true)), (75, (50, false)), (27, (48, true)), (193, (90, false)), (9, (91, true))], 242),
  ([(85, false), (41, false), (21, true)], [(44, (1, false)), (114, (23, false)), (20, (22, true)), (116, (55, false)), (153, (35, false)), (161, (34, false)), (30, (33, true)), (154, (54, false)), (29, (56, true)), (42, (2, false)), (10, (0, true)), (37, (36, false))], 256),
  ([(110, false), (3, true), (30, false), (98, true)], [(66, (8, false)), (145, (63, false)), (148, (96, false)), (4, (97, true)), (107, (19, false)), (197, (49, false)), (246, (92, false)), (364, (18, true)), (67, (9, false)), (103, (21, false)), (109, (105, false)), (365, (43, true)), (131, (28, false)), (366, (88, false)), (274, (78, false)), (367, (79, false)), (8, (80, true)), (78, (11, false)), (33, (10, true)), (71, (40, false)), (240, (89, false)), (12, (87, true)), (181, (39, false)), (23, (41, true)), (153, (35, false)), (368, (85, false)), (351, (27, false)), (35, (29, true)), (135, (65, false)), (19, (64, true)), (138, (86, false)), (25, (84, true)), (158, (34, false)), (30, (33, true))], 160)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass27 : prefixOK db27 steps27 = true := by decide +kernel

private def db28 : List Clause := extend db27 steps27

private def steps28 : List Step := [
  ([(29, false), (35, true), (85, true), (63, true)], [(135, (65, false)), (19, (64, true)), (138, (86, false)), (25, (84, true)), (158, (34, false)), (30, (33, true))], 160),
  ([(41, false), (3, true), (98, true), (30, false)], [(72, (11, false)), (139, (42, false)), (142, (45, false)), (145, (63, false)), (148, (96, false)), (4, (97, true)), (153, (35, false)), (183, (89, false)), (197, (49, false)), (330, (60, false)), (364, (18, true)), (67, (9, false)), (33, (10, true)), (77, (79, false)), (103, (21, false)), (368, (85, false)), (369, (110, false)), (281, (7, false)), (370, (29, false)), (363, (43, false)), (2, (44, true)), (186, (50, false)), (27, (48, true)), (189, (62, false)), (36, (61, true)), (193, (90, false)), (215, (91, false)), (9, (92, true)), (243, (80, false)), (8, (78, true)), (61, (6, false)), (24, (8, true)), (60, (47, false)), (14, (46, true)), (191, (88, false)), (12, (87, true))], 238),
  ([(88, false), (32, true), (42, true), (19, true), (110, true), (90, true), (3, true), (9, true)], [(191, (46, false)), (239, (79, false)), (279, (78, true)), (61, (6, false)), (280, (47, false)), (14, (45, true)), (121, (24, false)), (142, (30, false)), (13, (31, true)), (140, (43, false)), (2, (44, true)), (149, (97, false)), (186, (50, false)), (281, (7, false)), (24, (8, true)), (48, (5, false)), (28, (4, true)), (50, (25, false)), (3, (26, true)), (126, (98, false)), (4, (96, true)), (106, (18, false)), (31, (20, true)), (69, (11, false)), (33, (10, true)), (74, (49, false)), (27, (48, true))], 196),
  ([(79, true), (29, true), (85, true), (9, true), (19, true), (30, false), (90, true), (41, true), (3, true), (110, true)], [(142, (45, false)), (145, (63, false)), (256, (36, true)), (37, (0, false)), (279, (78, true)), (61, (6, false)), (238, (87, false)), (281, (7, false)), (24, (8, true)), (60, (47, false)), (14, (46, true)), (191, (88, false)), (12, (89, true)), (219, (65, false)), (19, (64, true)), (134, (28, false)), (35, (27, true)), (136, (84, false)), (25, (86, true)), (45, (2, false)), (10, (1, true)), (41, (55, false)), (158, (34, false)), (162, (35, false)), (30, (33, true)), (151, (39, false)), (23, (40, true)), (71, (10, false)), (33, (11, true)), (69, (20, false)), (31, (18, true)), (103, (21, false)), (113, (22, false)), (20, (23, true)), (117, (56, false)), (29, (54, true))], 154)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass28 : prefixOK db28 steps28 = true := by decide +kernel

private def db29 : List Clause := extend db28 steps28

private def steps29 : List Step := [
  ([(29, true), (85, true), (30, false), (3, true), (98, true)], [(139, (42, false)), (145, (63, false)), (148, (96, false)), (4, (97, true)), (107, (19, false)), (197, (49, false)), (330, (60, false)), (363, (43, false)), (2, (44, true)), (141, (32, false)), (186, (50, false)), (27, (48, true)), (73, (9, false)), (189, (62, false)), (36, (61, true)), (193, (90, false)), (215, (91, false)), (9, (92, true)), (246, (110, false)), (371, (41, false)), (372, (88, false)), (266, (34, false)), (373, (79, true)), (77, (10, false)), (33, (11, true)), (293, (86, false)), (25, (84, true)), (136, (27, false)), (35, (28, true)), (134, (64, false)), (19, (65, true)), (159, (35, false)), (30, (33, true))], 160),
  ([(43, false), (110, true), (9, true), (21, true), (41, true), (63, true)], [(131, (28, false)), (185, (49, false)), (188, (61, false)), (256, (36, true)), (166, (57, false)), (267, (13, false)), (330, (60, false)), (36, (62, true)), (81, (14, false)), (32, (12, true)), (88, (108, false)), (5, (109, true)), (99, (17, false)), (216, (92, false)), (245, (91, false)), (9, (90, true)), (193, (48, false)), (27, (50, true)), (75, (11, false)), (33, (10, true)), (71, (40, false)), (23, (39, true)), (77, (79, false)), (151, (33, false)), (181, (87, false)), (241, (78, false)), (8, (80, true)), (240, (89, false)), (12, (88, true)), (218, (64, false)), (19, (65, true)), (135, (29, false)), (35, (27, true)), (91, (15, false)), (0, (16, true)), (95, (58, false)), (1, (59, true)), (136, (84, false)), (159, (35, false)), (30, (34, true)), (161, (85, false)), (25, (86, true))], 213),
  ([(3, true), (30, false), (98, true)], [(139, (42, false)), (145, (63, false)), (256, (36, true)), (166, (57, false)), (330, (60, false)), (364, (18, true)), (67, (9, false)), (103, (21, false)), (369, (110, false)), (371, (41, false)), (375, (43, false)), (2, (44, true)), (132, (29, false)), (189, (62, false)), (36, (61, true)), (98, (16, false)), (374, (85, true)), (137, (28, false)), (35, (27, true)), (91, (15, false)), (0, (17, true)), (96, (59, false)), (1, (58, true))], 212),
  ([(27, false), (16, true), (86, true)], [(91, (15, false)), (0, (17, true)), (96, (59, false)), (136, (84, false)), (25, (85, true)), (212, (58, false)), (1, (57, true)), (166, (36, false))], 256)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass29 : prefixOK db29 steps29 = true := by decide +kernel

private def db30 : List Clause := extend db29 steps29

private def steps30 : List Step := [
  ([(41, true), (86, true), (63, true), (42, true), (88, true), (9, true), (21, true), (110, true)], [(266, (34, false)), (330, (60, false)), (375, (43, false)), (2, (44, true)), (132, (29, false)), (189, (62, false)), (36, (61, true)), (98, (16, false)), (377, (27, false)), (35, (28, true)), (134, (64, false)), (19, (65, true)), (137, (85, false)), (25, (84, true)), (159, (35, false)), (30, (33, true))], 160),
  ([(30, false), (98, true)], [(139, (42, false)), (142, (45, false)), (145, (63, false)), (148, (96, false)), (4, (97, true)), (107, (19, false)), (125, (25, false)), (364, (18, true)), (67, (9, false)), (103, (21, false)), (376, (3, true)), (46, (6, false)), (49, (24, false)), (3, (26, true)), (123, (47, false)), (14, (46, true)), (59, (7, false)), (24, (8, true)), (63, (80, false)), (66, (110, false)), (129, (107, false)), (191, (88, false)), (295, (86, false)), (378, (41, true)), (72, (11, false)), (33, (10, true)), (77, (79, false)), (8, (78, true)), (183, (89, false)), (12, (87, true))], 238),
  ([(63, true), (85, true), (65, true), (30, true), (35, true)], [(19, (64, true)), (134, (28, false)), (146, (31, false)), (13, (32, true)), (141, (44, false)), (144, (47, false)), (158, (34, false)), (30, (33, true)), (154, (54, false)), (160, (84, false)), (25, (86, true)), (45, (2, false)), (138, (29, false)), (35, (27, true)), (91, (15, false)), (130, (42, false)), (2, (43, true)), (185, (49, false)), (188, (61, false)), (213, (59, false)), (218, (88, false)), (256, (36, true)), (37, (0, false)), (10, (1, true)), (41, (55, false)), (29, (56, true)), (166, (57, false)), (1, (58, true)), (95, (16, false)), (0, (17, true)), (99, (62, false)), (36, (60, true)), (79, (12, false)), (178, (93, false)), (210, (95, false)), (26, (94, true)), (214, (90, false)), (227, (70, false)), (257, (52, true)), (200, (76, false)), (283, (75, false)), (34, (77, true)), (237, (107, false)), (291, (3, true)), (46, (6, false)), (49, (24, false)), (299, (9, true)), (73, (48, false)), (27, (50, true)), (76, (78, false)), (195, (92, false)), (9, (91, true)), (242, (79, false)), (8, (80, true)), (63, (8, false)), (24, (7, true)), (59, (46, false)), (14, (45, true)), (190, (87, false)), (12, (89, true))], 240),
  ([(41, false), (98, true)], [(72, (11, false)), (153, (35, false)), (183, (89, false)), (330, (60, false)), (364, (18, true)), (67, (9, false)), (33, (10, true)), (74, (49, false)), (103, (21, false)), (106, (96, false)), (4, (97, true)), (125, (25, false)), (149, (31, false)), (368, (85, false)), (379, (30, false)), (13, (32, true)), (141, (44, false)), (144, (47, false)), (147, (65, false)), (380, (63, true)), (217, (87, false)), (12, (88, true)), (191, (46, false)), (14, (45, true)), (58, (6, false)), (121, (24, false)), (3, (26, true)), (51, (5, false)), (333, (78, true)), (241, (90, false)), (356, (110, false)), (354, (62, false)), (36, (61, true)), (188, (43, false)), (2, (42, true)), (184, (48, false)), (27, (50, true)), (195, (92, false)), (9, (91, true))], 215)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass30 : prefixOK db30 steps30 = true := by decide +kernel

private def db31 : List Clause := extend db30 steps30

private def steps31 : List Step := [
  ([(88, false), (11, true), (98, true)], [(191, (46, false)), (330, (60, false)), (364, (18, true)), (67, (9, false)), (33, (10, true)), (74, (49, false)), (106, (96, false)), (4, (97, true)), (125, (25, false)), (149, (31, false)), (379, (30, false)), (13, (32, true)), (141, (44, false)), (144, (47, false)), (14, (45, true)), (58, (6, false)), (121, (24, false)), (3, (26, true)), (51, (5, false)), (333, (78, true)), (241, (90, false)), (356, (110, false)), (354, (62, false)), (36, (61, true)), (188, (43, false)), (2, (42, true)), (184, (48, false)), (27, (50, true)), (195, (92, false)), (9, (91, true))], 215),
  ([(50, false)], [(75, (11, false)), (195, (92, false)), (198, (98, false)), (257, (52, true)), (206, (103, false)), (330, (60, false)), (364, (18, true)), (67, (9, false)), (33, (10, true)), (71, (40, false)), (77, (79, false)), (106, (96, false)), (4, (97, true)), (125, (25, false)), (149, (31, false)), (379, (30, false)), (13, (32, true)), (144, (47, false)), (381, (41, false)), (23, (39, true)), (181, (87, false)), (382, (88, false)), (12, (89, true)), (240, (80, false)), (8, (78, true)), (61, (6, false)), (241, (90, false)), (9, (91, true)), (215, (61, false)), (36, (62, true)), (354, (110, true)), (66, (8, false)), (24, (7, true)), (47, (4, false)), (59, (46, false)), (14, (45, true)), (121, (24, false)), (3, (26, true)), (51, (5, false)), (28, (3, true)), (55, (102, false)), (16, (104, true))], 255),
  ([(98, true), (88, true)], [(257, (52, true)), (206, (103, false)), (330, (60, false)), (357, (18, true)), (67, (9, false)), (106, (96, false)), (4, (97, true)), (125, (25, false)), (149, (31, false)), (197, (49, false)), (379, (30, false)), (13, (32, true)), (141, (44, false)), (144, (47, false)), (381, (41, false)), (272, (80, false)), (383, (50, false)), (27, (48, true)), (184, (42, false)), (2, (43, true)), (188, (61, false)), (36, (62, true)), (193, (90, false)), (216, (92, false)), (9, (91, true)), (242, (79, false)), (8, (78, true)), (61, (6, false)), (354, (110, true)), (66, (8, false)), (24, (7, true)), (47, (4, false)), (59, (46, false)), (14, (45, true)), (121, (24, false)), (3, (26, true)), (51, (5, false)), (28, (3, true)), (55, (102, false)), (16, (104, true))], 255),
  ([(78, false), (92, true), (8, true), (88, true)], [(61, (6, false)), (24, (7, true)), (59, (46, false)), (238, (87, false)), (12, (89, true)), (192, (47, false)), (14, (45, true)), (121, (24, false)), (142, (30, false)), (241, (90, false)), (9, (91, true)), (194, (49, false)), (215, (61, false)), (257, (52, true)), (200, (76, false)), (203, (100, false)), (330, (60, false)), (36, (62, true)), (189, (44, false)), (332, (5, true)), (51, (26, false)), (3, (25, true)), (54, (77, false)), (34, (75, true)), (125, (97, false)), (128, (106, false)), (235, (105, false)), (11, (107, true)), (252, (101, false)), (15, (99, true)), (247, (96, false)), (4, (98, true)), (150, (32, false)), (13, (31, true)), (140, (43, false)), (2, (42, true)), (184, (48, false)), (27, (50, true))], 198)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass31 : prefixOK db31 steps31 = true := by decide +kernel

private def db32 : List Clause := extend db31 steps31

private def steps32 : List Step := [
  ([(91, false), (43, true)], [(194, (49, false)), (215, (61, false)), (242, (79, false)), (257, (52, true)), (206, (103, false)), (330, (60, false)), (36, (62, true)), (189, (44, false)), (2, (42, true)), (139, (30, false)), (184, (48, false)), (27, (50, true)), (75, (11, false)), (198, (98, false)), (364, (18, true)), (67, (9, false)), (33, (10, true)), (71, (40, false)), (106, (96, false)), (4, (97, true)), (125, (25, false)), (149, (31, false)), (13, (32, true)), (144, (47, false)), (381, (41, false)), (23, (39, true)), (181, (87, false)), (382, (88, false)), (12, (89, true)), (240, (80, false)), (8, (78, true)), (61, (6, false)), (241, (90, false)), (354, (110, true)), (66, (8, false)), (24, (7, true)), (47, (4, false)), (59, (46, false)), (14, (45, true)), (121, (24, false)), (3, (26, true)), (51, (5, false)), (28, (3, true)), (55, (102, false)), (16, (104, true))], 255),
  ([(34, true), (85, true), (56, true), (35, true)], [(30, (33, true)), (154, (54, false)), (29, (55, true)), (41, (1, false)), (160, (84, false)), (25, (86, true)), (45, (2, false)), (10, (0, true)), (37, (36, false))], 256),
  ([(80, false), (27, true), (88, true), (64, true), (10, true)], [(78, (11, false)), (33, (9, true)), (67, (18, false)), (70, (39, false)), (240, (89, false)), (12, (87, true)), (217, (63, false)), (19, (65, true)), (135, (29, false)), (35, (28, true)), (137, (85, false)), (159, (35, false)), (257, (52, true)), (203, (100, false)), (353, (98, true)), (108, (20, false)), (31, (19, true)), (104, (22, false)), (110, (106, false)), (249, (101, false)), (15, (99, true)), (250, (105, false)), (11, (107, true)), (231, (71, false)), (264, (56, false)), (387, (34, true)), (152, (40, false)), (23, (41, true)), (114, (23, false)), (20, (21, true)), (115, (54, false)), (29, (55, true))], 155),
  ([(41, false), (85, true), (10, true), (105, true), (20, true)], [(72, (11, false)), (33, (9, true)), (67, (18, false)), (31, (19, true)), (104, (22, false)), (110, (106, false)), (11, (107, true)), (114, (23, false)), (20, (21, true)), (115, (54, false)), (118, (69, false)), (153, (35, false)), (231, (71, false)), (22, (70, true)), (227, (94, false)), (256, (36, true)), (37, (0, false)), (178, (93, false)), (26, (95, true)), (210, (56, false)), (29, (55, true)), (41, (1, false)), (10, (2, true)), (45, (86, false)), (25, (84, true)), (155, (34, false)), (30, (33, true))], 160)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass32 : prefixOK db32 steps32 = true := by decide +kernel

private def db33 : List Clause := extend db32 steps32

private def steps33 : List Step := [
  ([(27, true), (10, true), (88, true), (64, true), (46, true), (8, true), (78, true)], [(256, (36, true)), (37, (0, false)), (178, (93, false)), (257, (52, true)), (203, (100, false)), (384, (98, true)), (108, (20, false)), (249, (101, false)), (15, (99, true)), (250, (105, false)), (388, (80, false)), (8, (79, true)), (62, (7, false)), (24, (6, true)), (58, (45, false)), (14, (47, true)), (192, (89, false)), (12, (87, true)), (181, (39, false)), (217, (63, false)), (19, (65, true)), (135, (29, false)), (35, (28, true)), (137, (85, false)), (159, (35, false)), (389, (41, false)), (23, (40, true)), (113, (22, false)), (152, (34, false)), (30, (33, true)), (154, (54, false)), (160, (84, false)), (25, (86, true)), (45, (2, false)), (10, (1, true)), (41, (55, false)), (29, (56, true)), (117, (23, false)), (20, (21, true)), (103, (18, false)), (31, (19, true)), (110, (106, false)), (11, (107, true)), (118, (69, false)), (210, (95, false)), (26, (94, true)), (227, (70, false)), (22, (71, true))], 231),
  ([(30, true), (8, true), (88, true), (92, true)], [(256, (36, true)), (37, (0, false)), (166, (57, false)), (178, (93, false)), (257, (52, true)), (203, (100, false)), (330, (60, false)), (383, (50, false)), (384, (98, true)), (108, (20, false)), (150, (32, false)), (13, (31, true)), (140, (43, false)), (143, (46, false)), (146, (64, false)), (249, (101, false)), (15, (99, true)), (250, (105, false)), (385, (78, false)), (386, (91, false)), (9, (90, true)), (193, (48, false)), (27, (49, true)), (74, (10, false)), (390, (27, true)), (91, (15, false)), (130, (42, false)), (2, (44, true)), (133, (63, false)), (19, (65, true)), (136, (84, false)), (159, (35, false)), (189, (62, false)), (36, (61, true)), (98, (16, false)), (0, (17, true)), (96, (59, false)), (1, (58, true)), (212, (85, false)), (25, (86, true)), (45, (2, false)), (10, (1, true)), (41, (55, false)), (219, (89, false)), (12, (87, true)), (181, (39, false)), (389, (41, false)), (23, (40, true)), (113, (22, false)), (152, (34, false)), (30, (33, true)), (154, (54, false)), (29, (56, true)), (117, (23, false)), (20, (21, true)), (103, (18, false)), (31, (19, true)), (110, (106, false)), (11, (107, true)), (118, (69, false)), (210, (95, false)), (26, (94, true)), (227, (70, false)), (22, (71, true))], 231),
  ([(56, false), (34, true), (105, true), (92, true), (63, true), (20, true)], [(42, (2, false)), (117, (23, false)), (156, (35, false)), (30, (33, true)), (151, (39, false)), (160, (84, false)), (210, (95, false)), (256, (36, true)), (37, (0, false)), (10, (1, true)), (44, (85, false)), (25, (86, true)), (138, (29, false)), (166, (57, false)), (178, (93, false)), (26, (94, true)), (213, (59, false)), (1, (58, true)), (95, (16, false)), (227, (70, false)), (336, (43, false)), (383, (50, false)), (386, (91, false)), (9, (90, true)), (193, (48, false)), (27, (49, true)), (74, (10, false)), (389, (41, false)), (23, (40, true)), (113, (22, false)), (20, (21, true)), (103, (18, false)), (31, (19, true)), (110, (106, false)), (11, (107, true)), (118, (69, false)), (22, (71, true))], 231),
  ([(44, false), (28, true), (86, true)], [(132, (29, false)), (35, (27, true)), (91, (15, false)), (130, (42, false)), (133, (63, false)), (136, (84, false)), (25, (85, true)), (44, (1, false)), (161, (34, false)), (186, (50, false)), (189, (62, false)), (212, (58, false)), (256, (36, true)), (37, (0, false)), (10, (2, true)), (42, (56, false)), (166, (57, false)), (1, (59, true)), (96, (17, false)), (0, (16, true)), (98, (61, false)), (36, (60, true)), (79, (12, false)), (101, (73, false)), (169, (66, false)), (172, (72, false)), (21, (74, true)), (87, (14, false)), (32, (13, true)), (83, (67, false)), (17, (68, true)), (89, (109, false)), (175, (81, false)), (214, (90, false)), (222, (104, false)), (257, (52, true)), (200, (76, false)), (206, (103, false)), (16, (102, true)), (55, (3, false)), (253, (108, false)), (5, (110, true)), (66, (8, false)), (246, (92, false)), (9, (91, true)), (194, (49, false)), (27, (48, true)), (73, (9, false)), (242, (79, false)), (283, (75, false)), (34, (77, true)), (54, (5, false)), (28, (4, true)), (47, (7, false)), (24, (6, true)), (61, (78, false)), (8, (80, true)), (78, (11, false)), (33, (10, true)), (71, (40, false)), (234, (83, false)), (6, (82, true)), (224, (70, false)), (240, (89, false)), (284, (41, false)), (23, (39, true)), (151, (33, false)), (30, (35, true)), (159, (65, false)), (19, (64, true)), (181, (87, false)), (12, (88, true))], 218)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass33 : prefixOK db33 steps33 = true := by decide +kernel

private def db34 : List Clause := extend db33 steps33

private def steps34 : List Step := [
  ([(28, false), (34, true), (56, true), (63, true)], [(134, (64, false)), (19, (65, true)), (137, (85, false)), (159, (35, false)), (30, (33, true)), (154, (54, false)), (29, (55, true)), (41, (1, false)), (160, (84, false)), (25, (86, true)), (45, (2, false)), (10, (0, true)), (37, (36, false))], 256),
  ([(34, true), (92, true), (88, true), (78, true), (42, true), (63, true)], [(257, (52, true)), (203, (100, false)), (383, (50, false)), (384, (98, true)), (108, (20, false)), (249, (101, false)), (15, (99, true)), (250, (105, false)), (392, (56, false)), (273, (86, false)), (394, (28, false)), (393, (44, false)), (2, (43, true)), (185, (49, false)), (27, (48, true)), (73, (9, false)), (193, (90, false)), (9, (91, true)), (242, (79, false)), (8, (80, true)), (78, (11, false)), (33, (10, true)), (68, (19, false)), (31, (18, true)), (71, (40, false)), (103, (21, false)), (240, (89, false)), (12, (87, true)), (181, (39, false)), (23, (41, true)), (114, (23, false)), (20, (22, true)), (116, (55, false)), (29, (54, true)), (153, (35, false)), (30, (33, true))], 154),
  ([(110, false), (88, true)], [(66, (8, false)), (246, (92, false)), (256, (36, true)), (178, (93, false)), (257, (52, true)), (203, (100, false)), (330, (60, false)), (383, (50, false)), (384, (98, true)), (108, (20, false)), (249, (101, false)), (15, (99, true)), (250, (105, false)), (385, (78, false)), (391, (30, true)), (139, (42, false)), (145, (63, false)), (395, (34, true)), (152, (40, false)), (155, (55, false)), (158, (64, false)), (19, (65, true)), (135, (29, false)), (161, (85, false)), (219, (89, false)), (12, (87, true)), (181, (39, false)), (23, (41, true)), (72, (11, false)), (114, (23, false)), (363, (43, false)), (2, (44, true)), (189, (62, false)), (36, (61, true)), (215, (91, false)), (9, (90, true)), (193, (48, false)), (27, (49, true)), (74, (10, false)), (33, (9, true)), (67, (18, false)), (31, (19, true)), (104, (22, false)), (20, (21, true)), (110, (106, false)), (11, (107, true)), (115, (54, false)), (29, (56, true)), (118, (69, false)), (210, (95, false)), (26, (94, true)), (227, (70, false)), (22, (71, true))], 231),
  ([(85, true), (78, true), (63, true), (41, false), (105, true), (20, true)], [(153, (35, false)), (370, (29, false)), (363, (43, false)), (381, (98, true)), (198, (50, false)), (386, (91, false)), (389, (10, true)), (74, (49, false)), (27, (48, true)), (77, (79, false)), (8, (80, true)), (193, (90, false)), (9, (92, true))], 243)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass34 : prefixOK db34 steps34 = true := by decide +kernel

private def db35 : List Clause := extend db34 steps34

private def steps35 : List Step := [
  ([(41, false), (88, true)], [(72, (11, false)), (114, (23, false)), (153, (35, false)), (183, (89, false)), (12, (87, true)), (217, (63, false)), (238, (78, false)), (256, (36, true)), (37, (0, false)), (257, (52, true)), (203, (100, false)), (381, (98, true)), (108, (20, false)), (150, (32, false)), (198, (50, false)), (249, (101, false)), (15, (99, true)), (250, (105, false)), (397, (85, true)), (44, (1, false)), (10, (2, true)), (42, (56, false)), (45, (86, false)), (137, (28, false)), (161, (34, false)), (30, (33, true)), (154, (54, false)), (29, (55, true)), (116, (22, false)), (20, (21, true)), (103, (18, false)), (31, (19, true)), (68, (10, false)), (33, (9, true)), (73, (48, false)), (27, (49, true)), (185, (43, false)), (393, (44, false)), (2, (42, true)), (130, (27, false)), (35, (29, true)), (135, (65, false)), (19, (64, true)), (139, (30, false)), (13, (31, true))], 146),
  ([(56, false), (63, true), (88, true)], [(117, (23, false)), (156, (35, false)), (210, (95, false)), (256, (36, true)), (178, (93, false)), (26, (94, true)), (227, (70, false)), (257, (52, true)), (203, (100, false)), (384, (98, true)), (108, (20, false)), (249, (101, false)), (15, (99, true)), (250, (105, false)), (398, (41, false)), (266, (34, false)), (30, (33, true)), (151, (39, false)), (23, (40, true)), (113, (22, false)), (20, (21, true)), (103, (18, false)), (31, (19, true)), (110, (106, false)), (11, (107, true)), (118, (69, false)), (22, (71, true))], 231),
  ([(63, true), (43, true), (88, true)], [(384, (98, true)), (150, (32, false)), (398, (41, false)), (266, (34, false)), (399, (56, false)), (273, (86, false)), (394, (28, false)), (393, (44, false)), (2, (42, true)), (130, (27, false)), (35, (29, true)), (135, (65, false)), (19, (64, true)), (139, (30, false)), (13, (31, true))], 146),
  ([(63, false), (88, true)], [(145, (30, false)), (217, (87, false)), (12, (89, true)), (192, (47, false)), (240, (80, false)), (257, (52, true)), (200, (76, false)), (203, (100, false)), (206, (103, false)), (330, (60, false)), (383, (50, false)), (384, (98, true)), (126, (26, false)), (150, (32, false)), (13, (31, true)), (140, (43, false)), (143, (46, false)), (14, (45, true)), (58, (6, false)), (121, (24, false)), (3, (25, true)), (50, (4, false)), (128, (106, false)), (249, (101, false)), (15, (99, true)), (250, (105, false)), (11, (107, true)), (237, (77, false)), (34, (75, true)), (52, (3, false)), (28, (5, true)), (48, (8, false)), (24, (7, true)), (57, (104, false)), (16, (102, true)), (62, (79, false)), (8, (78, true)), (65, (109, false)), (241, (90, false)), (253, (108, false)), (5, (110, true)), (246, (92, false)), (9, (91, true)), (194, (49, false)), (27, (48, true)), (184, (42, false)), (2, (44, true)), (189, (62, false)), (36, (61, true))], 215)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass35 : prefixOK db35 steps35 = true := by decide +kernel

private def db36 : List Clause := extend db35 steps35

private def steps36 : List Step := [
  ([(88, true)], [(330, (60, false)), (383, (50, false)), (396, (110, false)), (267, (13, false)), (401, (63, false)), (400, (43, true)), (185, (49, false)), (27, (48, true)), (188, (61, false)), (36, (62, true)), (81, (14, false)), (32, (12, true)), (88, (108, false)), (5, (109, true)), (193, (90, false)), (216, (92, false)), (9, (91, true))], 245),
  ([(43, false), (63, true)], [(131, (28, false)), (140, (31, false)), (185, (49, false)), (188, (61, false)), (256, (36, true)), (37, (0, false)), (166, (57, false)), (178, (93, false)), (330, (60, false)), (36, (62, true)), (99, (17, false)), (383, (50, false)), (27, (48, true)), (73, (9, false)), (193, (90, false)), (196, (96, false)), (354, (110, true)), (396, (88, true)), (182, (40, false)), (191, (46, false)), (218, (64, false)), (19, (65, true)), (135, (29, false)), (35, (27, true)), (91, (15, false)), (0, (16, true)), (95, (58, false)), (1, (59, true)), (136, (84, false)), (147, (32, false)), (13, (30, true)), (142, (45, false)), (14, (47, true)), (123, (26, false)), (159, (35, false)), (213, (86, false)), (25, (85, true)), (44, (1, false)), (10, (2, true)), (42, (56, false)), (161, (34, false)), (30, (33, true)), (151, (39, false)), (23, (41, true)), (72, (11, false)), (33, (10, true)), (68, (19, false)), (114, (23, false)), (154, (54, false)), (29, (55, true)), (116, (22, false)), (20, (21, true)), (103, (18, false)), (31, (20, true)), (108, (98, false)), (4, (97, true)), (111, (107, false)), (118, (69, false)), (125, (25, false)), (3, (24, true)), (127, (105, false)), (11, (106, true)), (209, (94, false)), (26, (95, true)), (228, (71, false)), (22, (70, true))], 230),
  ([(49, true), (96, true), (63, true), (11, true)], [(256, (36, true)), (37, (0, false)), (166, (57, false)), (178, (93, false)), (330, (60, false)), (383, (50, false)), (27, (48, true)), (73, (9, false)), (33, (10, true)), (68, (19, false)), (71, (40, false)), (77, (79, false)), (184, (42, false)), (193, (90, false)), (402, (88, true)), (191, (46, false)), (218, (64, false)), (19, (65, true)), (135, (29, false)), (147, (32, false)), (159, (35, false)), (313, (3, false)), (282, (110, true)), (246, (92, false)), (9, (91, true)), (215, (61, false)), (36, (62, true)), (99, (17, false)), (189, (44, false)), (2, (43, true)), (131, (28, false)), (35, (27, true)), (91, (15, false)), (0, (16, true)), (95, (58, false)), (1, (59, true)), (136, (84, false)), (140, (31, false)), (13, (30, true)), (142, (45, false)), (14, (47, true)), (123, (26, false)), (213, (86, false)), (25, (85, true)), (44, (1, false)), (10, (2, true)), (42, (56, false)), (161, (34, false)), (30, (33, true)), (151, (39, false)), (23, (41, true)), (114, (23, false)), (154, (54, false)), (29, (55, true)), (116, (22, false)), (20, (21, true)), (103, (18, false)), (31, (20, true)), (108, (98, false)), (4, (97, true)), (111, (107, false)), (118, (69, false)), (125, (25, false)), (3, (24, true)), (127, (105, false)), (11, (106, true)), (209, (94, false)), (26, (95, true)), (228, (71, false)), (22, (70, true))], 230),
  ([(41, false), (63, true)], [(72, (11, false)), (114, (23, false)), (153, (35, false)), (256, (36, true)), (37, (0, false)), (166, (57, false)), (178, (93, false)), (257, (52, true)), (203, (100, false)), (330, (60, false)), (381, (98, true)), (108, (20, false)), (249, (101, false)), (15, (99, true)), (247, (96, false)), (250, (105, false)), (398, (88, true)), (218, (64, false)), (19, (65, true)), (135, (29, false)), (403, (43, false)), (404, (49, true)), (74, (10, false)), (33, (9, true)), (67, (18, false)), (31, (19, true)), (104, (22, false)), (20, (21, true)), (110, (106, false)), (11, (107, true)), (115, (54, false)), (118, (69, false)), (231, (71, false)), (22, (70, true)), (227, (94, false)), (26, (95, true)), (210, (56, false)), (29, (55, true)), (41, (1, false)), (10, (2, true)), (45, (86, false)), (155, (34, false)), (30, (33, true)), (160, (84, false)), (25, (85, true)), (137, (28, false)), (35, (27, true)), (91, (15, false)), (130, (42, false)), (2, (44, true)), (189, (62, false)), (36, (61, true)), (98, (16, false)), (0, (17, true)), (96, (59, false)), (1, (58, true))], 212)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass36 : prefixOK db36 steps36 = true := by decide +kernel

private def db37 : List Clause := extend db36 steps36

private def steps37 : List Step := [
  ([(98, false), (110, true), (6, true)], [(126, (26, false)), (249, (101, false)), (257, (52, true)), (200, (76, false)), (203, (100, false)), (15, (99, true)), (206, (103, false)), (250, (105, false)), (402, (88, true)), (191, (46, false)), (268, (4, false)), (307, (24, false)), (3, (25, true)), (128, (106, false)), (11, (107, true)), (237, (77, false)), (34, (75, true)), (52, (3, false)), (28, (5, true)), (48, (8, false)), (24, (7, true)), (57, (104, false)), (16, (102, true)), (65, (109, false)), (5, (108, true))], 253),
  ([(49, false), (9, true)], [(74, (10, false)), (33, (11, true)), (69, (20, false)), (72, (41, false)), (78, (80, false)), (194, (91, false)), (197, (97, false)), (256, (36, true)), (175, (81, false)), (257, (52, true)), (200, (76, false)), (203, (100, false)), (402, (88, true)), (182, (40, false)), (23, (39, true)), (112, (21, false)), (239, (79, false)), (8, (78, true)), (61, (6, false)), (241, (90, false)), (9, (92, true)), (246, (110, false)), (406, (98, false)), (4, (96, true)), (106, (18, false)), (31, (19, true)), (104, (22, false)), (20, (23, true)), (110, (106, false)), (120, (71, false)), (247, (99, false)), (15, (101, true)), (252, (107, false)), (11, (105, true)), (229, (69, false)), (22, (70, true)), (224, (82, false)), (6, (83, true)), (234, (77, false)), (34, (75, true))], 235),
  ([(63, true)], [(257, (52, true)), (206, (103, false)), (383, (50, false)), (402, (88, true)), (182, (40, false)), (191, (46, false)), (218, (64, false)), (19, (65, true)), (147, (32, false)), (239, (79, false)), (403, (43, false)), (386, (91, false)), (405, (41, false)), (23, (39, true)), (70, (9, false)), (407, (49, false)), (27, (48, true)), (184, (42, false)), (193, (90, false)), (9, (92, true)), (196, (96, false)), (243, (80, false)), (8, (78, true)), (61, (6, false)), (246, (110, false)), (307, (24, false)), (313, (3, false)), (280, (47, false)), (14, (45, true)), (142, (30, false)), (13, (31, true)), (149, (97, false)), (4, (98, true)), (126, (26, false)), (3, (25, true)), (50, (4, false)), (28, (5, true)), (48, (8, false)), (24, (7, true)), (57, (104, false)), (16, (102, true)), (65, (109, false)), (5, (108, true))], 253),
  ([(110, true), (49, true)], [(256, (36, true)), (175, (81, false)), (257, (52, true)), (200, (76, false)), (330, (60, false)), (383, (50, false)), (27, (48, true)), (73, (9, false)), (184, (42, false)), (193, (90, false)), (196, (96, false)), (354, (62, false)), (36, (61, true)), (188, (43, false)), (2, (44, true)), (141, (32, false)), (215, (91, false)), (9, (92, true)), (243, (80, false)), (402, (88, true)), (182, (40, false)), (191, (46, false)), (239, (79, false)), (8, (78, true)), (61, (6, false)), (307, (24, false)), (314, (3, true)), (52, (75, false)), (34, (77, true)), (234, (83, false)), (6, (82, true)), (224, (70, false)), (237, (107, false)), (298, (19, true)), (68, (10, false)), (33, (11, true)), (72, (41, false)), (23, (39, true)), (104, (22, false)), (110, (106, false)), (11, (105, true)), (112, (21, false)), (20, (23, true)), (120, (71, false)), (22, (69, true))], 229)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass37 : prefixOK db37 steps37 = true := by decide +kernel

private def db38 : List Clause := extend db37 steps37

private def steps38 : List Step := [
  ([(49, true)], [(257, (52, true)), (206, (103, false)), (330, (60, false)), (383, (50, false)), (27, (48, true)), (184, (42, false)), (193, (90, false)), (196, (96, false)), (402, (88, true)), (191, (46, false)), (408, (63, true)), (145, (30, false)), (409, (110, true)), (66, (8, false)), (246, (92, false)), (9, (91, true)), (215, (61, false)), (36, (62, true)), (189, (44, false)), (2, (43, true)), (140, (31, false)), (13, (32, true)), (144, (47, false)), (14, (45, true)), (58, (6, false)), (24, (7, true)), (47, (4, false)), (121, (24, false)), (150, (98, false)), (4, (97, true)), (125, (25, false)), (3, (26, true)), (51, (5, false)), (28, (3, true)), (55, (102, false)), (16, (104, true))], 255),
  ([], [(256, (36, true)), (178, (93, false)), (257, (52, true)), (203, (100, false)), (402, (88, true)), (182, (40, false)), (408, (63, true)), (157, (33, false)), (410, (49, true)), (407, (9, true)), (67, (18, false)), (70, (39, false)), (23, (41, true)), (114, (23, false)), (153, (35, false)), (30, (34, true)), (155, (55, false)), (364, (98, true)), (108, (20, false)), (31, (19, true)), (104, (22, false)), (20, (21, true)), (110, (106, false)), (115, (54, false)), (29, (56, true)), (118, (69, false)), (210, (95, false)), (26, (94, true)), (227, (70, false)), (22, (71, true)), (231, (107, false)), (11, (105, true)), (249, (101, false)), (15, (99, true))], 250)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass38 : check db38 steps38 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27770

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27770 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 12), (0, 18), (0, 28), (1, 2), (1, 8), (1, 25), (1, 34), (2, 15), (2, 26), (2, 36), (3, 6), (3, 13), (3, 16), (3, 26), (4, 20), (4, 22), (4, 24), (4, 36), (5, 9), (5, 19), (5, 20), (5, 24), (6, 7), (6, 32), (6, 35), (7, 13), (7, 18), (7, 23), (8, 15), (8, 32), (8, 35), (9, 14), (9, 21), (9, 28), (10, 14), (10, 15), (10, 21), (10, 32), (11, 13), (11, 18), (11, 21), (11, 28), (12, 17), (12, 19), (12, 22), (12, 24), (12, 27), (12, 31), (13, 29), (14, 16), (14, 20), (15, 29), (16, 30), (16, 32), (17, 25), (17, 33), (17, 34), (18, 31), (19, 28), (20, 30), (21, 29), (22, 34), (23, 27), (23, 31), (23, 35), (25, 27), (25, 35), (26, 29), (26, 30), (30, 36), (32, 33), (33, 35), (34, 36)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27770.not_colorable [5, 19, 14, 8, 32, 36, 27, 12, 26, 30, 0, 35, 29, 10, 15, 33, 34, 22, 17, 21, 7, 24, 23, 13, 2, 28, 31, 16, 1, 18, 11, 6, 4, 3, 25, 9, 20] _ (12, 17) (by decide) PEqualNP.Outside.L_lib_27770.db0 (PEqualNP.Outside.L_lib_27770.steps0 ++ (PEqualNP.Outside.L_lib_27770.steps1 ++ (PEqualNP.Outside.L_lib_27770.steps2 ++ (PEqualNP.Outside.L_lib_27770.steps3 ++ (PEqualNP.Outside.L_lib_27770.steps4 ++ (PEqualNP.Outside.L_lib_27770.steps5 ++ (PEqualNP.Outside.L_lib_27770.steps6 ++ (PEqualNP.Outside.L_lib_27770.steps7 ++ (PEqualNP.Outside.L_lib_27770.steps8 ++ (PEqualNP.Outside.L_lib_27770.steps9 ++ (PEqualNP.Outside.L_lib_27770.steps10 ++ (PEqualNP.Outside.L_lib_27770.steps11 ++ (PEqualNP.Outside.L_lib_27770.steps12 ++ (PEqualNP.Outside.L_lib_27770.steps13 ++ (PEqualNP.Outside.L_lib_27770.steps14 ++ (PEqualNP.Outside.L_lib_27770.steps15 ++ (PEqualNP.Outside.L_lib_27770.steps16 ++ (PEqualNP.Outside.L_lib_27770.steps17 ++ (PEqualNP.Outside.L_lib_27770.steps18 ++ (PEqualNP.Outside.L_lib_27770.steps19 ++ (PEqualNP.Outside.L_lib_27770.steps20 ++ (PEqualNP.Outside.L_lib_27770.steps21 ++ (PEqualNP.Outside.L_lib_27770.steps22 ++ (PEqualNP.Outside.L_lib_27770.steps23 ++ (PEqualNP.Outside.L_lib_27770.steps24 ++ (PEqualNP.Outside.L_lib_27770.steps25 ++ (PEqualNP.Outside.L_lib_27770.steps26 ++ (PEqualNP.Outside.L_lib_27770.steps27 ++ (PEqualNP.Outside.L_lib_27770.steps28 ++ (PEqualNP.Outside.L_lib_27770.steps29 ++ (PEqualNP.Outside.L_lib_27770.steps30 ++ (PEqualNP.Outside.L_lib_27770.steps31 ++ (PEqualNP.Outside.L_lib_27770.steps32 ++ (PEqualNP.Outside.L_lib_27770.steps33 ++ (PEqualNP.Outside.L_lib_27770.steps34 ++ (PEqualNP.Outside.L_lib_27770.steps35 ++ (PEqualNP.Outside.L_lib_27770.steps36 ++ (PEqualNP.Outside.L_lib_27770.steps37 ++ PEqualNP.Outside.L_lib_27770.steps38)))))))))))))))))))))))))))))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass0 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass1 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass2 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass3 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass4 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass5 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass6 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass7 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass8 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass9 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass10 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass11 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass12 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass13 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass14 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass15 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass16 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass17 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass18 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass19 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass20 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass21 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass22 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass23 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass24 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass25 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass26 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass27 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass28 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass29 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass30 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass31 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass32 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass33 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass34 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass35 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass36 ?_
  refine PEqualNP.Outside.L_lib_27770.append_checked _ _ _ PEqualNP.Outside.L_lib_27770.pass37 ?_
  exact PEqualNP.Outside.L_lib_27770.pass38
