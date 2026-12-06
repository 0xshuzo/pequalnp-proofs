import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27440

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

private theorem not_colorable (vertices : List ℕ) (edges : List (ℕ × ℕ))
    (db : List Clause) (steps : List Step) (hdb : db = encode vertices edges)
    (hcheck : check db steps = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ edges, col e.1 ≠ col e.2 := by
  rintro ⟨col, proper⟩
  exact check_sound steps db (hdb ▸ encode_sat vertices edges col proper) hcheck

private def db0 : List Clause := [
  [(0, true), (1, true), (2, true)],
  [(3, true), (4, true), (5, true)],
  [(6, true), (7, true), (8, true)],
  [(9, true), (10, true), (11, true)],
  [(12, true), (13, true), (14, true)],
  [(15, true), (16, true), (17, true)],
  [(18, true), (19, true), (20, true)],
  [(21, true), (22, true), (23, true)],
  [(24, true), (25, true), (26, true)],
  [(27, true), (28, true), (29, true)],
  [(30, true), (31, true), (32, true)],
  [(33, true), (34, true), (35, true)],
  [(36, true), (37, true), (38, true)],
  [(39, true), (40, true), (41, true)],
  [(42, true), (43, true), (44, true)],
  [(45, true), (46, true), (47, true)],
  [(48, true), (49, true), (50, true)],
  [(51, true), (52, true), (53, true)],
  [(54, true), (55, true), (56, true)],
  [(57, true), (58, true), (59, true)],
  [(60, true), (61, true), (62, true)],
  [(63, true), (64, true), (65, true)],
  [(66, true), (67, true), (68, true)],
  [(69, true), (70, true), (71, true)],
  [(72, true), (73, true), (74, true)],
  [(75, true), (76, true), (77, true)],
  [(78, true), (79, true), (80, true)],
  [(81, true), (82, true), (83, true)],
  [(84, true), (85, true), (86, true)],
  [(87, true), (88, true), (89, true)],
  [(90, true), (91, true), (92, true)],
  [(93, true), (94, true), (95, true)],
  [(96, true), (97, true), (98, true)],
  [(99, true), (100, true), (101, true)],
  [(102, true), (103, true), (104, true)],
  [(105, true), (106, true), (107, true)],
  [(108, true), (109, true), (110, true)],
  [(0, false), (27, false)],
  [(1, false), (28, false)],
  [(2, false), (29, false)],
  [(0, false), (84, false)],
  [(1, false), (85, false)],
  [(2, false), (86, false)],
  [(0, false), (105, false)],
  [(1, false), (106, false)],
  [(2, false), (107, false)],
  [(3, false), (27, false)],
  [(4, false), (28, false)],
  [(5, false), (29, false)],
  [(3, false), (81, false)],
  [(4, false), (82, false)],
  [(5, false), (83, false)],
  [(3, false), (99, false)],
  [(4, false), (100, false)],
  [(5, false), (101, false)],
  [(6, false), (69, false)],
  [(7, false), (70, false)],
  [(8, false), (71, false)],
  [(6, false), (72, false)],
  [(7, false), (73, false)],
  [(8, false), (74, false)],
  [(6, false), (81, false)],
  [(7, false), (82, false)],
  [(8, false), (83, false)],
  [(6, false), (93, false)],
  [(7, false), (94, false)],
  [(8, false), (95, false)],
  [(9, false), (48, false)],
  [(10, false), (49, false)],
  [(11, false), (50, false)],
  [(9, false), (87, false)],
  [(10, false), (88, false)],
  [(11, false), (89, false)],
  [(9, false), (105, false)],
  [(10, false), (106, false)],
  [(11, false), (107, false)],
  [(9, false), (108, false)],
  [(10, false), (109, false)],
  [(11, false), (110, false)],
  [(12, false), (18, false)],
  [(13, false), (19, false)],
  [(14, false), (20, false)],
  [(12, false), (33, false)],
  [(13, false), (34, false)],
  [(14, false), (35, false)],
  [(12, false), (42, false)],
  [(13, false), (43, false)],
  [(14, false), (44, false)],
  [(12, false), (60, false)],
  [(13, false), (61, false)],
  [(14, false), (62, false)],
  [(15, false), (30, false)],
  [(16, false), (31, false)],
  [(17, false), (32, false)],
  [(15, false), (36, false)],
  [(16, false), (37, false)],
  [(17, false), (38, false)],
  [(15, false), (45, false)],
  [(16, false), (46, false)],
  [(17, false), (47, false)],
  [(15, false), (84, false)],
  [(16, false), (85, false)],
  [(17, false), (86, false)],
  [(18, false), (63, false)],
  [(19, false), (64, false)],
  [(20, false), (65, false)],
  [(18, false), (90, false)],
  [(19, false), (91, false)],
  [(20, false), (92, false)],
  [(21, false), (27, false)],
  [(22, false), (28, false)],
  [(23, false), (29, false)],
  [(21, false), (69, false)],
  [(22, false), (70, false)],
  [(23, false), (71, false)],
  [(21, false), (81, false)],
  [(22, false), (82, false)],
  [(23, false), (83, false)],
  [(24, false), (72, false)],
  [(25, false), (73, false)],
  [(26, false), (74, false)],
  [(24, false), (75, false)],
  [(25, false), (76, false)],
  [(26, false), (77, false)],
  [(24, false), (81, false)],
  [(25, false), (82, false)],
  [(26, false), (83, false)],
  [(24, false), (99, false)],
  [(25, false), (100, false)],
  [(26, false), (101, false)],
  [(27, false), (30, false)],
  [(28, false), (31, false)],
  [(29, false), (32, false)],
  [(27, false), (36, false)],
  [(28, false), (37, false)],
  [(29, false), (38, false)],
  [(27, false), (48, false)],
  [(28, false), (49, false)],
  [(29, false), (50, false)],
  [(27, false), (66, false)],
  [(28, false), (67, false)],
  [(29, false), (68, false)],
  [(27, false), (72, false)],
  [(28, false), (73, false)],
  [(29, false), (74, false)],
  [(27, false), (75, false)],
  [(28, false), (76, false)],
  [(29, false), (77, false)],
  [(27, false), (87, false)],
  [(28, false), (88, false)],
  [(29, false), (89, false)],
  [(27, false), (93, false)],
  [(28, false), (94, false)],
  [(29, false), (95, false)],
  [(27, false), (96, false)],
  [(28, false), (97, false)],
  [(29, false), (98, false)],
  [(27, false), (102, false)],
  [(28, false), (103, false)],
  [(29, false), (104, false)],
  [(30, false), (69, false)],
  [(31, false), (70, false)],
  [(32, false), (71, false)],
  [(33, false), (39, false)],
  [(34, false), (40, false)],
  [(35, false), (41, false)],
  [(33, false), (63, false)],
  [(34, false), (64, false)],
  [(35, false), (65, false)],
  [(33, false), (78, false)],
  [(34, false), (79, false)],
  [(35, false), (80, false)],
  [(36, false), (54, false)],
  [(37, false), (55, false)],
  [(38, false), (56, false)],
  [(39, false), (42, false)],
  [(40, false), (43, false)],
  [(41, false), (44, false)],
  [(39, false), (90, false)],
  [(40, false), (91, false)],
  [(41, false), (92, false)],
  [(42, false), (57, false)],
  [(43, false), (58, false)],
  [(44, false), (59, false)],
  [(42, false), (96, false)],
  [(43, false), (97, false)],
  [(44, false), (98, false)],
  [(45, false), (66, false)],
  [(46, false), (67, false)],
  [(47, false), (68, false)],
  [(45, false), (69, false)],
  [(46, false), (70, false)],
  [(47, false), (71, false)],
  [(45, false), (93, false)],
  [(46, false), (94, false)],
  [(47, false), (95, false)],
  [(48, false), (51, false)],
  [(49, false), (52, false)],
  [(50, false), (53, false)],
  [(51, false), (75, false)],
  [(52, false), (76, false)],
  [(53, false), (77, false)],
  [(51, false), (99, false)],
  [(52, false), (100, false)],
  [(53, false), (101, false)],
  [(51, false), (108, false)],
  [(52, false), (109, false)],
  [(53, false), (110, false)],
  [(54, false), (84, false)],
  [(55, false), (85, false)],
  [(56, false), (86, false)],
  [(54, false), (87, false)],
  [(55, false), (88, false)],
  [(56, false), (89, false)],
  [(54, false), (105, false)],
  [(55, false), (106, false)],
  [(56, false), (107, false)],
  [(57, false), (60, false)],
  [(58, false), (61, false)],
  [(59, false), (62, false)],
  [(57, false), (63, false)],
  [(58, false), (64, false)],
  [(59, false), (65, false)],
  [(57, false), (78, false)],
  [(58, false), (79, false)],
  [(59, false), (80, false)],
  [(60, false), (90, false)],
  [(61, false), (91, false)],
  [(62, false), (92, false)],
  [(63, false), (96, false)],
  [(64, false), (97, false)],
  [(65, false), (98, false)],
  [(66, false), (84, false)],
  [(67, false), (85, false)],
  [(68, false), (86, false)],
  [(78, false), (90, false)],
  [(79, false), (91, false)],
  [(80, false), (92, false)],
  [(90, false), (105, false)],
  [(91, false), (106, false)],
  [(92, false), (107, false)],
  [(90, false), (108, false)],
  [(91, false), (109, false)],
  [(92, false), (110, false)],
  [(99, false), (102, false)],
  [(100, false), (103, false)],
  [(101, false), (104, false)],
  [(102, false), (108, false)],
  [(103, false), (109, false)],
  [(104, false), (110, false)]
]

private def steps0 : List Step := [
  ([(70, false), (6, true), (23, true), (82, true)], [(56, (7, false)), (2, (8, true)), (57, (71, false)), (60, (74, false)), (63, (83, false)), (27, (81, true)), (49, (3, false)), (66, (95, false)), (113, (22, false)), (7, (21, true)), (109, (27, false)), (112, (69, false))], 115),
  ([(46, false), (38, true), (54, true), (85, true), (68, true)], [(98, (16, false)), (188, (67, false)), (22, (66, true)), (139, (27, false)), (187, (45, false)), (191, (70, false)), (194, (94, false)), (232, (84, false)), (28, (86, true)), (42, (2, false)), (102, (17, false)), (5, (15, true)), (91, (30, false)), (94, (36, false)), (12, (37, true)), (134, (28, false)), (9, (29, true)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (10, (31, true)), (138, (50, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (153, (95, false)), (31, (93, true)), (64, (6, false)), (156, (98, false)), (159, (104, false)), (173, (55, false)), (18, (56, true))], 210),
  ([(6, false), (82, true), (24, true), (74, true)], [(55, (69, false)), (58, (72, false)), (24, (73, true)), (59, (7, false)), (61, (81, false)), (27, (83, true)), (51, (5, false)), (63, (8, false)), (64, (93, false)), (117, (23, false)), (119, (25, false)), (8, (26, true)), (123, (77, false))], 126),
  ([(15, false), (85, true), (54, true), (38, true)], [(91, (30, false)), (94, (36, false)), (12, (37, true)), (95, (16, false)), (97, (45, false)), (100, (84, false)), (28, (86, true)), (42, (2, false)), (102, (17, false)), (134, (28, false)), (173, (55, false)), (18, (56, true))], 210)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(71, false), (95, true), (46, true), (6, true)], [(57, (8, false)), (2, (7, true)), (56, (70, false)), (59, (73, false)), (62, (82, false)), (65, (94, false)), (31, (93, true)), (114, (23, false)), (151, (27, false)), (162, (32, false)), (192, (47, false)), (15, (45, true)), (97, (15, false)), (187, (66, false)), (190, (69, false))], 193),
  ([(29, false), (24, true), (54, true), (3, true), (0, true)], [(39, (2, false)), (0, (1, true)), (38, (28, false)), (41, (85, false)), (44, (106, false)), (48, (5, false)), (1, (4, true)), (50, (82, false)), (53, (100, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (251, (46, false)), (252, (6, false)), (250, (70, false)), (253, (15, false)), (254, (71, false)), (23, (69, true)), (112, (21, false)), (7, (22, true)), (160, (30, false)), (10, (31, true)), (92, (16, false)), (5, (17, true)), (99, (47, false)), (15, (45, true)), (102, (86, false)), (28, (84, true)), (187, (66, false)), (22, (67, true))], 190),
  ([(47, false), (6, true), (36, true), (87, true), (9, true), (48, true), (51, true), (75, true), (24, true), (72, true), (54, true), (93, true), (66, true)], [(99, (17, false)), (189, (68, false)), (22, (67, true)), (140, (28, false)), (188, (46, false)), (192, (71, false)), (195, (95, false)), (31, (94, true)), (65, (7, false)), (2, (8, true)), (60, (74, false)), (24, (73, true)), (63, (83, false)), (119, (25, false)), (8, (26, true)), (123, (77, false)), (25, (76, true)), (129, (101, false)), (200, (52, false)), (17, (53, true)), (198, (50, false)), (16, (49, true)), (68, (10, false)), (3, (11, true)), (72, (89, false)), (29, (88, true)), (75, (107, false)), (78, (110, false)), (212, (55, false)), (18, (56, true)), (174, (38, false)), (12, (37, true)), (95, (16, false)), (5, (15, true)), (91, (30, false)), (97, (45, false)), (100, (84, false)), (210, (86, false)), (28, (85, true)), (41, (1, false))], 233),
  ([(37, false), (15, true), (72, true), (75, true), (6, true), (51, true), (93, true), (48, true), (47, true), (9, true), (71, true), (87, true), (30, true), (54, true), (24, true)], [(95, (16, false)), (5, (17, true)), (93, (32, false)), (10, (31, true)), (96, (38, false)), (102, (86, false)), (131, (28, false)), (161, (70, false)), (23, (69, true)), (112, (21, false)), (173, (55, false)), (18, (56, true)), (190, (45, false)), (15, (46, true)), (188, (67, false)), (194, (94, false)), (31, (95, true)), (66, (8, false)), (2, (7, true)), (59, (73, false)), (24, (74, true)), (62, (82, false)), (120, (26, false)), (8, (25, true)), (122, (76, false)), (25, (77, true)), (128, (100, false)), (144, (29, false)), (9, (27, true)), (37, (0, false)), (46, (3, false)), (133, (36, false)), (139, (66, false)), (22, (68, true)), (154, (96, false)), (157, (102, false)), (201, (53, false)), (17, (52, true)), (197, (49, false)), (16, (50, true)), (69, (11, false)), (3, (10, true)), (71, (88, false)), (29, (89, true)), (74, (106, false)), (77, (109, false))], 213)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(15, true), (6, true), (24, true), (51, true), (72, true), (48, true), (75, true), (9, true), (71, true), (87, true), (47, true), (54, true), (36, true), (93, true), (30, true)], [(257, (37, false)), (12, (38, true)), (96, (17, false)), (5, (16, true)), (92, (31, false)), (10, (32, true)), (98, (46, false)), (15, (45, true)), (101, (85, false)), (132, (29, false)), (174, (56, false)), (18, (55, true)), (187, (66, false)), (190, (69, false)), (23, (70, true)), (56, (7, false)), (2, (8, true)), (60, (74, false)), (24, (73, true)), (63, (83, false)), (66, (95, false)), (31, (94, true)), (113, (22, false)), (119, (25, false)), (8, (26, true)), (123, (77, false)), (25, (76, true)), (129, (101, false)), (143, (28, false)), (9, (27, true)), (37, (0, false)), (46, (3, false)), (109, (21, false)), (7, (23, true)), (154, (96, false)), (157, (102, false)), (200, (52, false)), (17, (53, true)), (198, (50, false)), (16, (49, true)), (68, (10, false)), (3, (11, true)), (72, (89, false)), (29, (88, true)), (75, (107, false)), (78, (110, false))], 212),
  ([(6, true), (71, true), (48, true), (75, true), (9, true), (24, true), (87, true), (72, true), (54, true), (93, true), (66, true), (51, true), (36, true), (30, true)], [(256, (47, false)), (258, (15, true)), (97, (45, false)), (15, (46, true)), (98, (16, false)), (100, (84, false)), (188, (67, false)), (22, (68, true)), (141, (29, false)), (191, (70, false)), (23, (69, true)), (112, (21, false)), (194, (94, false)), (31, (95, true)), (66, (8, false)), (2, (7, true)), (59, (73, false)), (24, (74, true)), (62, (82, false)), (120, (26, false)), (8, (25, true)), (122, (76, false)), (25, (77, true)), (128, (100, false)), (201, (53, false)), (17, (52, true)), (197, (49, false)), (16, (50, true)), (69, (11, false)), (3, (10, true)), (71, (88, false)), (29, (89, true)), (74, (106, false)), (77, (109, false)), (213, (56, false)), (18, (55, true)), (173, (37, false)), (12, (38, true)), (96, (17, false)), (209, (85, false)), (28, (86, true)), (42, (2, false))], 234),
  ([(71, true), (66, true), (54, true), (36, true), (87, true), (9, true), (48, true), (51, true), (75, true), (24, true), (30, true), (21, true), (72, true), (93, true)], [(259, (6, true)), (55, (69, false)), (23, (70, true)), (56, (7, false)), (61, (81, false)), (113, (22, false)), (7, (23, true)), (111, (29, false)), (117, (83, false)), (27, (82, true)), (50, (4, false)), (125, (25, false)), (8, (26, true)), (120, (74, false)), (24, (73, true)), (123, (77, false)), (25, (76, true)), (129, (101, false)), (143, (28, false)), (9, (27, true)), (37, (0, false)), (46, (3, false)), (1, (5, true)), (154, (96, false)), (157, (102, false)), (161, (31, false)), (10, (32, true)), (93, (17, false)), (191, (46, false)), (200, (52, false)), (17, (53, true)), (198, (50, false)), (16, (49, true)), (68, (10, false)), (3, (11, true)), (72, (89, false)), (29, (88, true)), (75, (107, false)), (78, (110, false)), (212, (55, false)), (18, (56, true)), (174, (38, false)), (12, (37, true)), (95, (16, false)), (5, (15, true)), (97, (45, false)), (15, (47, true)), (100, (84, false)), (189, (68, false)), (22, (67, true)), (195, (95, false)), (31, (94, true)), (210, (86, false)), (28, (85, true)), (41, (1, false)), (0, (2, true))], 233),
  ([(74, true), (8, true), (24, true), (82, true), (72, true)], [(24, (73, true)), (59, (7, false)), (2, (6, true)), (55, (69, false)), (61, (81, false)), (27, (83, true)), (51, (5, false)), (64, (93, false)), (117, (23, false)), (119, (25, false)), (8, (26, true)), (123, (77, false))], 126)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(99, false), (28, true), (9, true), (0, true), (54, true)], [(52, (3, false)), (127, (24, false)), (202, (51, false)), (244, (102, false)), (255, (29, false)), (9, (27, true)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (260, (71, true)), (57, (8, false)), (114, (23, false)), (7, (22, true)), (113, (70, false)), (116, (82, false)), (162, (32, false)), (10, (31, true)), (92, (16, false)), (192, (47, false)), (261, (74, true)), (120, (26, false)), (8, (25, true)), (119, (73, false)), (122, (76, false)), (25, (77, true)), (128, (100, false)), (201, (53, false)), (17, (52, true)), (197, (49, false)), (16, (50, true)), (69, (11, false)), (3, (10, true)), (71, (88, false)), (29, (89, true)), (74, (106, false)), (77, (109, false)), (213, (56, false)), (18, (55, true)), (173, (37, false)), (12, (38, true)), (96, (17, false)), (5, (15, true)), (97, (45, false)), (15, (46, true)), (100, (84, false)), (188, (67, false)), (22, (68, true)), (194, (94, false)), (31, (95, true)), (209, (85, false)), (28, (86, true)), (42, (2, false)), (0, (1, true))], 234),
  ([(71, false), (66, true), (85, true), (17, true), (30, true)], [(57, (8, false)), (114, (23, false)), (162, (32, false)), (10, (31, true)), (92, (16, false)), (5, (15, true)), (94, (36, false)), (97, (45, false)), (100, (84, false)), (28, (86, true)), (42, (2, false)), (131, (28, false)), (161, (70, false)), (192, (47, false)), (15, (46, true)), (188, (67, false)), (22, (68, true)), (141, (29, false)), (9, (27, true)), (37, (0, false)), (0, (1, true)), (44, (106, false)), (46, (3, false)), (109, (21, false)), (7, (22, true)), (116, (82, false)), (136, (48, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (194, (94, false)), (31, (95, true)), (210, (56, false))], 234),
  ([(74, false), (49, true), (9, true), (51, true), (54, true), (5, true), (28, true)], [(60, (8, false)), (120, (26, false)), (144, (29, false)), (9, (27, true)), (37, (0, false)), (46, (3, false)), (1, (4, true)), (50, (82, false)), (53, (100, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (16, (50, true)), (69, (11, false)), (3, (10, true)), (71, (88, false)), (74, (106, false)), (77, (109, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (29, (89, true)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (198, (53, false)), (17, (52, true)), (200, (76, false)), (25, (77, true)), (213, (56, false)), (18, (55, true)), (173, (37, false)), (12, (38, true)), (96, (17, false)), (209, (85, false)), (262, (99, false)), (33, (101, true)), (246, (104, false)), (34, (103, true)), (263, (71, false)), (260, (24, true)), (124, (81, false)), (27, (83, true)), (117, (23, false)), (7, (22, true)), (113, (70, false)), (23, (69, true)), (55, (6, false)), (2, (7, true)), (59, (73, false)), (65, (94, false)), (31, (95, true)), (190, (45, false)), (195, (47, false)), (15, (46, true)), (98, (16, false)), (5, (15, true)), (100, (84, false)), (28, (86, true)), (42, (2, false)), (0, (1, true)), (188, (67, false)), (22, (68, true))], 234),
  ([(85, true), (67, true), (28, true), (54, true), (15, false)], [(91, (30, false)), (94, (36, false)), (97, (45, false)), (100, (84, false)), (28, (86, true)), (42, (2, false)), (102, (17, false)), (210, (56, false)), (18, (55, true)), (173, (37, false)), (12, (38, true)), (135, (29, false)), (9, (27, true)), (37, (0, false)), (0, (1, true)), (44, (106, false)), (46, (3, false)), (109, (21, false)), (136, (48, false)), (139, (66, false)), (22, (68, true)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (189, (47, false)), (15, (46, true)), (98, (16, false)), (191, (70, false)), (194, (94, false)), (31, (95, true)), (66, (8, false)), (212, (88, false)), (29, (89, true)), (72, (11, false))], 234)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(85, false), (49, true), (9, true), (28, true), (54, true), (0, true)], [(41, (1, false)), (0, (2, true)), (39, (29, false)), (9, (27, true)), (42, (86, false)), (45, (107, false)), (46, (3, false)), (101, (16, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (16, (50, true)), (69, (11, false)), (3, (10, true)), (71, (88, false)), (74, (106, false)), (35, (105, true)), (77, (109, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (29, (89, true)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (198, (53, false)), (209, (55, false)), (18, (56, true)), (174, (38, false)), (12, (37, true))], 213),
  ([(15, false), (74, true), (9, true), (51, true), (54, true), (5, true), (28, true), (85, true)], [(91, (30, false)), (94, (36, false)), (97, (45, false)), (100, (84, false)), (28, (86, true)), (42, (2, false)), (102, (17, false)), (210, (56, false)), (18, (55, true)), (173, (37, false)), (12, (38, true)), (135, (29, false)), (9, (27, true)), (37, (0, false)), (0, (1, true)), (44, (106, false)), (46, (3, false)), (1, (4, true)), (50, (82, false)), (53, (100, false)), (109, (21, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (24, (73, true)), (59, (7, false)), (119, (25, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (212, (88, false)), (29, (89, true)), (72, (11, false)), (3, (10, true)), (68, (49, false)), (16, (50, true)), (77, (109, false)), (198, (53, false)), (17, (52, true)), (200, (76, false)), (25, (77, true)), (123, (26, false)), (8, (24, true)), (124, (81, false)), (27, (83, true)), (63, (8, false)), (2, (6, true)), (55, (69, false)), (117, (23, false)), (7, (22, true)), (113, (70, false)), (23, (71, true)), (127, (99, false)), (33, (101, true)), (162, (32, false)), (10, (31, true)), (92, (16, false)), (192, (47, false)), (15, (46, true)), (188, (67, false)), (22, (68, true)), (194, (94, false)), (31, (95, true))], 234),
  ([(38, false), (74, true), (9, true), (51, true), (54, true), (85, true), (5, true), (28, true)], [(96, (17, false)), (135, (29, false)), (9, (27, true)), (37, (0, false)), (46, (3, false)), (1, (4, true)), (50, (82, false)), (53, (100, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (24, (73, true)), (59, (7, false)), (119, (25, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (174, (56, false)), (18, (55, true)), (173, (37, false)), (212, (88, false)), (29, (89, true)), (72, (11, false)), (3, (10, true)), (68, (49, false)), (16, (50, true)), (74, (106, false)), (77, (109, false)), (198, (53, false)), (17, (52, true)), (200, (76, false)), (25, (77, true)), (123, (26, false)), (8, (24, true)), (124, (81, false)), (27, (83, true)), (63, (8, false)), (2, (6, true)), (55, (69, false)), (117, (23, false)), (7, (22, true)), (113, (70, false)), (23, (71, true)), (127, (99, false)), (33, (101, true)), (162, (32, false)), (10, (31, true)), (92, (16, false)), (5, (15, true)), (97, (45, false)), (100, (84, false)), (28, (86, true)), (42, (2, false)), (0, (1, true)), (192, (47, false)), (15, (46, true)), (188, (67, false)), (22, (68, true)), (194, (94, false)), (31, (95, true))], 234),
  ([(27, false), (49, true), (54, true), (9, true), (38, true)], [(37, (0, false)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (12, (37, true)), (95, (16, false)), (134, (28, false)), (136, (48, false)), (16, (50, true)), (69, (11, false)), (3, (10, true)), (71, (88, false)), (74, (106, false)), (77, (109, false)), (138, (29, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (29, (89, true)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (173, (55, false)), (18, (56, true)), (198, (53, false)), (210, (86, false))], 213)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(103, false), (54, true), (9, true), (51, true), (0, true)], [(158, (28, false)), (245, (100, false)), (248, (109, false)), (262, (99, false)), (33, (101, true)), (54, (5, false)), (129, (26, false)), (204, (53, false)), (17, (52, true)), (197, (49, false)), (200, (76, false)), (246, (104, false)), (264, (74, false)), (266, (85, false)), (267, (15, false)), (268, (38, false)), (269, (27, false)), (9, (29, true)), (39, (2, false)), (0, (1, true)), (44, (106, false)), (111, (23, false)), (132, (32, false)), (138, (50, false)), (16, (48, true)), (141, (68, false)), (147, (77, false)), (25, (75, true)), (121, (24, false)), (8, (25, true)), (119, (73, false)), (24, (72, true)), (58, (6, false)), (125, (82, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (250, (70, false)), (251, (46, false)), (254, (71, false)), (23, (69, true)), (112, (21, false)), (7, (22, true)), (160, (30, false)), (10, (31, true)), (92, (16, false)), (5, (17, true)), (99, (47, false)), (15, (45, true)), (102, (86, false)), (28, (84, true)), (187, (66, false)), (22, (67, true))], 190),
  ([(69, false), (47, true), (15, true), (31, true)], [(55, (6, false)), (112, (21, false)), (160, (30, false)), (10, (32, true)), (93, (17, false)), (5, (16, true)), (95, (37, false)), (98, (46, false)), (15, (45, true)), (101, (85, false)), (132, (29, false)), (162, (71, false)), (187, (66, false))], 190),
  ([(47, true), (6, true), (94, true), (71, true), (15, true), (31, true)], [(271, (69, false)), (23, (70, true)), (56, (7, false)), (2, (8, true)), (60, (74, false)), (63, (83, false)), (66, (95, false)), (31, (93, true)), (113, (22, false)), (151, (27, false)), (191, (46, false)), (15, (45, true)), (187, (66, false))], 193),
  ([(47, false), (86, true), (67, true), (15, true)], [(99, (17, false)), (5, (16, true)), (92, (31, false)), (95, (37, false)), (98, (46, false)), (101, (85, false)), (28, (84, true)), (40, (0, false)), (189, (68, false)), (22, (66, true)), (139, (27, false)), (187, (45, false)), (192, (71, false)), (195, (95, false)), (208, (54, false))], 232)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(25, false), (4, true), (101, true), (81, true)], [(119, (73, false)), (122, (76, false)), (125, (82, false)), (27, (83, true)), (51, (5, false)), (1, (3, true)), (46, (27, false)), (52, (99, false)), (33, (100, true)), (63, (8, false)), (117, (23, false)), (126, (26, false))], 128),
  ([(28, false), (38, true), (101, true), (71, true), (51, true), (0, true)], [(38, (1, false)), (0, (2, true)), (39, (29, false)), (42, (86, false)), (45, (107, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (12, (36, true)), (94, (15, false)), (133, (27, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (172, (54, false)), (273, (47, false)), (271, (69, false)), (23, (70, true)), (56, (7, false)), (191, (46, false)), (15, (45, true)), (187, (66, false)), (22, (68, true)), (193, (93, false)), (31, (95, true)), (66, (8, false)), (2, (6, true)), (58, (72, false)), (24, (74, true)), (61, (81, false)), (120, (26, false)), (274, (25, false)), (8, (24, true)), (121, (75, false)), (25, (77, true)), (127, (99, false)), (33, (100, true)), (201, (53, false)), (17, (52, true))], 203),
  ([(70, false), (47, true), (16, true), (30, true)], [(56, (7, false)), (113, (22, false)), (161, (31, false)), (10, (32, true)), (93, (17, false)), (5, (15, true)), (94, (36, false)), (97, (45, false)), (15, (46, true)), (100, (84, false)), (132, (29, false)), (162, (71, false)), (188, (67, false))], 191),
  ([(47, true), (93, true), (7, true), (71, true), (16, true), (30, true)], [(276, (70, false)), (23, (69, true)), (55, (6, false)), (2, (8, true)), (60, (74, false)), (63, (83, false)), (66, (95, false)), (31, (94, true)), (112, (21, false)), (152, (28, false)), (190, (45, false)), (15, (46, true)), (188, (67, false))], 194)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(38, true), (71, true), (54, true), (9, true), (51, true), (101, true), (29, true), (0, true)], [(270, (103, false)), (275, (28, false)), (9, (27, true)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (12, (37, true)), (95, (16, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (34, (104, true)), (173, (55, false)), (18, (56, true)), (210, (86, false)), (213, (89, false)), (29, (88, true)), (71, (10, false)), (3, (11, true)), (69, (50, false)), (16, (49, true)), (75, (107, false)), (78, (110, false)), (197, (52, false)), (17, (53, true)), (201, (77, false)), (25, (76, true)), (122, (25, false)), (260, (24, true)), (124, (81, false)), (127, (99, false)), (33, (100, true)), (53, (4, false)), (1, (5, true)), (51, (83, false)), (27, (82, true)), (62, (7, false)), (116, (22, false)), (7, (23, true)), (277, (47, true)), (99, (17, false)), (5, (15, true)), (97, (45, false)), (100, (84, false)), (28, (85, true)), (41, (1, false)), (0, (2, true)), (189, (68, false)), (22, (67, true)), (188, (46, false)), (195, (95, false)), (31, (94, true))], 233),
  ([(28, true), (88, true), (51, true), (9, true), (101, true), (29, true), (0, true), (54, true)], [(9, (27, true)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (29, (89, true)), (72, (11, false)), (3, (10, true)), (68, (49, false)), (16, (50, true)), (74, (106, false)), (77, (109, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (198, (53, false)), (17, (52, true)), (200, (76, false)), (25, (77, true)), (123, (26, false)), (203, (100, false)), (33, (99, true)), (127, (24, false)), (8, (25, true)), (119, (73, false)), (24, (74, true)), (60, (8, false)), (125, (82, false)), (213, (56, false)), (18, (55, true)), (173, (37, false)), (12, (38, true)), (96, (17, false)), (209, (85, false)), (260, (71, true)), (114, (23, false)), (7, (22, true)), (113, (70, false)), (162, (32, false)), (10, (31, true)), (92, (16, false)), (5, (15, true)), (97, (45, false)), (100, (84, false)), (28, (86, true)), (42, (2, false)), (0, (1, true)), (192, (47, false)), (15, (46, true)), (188, (67, false)), (22, (68, true)), (194, (94, false)), (31, (95, true))], 234),
  ([(71, true), (101, true), (51, true), (0, true), (9, true), (29, true), (54, true)], [(270, (103, false)), (278, (38, true)), (96, (17, false)), (174, (56, false)), (18, (55, true)), (173, (37, false)), (209, (85, false)), (212, (88, false)), (215, (106, false)), (279, (28, true)), (38, (1, false)), (0, (2, true)), (42, (86, false)), (28, (84, true)), (45, (107, false)), (35, (105, true)), (47, (4, false)), (100, (15, false)), (5, (16, true)), (92, (31, false)), (98, (46, false)), (110, (22, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (152, (94, false)), (155, (97, false)), (232, (66, false)), (22, (68, true)), (189, (47, false)), (15, (45, true)), (190, (69, false)), (23, (70, true)), (56, (7, false)), (193, (93, false)), (31, (95, true)), (66, (8, false)), (2, (6, true)), (58, (72, false)), (24, (74, true)), (61, (81, false)), (120, (26, false)), (238, (90, false)), (274, (25, false)), (8, (24, true)), (121, (75, false)), (25, (77, true)), (127, (99, false)), (33, (100, true)), (201, (53, false)), (17, (52, true))], 203),
  ([(28, false), (25, true), (77, true), (72, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (24, (74, true)), (60, (8, false)), (120, (26, false)), (8, (24, true)), (121, (75, false)), (25, (76, true)), (124, (81, false)), (127, (99, false)), (144, (29, false))], 146)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(100, false), (81, true), (23, true), (29, true), (72, true), (51, true)], [(53, (4, false)), (128, (25, false)), (203, (52, false)), (17, (53, true)), (198, (50, false)), (201, (77, false)), (204, (101, false)), (207, (110, false)), (245, (103, false)), (281, (28, false)), (9, (27, true)), (37, (0, false)), (46, (3, false)), (1, (5, true)), (51, (83, false)), (27, (82, true)), (62, (7, false)), (109, (21, false)), (7, (22, true)), (113, (70, false))], 116),
  ([(6, false), (101, true), (9, true), (0, true), (54, true), (29, true), (51, true)], [(55, (69, false)), (58, (72, false)), (61, (81, false)), (64, (93, false)), (270, (103, false)), (280, (71, true)), (57, (8, false)), (114, (23, false)), (162, (32, false)), (192, (47, false)), (282, (100, false)), (33, (99, true)), (52, (3, false)), (127, (24, false)), (244, (102, false)), (34, (104, true)), (249, (110, false)), (262, (28, true)), (38, (1, false)), (0, (2, true)), (42, (86, false)), (45, (107, false)), (47, (4, false)), (1, (5, true)), (51, (83, false)), (27, (82, true)), (62, (7, false)), (110, (22, false)), (7, (21, true)), (109, (27, false)), (125, (25, false)), (8, (26, true)), (120, (74, false)), (24, (73, true)), (123, (77, false)), (131, (31, false)), (10, (30, true)), (91, (15, false)), (134, (37, false)), (137, (49, false)), (140, (67, false))], 143),
  ([(28, false), (23, true), (29, true), (51, true), (101, true), (82, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (7, (21, true)), (109, (27, false)), (112, (69, false)), (115, (81, false)), (27, (83, true)), (51, (5, false)), (1, (3, true)), (52, (99, false)), (33, (100, true)), (63, (8, false)), (126, (26, false)), (128, (25, false)), (8, (24, true)), (118, (72, false)), (121, (75, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (24, (74, true)), (146, (76, false)), (25, (77, true)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (201, (53, false)), (17, (52, true))], 203),
  ([(105, false), (51, true), (102, true)], [(43, (0, false)), (73, (9, false)), (214, (54, false)), (238, (90, false)), (270, (103, false)), (34, (104, true)), (159, (29, false)), (246, (101, false)), (249, (110, false)), (280, (71, true)), (57, (8, false)), (114, (23, false)), (162, (32, false)), (192, (47, false)), (283, (6, false)), (2, (7, true)), (56, (70, false)), (59, (73, false)), (62, (82, false)), (65, (94, false)), (284, (28, false)), (9, (27, true)), (46, (3, false)), (109, (21, false)), (7, (22, true)), (130, (30, false)), (10, (31, true)), (92, (16, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (24, (74, true)), (120, (26, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (31, (95, true)), (154, (96, false)), (262, (99, false)), (33, (100, true)), (53, (4, false)), (1, (5, true)), (51, (83, false)), (27, (81, true)), (124, (24, false)), (8, (25, true)), (122, (76, false)), (25, (77, true))], 128)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(81, false), (66, true), (93, true), (30, true), (86, true), (51, true), (101, true), (9, true), (29, true), (0, true), (72, true), (25, true)], [(49, (3, false)), (61, (6, false)), (115, (21, false)), (124, (24, false)), (8, (26, true)), (120, (74, false)), (24, (73, true)), (59, (7, false)), (2, (8, true)), (57, (71, false)), (63, (83, false)), (66, (95, false)), (31, (94, true)), (123, (77, false)), (143, (28, false)), (9, (27, true)), (133, (36, false)), (136, (48, false)), (145, (75, false)), (25, (76, true)), (148, (87, false)), (154, (96, false)), (157, (102, false)), (194, (46, false)), (200, (52, false)), (17, (53, true)), (198, (50, false)), (16, (49, true)), (68, (10, false)), (3, (11, true)), (72, (89, false)), (29, (88, true)), (75, (107, false)), (78, (110, false)), (212, (55, false)), (259, (54, true)), (208, (84, false)), (28, (85, true)), (41, (1, false)), (0, (2, true)), (101, (16, false)), (214, (105, false)), (35, (106, true)), (233, (67, false)), (22, (68, true)), (189, (47, false)), (15, (45, true)), (97, (15, false)), (5, (17, true)), (93, (32, false)), (10, (31, true)), (96, (38, false)), (12, (37, true)), (161, (70, false)), (23, (69, true))], 190),
  ([(100, false), (72, true), (9, true), (51, true), (102, true), (28, true)], [(53, (4, false)), (128, (25, false)), (203, (52, false)), (17, (53, true)), (198, (50, false)), (201, (77, false)), (204, (101, false)), (207, (110, false)), (245, (103, false)), (34, (104, true)), (159, (29, false)), (9, (27, true)), (37, (0, false)), (46, (3, false)), (1, (5, true)), (51, (83, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (16, (49, true)), (68, (10, false)), (3, (11, true)), (72, (89, false)), (75, (107, false)), (139, (66, false)), (145, (75, false)), (25, (76, true)), (148, (87, false)), (29, (88, true)), (151, (93, false)), (154, (96, false)), (212, (55, false)), (285, (105, false)), (35, (106, true)), (44, (1, false)), (0, (2, true)), (42, (86, false)), (239, (91, false)), (286, (81, false)), (27, (82, true)), (62, (7, false)), (116, (22, false)), (7, (23, true)), (114, (71, false)), (280, (54, true)), (208, (84, false)), (28, (85, true)), (101, (16, false)), (233, (67, false)), (22, (68, true)), (189, (47, false)), (276, (70, false)), (23, (69, true)), (55, (6, false)), (2, (8, true)), (60, (74, false)), (24, (73, true)), (66, (95, false)), (31, (94, true)), (190, (45, false)), (15, (46, true))], 194),
  ([(27, false), (25, true), (100, true), (71, true), (51, true), (9, true), (105, true), (84, true), (95, true), (68, true)], [(37, (0, false)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (22, (67, true)), (140, (28, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (31, (94, true)), (65, (7, false)), (154, (96, false)), (157, (102, false)), (188, (46, false)), (233, (85, false)), (28, (86, true)), (42, (2, false)), (0, (1, true)), (44, (106, false)), (35, (107, true)), (75, (11, false)), (3, (10, true)), (68, (49, false)), (16, (50, true)), (71, (88, false)), (29, (89, true)), (77, (109, false)), (102, (17, false)), (138, (29, false)), (198, (53, false)), (17, (52, true)), (200, (76, false)), (25, (77, true)), (123, (26, false)), (8, (24, true)), (124, (81, false)), (127, (99, false)), (33, (101, true)), (54, (5, false)), (1, (4, true)), (50, (82, false)), (27, (83, true)), (63, (8, false)), (2, (6, true)), (55, (69, false)), (23, (70, true)), (113, (22, false)), (7, (23, true))], 117),
  ([(57, false), (33, true), (80, true), (64, true)], [(181, (42, false)), (217, (60, false)), (220, (63, false)), (21, (65, true)), (105, (20, false)), (168, (35, false)), (11, (34, true)), (83, (13, false)), (164, (40, false)), (170, (79, false)), (26, (78, true)), (222, (59, false))], 223)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(12, false), (98, true), (80, true), (62, true), (20, true)], [(79, (18, false)), (6, (19, true)), (80, (13, false)), (82, (33, false)), (85, (42, false)), (88, (60, false)), (20, (61, true)), (104, (64, false)), (107, (91, false)), (218, (58, false)), (289, (57, false)), (19, (59, true)), (183, (44, false)), (14, (43, true)), (176, (40, false)), (185, (97, false)), (32, (96, true)), (154, (27, false)), (222, (65, false)), (21, (63, true))], 229),
  ([(63, false), (41, true), (12, true), (98, true), (20, true)], [(103, (18, false)), (6, (19, true)), (80, (13, false)), (4, (14, true)), (84, (35, false)), (87, (44, false)), (90, (62, false)), (104, (64, false)), (107, (91, false)), (166, (33, false)), (11, (34, true)), (164, (40, false)), (13, (39, true)), (170, (79, false)), (175, (42, false)), (14, (43, true)), (178, (90, false)), (30, (92, true)), (182, (58, false)), (185, (97, false)), (32, (96, true)), (154, (27, false)), (220, (57, false)), (19, (59, true)), (222, (65, false)), (225, (80, false)), (26, (78, true))], 229),
  ([(97, false), (33, true), (12, true), (41, true), (63, true)], [(155, (28, false)), (185, (43, false)), (230, (64, false)), (21, (65, true)), (105, (20, false)), (168, (35, false)), (11, (34, true)), (83, (13, false)), (4, (14, true)), (87, (44, false)), (14, (42, true)), (90, (62, false)), (164, (40, false)), (13, (39, true)), (170, (79, false))], 175),
  ([(44, false), (33, true), (62, true), (63, true), (12, true)], [(87, (14, false)), (4, (13, true)), (80, (19, false)), (83, (34, false)), (11, (35, true)), (86, (43, false)), (89, (61, false)), (20, (60, true)), (165, (41, false)), (168, (65, false)), (21, (64, true)), (171, (80, false)), (183, (59, false)), (186, (98, false)), (217, (57, false)), (19, (58, true))], 221)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(33, true), (80, true), (63, true), (12, true), (62, true), (98, true), (41, true)], [(292, (97, false)), (32, (96, true)), (154, (27, false)), (184, (42, false)), (293, (44, false)), (14, (43, true)), (86, (13, false)), (4, (14, true)), (81, (20, false)), (84, (35, false)), (11, (34, true)), (164, (40, false)), (13, (39, true)), (167, (64, false)), (21, (65, true)), (170, (79, false)), (26, (78, true)), (178, (90, false)), (182, (58, false)), (222, (59, false)), (19, (57, true)), (217, (60, false)), (20, (61, true))], 223),
  ([(42, false), (63, true), (98, true), (58, true)], [(85, (12, false)), (175, (39, false)), (181, (57, false)), (19, (59, true)), (183, (44, false)), (184, (96, false)), (32, (97, true)), (155, (28, false)), (185, (43, false)), (219, (62, false)), (222, (65, false)), (21, (64, true)), (104, (19, false)), (167, (34, false)), (225, (80, false))], 230),
  ([(29, false), (87, true), (105, true), (9, true), (90, true)], [(39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (29, (88, true)), (71, (10, false)), (3, (11, true)), (75, (107, false)), (35, (106, true)), (44, (1, false)), (0, (0, true)), (37, (27, false)), (40, (84, false)), (78, (110, false)), (149, (28, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (212, (55, false)), (239, (91, false)), (30, (92, true)), (108, (20, false)), (180, (41, false)), (228, (62, false)), (237, (80, false)), (290, (12, false)), (291, (63, false)), (294, (33, true)), (163, (39, false)), (13, (40, true)), (164, (34, false)), (169, (78, false)), (26, (79, true)), (176, (43, false)), (224, (58, false)), (295, (42, false)), (14, (44, true)), (87, (14, false)), (4, (13, true)), (80, (19, false)), (6, (18, true)), (89, (61, false)), (20, (60, true)), (183, (59, false)), (19, (57, true))], 217),
  ([(44, false), (60, true), (90, true), (39, true), (12, true)], [(87, (14, false)), (4, (13, true)), (80, (19, false)), (83, (34, false)), (86, (43, false)), (89, (61, false)), (20, (62, true)), (177, (41, false)), (13, (40, true)), (179, (91, false)), (30, (92, true)), (108, (20, false)), (6, (18, true)), (103, (63, false)), (183, (59, false)), (186, (98, false))], 228)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([(60, true), (39, true), (90, true), (12, true), (42, true)], [(297, (44, false)), (14, (43, true)), (86, (13, false)), (4, (14, true)), (81, (20, false)), (84, (35, false)), (90, (62, false)), (20, (61, true)), (176, (40, false)), (13, (41, true)), (180, (92, false)), (30, (91, true)), (107, (19, false)), (6, (18, true)), (103, (63, false)), (182, (58, false)), (185, (97, false))], 227),
  ([(43, false), (78, true), (90, true), (57, true), (39, true)], [(86, (13, false)), (176, (40, false)), (13, (41, true)), (165, (35, false)), (177, (44, false)), (180, (92, false)), (30, (91, true)), (107, (19, false)), (182, (58, false)), (19, (59, true)), (185, (97, false)), (219, (62, false)), (222, (65, false)), (225, (80, false)), (26, (79, true)), (170, (34, false)), (11, (33, true)), (82, (12, false)), (4, (14, true)), (81, (20, false)), (6, (18, true)), (103, (63, false)), (21, (64, true)), (227, (61, false)), (20, (60, true))], 236),
  ([(33, false), (42, true), (90, true)], [(82, (12, false)), (163, (39, false)), (166, (63, false)), (169, (78, false)), (298, (60, true)), (217, (57, false)), (299, (43, false)), (14, (44, true)), (87, (14, false)), (4, (13, true)), (80, (19, false)), (83, (34, false)), (89, (61, false)), (177, (41, false)), (13, (40, true)), (179, (91, false)), (30, (92, true)), (108, (20, false)), (6, (18, true)), (183, (59, false)), (19, (58, true)), (186, (98, false)), (221, (64, false)), (21, (65, true)), (168, (35, false)), (224, (79, false)), (26, (80, true)), (228, (62, false))], 237),
  ([(12, true), (41, true), (63, true), (42, true), (96, true), (33, true)], [(292, (97, false)), (32, (98, true)), (156, (29, false)), (186, (44, false)), (14, (43, true)), (86, (13, false)), (4, (14, true)), (81, (20, false)), (84, (35, false)), (11, (34, true)), (90, (62, false)), (164, (40, false)), (13, (39, true)), (167, (64, false)), (21, (65, true)), (170, (79, false)), (178, (90, false)), (182, (58, false)), (222, (59, false)), (19, (57, true)), (217, (60, false)), (20, (61, true)), (223, (78, false)), (26, (80, true)), (227, (91, false)), (30, (92, true))], 231)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : prefixOK db12 steps12 = true := by decide +kernel

private def db13 : List Clause := extend db12 steps12

private def steps13 : List Step := [
  ([(43, false), (60, true), (90, true), (33, true), (18, true), (63, true), (96, true)], [(86, (13, false)), (176, (40, false)), (182, (58, false)), (185, (97, false)), (32, (98, true)), (156, (29, false)), (186, (44, false)), (231, (65, false)), (21, (64, true)), (104, (19, false)), (6, (20, true)), (81, (14, false)), (4, (12, true)), (85, (42, false)), (108, (92, false)), (30, (91, true)), (167, (34, false)), (11, (35, true)), (165, (41, false)), (13, (39, true)), (171, (80, false)), (227, (61, false)), (20, (62, true)), (219, (59, false)), (19, (57, true)), (223, (78, false)), (26, (79, true))], 236),
  ([(12, false), (63, true), (90, true), (96, true)], [(79, (18, false)), (82, (33, false)), (85, (42, false)), (88, (60, false)), (302, (43, false)), (14, (44, true)), (87, (14, false)), (177, (41, false)), (183, (59, false)), (186, (98, false)), (32, (97, true)), (155, (28, false)), (230, (64, false)), (21, (65, true)), (105, (20, false)), (6, (19, true)), (80, (13, false)), (107, (91, false)), (30, (92, true)), (168, (35, false)), (11, (34, true)), (164, (40, false)), (13, (39, true)), (170, (79, false)), (228, (62, false)), (20, (61, true)), (218, (58, false)), (19, (57, true)), (223, (78, false)), (26, (80, true))], 237),
  ([(25, true), (71, true), (100, true), (26, true), (27, false), (51, true), (9, true), (105, true), (84, true), (68, true)], [(8, (24, true)), (37, (0, false)), (46, (3, false)), (109, (21, false)), (118, (72, false)), (121, (75, false)), (124, (81, false)), (127, (99, false)), (33, (101, true)), (54, (5, false)), (1, (4, true)), (47, (28, false)), (50, (82, false)), (27, (83, true)), (63, (8, false)), (117, (23, false)), (7, (22, true)), (113, (70, false)), (23, (69, true)), (55, (6, false)), (2, (7, true)), (59, (73, false)), (24, (74, true)), (65, (94, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (22, (67, true)), (144, (29, false)), (148, (87, false)), (151, (93, false)), (31, (95, true)), (154, (96, false)), (157, (102, false)), (188, (46, false)), (190, (45, false)), (15, (47, true)), (99, (17, false))], 195),
  ([(69, false), (46, true), (93, true), (8, true)], [(55, (6, false)), (2, (7, true)), (56, (70, false)), (59, (73, false)), (62, (82, false)), (65, (94, false)), (31, (95, true)), (112, (21, false)), (153, (29, false)), (160, (30, false)), (190, (45, false)), (15, (47, true)), (99, (17, false)), (189, (68, false)), (192, (71, false))], 195)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass13 : prefixOK db13 steps13 = true := by decide +kernel

private def db14 : List Clause := extend db13 steps13

private def steps14 : List Step := [
  ([(107, false), (27, false), (100, true), (72, true), (51, true), (9, true), (105, true), (84, true)], [(37, (0, false)), (45, (2, false)), (0, (1, true)), (38, (28, false)), (41, (85, false)), (28, (86, true)), (44, (106, false)), (46, (3, false)), (75, (11, false)), (3, (10, true)), (68, (49, false)), (71, (88, false)), (77, (109, false)), (102, (17, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (16, (50, true)), (138, (29, false)), (139, (66, false)), (145, (75, false)), (148, (87, false)), (29, (89, true)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (198, (53, false)), (17, (52, true)), (200, (76, false)), (25, (77, true)), (123, (26, false)), (210, (56, false)), (234, (68, false)), (22, (67, true)), (188, (46, false)), (240, (92, false)), (263, (71, false)), (304, (25, true)), (119, (73, false)), (24, (74, true)), (60, (8, false)), (125, (82, false)), (305, (69, false)), (23, (70, true)), (56, (7, false)), (2, (6, true)), (61, (81, false)), (27, (83, true)), (51, (5, false)), (1, (4, true)), (113, (22, false)), (7, (23, true))], 117),
  ([(54, false), (72, true), (51, true), (9, true), (100, true), (90, true), (28, true)], [(172, (36, false)), (208, (84, false)), (211, (87, false)), (214, (105, false)), (296, (29, false)), (9, (27, true)), (37, (0, false)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (136, (48, false)), (139, (66, false)), (145, (75, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (306, (107, false)), (35, (106, true)), (44, (1, false)), (0, (2, true)), (42, (86, false)), (28, (85, true)), (74, (10, false)), (3, (11, true)), (69, (50, false)), (16, (49, true)), (72, (89, false)), (29, (88, true)), (78, (110, false)), (101, (16, false)), (197, (52, false)), (17, (53, true)), (201, (77, false)), (25, (76, true)), (122, (25, false)), (204, (101, false)), (33, (99, true)), (127, (24, false)), (8, (26, true)), (120, (74, false)), (24, (73, true)), (59, (7, false)), (126, (83, false)), (209, (55, false)), (233, (67, false)), (22, (68, true)), (189, (47, false)), (239, (91, false)), (30, (92, true)), (108, (20, false)), (180, (41, false)), (228, (62, false)), (237, (80, false)), (276, (70, false)), (277, (71, true)), (57, (8, false)), (2, (6, true)), (55, (69, false)), (61, (81, false)), (27, (82, true)), (50, (4, false)), (1, (5, true)), (114, (23, false)), (7, (22, true))], 116),
  ([(26, false), (81, true), (9, true), (54, true), (100, true), (28, true)], [(120, (74, false)), (123, (77, false)), (126, (83, false)), (27, (82, true)), (50, (4, false)), (62, (7, false)), (116, (22, false)), (125, (25, false)), (129, (101, false)), (33, (99, true)), (52, (3, false)), (1, (5, true)), (48, (29, false)), (9, (27, true)), (37, (0, false)), (109, (21, false)), (7, (23, true)), (114, (71, false)), (127, (24, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (24, (73, true)), (145, (75, false)), (25, (76, true)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (200, (52, false)), (202, (51, false)), (17, (53, true)), (198, (50, false)), (16, (49, true)), (68, (10, false)), (3, (11, true)), (72, (89, false)), (29, (88, true)), (75, (107, false)), (78, (110, false)), (212, (55, false)), (18, (56, true)), (174, (38, false)), (12, (37, true)), (95, (16, false)), (210, (86, false)), (259, (6, true)), (55, (69, false)), (23, (70, true)), (161, (31, false)), (10, (32, true)), (93, (17, false)), (5, (15, true)), (97, (45, false)), (100, (84, false)), (28, (85, true)), (41, (1, false)), (0, (2, true)), (191, (46, false)), (15, (47, true)), (189, (68, false)), (22, (67, true)), (195, (95, false)), (31, (94, true))], 233),
  ([(29, false), (26, true), (100, true), (51, true), (72, true)], [(39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (24, (73, true)), (59, (7, false)), (119, (25, false)), (8, (24, true)), (121, (75, false)), (124, (81, false)), (127, (99, false)), (33, (101, true)), (143, (28, false)), (147, (77, false)), (25, (76, true)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (200, (52, false)), (17, (53, true))], 204)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass14 : prefixOK db14 steps14 = true := by decide +kernel

private def db15 : List Clause := extend db14 steps14

private def steps15 : List Step := [
  ([(0, true), (100, true), (102, true), (9, true), (28, true), (54, true), (51, true)], [(262, (99, false)), (33, (101, true)), (54, (5, false)), (129, (26, false)), (204, (53, false)), (17, (52, true)), (197, (49, false)), (200, (76, false)), (206, (109, false)), (246, (104, false)), (34, (103, true)), (264, (74, false)), (266, (85, false)), (267, (15, false)), (268, (38, false)), (269, (27, false)), (9, (29, true)), (39, (2, false)), (0, (1, true)), (44, (106, false)), (111, (23, false)), (132, (32, false)), (138, (50, false)), (16, (48, true)), (141, (68, false)), (147, (77, false)), (25, (75, true)), (121, (24, false)), (8, (25, true)), (119, (73, false)), (24, (72, true)), (58, (6, false)), (125, (82, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (250, (70, false)), (251, (46, false)), (254, (71, false)), (23, (69, true)), (112, (21, false)), (7, (22, true)), (160, (30, false)), (10, (31, true)), (92, (16, false)), (5, (17, true)), (99, (47, false)), (15, (45, true)), (102, (86, false)), (28, (84, true)), (187, (66, false)), (22, (67, true))], 190),
  ([(92, false), (98, true), (90, true)], [(108, (20, false)), (180, (41, false)), (228, (62, false)), (237, (80, false)), (240, (107, false)), (243, (110, false)), (290, (12, false)), (291, (63, false)), (294, (33, true)), (163, (39, false)), (13, (40, true)), (164, (34, false)), (169, (78, false)), (26, (79, true)), (176, (43, false)), (179, (91, false)), (224, (58, false)), (295, (42, false)), (14, (44, true)), (87, (14, false)), (4, (13, true)), (80, (19, false)), (6, (18, true)), (89, (61, false)), (20, (60, true)), (183, (59, false)), (19, (57, true))], 217),
  ([(72, true), (28, true), (51, true), (9, true), (90, true), (102, true)], [(285, (105, false)), (287, (100, false)), (307, (54, false)), (310, (0, true)), (37, (27, false)), (9, (29, true)), (39, (2, false)), (40, (84, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (24, (73, true)), (59, (7, false)), (119, (25, false)), (147, (77, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (34, (103, true)), (248, (109, false)), (296, (87, true)), (309, (26, true)), (126, (83, false)), (129, (101, false)), (33, (99, true)), (52, (3, false)), (1, (4, true)), (50, (82, false)), (27, (81, true)), (61, (6, false)), (2, (8, true)), (57, (71, false)), (115, (21, false)), (7, (22, true)), (113, (70, false)), (23, (69, true)), (124, (24, false)), (160, (30, false)), (10, (31, true)), (92, (16, false)), (190, (45, false)), (311, (92, false)), (30, (91, true)), (107, (19, false)), (179, (40, false)), (227, (61, false)), (236, (79, false)), (239, (106, false)), (35, (107, true)), (75, (11, false)), (3, (10, true)), (68, (49, false)), (16, (48, true)), (71, (88, false)), (216, (56, false)), (18, (55, true)), (173, (37, false)), (12, (36, true)), (94, (15, false)), (5, (17, true)), (99, (47, false)), (15, (46, true)), (102, (86, false)), (28, (85, true)), (41, (1, false)), (188, (67, false)), (22, (66, true)), (194, (94, false)), (31, (93, true))], 209),
  ([(28, true), (9, true), (51, true), (90, true), (102, true)], [(285, (105, false)), (312, (72, true)), (58, (6, false)), (118, (24, false)), (142, (27, false)), (9, (29, true)), (39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (34, (103, true)), (245, (100, false)), (248, (109, false)), (296, (87, true)), (211, (54, false)), (270, (0, true)), (40, (84, false)), (311, (92, false)), (30, (91, true)), (107, (19, false)), (179, (40, false)), (227, (61, false)), (236, (79, false)), (239, (106, false)), (35, (107, true)), (75, (11, false)), (3, (10, true)), (68, (49, false)), (16, (48, true)), (71, (88, false)), (216, (56, false)), (18, (55, true)), (173, (37, false)), (12, (36, true)), (94, (15, false)), (209, (85, false)), (28, (86, true)), (102, (17, false)), (5, (16, true)), (92, (31, false)), (10, (30, true)), (98, (46, false)), (160, (69, false)), (254, (71, false)), (23, (70, true)), (56, (7, false)), (2, (8, true)), (63, (83, false)), (113, (22, false)), (7, (21, true)), (115, (81, false)), (27, (82, true)), (50, (4, false)), (1, (3, true)), (52, (99, false)), (33, (101, true)), (125, (25, false)), (8, (26, true))], 129)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass15 : prefixOK db15 steps15 = true := by decide +kernel

private def db16 : List Clause := extend db15 steps15

private def steps16 : List Step := [
  ([(58, false), (12, true), (33, true), (63, true), (42, true)], [(182, (43, false)), (14, (44, true)), (87, (14, false)), (4, (13, true)), (80, (19, false)), (83, (34, false)), (11, (35, true)), (89, (61, false)), (165, (41, false)), (168, (65, false)), (21, (64, true)), (171, (80, false)), (183, (59, false)), (186, (98, false))], 221),
  ([(44, false), (58, true), (33, true), (79, true), (12, true)], [(87, (14, false)), (4, (13, true)), (80, (19, false)), (83, (34, false)), (11, (35, true)), (86, (43, false)), (89, (61, false)), (165, (41, false)), (168, (65, false)), (171, (80, false)), (26, (78, true)), (183, (59, false)), (19, (57, true)), (181, (42, false)), (186, (98, false)), (217, (60, false)), (20, (62, true)), (220, (63, false)), (21, (64, true))], 223),
  ([(12, true), (63, true), (61, true), (33, true), (42, true), (79, true)], [(314, (58, false)), (315, (44, false)), (14, (43, true)), (86, (13, false)), (4, (14, true)), (81, (20, false)), (84, (35, false)), (11, (34, true)), (90, (62, false)), (20, (60, true)), (164, (40, false)), (167, (64, false)), (21, (65, true)), (185, (97, false)), (217, (57, false)), (19, (59, true))], 222),
  ([(96, false), (79, true), (61, true), (19, true), (90, true)], [(154, (27, false)), (184, (42, false)), (229, (63, false)), (300, (33, false)), (316, (12, true)), (79, (18, false)), (6, (20, true)), (81, (14, false)), (88, (60, false)), (20, (62, true)), (105, (65, false)), (21, (64, true)), (108, (92, false)), (30, (91, true)), (167, (34, false)), (11, (35, true)), (165, (41, false)), (171, (80, false)), (26, (78, true)), (179, (40, false)), (13, (39, true)), (219, (59, false)), (221, (58, false)), (19, (57, true))], 223)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass16 : prefixOK db16 steps16 = true := by decide +kernel

private def db17 : List Clause := extend db16 steps16

private def steps17 : List Step := [
  ([(12, false), (61, true), (44, true), (90, true), (96, true)], [(79, (18, false)), (82, (33, false)), (85, (42, false)), (14, (43, true)), (86, (13, false)), (88, (60, false)), (20, (62, true)), (90, (14, false)), (176, (40, false)), (182, (58, false)), (185, (97, false)), (32, (98, true)), (156, (29, false)), (219, (59, false)), (19, (57, true)), (220, (63, false)), (223, (78, false)), (228, (92, false)), (30, (91, true)), (107, (19, false)), (6, (20, true)), (105, (65, false)), (21, (64, true)), (167, (34, false)), (11, (35, true)), (165, (41, false)), (13, (39, true)), (171, (80, false)), (26, (79, true))], 236),
  ([(63, false), (40, true), (44, true), (12, true), (19, true)], [(103, (18, false)), (6, (20, true)), (81, (14, false)), (4, (13, true)), (83, (34, false)), (86, (43, false)), (14, (42, true)), (89, (61, false)), (105, (65, false)), (108, (92, false)), (166, (33, false)), (11, (35, true)), (165, (41, false)), (13, (39, true)), (171, (80, false))], 175),
  ([(42, false), (79, true), (34, true), (58, true), (40, true)], [(85, (12, false)), (175, (39, false)), (13, (41, true)), (165, (35, false)), (11, (33, true)), (166, (63, false)), (169, (78, false)), (26, (80, true)), (177, (44, false)), (180, (92, false)), (181, (57, false)), (19, (59, true)), (184, (96, false)), (219, (62, false)), (222, (65, false)), (21, (64, true)), (104, (19, false))], 225),
  ([(91, false), (90, true), (97, true)], [(107, (19, false)), (179, (40, false)), (227, (61, false)), (236, (79, false)), (239, (106, false)), (242, (109, false)), (317, (96, false)), (32, (98, true)), (156, (29, false)), (186, (44, false)), (231, (65, false)), (318, (12, false)), (319, (63, false)), (21, (64, true)), (167, (34, false)), (221, (58, false)), (320, (42, false)), (14, (43, true)), (86, (13, false)), (4, (14, true)), (81, (20, false)), (6, (18, true)), (84, (35, false)), (11, (33, true)), (90, (62, false)), (20, (60, true)), (163, (39, false)), (13, (41, true)), (169, (78, false)), (26, (80, true)), (180, (92, false)), (217, (57, false)), (19, (59, true))], 225)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass17 : prefixOK db17 steps17 = true := by decide +kernel

private def db18 : List Clause := extend db17 steps17

private def steps18 : List Step := [
  ([(6, true), (28, false), (51, true), (101, true), (29, true), (15, true), (47, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (271, (69, false)), (272, (71, true)), (57, (8, false)), (2, (7, true)), (56, (70, false)), (62, (82, false)), (114, (23, false)), (7, (21, true)), (109, (27, false)), (115, (81, false)), (27, (83, true)), (51, (5, false)), (1, (3, true)), (52, (99, false)), (33, (100, true)), (126, (26, false)), (128, (25, false)), (8, (24, true)), (118, (72, false)), (24, (74, true)), (121, (75, false)), (25, (77, true)), (162, (32, false)), (10, (30, true)), (201, (53, false)), (17, (52, true))], 203),
  ([(108, false)], [(76, (9, false)), (205, (51, false)), (241, (90, false)), (247, (102, false)), (285, (105, false)), (313, (28, true)), (38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (34, (104, true)), (159, (29, false)), (246, (101, false)), (249, (110, false)), (321, (91, false)), (30, (92, true)), (108, (20, false)), (180, (41, false)), (228, (62, false)), (237, (80, false)), (240, (107, false)), (35, (106, true)), (74, (10, false)), (3, (11, true)), (69, (50, false)), (16, (48, true)), (72, (89, false)), (29, (87, true)), (136, (27, false)), (211, (54, false)), (215, (55, false)), (18, (56, true)), (174, (38, false)), (12, (36, true)), (94, (15, false)), (210, (86, false)), (273, (47, false)), (271, (69, false)), (311, (98, true)), (186, (44, false)), (231, (65, false)), (322, (6, true)), (58, (72, false)), (24, (74, true)), (60, (8, false)), (61, (81, false)), (64, (93, false)), (31, (95, true)), (120, (26, false)), (274, (25, false)), (8, (24, true)), (121, (75, false)), (25, (77, true)), (127, (99, false)), (33, (100, true)), (201, (53, false)), (17, (52, true))], 203),
  ([(6, false), (28, false), (77, true), (101, true)], [(38, (1, false)), (47, (4, false)), (55, (69, false)), (58, (72, false)), (61, (81, false)), (64, (93, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (24, (74, true)), (60, (8, false)), (120, (26, false)), (144, (29, false)), (146, (76, false)), (25, (75, true)), (121, (24, false)), (8, (25, true)), (125, (82, false)), (27, (83, true)), (51, (5, false)), (1, (3, true)), (46, (27, false)), (52, (99, false)), (33, (100, true)), (117, (23, false)), (7, (21, true))], 128),
  ([(56, false), (28, false), (101, true), (29, true), (51, true), (6, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (174, (38, false)), (12, (36, true)), (94, (15, false)), (133, (27, false)), (172, (54, false)), (210, (86, false)), (213, (89, false)), (29, (87, true)), (70, (9, false)), (216, (107, false)), (273, (47, false)), (271, (69, false)), (272, (71, true)), (57, (8, false)), (2, (7, true)), (56, (70, false)), (62, (82, false)), (114, (23, false)), (7, (21, true)), (115, (81, false)), (27, (83, true)), (51, (5, false)), (1, (3, true)), (52, (99, false)), (33, (100, true)), (126, (26, false)), (128, (25, false)), (8, (24, true)), (118, (72, false)), (24, (74, true)), (121, (75, false)), (25, (77, true)), (162, (32, false)), (10, (30, true)), (201, (53, false)), (17, (52, true))], 203)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass18 : prefixOK db18 steps18 = true := by decide +kernel

private def db19 : List Clause := extend db18 steps18

private def steps19 : List Step := [
  ([(28, false), (51, true), (101, true), (29, true), (107, true), (77, true), (10, true), (50, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (16, (48, true)), (67, (9, false)), (3, (11, true)), (72, (89, false)), (78, (110, false)), (136, (27, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (25, (75, true)), (121, (24, false)), (149, (88, false)), (29, (87, true)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (211, (54, false)), (323, (108, false)), (36, (109, true)), (206, (52, false)), (17, (53, true)), (242, (91, false)), (324, (6, false)), (325, (56, false)), (18, (55, true)), (209, (85, false)), (215, (106, false)), (35, (105, true)), (43, (0, false)), (0, (2, true)), (42, (86, false)), (28, (84, true)), (100, (15, false)), (232, (66, false)), (22, (68, true)), (189, (47, false)), (238, (90, false)), (30, (92, true)), (108, (20, false)), (180, (41, false)), (228, (62, false)), (237, (80, false)), (271, (69, false)), (272, (71, true)), (57, (8, false)), (2, (7, true)), (56, (70, false)), (62, (82, false)), (114, (23, false)), (7, (21, true)), (115, (81, false)), (27, (83, true)), (51, (5, false)), (1, (3, true)), (52, (99, false)), (33, (100, true)), (126, (26, false)), (8, (25, true))], 128),
  ([(7, false), (72, true), (29, true), (51, true), (101, true), (25, true)], [(56, (70, false)), (59, (73, false)), (24, (74, true)), (60, (8, false)), (62, (82, false)), (65, (94, false)), (120, (26, false)), (8, (24, true)), (121, (75, false)), (124, (81, false)), (27, (83, true)), (51, (5, false)), (117, (23, false)), (127, (99, false)), (33, (100, true)), (53, (4, false)), (1, (3, true)), (46, (27, false)), (9, (28, true)), (38, (1, false)), (110, (22, false)), (7, (21, true)), (112, (69, false)), (23, (71, true)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (146, (76, false)), (25, (77, true)), (149, (88, false)), (155, (97, false)), (158, (103, false)), (162, (32, false)), (10, (30, true)), (91, (15, false)), (192, (47, false)), (201, (53, false)), (17, (52, true))], 203),
  ([(71, false), (25, true), (101, true), (72, true), (29, true), (51, true), (21, true)], [(57, (8, false)), (114, (23, false)), (7, (22, true)), (110, (28, false)), (9, (27, true)), (37, (0, false)), (46, (3, false)), (113, (70, false)), (116, (82, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (162, (32, false)), (10, (31, true)), (92, (16, false)), (192, (47, false)), (285, (105, false)), (323, (108, false)), (327, (7, false)), (2, (6, true)), (55, (69, false)), (61, (81, false)), (27, (83, true)), (51, (5, false)), (1, (4, true)), (53, (100, false)), (33, (99, true)), (126, (26, false)), (8, (24, true))], 127),
  ([(15, false), (46, true), (86, true), (66, true)], [(91, (30, false)), (94, (36, false)), (97, (45, false)), (15, (47, true)), (99, (17, false)), (100, (84, false)), (28, (85, true)), (41, (1, false)), (101, (16, false)), (189, (68, false)), (22, (67, true)), (140, (28, false)), (192, (71, false)), (195, (95, false)), (209, (55, false))], 233)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass19 : prefixOK db19 steps19 = true := by decide +kernel

private def db20 : List Clause := extend db19 steps19

private def steps20 : List Step := [
  ([(16, false), (55, true), (86, true), (36, true)], [(92, (31, false)), (95, (37, false)), (12, (38, true)), (96, (17, false)), (98, (46, false)), (101, (85, false)), (28, (84, true)), (40, (0, false)), (100, (15, false)), (135, (29, false)), (174, (56, false)), (18, (54, true))], 208),
  ([(51, true), (29, true), (107, true), (10, true), (52, true)], [(17, (53, true)), (198, (50, false)), (201, (77, false)), (204, (101, false)), (207, (110, false)), (323, (108, false)), (36, (109, true)), (242, (91, false)), (248, (103, false)), (326, (28, false)), (9, (27, true)), (37, (0, false)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (16, (49, true)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (25, (76, true)), (122, (25, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (34, (104, true)), (285, (105, false)), (35, (106, true)), (44, (1, false)), (0, (2, true)), (42, (86, false)), (215, (55, false)), (327, (7, false)), (328, (71, false)), (330, (16, false)), (277, (47, true)), (99, (17, false)), (5, (15, true)), (97, (45, false)), (100, (84, false)), (28, (85, true)), (189, (68, false)), (22, (67, true)), (188, (46, false)), (195, (95, false)), (31, (94, true))], 233),
  ([(28, false), (25, true), (71, true), (95, true), (75, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (25, (77, true)), (123, (26, false)), (8, (24, true)), (118, (72, false)), (24, (74, true)), (60, (8, false)), (124, (81, false)), (127, (99, false)), (144, (29, false)), (149, (88, false)), (152, (94, false)), (31, (93, true)), (64, (6, false)), (2, (7, true)), (56, (70, false)), (23, (69, true)), (62, (82, false)), (27, (83, true)), (51, (5, false)), (1, (3, true)), (46, (27, false)), (112, (21, false)), (7, (23, true))], 117),
  ([(27, false), (86, true), (107, true), (10, true), (17, true), (68, true)], [(37, (0, false)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (22, (67, true)), (140, (28, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (188, (46, false)), (233, (85, false)), (28, (84, true)), (100, (15, false)), (5, (16, true)), (92, (31, false)), (10, (32, true)), (95, (37, false)), (12, (38, true)), (132, (29, false)), (162, (71, false)), (174, (56, false)), (208, (54, false)), (18, (55, true)), (212, (88, false)), (29, (89, true)), (72, (11, false)), (3, (9, true)), (73, (105, false)), (35, (106, true)), (44, (1, false)), (0, (2, true)), (76, (108, false))], 215)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass20 : prefixOK db20 steps20 = true := by decide +kernel

private def db21 : List Clause := extend db20 steps20

private def steps21 : List Step := [
  ([(28, false), (71, true), (99, true), (95, true), (75, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (25, (77, true)), (123, (26, false)), (147, (29, false)), (149, (88, false)), (152, (94, false)), (31, (93, true)), (64, (6, false)), (151, (27, false)), (155, (97, false)), (158, (103, false)), (193, (45, false)), (201, (53, false)), (323, (108, false)), (332, (25, true)), (125, (82, false)), (128, (100, false)), (33, (101, true)), (54, (5, false)), (1, (3, true)), (49, (81, false)), (27, (83, true)), (63, (8, false)), (2, (7, true)), (56, (70, false)), (23, (69, true)), (112, (21, false)), (7, (23, true))], 117),
  ([(47, false), (10, true), (107, true), (29, true), (99, true), (75, true)], [(99, (17, false)), (189, (68, false)), (192, (71, false)), (195, (95, false)), (323, (108, false)), (334, (28, false)), (9, (27, true)), (37, (0, false)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (22, (67, true)), (142, (72, false)), (148, (87, false)), (151, (93, false)), (31, (94, true)), (65, (7, false)), (154, (96, false)), (157, (102, false)), (188, (46, false)), (233, (85, false)), (333, (86, true)), (42, (2, false)), (0, (1, true)), (44, (106, false)), (35, (105, true)), (73, (9, false)), (3, (11, true)), (69, (50, false)), (16, (49, true)), (72, (89, false)), (29, (88, true)), (78, (110, false)), (36, (109, true)), (197, (52, false)), (210, (56, false)), (212, (55, false)), (18, (54, true)), (208, (84, false))], 214),
  ([(55, false), (29, true), (48, true), (10, true), (107, true)], [(173, (37, false)), (209, (85, false)), (212, (88, false)), (215, (106, false)), (35, (105, true)), (43, (0, false)), (73, (9, false)), (3, (11, true)), (69, (50, false)), (16, (49, true)), (72, (89, false)), (29, (87, true)), (78, (110, false)), (137, (28, false)), (9, (27, true)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (12, (38, true)), (96, (17, false)), (139, (66, false)), (142, (72, false)), (145, (75, false))], 148),
  ([(7, false), (25, true), (83, true), (72, true)], [(56, (70, false)), (59, (73, false)), (24, (74, true)), (60, (8, false)), (62, (82, false)), (27, (81, true)), (49, (3, false)), (61, (6, false)), (65, (94, false)), (115, (21, false)), (120, (26, false)), (8, (24, true)), (121, (75, false))], 124)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass21 : prefixOK db21 steps21 = true := by decide +kernel

private def db22 : List Clause := extend db21 steps21

private def steps22 : List Step := [
  ([(71, false), (83, true), (21, true), (7, true)], [(57, (8, false)), (2, (6, true)), (55, (69, false)), (58, (72, false)), (61, (81, false)), (27, (82, true)), (50, (4, false)), (64, (93, false)), (114, (23, false)), (7, (22, true)), (110, (28, false)), (113, (70, false))], 116),
  ([(27, false), (107, true), (55, true), (47, true), (99, true), (103, true)], [(37, (0, false)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (34, (104, true)), (159, (29, false)), (246, (101, false)), (33, (100, true)), (53, (4, false)), (1, (5, true)), (51, (83, false)), (128, (25, false)), (203, (52, false)), (249, (110, false)), (323, (108, false)), (36, (109, true)), (77, (10, false)), (242, (91, false)), (331, (51, true)), (337, (7, false)), (338, (71, false)), (277, (16, true)), (92, (31, false)), (10, (32, true)), (93, (17, false)), (95, (37, false)), (12, (38, true)), (98, (46, false)), (15, (45, true)), (97, (15, false)), (101, (85, false)), (174, (56, false)), (18, (54, true)), (190, (69, false)), (23, (70, true)), (113, (22, false)), (7, (23, true)), (208, (84, false)), (28, (86, true)), (42, (2, false)), (0, (1, true)), (38, (28, false)), (44, (106, false)), (35, (105, true)), (73, (9, false)), (3, (11, true)), (69, (50, false)), (16, (49, true)), (72, (89, false)), (29, (88, true))], 214),
  ([(45, false), (55, true), (36, true), (67, true), (17, true)], [(97, (15, false)), (5, (16, true)), (92, (31, false)), (95, (37, false)), (12, (38, true)), (98, (46, false)), (101, (85, false)), (135, (29, false)), (174, (56, false)), (18, (54, true)), (187, (66, false)), (22, (68, true)), (189, (47, false)), (190, (69, false)), (193, (93, false)), (208, (84, false)), (28, (86, true)), (42, (2, false)), (211, (87, false)), (214, (105, false))], 234),
  ([(63, false), (12, false), (90, true), (42, true), (58, true)], [(79, (18, false)), (82, (33, false)), (88, (60, false)), (220, (57, false)), (19, (59, true)), (183, (44, false)), (14, (43, true)), (86, (13, false)), (176, (40, false)), (185, (97, false)), (219, (62, false)), (20, (61, true)), (222, (65, false)), (225, (80, false)), (227, (91, false)), (30, (92, true)), (108, (20, false)), (6, (19, true)), (104, (64, false)), (180, (41, false)), (13, (39, true)), (229, (96, false)), (32, (98, true)), (156, (29, false)), (240, (107, false)), (243, (110, false)), (323, (108, false)), (36, (109, true)), (77, (10, false)), (206, (52, false)), (248, (103, false)), (331, (51, true)), (196, (48, false)), (199, (75, false)), (202, (99, false)), (335, (47, false)), (336, (55, false)), (339, (27, false)), (9, (28, true)), (38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (16, (50, true)), (69, (11, false)), (3, (9, true)), (70, (87, false)), (73, (105, false)), (35, (106, true)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (25, (77, true)), (123, (26, false)), (149, (88, false)), (29, (89, true)), (152, (94, false)), (198, (53, false)), (213, (56, false)), (18, (54, true)), (172, (36, false)), (12, (38, true)), (96, (17, false)), (208, (84, false)), (340, (45, false)), (15, (46, true)), (98, (16, false)), (5, (15, true)), (91, (30, false)), (10, (32, true)), (162, (71, false)), (191, (70, false)), (23, (69, true)), (55, (6, false)), (112, (21, false)), (7, (23, true)), (117, (83, false)), (334, (95, true)), (66, (8, false)), (2, (7, true)), (62, (82, false)), (27, (81, true)), (49, (3, false)), (1, (5, true)), (54, (101, false)), (33, (100, true)), (124, (24, false)), (8, (25, true))], 128)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass22 : prefixOK db22 steps22 = true := by decide +kernel

private def db23 : List Clause := extend db22 steps22

private def steps23 : List Step := [
  ([(12, false), (65, true), (90, true), (58, true)], [(79, (18, false)), (82, (33, false)), (85, (42, false)), (88, (60, false)), (323, (108, false)), (341, (63, false)), (21, (64, true)), (104, (19, false)), (6, (20, true)), (81, (14, false)), (108, (92, false)), (30, (91, true)), (167, (34, false)), (11, (35, true)), (165, (41, false)), (171, (80, false)), (179, (40, false)), (13, (39, true)), (227, (61, false)), (20, (62, true)), (219, (59, false)), (19, (57, true)), (223, (78, false)), (26, (79, true)), (230, (97, false))], 236),
  ([(35, false), (58, true), (90, true), (42, true)], [(84, (14, false)), (165, (41, false)), (168, (65, false)), (171, (80, false)), (300, (33, false)), (323, (108, false)), (342, (12, false)), (4, (13, true)), (80, (19, false)), (83, (34, false)), (86, (43, false)), (14, (44, true)), (89, (61, false)), (183, (59, false)), (19, (57, true)), (186, (98, false)), (217, (60, false)), (20, (62, true)), (220, (63, false)), (21, (64, true)), (223, (78, false)), (26, (79, true)), (228, (92, false)), (30, (91, true)), (179, (40, false)), (13, (39, true)), (230, (97, false)), (32, (96, true)), (154, (27, false))], 236),
  ([(91, false), (58, true), (42, true), (90, true)], [(107, (19, false)), (179, (40, false)), (227, (61, false)), (236, (79, false)), (239, (106, false)), (242, (109, false)), (300, (33, false)), (317, (96, false)), (321, (97, true)), (155, (28, false)), (185, (43, false)), (14, (44, true)), (87, (14, false)), (177, (41, false)), (13, (39, true)), (183, (59, false)), (19, (57, true)), (186, (98, false)), (217, (60, false)), (20, (62, true)), (220, (63, false)), (223, (78, false)), (26, (80, true)), (171, (35, false)), (11, (34, true)), (83, (13, false)), (4, (12, true)), (79, (18, false)), (6, (20, true)), (105, (65, false)), (21, (64, true)), (108, (92, false))], 167),
  ([(92, false), (90, true)], [(108, (20, false)), (180, (41, false)), (228, (62, false)), (237, (80, false)), (240, (107, false)), (243, (110, false)), (311, (98, true)), (156, (29, false)), (186, (44, false)), (231, (65, false)), (323, (108, false)), (36, (109, true)), (77, (10, false)), (206, (52, false)), (242, (91, false)), (248, (103, false)), (331, (51, true)), (196, (48, false)), (199, (75, false)), (202, (99, false)), (335, (47, false)), (336, (55, false)), (339, (27, false)), (9, (28, true)), (38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (16, (50, true)), (69, (11, false)), (3, (9, true)), (70, (87, false)), (73, (105, false)), (35, (106, true)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (25, (77, true)), (123, (26, false)), (149, (88, false)), (29, (89, true)), (152, (94, false)), (155, (97, false)), (198, (53, false)), (213, (56, false)), (18, (54, true)), (172, (36, false)), (12, (38, true)), (96, (17, false)), (208, (84, false)), (340, (45, false)), (15, (46, true)), (98, (16, false)), (5, (15, true)), (91, (30, false)), (10, (32, true)), (162, (71, false)), (191, (70, false)), (23, (69, true)), (55, (6, false)), (112, (21, false)), (7, (23, true)), (117, (83, false)), (334, (95, true)), (66, (8, false)), (2, (7, true)), (62, (82, false)), (27, (81, true)), (49, (3, false)), (1, (5, true)), (54, (101, false)), (33, (100, true)), (124, (24, false)), (8, (25, true))], 128)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass23 : prefixOK db23 steps23 = true := by decide +kernel

private def db24 : List Clause := extend db23 steps23

private def steps24 : List Step := [
  ([(105, false), (55, true), (27, false), (11, true)], [(37, (0, false)), (46, (3, false)), (73, (9, false)), (3, (10, true)), (68, (49, false)), (71, (88, false)), (74, (106, false)), (77, (109, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (16, (50, true)), (138, (29, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (29, (89, true)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (198, (53, false)), (213, (56, false)), (18, (54, true)), (208, (84, false))], 214),
  ([(82, false), (75, true), (53, true), (100, true), (3, true)], [(50, (4, false)), (1, (5, true)), (48, (29, false)), (51, (83, false)), (54, (101, false)), (33, (99, true)), (62, (7, false)), (116, (22, false)), (125, (25, false)), (127, (24, false)), (8, (26, true)), (120, (74, false)), (123, (77, false)), (25, (76, true)), (146, (28, false)), (9, (27, true)), (37, (0, false)), (109, (21, false)), (7, (23, true)), (114, (71, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (24, (73, true)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (200, (52, false)), (17, (51, true))], 202),
  ([(70, false), (82, true), (21, true), (8, true)], [(56, (7, false)), (2, (6, true)), (55, (69, false)), (58, (72, false)), (61, (81, false)), (27, (83, true)), (51, (5, false)), (64, (93, false)), (113, (22, false)), (7, (23, true)), (111, (29, false)), (114, (71, false))], 117),
  ([(55, true), (71, false), (106, true), (27, false), (11, true)], [(37, (0, false)), (46, (3, false)), (57, (8, false)), (109, (21, false)), (114, (23, false)), (7, (22, true)), (110, (28, false)), (113, (70, false)), (116, (82, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (162, (32, false)), (10, (31, true)), (92, (16, false)), (192, (47, false)), (323, (108, false)), (346, (105, false)), (35, (107, true)), (45, (2, false)), (0, (1, true)), (41, (85, false)), (216, (56, false)), (18, (54, true)), (208, (84, false)), (28, (86, true)), (102, (17, false)), (5, (15, true)), (97, (45, false)), (15, (46, true)), (188, (67, false)), (22, (68, true)), (141, (29, false)), (194, (94, false)), (31, (95, true))], 234)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass24 : prefixOK db24 steps24 = true := by decide +kernel

private def db25 : List Clause := extend db24 steps24

private def steps25 : List Step := [
  ([(71, false), (27, false), (106, true), (11, true)], [(37, (0, false)), (46, (3, false)), (57, (8, false)), (109, (21, false)), (114, (23, false)), (7, (22, true)), (110, (28, false)), (113, (70, false)), (116, (82, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (162, (32, false)), (10, (31, true)), (92, (16, false)), (192, (47, false)), (323, (108, false)), (349, (55, true)), (173, (37, false)), (12, (38, true)), (96, (17, false)), (5, (15, true)), (97, (45, false)), (15, (46, true)), (100, (84, false)), (135, (29, false)), (174, (56, false)), (188, (67, false)), (22, (68, true)), (194, (94, false)), (31, (95, true)), (209, (85, false)), (28, (86, true)), (42, (2, false)), (0, (1, true)), (212, (88, false)), (29, (89, true))], 234),
  ([(55, true), (86, true), (106, true), (27, false), (11, true)], [(37, (0, false)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (323, (108, false)), (330, (16, false)), (346, (105, false)), (35, (107, true)), (45, (2, false)), (0, (1, true)), (38, (28, false)), (41, (85, false)), (28, (84, true)), (100, (15, false)), (5, (17, true)), (93, (32, false)), (10, (31, true)), (96, (38, false)), (12, (37, true)), (99, (47, false)), (161, (70, false)), (208, (54, false)), (18, (56, true)), (213, (89, false)), (29, (88, true)), (71, (10, false)), (3, (9, true))], 216),
  ([(95, false), (106, true), (11, true), (53, true), (104, true), (28, true)], [(66, (8, false)), (153, (29, false)), (9, (27, true)), (37, (0, false)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (157, (102, false)), (34, (103, true)), (195, (47, false)), (245, (100, false)), (248, (109, false)), (323, (108, false)), (36, (110, true)), (243, (92, false)), (347, (82, false)), (348, (70, false)), (350, (71, false)), (23, (69, true)), (55, (6, false)), (2, (7, true)), (59, (73, false)), (24, (74, true)), (65, (94, false)), (120, (26, false)), (190, (45, false)), (15, (46, true)), (98, (16, false)), (188, (67, false)), (22, (68, true)), (234, (86, false)), (351, (55, true)), (173, (37, false)), (12, (38, true)), (96, (17, false)), (5, (15, true)), (100, (84, false)), (28, (85, true)), (41, (1, false)), (0, (2, true)), (45, (107, false)), (35, (105, true)), (73, (9, false)), (3, (10, true)), (68, (49, false)), (16, (50, true)), (71, (88, false)), (29, (89, true)), (174, (56, false))], 209),
  ([(8, true), (71, true), (21, true), (82, true), (46, true), (93, true)], [(305, (69, false)), (23, (70, true)), (56, (7, false)), (2, (6, true)), (58, (72, false)), (61, (81, false)), (27, (83, true)), (51, (5, false)), (113, (22, false)), (7, (23, true)), (111, (29, false))], 117)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass25 : prefixOK db25 steps25 = true := by decide +kernel

private def db26 : List Clause := extend db25 steps25

private def steps26 : List Step := [
  ([(27, false), (53, true), (104, true), (95, true), (106, true), (11, true)], [(37, (0, false)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (31, (94, true)), (65, (7, false)), (152, (28, false)), (154, (96, false)), (157, (102, false)), (34, (103, true)), (194, (46, false)), (245, (100, false)), (248, (109, false)), (323, (108, false)), (36, (110, true)), (243, (92, false)), (347, (82, false)), (350, (71, false)), (353, (8, true)), (60, (74, false)), (24, (73, true)), (63, (83, false)), (27, (81, true)), (61, (6, false)), (119, (25, false)), (124, (24, false)), (8, (26, true)), (123, (77, false)), (25, (76, true)), (129, (101, false)), (33, (99, true)), (200, (52, false)), (17, (51, true))], 202),
  ([(76, false), (100, true), (53, true), (24, true)], [(122, (25, false)), (8, (26, true)), (120, (74, false)), (123, (77, false)), (126, (83, false)), (129, (101, false)), (33, (99, true)), (52, (3, false)), (146, (28, false)), (200, (52, false)), (17, (51, true)), (196, (48, false)), (199, (75, false))], 202),
  ([(81, false), (55, true), (29, false), (106, true), (11, true), (53, true)], [(39, (2, false)), (48, (5, false)), (49, (3, false)), (1, (4, true)), (47, (28, false)), (50, (82, false)), (53, (100, false)), (61, (6, false)), (111, (23, false)), (115, (21, false)), (7, (22, true)), (113, (70, false)), (124, (24, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (323, (108, false)), (354, (27, false)), (355, (76, false)), (25, (75, true)), (199, (51, false)), (17, (52, true)), (197, (49, false)), (16, (48, true)), (67, (9, false)), (3, (10, true)), (71, (88, false)), (29, (87, true)), (77, (109, false)), (36, (110, true)), (211, (54, false)), (18, (56, true)), (210, (86, false)), (216, (107, false)), (35, (105, true)), (43, (0, false)), (0, (1, true)), (41, (85, false)), (28, (84, true)), (100, (15, false)), (232, (66, false)), (22, (67, true)), (188, (46, false)), (238, (90, false)), (243, (92, false)), (30, (91, true)), (107, (19, false)), (179, (40, false)), (227, (61, false)), (236, (79, false)), (254, (71, false)), (23, (69, true)), (160, (30, false)), (10, (31, true)), (92, (16, false)), (5, (17, true)), (99, (47, false)), (15, (45, true))], 190),
  ([(69, false), (82, true), (28, true), (11, true), (53, true), (106, true), (29, false), (46, true)], [(39, (2, false)), (48, (5, false)), (55, (6, false)), (111, (23, false)), (112, (21, false)), (7, (22, true)), (113, (70, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (160, (30, false)), (10, (31, true)), (92, (16, false)), (190, (45, false)), (15, (47, true)), (99, (17, false)), (5, (15, true)), (94, (36, false)), (12, (37, true)), (100, (84, false)), (173, (55, false)), (192, (71, false)), (323, (108, false)), (354, (27, false)), (356, (81, false)), (27, (83, true)), (63, (8, false)), (2, (7, true)), (59, (73, false)), (24, (72, true)), (65, (94, false)), (31, (93, true)), (118, (24, false)), (126, (26, false)), (8, (25, true)), (122, (76, false)), (25, (75, true)), (128, (100, false)), (199, (51, false)), (17, (52, true)), (197, (49, false)), (16, (48, true)), (67, (9, false)), (3, (10, true)), (71, (88, false)), (29, (87, true)), (77, (109, false)), (36, (110, true)), (211, (54, false)), (18, (56, true)), (210, (86, false)), (28, (85, true)), (41, (1, false)), (0, (0, true)), (43, (105, false)), (35, (107, true))], 216)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass26 : prefixOK db26 steps26 = true := by decide +kernel

private def db27 : List Clause := extend db26 steps26

private def steps27 : List Step := [
  ([(82, true), (46, true), (106, true), (11, true), (53, true), (71, true), (28, true), (29, false)], [(39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (323, (108, false)), (354, (27, false)), (357, (69, false)), (23, (70, true)), (56, (7, false)), (113, (22, false)), (7, (21, true)), (115, (81, false)), (27, (83, true)), (63, (8, false)), (2, (6, true)), (58, (72, false)), (24, (73, true)), (64, (93, false)), (31, (94, true)), (119, (25, false)), (126, (26, false)), (8, (24, true)), (121, (75, false)), (25, (76, true)), (127, (99, false)), (161, (31, false)), (10, (30, true)), (91, (15, false)), (200, (52, false)), (17, (51, true)), (196, (48, false)), (16, (49, true)), (68, (10, false)), (3, (9, true)), (70, (87, false)), (29, (88, true)), (73, (105, false)), (35, (107, true)), (212, (55, false)), (216, (56, false)), (18, (54, true)), (172, (36, false)), (12, (37, true)), (95, (16, false)), (5, (17, true)), (99, (47, false)), (15, (45, true)), (102, (86, false)), (187, (66, false)), (22, (67, true)), (208, (84, false)), (28, (85, true)), (41, (1, false)), (0, (0, true))], 233),
  ([(54, false), (46, true), (68, true), (15, true), (38, true)], [(172, (36, false)), (12, (37, true)), (95, (16, false)), (5, (17, true)), (93, (32, false)), (99, (47, false)), (15, (45, true)), (102, (86, false)), (134, (28, false)), (173, (55, false)), (187, (66, false)), (22, (67, true)), (190, (69, false)), (193, (93, false)), (208, (84, false)), (28, (85, true)), (41, (1, false)), (211, (87, false)), (214, (105, false))], 233),
  ([(85, false), (54, true), (106, true), (2, true)], [(41, (1, false)), (0, (0, true)), (37, (27, false)), (40, (84, false)), (43, (105, false)), (35, (107, true)), (75, (11, false)), (101, (16, false)), (209, (55, false)), (18, (56, true)), (174, (38, false)), (210, (86, false)), (213, (89, false))], 216),
  ([(9, true), (25, true), (28, true), (54, true), (81, true), (77, true), (53, true), (50, true), (11, true)], [(3, (10, true)), (68, (49, false)), (16, (48, true)), (71, (88, false)), (74, (106, false)), (77, (109, false)), (136, (27, false)), (9, (29, true)), (39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (141, (68, false)), (144, (74, false)), (150, (89, false)), (29, (87, true)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (196, (51, false)), (17, (52, true)), (200, (76, false)), (25, (75, true)), (121, (24, false)), (8, (26, true)), (126, (83, false)), (27, (82, true)), (50, (4, false)), (1, (3, true)), (52, (99, false)), (62, (7, false)), (116, (22, false)), (7, (21, true)), (112, (69, false)), (129, (101, false)), (33, (100, true))], 203)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass27 : prefixOK db27 steps27 = true := by decide +kernel

private def db28 : List Clause := extend db27 steps27

private def steps28 : List Step := [
  ([(46, true), (71, true), (28, true), (53, true), (11, true), (106, true), (29, false)], [(39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (323, (108, false)), (354, (27, false)), (358, (82, true)), (50, (4, false)), (1, (3, true)), (49, (81, false)), (52, (99, false)), (62, (7, false)), (116, (22, false)), (7, (21, true)), (112, (69, false)), (23, (70, true)), (125, (25, false)), (161, (31, false)), (10, (30, true)), (91, (15, false)), (359, (54, false)), (360, (85, false)), (361, (9, true)), (67, (48, false)), (16, (49, true)), (68, (10, false)), (70, (87, false)), (29, (88, true)), (73, (105, false)), (35, (107, true)), (197, (52, false)), (17, (51, true)), (199, (75, false)), (25, (76, true)), (212, (55, false)), (18, (56, true)), (210, (86, false)), (28, (84, true)), (40, (0, false)), (0, (1, true))], 216),
  ([(54, true), (46, false), (68, true), (38, true), (106, true), (2, true)], [(98, (16, false)), (188, (67, false)), (22, (66, true)), (139, (27, false)), (187, (45, false)), (191, (70, false)), (194, (94, false)), (232, (84, false)), (251, (85, true)), (41, (1, false)), (0, (0, true)), (43, (105, false)), (35, (107, true)), (75, (11, false)), (209, (55, false)), (18, (56, true)), (210, (86, false)), (213, (89, false))], 216),
  ([(71, true), (90, true)], [(323, (108, false)), (345, (92, false)), (30, (91, true)), (107, (19, false)), (179, (40, false)), (227, (61, false)), (236, (79, false)), (239, (106, false)), (242, (109, false)), (36, (110, true)), (78, (11, false)), (207, (53, false)), (249, (104, false)), (317, (96, false)), (321, (97, true)), (155, (28, false)), (185, (43, false)), (230, (64, false)), (352, (95, false)), (354, (27, false)), (9, (29, true)), (39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (156, (98, false)), (362, (46, true)), (98, (16, false)), (188, (67, false)), (22, (66, true)), (187, (45, false)), (191, (70, false)), (23, (69, true)), (55, (6, false)), (112, (21, false)), (7, (22, true)), (116, (82, false)), (160, (30, false)), (10, (31, true)), (194, (94, false)), (31, (93, true)), (232, (84, false)), (363, (54, true)), (172, (36, false)), (12, (37, true)), (173, (55, false)), (211, (87, false)), (29, (88, true)), (71, (10, false)), (3, (9, true)), (67, (48, false)), (16, (49, true)), (73, (105, false)), (35, (107, true)), (197, (52, false)), (17, (51, true)), (199, (75, false)), (25, (76, true)), (122, (25, false)), (202, (99, false)), (216, (56, false)), (356, (81, false)), (27, (83, true)), (63, (8, false)), (2, (7, true)), (59, (73, false)), (24, (72, true)), (118, (24, false)), (8, (26, true))], 126),
  ([(7, false), (25, true), (81, true), (74, true)], [(56, (70, false)), (59, (73, false)), (24, (72, true)), (58, (6, false)), (62, (82, false)), (27, (83, true)), (51, (5, false)), (63, (8, false)), (65, (94, false)), (117, (23, false)), (118, (24, false)), (8, (26, true)), (123, (77, false))], 126)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass28 : prefixOK db28 steps28 = true := by decide +kernel

private def db29 : List Clause := extend db28 steps28

private def steps29 : List Step := [
  ([(54, false), (90, true)], [(172, (36, false)), (208, (84, false)), (211, (87, false)), (214, (105, false)), (323, (108, false)), (345, (92, false)), (30, (91, true)), (107, (19, false)), (179, (40, false)), (227, (61, false)), (236, (79, false)), (239, (106, false)), (35, (107, true)), (45, (2, false)), (75, (11, false)), (216, (56, false)), (242, (109, false)), (36, (110, true)), (207, (53, false)), (249, (104, false)), (317, (96, false)), (321, (97, true)), (155, (28, false)), (185, (43, false)), (230, (64, false)), (352, (95, false)), (354, (27, false)), (9, (29, true)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (12, (37, true)), (95, (16, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (29, (88, true)), (71, (10, false)), (3, (9, true)), (67, (48, false)), (16, (49, true)), (156, (98, false)), (173, (55, false)), (197, (52, false)), (17, (51, true)), (199, (75, false)), (25, (76, true)), (122, (25, false)), (202, (99, false)), (356, (81, false)), (364, (71, true)), (57, (8, false)), (192, (47, false)), (365, (7, false)), (2, (6, true)), (55, (69, false)), (58, (72, false)), (24, (73, true)), (64, (93, false)), (31, (94, true)), (194, (46, false)), (15, (45, true)), (97, (15, false)), (5, (17, true)), (102, (86, false)), (28, (85, true)), (41, (1, false)), (0, (0, true)), (187, (66, false)), (22, (67, true))], 233),
  ([(90, true)], [(323, (108, false)), (345, (92, false)), (30, (91, true)), (107, (19, false)), (179, (40, false)), (227, (61, false)), (236, (79, false)), (239, (106, false)), (242, (109, false)), (36, (110, true)), (78, (11, false)), (207, (53, false)), (249, (104, false)), (317, (96, false)), (321, (97, true)), (155, (28, false)), (185, (43, false)), (230, (64, false)), (352, (95, false)), (354, (27, false)), (9, (29, true)), (39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (156, (98, false)), (364, (71, true)), (57, (8, false)), (192, (47, false)), (366, (54, false)), (360, (85, false)), (251, (46, false)), (15, (45, true)), (97, (15, false)), (187, (66, false)), (22, (67, true)), (190, (69, false)), (193, (93, false)), (31, (94, true)), (65, (7, false)), (2, (6, true)), (58, (72, false)), (24, (73, true)), (61, (81, false)), (119, (25, false)), (361, (9, true)), (67, (48, false)), (16, (49, true)), (68, (10, false)), (70, (87, false)), (29, (88, true)), (73, (105, false)), (35, (107, true)), (197, (52, false)), (17, (51, true)), (199, (75, false)), (25, (76, true)), (202, (99, false)), (212, (55, false)), (18, (56, true)), (210, (86, false)), (28, (84, true)), (40, (0, false)), (0, (1, true))], 216),
  ([(28, false), (77, true), (25, true), (53, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (25, (75, true)), (121, (24, false)), (8, (26, true)), (120, (74, false)), (24, (72, true)), (58, (6, false)), (126, (83, false)), (129, (101, false)), (142, (27, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (199, (51, false)), (17, (52, true)), (203, (100, false)), (33, (99, true)), (52, (3, false)), (1, (5, true)), (48, (29, false)), (206, (109, false)), (244, (102, false)), (34, (104, true)), (249, (110, false)), (36, (108, true)), (76, (9, false)), (241, (90, false)), (285, (105, false)), (321, (91, false)), (30, (92, true)), (108, (20, false)), (180, (41, false)), (228, (62, false)), (237, (80, false)), (240, (107, false)), (35, (106, true)), (74, (10, false)), (3, (11, true)), (69, (50, false)), (16, (48, true)), (72, (89, false)), (29, (87, true)), (211, (54, false)), (215, (55, false)), (18, (56, true)), (174, (38, false)), (12, (36, true)), (94, (15, false)), (210, (86, false)), (273, (47, false)), (271, (69, false)), (272, (71, true)), (57, (8, false)), (2, (7, true)), (56, (70, false)), (62, (82, false)), (27, (81, true)), (114, (23, false)), (7, (21, true))], 115),
  ([(77, true), (53, true), (25, true), (54, true), (81, true), (88, true), (11, true), (27, true)], [(323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (368, (28, false)), (9, (29, true)), (39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (150, (89, false)), (29, (87, true)), (70, (9, false)), (3, (10, true)), (68, (49, false)), (16, (48, true)), (74, (106, false)), (35, (107, true)), (77, (109, false)), (36, (110, true)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (196, (51, false)), (17, (52, true)), (200, (76, false)), (25, (75, true)), (121, (24, false)), (8, (26, true)), (126, (83, false)), (27, (82, true)), (50, (4, false)), (1, (3, true)), (52, (99, false)), (62, (7, false)), (116, (22, false)), (7, (21, true)), (112, (69, false)), (129, (101, false)), (33, (100, true))], 203)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass29 : prefixOK db29 steps29 = true := by decide +kernel

private def db30 : List Clause := extend db29 steps29

private def steps30 : List Step := [
  ([(77, false), (27, true), (46, true), (85, true), (2, true), (25, true)], [(123, (26, false)), (8, (24, true)), (118, (72, false)), (121, (75, false)), (124, (81, false)), (127, (99, false)), (147, (29, false)), (9, (28, true)), (38, (1, false)), (0, (0, true)), (40, (84, false)), (28, (86, true)), (43, (105, false)), (47, (4, false)), (102, (17, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (24, (74, true)), (60, (8, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (201, (53, false)), (210, (56, false)), (234, (68, false)), (22, (66, true)), (187, (45, false)), (15, (47, true)), (192, (71, false)), (195, (95, false)), (31, (93, true)), (64, (6, false)), (2, (7, true)), (56, (70, false)), (23, (69, true)), (62, (82, false)), (27, (83, true)), (51, (5, false)), (1, (3, true)), (112, (21, false)), (7, (23, true))], 117),
  ([(27, true), (46, true), (11, true), (25, true), (54, true), (81, true), (88, true), (85, true), (2, true)], [(323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (370, (77, false)), (369, (53, true)), (198, (50, false)), (204, (101, false)), (207, (110, false)), (36, (109, true)), (77, (10, false)), (3, (9, true)), (67, (48, false)), (16, (49, true)), (70, (87, false)), (29, (89, true)), (137, (28, false)), (9, (29, true)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (141, (68, false)), (144, (74, false))], 150),
  ([(63, false), (58, true), (35, true)], [(103, (18, false)), (166, (33, false)), (11, (34, true)), (83, (13, false)), (164, (40, false)), (167, (64, false)), (170, (79, false)), (220, (57, false)), (19, (59, true)), (183, (44, false)), (219, (62, false)), (222, (65, false)), (225, (80, false)), (26, (78, true)), (229, (96, false)), (235, (90, false)), (323, (108, false)), (342, (12, false)), (4, (14, true)), (81, (20, false)), (6, (19, true)), (107, (91, false)), (30, (92, true)), (180, (41, false)), (13, (39, true)), (175, (42, false)), (14, (43, true)), (185, (97, false)), (32, (98, true)), (156, (29, false)), (240, (107, false)), (243, (110, false)), (36, (109, true)), (77, (10, false)), (206, (52, false)), (248, (103, false)), (331, (51, true)), (196, (48, false)), (199, (75, false)), (202, (99, false)), (335, (47, false)), (336, (55, false)), (339, (27, false)), (9, (28, true)), (38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (16, (50, true)), (69, (11, false)), (3, (9, true)), (70, (87, false)), (73, (105, false)), (35, (106, true)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (25, (77, true)), (123, (26, false)), (149, (88, false)), (29, (89, true)), (152, (94, false)), (198, (53, false)), (213, (56, false)), (18, (54, true)), (172, (36, false)), (12, (38, true)), (96, (17, false)), (208, (84, false)), (340, (45, false)), (15, (46, true)), (98, (16, false)), (5, (15, true)), (91, (30, false)), (10, (32, true)), (162, (71, false)), (191, (70, false)), (23, (69, true)), (55, (6, false)), (112, (21, false)), (7, (23, true)), (117, (83, false)), (334, (95, true)), (66, (8, false)), (2, (7, true)), (62, (82, false)), (27, (81, true)), (49, (3, false)), (1, (5, true)), (54, (101, false)), (33, (100, true)), (124, (24, false)), (8, (25, true))], 128),
  ([(43, false), (65, true)], [(86, (13, false)), (176, (40, false)), (182, (58, false)), (185, (97, false)), (323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (13, (41, true)), (165, (35, false)), (177, (44, false)), (180, (92, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (372, (63, false)), (21, (64, true)), (104, (19, false)), (6, (20, true)), (81, (14, false)), (4, (12, true)), (82, (33, false)), (11, (34, true)), (85, (42, false))], 167)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass30 : prefixOK db30 steps30 = true := by decide +kernel

private def db31 : List Clause := extend db30 steps30

private def steps31 : List Step := [
  ([(58, true), (65, true), (12, true), (57, true)], [(19, (59, true)), (183, (44, false)), (219, (62, false)), (225, (80, false)), (323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (20, (61, true)), (89, (13, false)), (4, (14, true)), (81, (20, false)), (6, (19, true)), (84, (35, false)), (104, (64, false)), (21, (63, true)), (107, (91, false)), (166, (33, false)), (11, (34, true)), (164, (40, false)), (13, (41, true)), (170, (79, false)), (26, (78, true)), (180, (92, false)), (229, (96, false))], 235),
  ([(98, false)], [(156, (29, false)), (186, (44, false)), (231, (65, false)), (323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (373, (43, false)), (14, (42, true)), (85, (12, false)), (181, (57, false)), (184, (96, false)), (374, (58, true)), (218, (61, false)), (20, (62, true)), (90, (14, false)), (4, (13, true)), (80, (19, false)), (6, (20, true)), (83, (34, false)), (108, (92, false)), (219, (59, false)), (221, (64, false)), (21, (63, true)), (166, (33, false)), (11, (35, true)), (165, (41, false)), (13, (40, true)), (171, (80, false)), (26, (79, true)), (179, (91, false))], 224),
  ([(34, false), (43, true), (14, true)], [(83, (13, false)), (4, (12, true)), (79, (18, false)), (82, (33, false)), (85, (42, false)), (14, (44, true)), (88, (60, false)), (164, (40, false)), (167, (64, false)), (170, (79, false)), (177, (41, false)), (13, (39, true)), (178, (90, false)), (183, (59, false)), (186, (98, false)), (311, (92, false)), (30, (91, true)), (107, (19, false)), (6, (20, true)), (105, (65, false)), (21, (63, true)), (220, (57, false)), (19, (58, true)), (218, (61, false)), (20, (62, true)), (229, (96, false)), (32, (97, true)), (155, (28, false)), (239, (106, false)), (242, (109, false)), (323, (108, false)), (36, (110, true)), (78, (11, false)), (207, (53, false)), (249, (104, false)), (352, (95, false)), (354, (27, false)), (9, (29, true)), (39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (364, (71, true)), (57, (8, false)), (192, (47, false)), (366, (54, false)), (360, (85, false)), (251, (46, false)), (15, (45, true)), (97, (15, false)), (187, (66, false)), (22, (67, true)), (190, (69, false)), (193, (93, false)), (31, (94, true)), (65, (7, false)), (2, (6, true)), (58, (72, false)), (24, (73, true)), (61, (81, false)), (119, (25, false)), (361, (9, true)), (67, (48, false)), (16, (49, true)), (68, (10, false)), (70, (87, false)), (29, (88, true)), (73, (105, false)), (35, (107, true)), (197, (52, false)), (17, (51, true)), (199, (75, false)), (25, (76, true)), (202, (99, false)), (212, (55, false)), (18, (56, true)), (210, (86, false)), (28, (84, true)), (40, (0, false)), (0, (1, true))], 216),
  ([(58, false)], [(182, (43, false)), (218, (61, false)), (221, (64, false)), (224, (79, false)), (323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (20, (62, true)), (90, (14, false)), (219, (59, false)), (228, (92, false)), (235, (78, false)), (26, (80, true)), (171, (35, false)), (238, (105, false)), (375, (98, false)), (376, (34, false)), (11, (33, true)), (82, (12, false)), (4, (13, true)), (80, (19, false)), (6, (20, true)), (105, (65, false)), (21, (63, true))], 166)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass31 : prefixOK db31 steps31 = true := by decide +kernel

private def db32 : List Clause := extend db31 steps31

private def steps32 : List Step := [
  ([(69, false), (81, true), (23, true), (7, true)], [(55, (6, false)), (2, (8, true)), (57, (71, false)), (60, (74, false)), (63, (83, false)), (27, (82, true)), (50, (4, false)), (66, (95, false)), (112, (21, false)), (7, (22, true)), (110, (28, false)), (113, (70, false))], 116),
  ([(56, false), (46, true), (15, true), (68, true), (2, true)], [(174, (38, false)), (210, (86, false)), (213, (89, false)), (216, (107, false)), (323, (108, false)), (359, (54, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (35, (106, true)), (44, (1, false)), (0, (0, true)), (37, (27, false)), (40, (84, false)), (28, (85, true)), (74, (10, false)), (101, (16, false)), (5, (17, true)), (93, (32, false)), (99, (47, false)), (15, (45, true)), (187, (66, false)), (22, (67, true)), (140, (28, false)), (9, (29, true)), (48, (5, false)), (111, (23, false)), (138, (50, false)), (144, (74, false)), (147, (77, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (190, (69, false)), (193, (93, false)), (31, (94, true)), (65, (7, false)), (209, (55, false))], 233),
  ([(70, false), (25, true), (27, true), (81, true), (2, true), (68, true), (38, true), (32, true)], [(56, (7, false)), (113, (22, false)), (161, (31, false)), (10, (30, true)), (91, (15, false)), (160, (69, false)), (191, (46, false)), (323, (108, false)), (359, (54, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (375, (98, false)), (377, (58, false)), (379, (56, false)), (18, (55, true)), (173, (37, false)), (12, (36, true)), (209, (85, false)), (212, (88, false)), (215, (106, false)), (35, (107, true)), (75, (11, false)), (240, (92, false)), (370, (77, false)), (369, (53, true)), (198, (50, false)), (204, (101, false)), (207, (110, false)), (36, (109, true)), (77, (10, false)), (3, (9, true)), (67, (48, false)), (16, (49, true)), (70, (87, false)), (29, (89, true)), (137, (28, false)), (9, (29, true)), (48, (5, false)), (111, (23, false)), (7, (21, true)), (144, (74, false))], 150),
  ([(100, false), (2, true), (27, true), (68, true), (38, true), (95, true), (32, true), (23, true), (74, true), (5, true)], [(53, (4, false)), (1, (3, true)), (49, (81, false)), (52, (99, false)), (128, (25, false)), (203, (52, false)), (245, (103, false)), (323, (108, false)), (365, (7, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (375, (98, false)), (377, (58, false)), (378, (69, false)), (380, (70, false)), (23, (71, true)), (57, (8, false)), (2, (6, true)), (58, (72, false)), (24, (73, true)), (64, (93, false)), (31, (94, true)), (143, (28, false)), (9, (29, true)), (138, (50, false)), (147, (77, false)), (150, (89, false)), (159, (104, false)), (34, (102, true)), (192, (47, false)), (194, (46, false)), (15, (45, true)), (97, (15, false)), (187, (66, false)), (22, (67, true)), (233, (85, false)), (359, (54, false)), (379, (56, false)), (18, (55, true)), (173, (37, false)), (12, (36, true)), (212, (88, false)), (29, (87, true)), (70, (9, false)), (215, (106, false)), (35, (107, true)), (75, (11, false)), (3, (10, true)), (68, (49, false)), (16, (48, true)), (77, (109, false)), (36, (110, true)), (196, (51, false)), (17, (53, true)), (204, (101, false))], 207)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass32 : prefixOK db32 steps32 = true := by decide +kernel

private def db33 : List Clause := extend db32 steps32

private def steps33 : List Step := [
  ([(54, true), (56, true), (100, true), (29, false), (28, true)], [(18, (55, true)), (39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (173, (37, false)), (12, (36, true)), (94, (15, false)), (133, (27, false)), (209, (85, false)), (212, (88, false)), (29, (87, true)), (70, (9, false)), (215, (106, false)), (251, (46, false)), (323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (35, (107, true)), (75, (11, false)), (3, (10, true)), (68, (49, false)), (16, (48, true)), (77, (109, false)), (36, (110, true)), (196, (51, false)), (207, (53, false)), (17, (52, true)), (200, (76, false)), (25, (75, true)), (121, (24, false)), (240, (92, false)), (362, (71, true)), (57, (8, false)), (192, (47, false)), (15, (45, true)), (187, (66, false)), (22, (67, true)), (190, (69, false)), (193, (93, false)), (31, (94, true)), (65, (7, false)), (2, (6, true)), (58, (72, false)), (24, (73, true)), (61, (81, false)), (119, (25, false)), (8, (26, true)), (126, (83, false)), (27, (82, true)), (50, (4, false)), (1, (3, true)), (52, (99, false)), (33, (101, true)), (116, (22, false)), (7, (21, true))], 129),
  ([(53, false), (104, true), (100, true)], [(198, (50, false)), (201, (77, false)), (204, (101, false)), (33, (99, true)), (52, (3, false)), (127, (24, false)), (202, (51, false)), (207, (110, false)), (244, (102, false)), (34, (103, true)), (158, (28, false)), (248, (109, false)), (36, (108, true)), (76, (9, false)), (241, (90, false)), (285, (105, false)), (312, (72, true)), (58, (6, false)), (142, (27, false)), (9, (29, true)), (39, (2, false)), (48, (5, false)), (1, (4, true)), (50, (82, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (141, (68, false)), (144, (74, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (250, (70, false)), (296, (87, true)), (211, (54, false)), (255, (0, true)), (40, (84, false)), (311, (92, false)), (30, (91, true)), (107, (19, false)), (179, (40, false)), (227, (61, false)), (236, (79, false)), (239, (106, false)), (35, (107, true)), (75, (11, false)), (3, (10, true)), (68, (49, false)), (16, (48, true)), (71, (88, false)), (216, (56, false)), (18, (55, true)), (173, (37, false)), (12, (36, true)), (94, (15, false)), (209, (85, false)), (28, (86, true)), (102, (17, false)), (5, (16, true)), (92, (31, false)), (10, (30, true)), (98, (46, false)), (160, (69, false)), (23, (71, true)), (57, (8, false)), (2, (7, true)), (59, (73, false)), (65, (94, false)), (31, (93, true)), (192, (47, false)), (15, (45, true)), (187, (66, false)), (22, (67, true))], 193),
  ([(52, false), (10, true), (50, true)], [(197, (49, false)), (16, (48, true)), (67, (9, false)), (3, (11, true)), (72, (89, false)), (75, (107, false)), (78, (110, false)), (136, (27, false)), (196, (51, false)), (200, (76, false)), (203, (100, false)), (206, (109, false)), (36, (108, true)), (241, (90, false)), (247, (102, false)), (285, (105, false)), (35, (106, true)), (44, (1, false)), (215, (55, false)), (239, (91, false)), (30, (92, true)), (108, (20, false)), (180, (41, false)), (228, (62, false)), (237, (80, false)), (311, (98, true)), (156, (29, false)), (9, (28, true)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (140, (67, false)), (143, (73, false)), (149, (88, false)), (29, (87, true)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (34, (104, true)), (186, (44, false)), (211, (54, false)), (18, (56, true)), (174, (38, false)), (12, (36, true)), (94, (15, false)), (210, (86, false)), (231, (65, false)), (246, (101, false)), (33, (99, true)), (52, (3, false)), (1, (5, true)), (51, (83, false)), (127, (24, false)), (273, (47, false)), (271, (69, false)), (322, (6, true)), (58, (72, false)), (24, (74, true)), (60, (8, false)), (61, (81, false)), (27, (82, true)), (62, (7, false)), (64, (93, false)), (31, (95, true)), (120, (26, false)), (8, (25, true))], 125),
  ([(54, false), (46, true), (23, true), (100, true), (53, true), (77, true), (50, true), (74, true), (32, true), (89, true), (68, true), (38, true)], [(172, (36, false)), (12, (37, true)), (95, (16, false)), (134, (28, false)), (173, (55, false)), (208, (84, false)), (211, (87, false)), (29, (88, true)), (71, (10, false)), (214, (105, false)), (323, (108, false)), (359, (15, true)), (91, (30, false)), (10, (31, true)), (97, (45, false)), (15, (47, true)), (99, (17, false)), (161, (70, false)), (192, (71, false)), (23, (69, true)), (55, (6, false)), (112, (21, false)), (7, (22, true)), (116, (82, false)), (195, (95, false)), (364, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (375, (98, false)), (377, (58, false)), (384, (52, false)), (17, (51, true)), (196, (48, false)), (16, (49, true)), (199, (75, false)), (25, (76, true)), (122, (25, false)), (202, (99, false)), (33, (101, true)), (54, (5, false)), (129, (26, false)), (8, (24, true)), (118, (72, false)), (24, (73, true)), (59, (7, false)), (2, (8, true)), (63, (83, false)), (27, (81, true)), (49, (3, false)), (1, (4, true))], 124)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass33 : prefixOK db33 steps33 = true := by decide +kernel

private def db34 : List Clause := extend db33 steps33

private def steps34 : List Step := [
  ([(46, true), (100, true), (77, true), (29, false), (28, true)], [(39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (377, (58, false)), (383, (53, false)), (385, (54, false)), (382, (56, true)), (210, (86, false)), (216, (107, false)), (35, (106, true)), (44, (1, false)), (0, (0, true)), (37, (27, false)), (40, (84, false)), (28, (85, true)), (74, (10, false)), (101, (16, false)), (209, (55, false)), (233, (67, false)), (22, (66, true)), (187, (45, false)), (15, (47, true)), (99, (17, false)), (5, (15, true)), (91, (30, false)), (10, (31, true)), (94, (36, false)), (12, (37, true)), (161, (70, false)), (192, (71, false)), (23, (69, true)), (55, (6, false)), (112, (21, false)), (7, (22, true)), (116, (82, false)), (239, (91, false)), (384, (52, false)), (17, (51, true)), (196, (48, false)), (16, (49, true)), (199, (75, false)), (25, (76, true)), (122, (25, false)), (202, (99, false)), (33, (101, true)), (129, (26, false)), (8, (24, true)), (118, (72, false)), (24, (73, true)), (59, (7, false)), (2, (8, true)), (63, (83, false)), (27, (81, true)), (49, (3, false)), (1, (4, true))], 124),
  ([(76, false), (70, true), (6, true), (23, true), (74, true), (100, true), (53, true)], [(122, (25, false)), (146, (28, false)), (200, (52, false)), (17, (51, true)), (196, (48, false)), (199, (75, false)), (202, (99, false)), (33, (101, true)), (54, (5, false)), (129, (26, false)), (8, (24, true)), (118, (72, false)), (24, (73, true)), (59, (7, false)), (2, (8, true)), (57, (71, false)), (23, (69, true)), (63, (83, false)), (66, (95, false)), (112, (21, false)), (7, (22, true)), (116, (82, false)), (27, (81, true)), (49, (3, false)), (1, (4, true))], 124),
  ([(28, true), (77, true), (27, true)], [(9, (29, true)), (39, (2, false)), (48, (5, false)), (111, (23, false)), (132, (32, false)), (135, (38, false)), (138, (50, false)), (141, (68, false)), (144, (74, false)), (150, (89, false)), (153, (95, false)), (156, (98, false)), (159, (104, false)), (323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (377, (58, false)), (381, (100, false)), (383, (53, false)), (386, (46, true)), (98, (16, false)), (188, (67, false)), (22, (66, true)), (187, (45, false)), (191, (70, false)), (194, (94, false)), (31, (93, true)), (64, (6, false)), (232, (84, false)), (387, (76, false)), (25, (75, true)), (121, (24, false)), (199, (51, false)), (17, (52, true)), (197, (49, false)), (16, (48, true)), (67, (9, false)), (206, (109, false)), (36, (110, true)), (78, (11, false)), (3, (10, true)), (71, (88, false)), (29, (87, true)), (74, (106, false)), (35, (107, true)), (211, (54, false)), (216, (56, false)), (18, (55, true)), (173, (37, false)), (12, (36, true)), (94, (15, false)), (5, (17, true)), (99, (47, false)), (102, (86, false)), (28, (85, true)), (41, (1, false)), (0, (0, true))], 209),
  ([(71, false), (84, true), (67, true), (17, true), (31, true)], [(57, (8, false)), (114, (23, false)), (162, (32, false)), (10, (30, true)), (91, (15, false)), (5, (16, true)), (95, (37, false)), (98, (46, false)), (101, (85, false)), (28, (86, true)), (42, (2, false)), (130, (27, false)), (160, (69, false)), (192, (47, false)), (15, (45, true)), (187, (66, false)), (22, (68, true)), (141, (29, false)), (9, (28, true)), (38, (1, false)), (0, (0, true)), (43, (105, false)), (47, (4, false)), (110, (22, false)), (7, (21, true)), (115, (81, false)), (137, (49, false)), (143, (73, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (193, (93, false)), (31, (95, true)), (210, (56, false))], 234)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass34 : prefixOK db34 steps34 = true := by decide +kernel

private def db35 : List Clause := extend db34 steps34

private def steps35 : List Step := [
  ([(54, false), (82, true), (94, true), (67, true), (23, true), (69, true), (31, true), (37, true)], [(172, (36, false)), (12, (38, true)), (96, (17, false)), (135, (29, false)), (174, (56, false)), (208, (84, false)), (211, (87, false)), (214, (105, false)), (323, (108, false)), (366, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (375, (98, false)), (377, (58, false)), (389, (71, false)), (23, (70, true)), (56, (7, false)), (113, (22, false)), (7, (21, true)), (109, (27, false)), (9, (28, true)), (38, (1, false)), (47, (4, false)), (115, (81, false)), (27, (83, true)), (51, (5, false)), (1, (3, true)), (52, (99, false)), (63, (8, false)), (2, (6, true)), (58, (72, false)), (64, (93, false)), (31, (95, true)), (126, (26, false)), (137, (49, false)), (143, (73, false)), (24, (74, true)), (146, (76, false)), (149, (88, false)), (29, (89, true)), (72, (11, false)), (155, (97, false)), (32, (96, true)), (158, (103, false)), (184, (42, false)), (191, (46, false)), (195, (47, false)), (15, (45, true)), (97, (15, false)), (5, (16, true)), (101, (85, false)), (28, (86, true)), (42, (2, false)), (0, (0, true)), (187, (66, false)), (22, (68, true)), (229, (63, false))], 234),
  ([(38, false), (86, true), (1, true), (54, true), (15, true)], [(96, (17, false)), (5, (16, true)), (92, (31, false)), (95, (37, false)), (98, (46, false)), (101, (85, false)), (28, (84, true)), (40, (0, false)), (0, (2, true)), (39, (29, false)), (45, (107, false)), (174, (56, false)), (18, (55, true)), (212, (88, false)), (215, (106, false)), (35, (105, true)), (73, (9, false)), (232, (66, false)), (238, (90, false)), (323, (108, false)), (345, (92, false)), (30, (91, true)), (107, (19, false)), (179, (40, false)), (227, (61, false)), (236, (79, false)), (242, (109, false)), (36, (110, true)), (78, (11, false)), (3, (10, true)), (68, (49, false)), (207, (53, false)), (249, (104, false)), (317, (96, false)), (321, (97, true)), (155, (28, false)), (9, (27, true)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (10, (32, true)), (133, (36, false)), (136, (48, false)), (16, (50, true)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (29, (89, true)), (151, (93, false)), (157, (102, false)), (34, (103, true)), (162, (71, false)), (185, (43, false)), (230, (64, false)), (245, (100, false)), (262, (99, false)), (33, (101, true)), (54, (5, false)), (1, (4, true)), (50, (82, false)), (129, (26, false)), (270, (51, true)), (352, (95, false)), (31, (94, true)), (65, (7, false)), (353, (8, true)), (60, (74, false)), (24, (73, true)), (63, (83, false)), (27, (81, true)), (61, (6, false)), (119, (25, false)), (8, (24, true))], 124),
  ([(55, false), (86, true), (1, true)], [(173, (37, false)), (209, (85, false)), (28, (84, true)), (40, (0, false)), (0, (2, true)), (39, (29, false)), (45, (107, false)), (100, (15, false)), (208, (54, false)), (212, (88, false)), (215, (106, false)), (35, (105, true)), (73, (9, false)), (232, (66, false)), (238, (90, false)), (323, (108, false)), (345, (92, false)), (30, (91, true)), (107, (19, false)), (179, (40, false)), (227, (61, false)), (236, (79, false)), (242, (109, false)), (36, (110, true)), (78, (11, false)), (3, (10, true)), (68, (49, false)), (207, (53, false)), (249, (104, false)), (317, (96, false)), (321, (97, true)), (155, (28, false)), (9, (27, true)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (12, (38, true)), (96, (17, false)), (5, (16, true)), (92, (31, false)), (10, (32, true)), (98, (46, false)), (136, (48, false)), (16, (50, true)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (29, (89, true)), (151, (93, false)), (157, (102, false)), (34, (103, true)), (162, (71, false)), (174, (56, false)), (185, (43, false)), (230, (64, false)), (245, (100, false)), (262, (99, false)), (33, (101, true)), (54, (5, false)), (1, (4, true)), (50, (82, false)), (129, (26, false)), (270, (51, true)), (352, (95, false)), (31, (94, true)), (65, (7, false)), (353, (8, true)), (60, (74, false)), (24, (73, true)), (63, (83, false)), (27, (81, true)), (61, (6, false)), (119, (25, false)), (8, (24, true))], 124),
  ([(56, false), (11, true), (88, true)], [(174, (38, false)), (210, (86, false)), (213, (89, false)), (29, (87, true)), (70, (9, false)), (3, (10, true)), (68, (49, false)), (74, (106, false)), (77, (109, false)), (148, (27, false)), (211, (54, false)), (216, (107, false)), (35, (105, true)), (43, (0, false)), (238, (90, false)), (323, (108, false)), (36, (110, true)), (207, (53, false)), (243, (92, false)), (30, (91, true)), (107, (19, false)), (179, (40, false)), (227, (61, false)), (236, (79, false)), (249, (104, false)), (317, (96, false)), (321, (97, true)), (155, (28, false)), (9, (29, true)), (39, (2, false)), (0, (1, true)), (41, (85, false)), (28, (84, true)), (48, (5, false)), (100, (15, false)), (111, (23, false)), (132, (32, false)), (138, (50, false)), (16, (48, true)), (141, (68, false)), (144, (74, false)), (147, (77, false)), (153, (95, false)), (156, (98, false)), (185, (43, false)), (196, (51, false)), (17, (52, true)), (200, (76, false)), (25, (75, true)), (121, (24, false)), (203, (100, false)), (230, (64, false)), (232, (66, false)), (22, (67, true)), (188, (46, false)), (255, (3, true)), (49, (81, false)), (52, (99, false)), (33, (101, true)), (129, (26, false)), (8, (25, true)), (119, (73, false)), (24, (72, true)), (58, (6, false)), (125, (82, false)), (27, (83, true)), (63, (8, false)), (2, (7, true)), (56, (70, false)), (65, (94, false)), (31, (93, true)), (193, (45, false)), (15, (47, true)), (99, (17, false)), (5, (16, true)), (92, (31, false)), (10, (30, true)), (95, (37, false)), (12, (36, true)), (160, (69, false)), (23, (71, true))], 192)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass35 : prefixOK db35 steps35 = true := by decide +kernel

private def db36 : List Clause := extend db35 steps35

private def steps36 : List Step := [
  ([(53, true), (28, false), (77, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (25, (75, true)), (121, (24, false)), (145, (27, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (199, (51, false)), (17, (52, true)), (203, (100, false)), (206, (109, false)), (323, (108, false)), (36, (110, true)), (78, (11, false)), (243, (92, false)), (249, (104, false)), (34, (102, true)), (244, (99, false)), (33, (101, true)), (54, (5, false)), (1, (3, true)), (49, (81, false)), (129, (26, false)), (8, (25, true)), (125, (82, false)), (27, (83, true)), (63, (8, false)), (117, (23, false)), (7, (21, true)), (112, (69, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (375, (98, false)), (32, (96, true)), (184, (42, false)), (229, (63, false)), (377, (58, false)), (390, (54, false)), (393, (56, false)), (18, (55, true)), (209, (85, false)), (215, (106, false)), (35, (107, true)), (45, (2, false)), (0, (0, true)), (40, (84, false)), (28, (86, true)), (102, (17, false)), (234, (68, false)), (22, (66, true)), (187, (45, false)), (389, (71, false)), (23, (70, true)), (56, (7, false)), (2, (6, true)), (58, (72, false)), (24, (74, true)), (64, (93, false)), (31, (95, true)), (144, (29, false)), (191, (46, false)), (15, (47, true))], 195),
  ([(77, true), (27, true)], [(323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (375, (98, false)), (377, (58, false)), (388, (28, true)), (38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (25, (75, true)), (121, (24, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (32, (96, true)), (158, (103, false)), (184, (42, false)), (199, (51, false)), (229, (63, false)), (394, (53, true)), (198, (50, false)), (16, (48, true)), (67, (9, false)), (204, (101, false)), (207, (110, false)), (36, (109, true)), (77, (10, false)), (3, (11, true)), (72, (89, false)), (29, (87, true)), (75, (107, false)), (35, (106, true)), (206, (52, false)), (211, (54, false)), (215, (55, false)), (18, (56, true)), (174, (38, false)), (12, (36, true)), (94, (15, false)), (210, (86, false)), (239, (91, false)), (273, (47, false)), (271, (69, false)), (324, (6, false)), (272, (71, true)), (57, (8, false)), (2, (7, true)), (56, (70, false)), (62, (82, false)), (114, (23, false)), (7, (21, true)), (115, (81, false)), (27, (83, true)), (51, (5, false)), (1, (3, true)), (52, (99, false)), (33, (100, true)), (126, (26, false)), (8, (25, true))], 128),
  ([(50, true), (10, true), (53, true), (49, true)], [(16, (48, true)), (67, (9, false)), (3, (11, true)), (72, (89, false)), (75, (107, false)), (78, (110, false)), (136, (27, false)), (196, (51, false)), (17, (52, true)), (200, (76, false)), (203, (100, false)), (206, (109, false)), (36, (108, true)), (241, (90, false)), (247, (102, false)), (285, (105, false)), (35, (106, true)), (44, (1, false)), (215, (55, false)), (239, (91, false)), (30, (92, true)), (108, (20, false)), (180, (41, false)), (228, (62, false)), (237, (80, false)), (311, (98, true)), (156, (29, false)), (9, (28, true)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (140, (67, false)), (143, (73, false)), (149, (88, false)), (29, (87, true)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (34, (104, true)), (186, (44, false)), (211, (54, false)), (18, (56, true)), (174, (38, false)), (12, (36, true)), (94, (15, false)), (210, (86, false)), (231, (65, false)), (246, (101, false)), (33, (99, true)), (52, (3, false)), (1, (5, true)), (51, (83, false)), (127, (24, false)), (273, (47, false)), (271, (69, false)), (322, (6, true)), (58, (72, false)), (24, (74, true)), (60, (8, false)), (61, (81, false)), (27, (82, true)), (62, (7, false)), (64, (93, false)), (31, (95, true)), (120, (26, false)), (8, (25, true))], 125),
  ([(51, false), (71, true), (26, true), (45, true), (29, true), (107, true), (28, false)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (196, (48, false)), (16, (50, true)), (69, (11, false)), (198, (53, false)), (199, (75, false)), (25, (77, true)), (202, (99, false)), (205, (108, false)), (334, (95, true)), (66, (8, false)), (195, (47, false)), (15, (46, true)), (98, (16, false)), (191, (70, false)), (23, (69, true)), (55, (6, false)), (2, (7, true)), (62, (82, false)), (112, (21, false)), (7, (23, true)), (117, (83, false)), (27, (81, true)), (49, (3, false)), (1, (5, true)), (54, (101, false)), (33, (100, true)), (124, (24, false)), (8, (25, true))], 128)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass36 : prefixOK db36 steps36 = true := by decide +kernel

private def db37 : List Clause := extend db36 steps36

private def steps37 : List Step := [
  ([(95, false), (81, true), (22, true), (71, true), (45, true)], [(66, (8, false)), (153, (29, false)), (195, (47, false)), (15, (46, true)), (98, (16, false)), (188, (67, false)), (191, (70, false)), (23, (69, true)), (55, (6, false)), (2, (7, true)), (59, (73, false)), (62, (82, false)), (27, (83, true)), (51, (5, false)), (65, (94, false)), (112, (21, false)), (7, (23, true))], 117),
  ([(107, true), (45, true), (28, false), (26, true), (53, true), (29, true), (84, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (35, (106, true)), (74, (10, false)), (215, (55, false)), (239, (91, false)), (375, (98, false)), (32, (96, true)), (154, (27, false)), (184, (42, false)), (229, (63, false)), (377, (58, false)), (394, (77, true)), (396, (50, true)), (69, (11, false)), (3, (9, true)), (67, (48, false)), (70, (87, false)), (29, (89, true)), (213, (56, false)), (18, (54, true)), (172, (36, false)), (12, (38, true)), (96, (17, false)), (389, (71, false)), (397, (51, false)), (17, (52, true)), (203, (100, false)), (206, (109, false)), (36, (110, true)), (243, (92, false)), (249, (104, false)), (34, (102, true)), (244, (99, false)), (33, (101, true)), (54, (5, false)), (1, (3, true)), (49, (81, false)), (398, (95, false)), (31, (93, true)), (64, (6, false)), (334, (75, true)), (121, (24, false)), (8, (25, true)), (125, (82, false)), (27, (83, true)), (63, (8, false)), (2, (7, true)), (56, (70, false)), (23, (69, true)), (112, (21, false)), (7, (23, true))], 117),
  ([(75, false), (83, true), (4, true), (103, true), (53, true), (26, true)], [(121, (24, false)), (8, (25, true)), (119, (73, false)), (122, (76, false)), (125, (82, false)), (27, (81, true)), (49, (3, false)), (1, (5, true)), (48, (29, false)), (54, (101, false)), (61, (6, false)), (115, (21, false)), (128, (100, false)), (33, (99, true)), (145, (27, false)), (9, (28, true)), (38, (1, false)), (110, (22, false)), (7, (23, true)), (114, (71, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (199, (51, false)), (17, (52, true)), (206, (109, false)), (244, (102, false)), (34, (104, true)), (249, (110, false)), (36, (108, true)), (76, (9, false)), (241, (90, false)), (285, (105, false)), (321, (91, false)), (30, (92, true)), (108, (20, false)), (180, (41, false)), (228, (62, false)), (237, (80, false)), (240, (107, false)), (35, (106, true)), (74, (10, false)), (3, (11, true)), (69, (50, false)), (16, (48, true)), (72, (89, false)), (29, (87, true)), (211, (54, false)), (215, (55, false)), (18, (56, true)), (174, (38, false)), (12, (36, true)), (94, (15, false)), (210, (86, false)), (272, (47, true)), (99, (17, false)), (5, (16, true)), (98, (46, false)), (101, (85, false)), (28, (84, true)), (40, (0, false)), (0, (2, true)), (189, (68, false)), (22, (66, true)), (187, (45, false)), (195, (95, false)), (31, (93, true))], 232),
  ([(52, false), (75, true), (45, true), (28, false), (71, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (25, (77, true)), (123, (26, false)), (147, (29, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (201, (53, false)), (203, (100, false)), (206, (109, false)), (323, (108, false)), (36, (110, true)), (78, (11, false)), (243, (92, false)), (249, (104, false)), (34, (102, true)), (157, (27, false)), (244, (99, false)), (33, (101, true)), (54, (5, false)), (1, (3, true)), (49, (81, false)), (334, (95, true)), (66, (8, false)), (195, (47, false)), (15, (46, true)), (98, (16, false)), (191, (70, false)), (23, (69, true)), (55, (6, false)), (2, (7, true)), (62, (82, false)), (27, (83, true)), (112, (21, false)), (7, (23, true))], 117)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass37 : prefixOK db37 steps37 = true := by decide +kernel

private def db38 : List Clause := extend db37 steps37

private def steps38 : List Step := [
  ([(75, true), (71, true), (26, true), (45, true), (28, false), (53, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (25, (77, true)), (147, (29, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (323, (108, false)), (364, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (375, (98, false)), (32, (96, true)), (154, (27, false)), (184, (42, false)), (229, (63, false)), (377, (58, false)), (401, (52, false)), (17, (51, true)), (196, (48, false)), (16, (50, true)), (69, (11, false)), (202, (99, false)), (334, (95, true)), (66, (8, false)), (195, (47, false)), (15, (46, true)), (98, (16, false)), (191, (70, false)), (23, (69, true)), (55, (6, false)), (2, (7, true)), (62, (82, false)), (112, (21, false)), (7, (23, true)), (117, (83, false)), (27, (81, true)), (49, (3, false)), (1, (5, true)), (54, (101, false)), (33, (100, true)), (124, (24, false)), (8, (25, true))], 128),
  ([(71, true), (45, true), (26, true), (53, true), (28, false)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (323, (108, false)), (364, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (375, (98, false)), (32, (96, true)), (154, (27, false)), (184, (42, false)), (229, (63, false)), (377, (58, false)), (394, (77, true)), (147, (29, false)), (402, (75, true)), (121, (24, false)), (8, (25, true)), (125, (82, false)), (128, (100, false)), (199, (51, false)), (17, (52, true)), (206, (109, false)), (36, (110, true)), (78, (11, false)), (243, (92, false)), (249, (104, false)), (34, (102, true)), (244, (99, false)), (33, (101, true)), (54, (5, false)), (1, (3, true)), (49, (81, false)), (27, (83, true)), (63, (8, false)), (117, (23, false)), (7, (21, true)), (112, (69, false)), (23, (70, true)), (56, (7, false)), (2, (6, true)), (58, (72, false)), (24, (74, true)), (64, (93, false)), (31, (95, true)), (191, (46, false)), (15, (47, true)), (99, (17, false)), (189, (68, false)), (22, (66, true))], 195),
  ([(45, true), (84, true), (26, true), (53, true), (28, false), (29, true)], [(38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (375, (98, false)), (32, (96, true)), (154, (27, false)), (184, (42, false)), (229, (63, false)), (377, (58, false)), (394, (77, true)), (399, (107, true)), (45, (2, false)), (0, (0, true)), (75, (11, false)), (216, (56, false)), (240, (92, false)), (403, (71, true)), (57, (8, false)), (114, (23, false)), (7, (21, true)), (112, (69, false)), (115, (81, false)), (162, (32, false)), (10, (30, true)), (91, (15, false)), (192, (47, false)), (15, (46, true)), (98, (16, false)), (5, (17, true)), (96, (38, false)), (12, (36, true)), (102, (86, false)), (28, (85, true)), (172, (54, false)), (18, (55, true)), (191, (70, false))], 209),
  ([(2, true), (53, true), (26, true), (28, false), (29, true)], [(38, (1, false)), (0, (0, true)), (37, (27, false)), (40, (84, false)), (43, (105, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (158, (103, false)), (323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (375, (98, false)), (32, (96, true)), (184, (42, false)), (229, (63, false)), (377, (58, false)), (394, (77, true)), (404, (45, true)), (97, (15, false)), (187, (66, false)), (22, (68, true)), (189, (47, false)), (190, (69, false)), (193, (93, false)), (31, (95, true)), (66, (8, false)), (234, (86, false)), (28, (85, true)), (101, (16, false)), (5, (17, true)), (93, (32, false)), (10, (30, true)), (96, (38, false)), (12, (36, true)), (172, (54, false)), (209, (55, false)), (18, (56, true)), (213, (89, false)), (29, (87, true)), (70, (9, false)), (216, (107, false)), (35, (106, true)), (74, (10, false)), (3, (11, true)), (69, (50, false)), (16, (48, true)), (78, (110, false)), (36, (109, true)), (196, (51, false)), (17, (52, true)), (203, (100, false))], 206)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass38 : prefixOK db38 steps38 = true := by decide +kernel

private def db39 : List Clause := extend db38 steps38

private def steps39 : List Step := [
  ([(27, true)], [(323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (375, (98, false)), (377, (58, false)), (395, (77, true)), (123, (26, false)), (147, (29, false)), (9, (28, true)), (38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (155, (97, false)), (32, (96, true)), (158, (103, false)), (184, (42, false)), (201, (53, false)), (229, (63, false)), (405, (2, true)), (42, (86, false)), (45, (107, false)), (35, (106, true)), (74, (10, false)), (215, (55, false)), (239, (91, false)), (396, (50, true)), (69, (11, false)), (3, (9, true)), (67, (48, false)), (70, (87, false)), (29, (89, true)), (213, (56, false)), (18, (54, true)), (172, (36, false)), (12, (38, true)), (96, (17, false)), (208, (84, false)), (28, (85, true)), (101, (16, false)), (5, (15, true)), (91, (30, false)), (10, (32, true)), (97, (45, false)), (162, (71, false)), (397, (51, false)), (17, (52, true)), (203, (100, false)), (206, (109, false)), (36, (110, true)), (243, (92, false)), (249, (104, false)), (34, (102, true)), (244, (99, false)), (33, (101, true)), (54, (5, false)), (1, (3, true)), (49, (81, false)), (398, (95, false)), (31, (93, true)), (64, (6, false)), (334, (75, true)), (121, (24, false)), (8, (25, true)), (125, (82, false)), (27, (83, true)), (63, (8, false)), (2, (7, true)), (56, (70, false)), (23, (69, true)), (112, (21, false)), (7, (23, true))], 117),
  ([(65, true), (12, true)], [(323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (373, (43, false)), (375, (98, false)), (377, (58, false)), (374, (57, true)), (181, (42, false)), (14, (44, true)), (87, (14, false)), (4, (13, true)), (80, (19, false)), (6, (20, true)), (83, (34, false)), (89, (61, false)), (20, (62, true)), (108, (92, false)), (177, (41, false)), (13, (40, true)), (179, (91, false)), (183, (59, false)), (220, (63, false)), (21, (64, true)), (230, (97, false)), (32, (96, true)), (154, (27, false)), (395, (77, true)), (123, (26, false)), (147, (29, false)), (9, (28, true)), (38, (1, false)), (47, (4, false)), (110, (22, false)), (131, (31, false)), (134, (37, false)), (137, (49, false)), (140, (67, false)), (143, (73, false)), (146, (76, false)), (149, (88, false)), (152, (94, false)), (158, (103, false)), (201, (53, false)), (405, (2, true)), (42, (86, false)), (45, (107, false)), (35, (106, true)), (74, (10, false)), (215, (55, false)), (396, (50, true)), (69, (11, false)), (3, (9, true)), (67, (48, false)), (70, (87, false)), (29, (89, true)), (213, (56, false)), (18, (54, true)), (172, (36, false)), (12, (38, true)), (96, (17, false)), (208, (84, false)), (28, (85, true)), (101, (16, false)), (5, (15, true)), (91, (30, false)), (10, (32, true)), (97, (45, false)), (162, (71, false)), (397, (51, false)), (17, (52, true)), (203, (100, false)), (206, (109, false)), (36, (110, true)), (249, (104, false)), (34, (102, true)), (244, (99, false)), (33, (101, true)), (54, (5, false)), (1, (3, true)), (49, (81, false)), (398, (95, false)), (31, (93, true)), (64, (6, false)), (334, (75, true)), (121, (24, false)), (8, (25, true)), (125, (82, false)), (27, (83, true)), (63, (8, false)), (2, (7, true)), (56, (70, false)), (23, (69, true)), (112, (21, false)), (7, (23, true))], 117),
  ([(12, true)], [(323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (375, (98, false)), (377, (58, false)), (406, (27, true)), (37, (0, false)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (32, (97, true)), (155, (28, false)), (157, (102, false)), (185, (43, false)), (230, (64, false)), (407, (65, true)), (105, (20, false)), (6, (19, true)), (80, (13, false)), (4, (14, true)), (84, (35, false)), (87, (44, false)), (14, (42, true)), (90, (62, false)), (20, (61, true)), (107, (91, false)), (181, (57, false)), (19, (59, true))], 222),
  ([], [(323, (108, false)), (367, (90, true)), (106, (18, false)), (178, (39, false)), (226, (60, false)), (235, (78, false)), (238, (105, false)), (375, (98, false)), (377, (58, false)), (406, (27, true)), (37, (0, false)), (46, (3, false)), (109, (21, false)), (130, (30, false)), (133, (36, false)), (136, (48, false)), (139, (66, false)), (142, (72, false)), (145, (75, false)), (148, (87, false)), (151, (93, false)), (154, (96, false)), (32, (97, true)), (155, (28, false)), (157, (102, false)), (185, (43, false)), (230, (64, false)), (408, (12, true)), (82, (33, false)), (85, (42, false)), (14, (44, true)), (87, (14, false)), (177, (41, false)), (13, (40, true)), (164, (34, false)), (11, (35, true)), (168, (65, false)), (21, (63, true)), (171, (80, false)), (26, (79, true)), (179, (91, false)), (183, (59, false)), (19, (57, true))], 220)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass39 : check db39 steps39 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27440

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27440 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 9), (0, 28), (0, 35), (1, 9), (1, 27), (1, 33), (2, 23), (2, 24), (2, 27), (2, 31), (3, 16), (3, 29), (3, 35), (3, 36), (4, 6), (4, 11), (4, 14), (4, 20), (5, 10), (5, 12), (5, 15), (5, 28), (6, 21), (6, 30), (7, 9), (7, 23), (7, 27), (8, 24), (8, 25), (8, 27), (8, 33), (9, 10), (9, 12), (9, 16), (9, 22), (9, 24), (9, 25), (9, 29), (9, 31), (9, 32), (9, 34), (10, 23), (11, 13), (11, 21), (11, 26), (12, 18), (13, 14), (13, 30), (14, 19), (14, 32), (15, 22), (15, 23), (15, 31), (16, 17), (17, 25), (17, 33), (17, 36), (18, 28), (18, 29), (18, 35), (19, 20), (19, 21), (19, 26), (20, 30), (21, 32), (22, 28), (26, 30), (30, 35), (30, 36), (33, 34), (34, 36)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27440.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] _ PEqualNP.Outside.L_lib_27440.db0 (PEqualNP.Outside.L_lib_27440.steps0 ++ (PEqualNP.Outside.L_lib_27440.steps1 ++ (PEqualNP.Outside.L_lib_27440.steps2 ++ (PEqualNP.Outside.L_lib_27440.steps3 ++ (PEqualNP.Outside.L_lib_27440.steps4 ++ (PEqualNP.Outside.L_lib_27440.steps5 ++ (PEqualNP.Outside.L_lib_27440.steps6 ++ (PEqualNP.Outside.L_lib_27440.steps7 ++ (PEqualNP.Outside.L_lib_27440.steps8 ++ (PEqualNP.Outside.L_lib_27440.steps9 ++ (PEqualNP.Outside.L_lib_27440.steps10 ++ (PEqualNP.Outside.L_lib_27440.steps11 ++ (PEqualNP.Outside.L_lib_27440.steps12 ++ (PEqualNP.Outside.L_lib_27440.steps13 ++ (PEqualNP.Outside.L_lib_27440.steps14 ++ (PEqualNP.Outside.L_lib_27440.steps15 ++ (PEqualNP.Outside.L_lib_27440.steps16 ++ (PEqualNP.Outside.L_lib_27440.steps17 ++ (PEqualNP.Outside.L_lib_27440.steps18 ++ (PEqualNP.Outside.L_lib_27440.steps19 ++ (PEqualNP.Outside.L_lib_27440.steps20 ++ (PEqualNP.Outside.L_lib_27440.steps21 ++ (PEqualNP.Outside.L_lib_27440.steps22 ++ (PEqualNP.Outside.L_lib_27440.steps23 ++ (PEqualNP.Outside.L_lib_27440.steps24 ++ (PEqualNP.Outside.L_lib_27440.steps25 ++ (PEqualNP.Outside.L_lib_27440.steps26 ++ (PEqualNP.Outside.L_lib_27440.steps27 ++ (PEqualNP.Outside.L_lib_27440.steps28 ++ (PEqualNP.Outside.L_lib_27440.steps29 ++ (PEqualNP.Outside.L_lib_27440.steps30 ++ (PEqualNP.Outside.L_lib_27440.steps31 ++ (PEqualNP.Outside.L_lib_27440.steps32 ++ (PEqualNP.Outside.L_lib_27440.steps33 ++ (PEqualNP.Outside.L_lib_27440.steps34 ++ (PEqualNP.Outside.L_lib_27440.steps35 ++ (PEqualNP.Outside.L_lib_27440.steps36 ++ (PEqualNP.Outside.L_lib_27440.steps37 ++ (PEqualNP.Outside.L_lib_27440.steps38 ++ PEqualNP.Outside.L_lib_27440.steps39))))))))))))))))))))))))))))))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass0 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass1 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass2 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass3 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass4 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass5 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass6 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass7 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass8 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass9 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass10 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass11 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass12 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass13 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass14 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass15 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass16 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass17 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass18 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass19 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass20 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass21 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass22 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass23 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass24 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass25 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass26 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass27 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass28 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass29 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass30 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass31 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass32 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass33 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass34 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass35 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass36 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass37 ?_
  refine PEqualNP.Outside.L_lib_27440.append_checked _ _ _ PEqualNP.Outside.L_lib_27440.pass38 ?_
  exact PEqualNP.Outside.L_lib_27440.pass39
