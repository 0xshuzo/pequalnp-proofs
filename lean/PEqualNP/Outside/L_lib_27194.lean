import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27194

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
  [(0, false), (12, false)],
  [(1, false), (13, false)],
  [(2, false), (14, false)],
  [(0, false), (21, false)],
  [(1, false), (22, false)],
  [(2, false), (23, false)],
  [(0, false), (27, false)],
  [(1, false), (28, false)],
  [(2, false), (29, false)],
  [(0, false), (39, false)],
  [(1, false), (40, false)],
  [(2, false), (41, false)],
  [(3, false), (12, false)],
  [(4, false), (13, false)],
  [(5, false), (14, false)],
  [(3, false), (21, false)],
  [(4, false), (22, false)],
  [(5, false), (23, false)],
  [(3, false), (42, false)],
  [(4, false), (43, false)],
  [(5, false), (44, false)],
  [(6, false), (15, false)],
  [(7, false), (16, false)],
  [(8, false), (17, false)],
  [(6, false), (18, false)],
  [(7, false), (19, false)],
  [(8, false), (20, false)],
  [(6, false), (48, false)],
  [(7, false), (49, false)],
  [(8, false), (50, false)],
  [(6, false), (51, false)],
  [(7, false), (52, false)],
  [(8, false), (53, false)],
  [(6, false), (54, false)],
  [(7, false), (55, false)],
  [(8, false), (56, false)],
  [(9, false), (21, false)],
  [(10, false), (22, false)],
  [(11, false), (23, false)],
  [(9, false), (30, false)],
  [(10, false), (31, false)],
  [(11, false), (32, false)],
  [(9, false), (42, false)],
  [(10, false), (43, false)],
  [(11, false), (44, false)],
  [(12, false), (33, false)],
  [(13, false), (34, false)],
  [(14, false), (35, false)],
  [(12, false), (57, false)],
  [(13, false), (58, false)],
  [(14, false), (59, false)],
  [(15, false), (27, false)],
  [(16, false), (28, false)],
  [(17, false), (29, false)],
  [(15, false), (39, false)],
  [(16, false), (40, false)],
  [(17, false), (41, false)],
  [(15, false), (51, false)],
  [(16, false), (52, false)],
  [(17, false), (53, false)],
  [(18, false), (36, false)],
  [(19, false), (37, false)],
  [(20, false), (38, false)],
  [(18, false), (48, false)],
  [(19, false), (49, false)],
  [(20, false), (50, false)],
  [(18, false), (51, false)],
  [(19, false), (52, false)],
  [(20, false), (53, false)],
  [(21, false), (24, false)],
  [(22, false), (25, false)],
  [(23, false), (26, false)],
  [(24, false), (30, false)],
  [(25, false), (31, false)],
  [(26, false), (32, false)],
  [(24, false), (39, false)],
  [(25, false), (40, false)],
  [(26, false), (41, false)],
  [(24, false), (45, false)],
  [(25, false), (46, false)],
  [(26, false), (47, false)],
  [(24, false), (54, false)],
  [(25, false), (55, false)],
  [(26, false), (56, false)],
  [(27, false), (36, false)],
  [(28, false), (37, false)],
  [(29, false), (38, false)],
  [(27, false), (57, false)],
  [(28, false), (58, false)],
  [(29, false), (59, false)],
  [(30, false), (33, false)],
  [(31, false), (34, false)],
  [(32, false), (35, false)],
  [(30, false), (57, false)],
  [(31, false), (58, false)],
  [(32, false), (59, false)],
  [(33, false), (42, false)],
  [(34, false), (43, false)],
  [(35, false), (44, false)],
  [(36, false), (45, false)],
  [(37, false), (46, false)],
  [(38, false), (47, false)],
  [(36, false), (51, false)],
  [(37, false), (52, false)],
  [(38, false), (53, false)],
  [(39, false), (48, false)],
  [(40, false), (49, false)],
  [(41, false), (50, false)],
  [(45, false), (48, false)],
  [(46, false), (49, false)],
  [(47, false), (50, false)],
  [(45, false), (57, false)],
  [(46, false), (58, false)],
  [(47, false), (59, false)],
  [(54, false), (57, false)],
  [(55, false), (58, false)],
  [(56, false), (59, false)]
]

private def steps0 : List Step := [
  ([(51, false), (7, true), (27, true)], [(50, (6, false)), (2, (8, true)), (43, (17, false)), (46, (20, false)), (49, (50, false)), (52, (53, false)), (55, (56, false)), (77, (15, false)), (5, (16, true)), (72, (28, false)), (9, (29, true)), (28, (2, false)), (75, (40, false)), (78, (52, false)), (86, (18, false)), (6, (19, true)), (81, (37, false)), (84, (49, false)), (16, (48, true)), (106, (38, false)), (12, (36, true)), (109, (59, false)), (119, (45, false))], 122),
  ([(39, false), (2, true), (12, true), (25, true), (30, true)], [(29, (0, false)), (0, (1, true)), (21, (13, false)), (4, (14, true)), (24, (22, false)), (27, (28, false)), (30, (40, false)), (34, (5, false)), (67, (35, false)), (70, (59, false)), (74, (15, false)), (95, (24, false)), (8, (26, true)), (91, (23, false)), (7, (21, true)), (35, (3, false)), (1, (4, true)), (39, (43, false)), (56, (9, false)), (94, (32, false)), (10, (31, true)), (60, (10, false)), (3, (11, true)), (64, (44, false)), (14, (42, true)), (97, (41, false)), (100, (47, false)), (103, (56, false)), (111, (34, false)), (11, (33, true)), (114, (58, false)), (19, (57, true)), (107, (27, false)), (9, (29, true)), (73, (17, false)), (5, (16, true)), (42, (7, false)), (78, (52, false)), (106, (38, false))], 116),
  ([(6, false), (20, true), (50, true)], [(41, (15, false)), (44, (18, false)), (6, (19, true)), (45, (7, false)), (47, (48, false)), (16, (49, true)), (50, (51, false)), (53, (54, false)), (81, (37, false))], 84),
  ([(20, true), (50, true), (51, true), (7, true), (38, true)], [(139, (6, false)), (2, (8, true)), (43, (17, false)), (52, (53, false)), (17, (52, true)), (55, (56, false)), (78, (16, false)), (5, (15, true)), (71, (27, false)), (74, (39, false)), (87, (19, false)), (6, (18, true)), (80, (36, false)), (12, (37, true)), (83, (48, false)), (16, (49, true)), (105, (28, false)), (9, (29, true)), (28, (2, false)), (109, (59, false)), (120, (46, false))], 123)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(20, false), (17, true), (51, true), (7, true)], [(46, (8, false)), (2, (6, true)), (41, (15, false)), (5, (16, true)), (44, (18, false)), (47, (48, false)), (53, (54, false)), (72, (28, false)), (75, (40, false)), (78, (52, false)), (17, (53, true)), (82, (38, false)), (85, (50, false)), (16, (49, true)), (84, (19, false))], 88),
  ([(29, false), (7, true), (51, true), (12, true), (25, true), (30, true)], [(28, (2, false)), (73, (17, false)), (106, (38, false)), (109, (59, false)), (138, (39, false)), (141, (20, false)), (140, (50, true)), (49, (8, false)), (2, (6, true)), (41, (15, false)), (5, (16, true)), (44, (18, false)), (6, (19, true)), (47, (48, false)), (53, (54, false)), (72, (28, false)), (75, (40, false)), (13, (41, true)), (78, (52, false)), (17, (53, true)), (81, (37, false)), (12, (36, true)), (84, (49, false)), (97, (26, false)), (8, (24, true)), (89, (21, false)), (98, (45, false)), (104, (27, false))], 127),
  ([(6, false), (25, true), (45, true), (16, true)], [(41, (15, false)), (5, (17, true)), (43, (8, false)), (44, (18, false)), (47, (48, false)), (50, (51, false)), (53, (54, false)), (73, (29, false)), (76, (41, false)), (79, (53, false)), (17, (52, true)), (51, (7, false)), (87, (19, false)), (6, (20, true)), (82, (38, false)), (85, (50, false)), (16, (49, true)), (123, (37, false)), (12, (36, true)), (104, (27, false)), (9, (28, true)), (27, (1, false)), (108, (58, false)), (126, (40, false)), (13, (39, true)), (29, (0, false)), (0, (2, true)), (22, (14, false)), (25, (23, false)), (95, (24, false)), (8, (26, true)), (94, (32, false)), (100, (47, false)), (15, (46, true)), (103, (56, false)), (18, (55, true))], 129),
  ([(55, false), (45, true), (27, true), (12, true), (30, true)], [(54, (7, false)), (102, (25, false)), (135, (58, false)), (137, (51, false)), (142, (29, false)), (9, (28, true)), (27, (1, false)), (72, (16, false)), (105, (37, false)), (143, (6, false)), (2, (8, true)), (43, (17, false)), (5, (15, true)), (46, (20, false)), (49, (50, false)), (52, (53, false)), (17, (52, true)), (55, (56, false)), (74, (39, false)), (87, (19, false)), (6, (18, true)), (80, (36, false)), (12, (38, true)), (83, (48, false)), (16, (49, true)), (121, (47, false)), (15, (46, true)), (126, (40, false)), (13, (41, true)), (31, (2, false)), (0, (0, true)), (23, (21, false)), (97, (26, false)), (8, (24, true)), (101, (54, false))], 129)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(18, false), (52, true), (45, true), (49, true)], [(44, (6, false)), (80, (36, false)), (83, (48, false)), (16, (50, true)), (49, (8, false)), (2, (7, true)), (42, (16, false)), (45, (19, false)), (54, (55, false)), (85, (20, false)), (86, (51, false)), (17, (53, true)), (79, (17, false)), (5, (15, true)), (71, (27, false)), (74, (39, false)), (124, (38, false)), (12, (37, true)), (105, (28, false)), (9, (29, true)), (28, (2, false)), (109, (59, false)), (120, (46, false)), (15, (47, true)), (100, (26, false)), (127, (41, false)), (13, (40, true)), (30, (1, false)), (0, (0, true)), (20, (12, false)), (23, (21, false)), (96, (25, false)), (8, (24, true)), (92, (30, false)), (101, (54, false)), (18, (56, true))], 130),
  ([(7, false), (27, true), (45, true)], [(42, (16, false)), (45, (19, false)), (48, (49, false)), (51, (52, false)), (54, (55, false)), (145, (18, false)), (6, (20, true)), (46, (8, false)), (82, (38, false)), (85, (50, false)), (16, (48, true)), (47, (6, false)), (88, (53, false)), (17, (51, true)), (77, (15, false)), (5, (17, true)), (73, (29, false)), (9, (28, true)), (27, (1, false)), (76, (41, false)), (105, (37, false)), (12, (36, true)), (108, (58, false))], 122),
  ([(16, true), (12, true), (27, true), (30, true), (45, true), (6, false)], [(41, (15, false)), (5, (17, true)), (43, (8, false)), (44, (18, false)), (47, (48, false)), (50, (51, false)), (53, (54, false)), (73, (29, false)), (9, (28, true)), (27, (1, false)), (76, (41, false)), (79, (53, false)), (17, (52, true)), (51, (7, false)), (87, (19, false)), (6, (20, true)), (82, (38, false)), (85, (50, false)), (16, (49, true)), (105, (37, false)), (12, (36, true)), (108, (58, false)), (126, (40, false)), (13, (39, true)), (29, (0, false)), (0, (2, true)), (22, (14, false)), (4, (13, true)), (25, (23, false)), (33, (4, false)), (66, (34, false)), (95, (24, false)), (129, (46, false)), (15, (47, true)), (100, (26, false)), (8, (25, true)), (90, (22, false)), (7, (21, true)), (35, (3, false)), (1, (5, true)), (40, (44, false)), (56, (9, false)), (93, (31, false)), (10, (32, true)), (61, (11, false)), (3, (10, true)), (63, (43, false)), (14, (42, true)), (102, (55, false)), (18, (56, true)), (112, (35, false)), (11, (33, true)), (115, (59, false)), (19, (57, true))], 116),
  ([(57, false)], [(68, (12, false)), (107, (27, false)), (113, (30, false)), (131, (45, false)), (134, (54, false)), (144, (55, false)), (18, (56, true)), (55, (8, false)), (103, (26, false)), (136, (59, false)), (146, (7, false)), (2, (6, true)), (41, (15, false)), (44, (18, false)), (47, (48, false)), (50, (51, false)), (147, (16, true)), (72, (28, false)), (9, (29, true)), (28, (2, false)), (73, (17, false)), (75, (40, false)), (78, (52, false)), (17, (53, true)), (88, (20, false)), (6, (19, true)), (81, (37, false)), (84, (49, false)), (16, (50, true)), (106, (38, false)), (12, (36, true)), (127, (41, false)), (13, (39, true)), (29, (0, false)), (0, (1, true)), (21, (13, false)), (4, (14, true)), (24, (22, false)), (34, (5, false)), (67, (35, false)), (95, (24, false)), (8, (25, true)), (93, (31, false)), (10, (32, true)), (61, (11, false)), (99, (46, false)), (15, (47, true))], 130)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(53, false), (45, true), (28, true), (7, true)], [(52, (8, false)), (2, (6, true)), (41, (15, false)), (44, (18, false)), (47, (48, false)), (50, (51, false)), (53, (54, false)), (79, (17, false)), (5, (16, true)), (75, (40, false)), (78, (52, false)), (88, (20, false)), (6, (19, true)), (81, (37, false)), (84, (49, false)), (16, (50, true)), (124, (38, false)), (12, (36, true)), (104, (27, false)), (9, (29, true)), (28, (2, false)), (109, (59, false)), (127, (41, false)), (13, (39, true)), (29, (0, false)), (0, (1, true)), (21, (13, false)), (24, (22, false)), (95, (24, false)), (130, (47, false)), (15, (46, true)), (99, (25, false)), (8, (26, true)), (91, (23, false)), (7, (21, true)), (35, (3, false)), (56, (9, false)), (94, (32, false)), (103, (56, false)), (18, (55, true)), (132, (58, false)), (19, (57, true)), (68, (12, false)), (4, (14, true)), (34, (5, false)), (1, (4, true)), (39, (43, false)), (67, (35, false)), (113, (30, false)), (10, (31, true)), (60, (10, false)), (3, (11, true)), (64, (44, false)), (14, (42, true)), (111, (34, false)), (11, (33, true))], 116),
  ([(45, true), (40, true), (7, true), (52, true), (28, true)], [(148, (57, false)), (149, (53, false)), (17, (51, true)), (50, (6, false)), (2, (8, true)), (43, (17, false)), (46, (20, false)), (49, (50, false)), (55, (56, false)), (77, (15, false)), (5, (16, true)), (86, (18, false)), (6, (19, true)), (81, (37, false)), (84, (49, false)), (16, (48, true)), (122, (36, false)), (12, (38, true)), (106, (29, false)), (9, (27, true)), (26, (0, false)), (121, (47, false)), (15, (46, true)), (99, (25, false)), (125, (39, false)), (13, (41, true)), (31, (2, false)), (0, (1, true)), (21, (13, false)), (24, (22, false)), (97, (26, false)), (8, (24, true)), (89, (21, false)), (7, (23, true)), (37, (5, false)), (58, (11, false)), (92, (30, false)), (101, (54, false)), (18, (55, true)), (132, (58, false)), (19, (59, true)), (70, (14, false)), (4, (12, true)), (32, (3, false)), (1, (4, true)), (39, (43, false)), (65, (33, false)), (115, (32, false)), (10, (31, true)), (60, (10, false)), (3, (9, true)), (62, (42, false)), (14, (44, true)), (111, (34, false)), (11, (35, true))], 118),
  ([(8, false), (19, true), (52, true)], [(43, (17, false)), (46, (20, false)), (6, (18, true)), (44, (6, false)), (49, (50, false)), (52, (53, false)), (17, (51, true)), (55, (56, false)), (77, (15, false)), (5, (16, true)), (42, (7, false)), (72, (28, false)), (75, (40, false)), (80, (36, false)), (83, (48, false)), (16, (49, true))], 86),
  ([(50, true), (52, true), (7, true), (48, true)], [(16, (49, true)), (84, (19, false)), (126, (40, false)), (129, (46, false)), (148, (57, false)), (151, (8, false)), (2, (6, true)), (41, (15, false)), (44, (18, false)), (6, (20, true)), (50, (51, false)), (17, (53, true)), (53, (54, false)), (79, (17, false)), (5, (16, true)), (72, (28, false)), (82, (38, false))], 88)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(16, false)], [(42, (7, false)), (72, (28, false)), (75, (40, false)), (78, (52, false)), (148, (57, false)), (150, (45, true)), (98, (24, false)), (119, (36, false)), (128, (48, false)), (152, (50, true)), (49, (8, false)), (2, (6, true)), (41, (15, false)), (44, (18, false)), (50, (51, false)), (17, (53, true)), (53, (54, false)), (79, (17, false)), (85, (20, false)), (6, (19, true)), (81, (37, false)), (12, (38, true)), (84, (49, false)), (106, (29, false)), (9, (27, true)), (26, (0, false)), (121, (47, false))], 124),
  ([(53, false)], [(52, (8, false)), (79, (17, false)), (88, (20, false)), (124, (38, false)), (148, (57, false)), (153, (16, false)), (5, (15, true)), (41, (6, false)), (2, (7, true)), (45, (19, false)), (6, (18, true)), (48, (49, false)), (51, (52, false)), (54, (55, false)), (71, (27, false)), (74, (39, false)), (77, (51, false)), (80, (36, false)), (12, (37, true)), (83, (48, false)), (16, (50, true)), (105, (28, false)), (9, (29, true)), (28, (2, false)), (109, (59, false)), (19, (58, true)), (69, (13, false)), (114, (31, false)), (120, (46, false)), (127, (41, false)), (13, (40, true)), (30, (1, false)), (0, (0, true)), (20, (12, false)), (4, (14, true)), (23, (21, false)), (34, (5, false)), (67, (35, false)), (96, (25, false)), (130, (47, false)), (15, (45, true)), (98, (24, false)), (8, (26, true)), (91, (23, false)), (7, (22, true)), (36, (4, false)), (1, (3, true)), (38, (42, false)), (57, (10, false)), (94, (32, false)), (10, (30, true)), (59, (9, false)), (3, (11, true)), (64, (44, false)), (14, (43, true)), (103, (56, false)), (18, (54, true)), (110, (33, false)), (11, (34, true))], 117),
  ([(7, false), (20, true)], [(42, (16, false)), (45, (19, false)), (6, (18, true)), (44, (6, false)), (48, (49, false)), (51, (52, false)), (54, (55, false)), (80, (36, false)), (83, (48, false)), (16, (50, true)), (49, (8, false)), (86, (51, false)), (17, (53, true)), (79, (17, false)), (5, (15, true)), (71, (27, false)), (74, (39, false)), (124, (38, false)), (12, (37, true)), (105, (28, false)), (9, (29, true)), (28, (2, false)), (109, (59, false)), (120, (46, false)), (127, (41, false)), (13, (40, true)), (30, (1, false)), (0, (0, true)), (20, (12, false)), (23, (21, false)), (96, (25, false)), (130, (47, false)), (15, (45, true)), (98, (24, false)), (8, (26, true)), (91, (23, false)), (7, (22, true)), (36, (4, false)), (57, (10, false)), (94, (32, false)), (103, (56, false)), (18, (54, true)), (131, (57, false)), (19, (58, true)), (69, (13, false)), (4, (14, true)), (34, (5, false)), (1, (3, true)), (38, (42, false)), (67, (35, false)), (114, (31, false)), (10, (30, true)), (59, (9, false)), (3, (11, true)), (64, (44, false)), (14, (43, true)), (110, (33, false)), (11, (34, true))], 117),
  ([(50, false)], [(49, (8, false)), (85, (20, false)), (127, (41, false)), (130, (47, false)), (148, (57, false)), (153, (16, false)), (154, (53, false)), (155, (7, false)), (2, (6, true)), (41, (15, false)), (5, (17, true)), (44, (18, false)), (6, (19, true)), (47, (48, false)), (50, (51, false)), (17, (52, true)), (53, (54, false)), (73, (29, false)), (81, (37, false)), (84, (49, false))], 87)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(20, true)], [(148, (57, false)), (153, (16, false)), (154, (53, false)), (155, (7, false)), (156, (50, false)), (139, (6, false)), (2, (8, true)), (43, (17, false)), (5, (15, true)), (55, (56, false)), (71, (27, false)), (74, (39, false)), (77, (51, false)), (17, (52, true)), (87, (19, false)), (6, (18, true)), (80, (36, false)), (83, (48, false)), (16, (49, true)), (123, (37, false)), (12, (38, true)), (106, (29, false)), (9, (28, true)), (27, (1, false)), (108, (58, false)), (19, (59, true)), (70, (14, false)), (115, (32, false)), (121, (47, false)), (126, (40, false)), (13, (41, true)), (31, (2, false)), (0, (0, true)), (20, (12, false)), (4, (13, true)), (23, (21, false)), (33, (4, false)), (66, (34, false)), (97, (26, false)), (129, (46, false)), (15, (45, true)), (98, (24, false)), (8, (25, true)), (90, (22, false)), (7, (23, true)), (37, (5, false)), (1, (3, true)), (38, (42, false)), (58, (11, false)), (93, (31, false)), (10, (30, true)), (59, (9, false)), (3, (10, true)), (63, (43, false)), (14, (44, true)), (102, (55, false)), (18, (54, true)), (110, (33, false)), (11, (35, true))], 118),
  ([(7, true)], [(148, (57, false)), (153, (16, false)), (154, (53, false)), (156, (50, false)), (157, (20, true)), (46, (8, false)), (2, (6, true)), (41, (15, false)), (5, (17, true)), (44, (18, false)), (47, (48, false)), (16, (49, true)), (50, (51, false)), (17, (52, true)), (53, (54, false)), (73, (29, false)), (76, (41, false)), (82, (38, false)), (84, (19, false)), (123, (37, false)), (12, (36, true)), (104, (27, false)), (9, (28, true)), (27, (1, false)), (108, (58, false)), (19, (59, true)), (70, (14, false)), (115, (32, false)), (119, (45, false)), (126, (40, false)), (13, (39, true)), (29, (0, false)), (0, (2, true)), (25, (23, false)), (95, (24, false)), (129, (46, false)), (15, (47, true)), (100, (26, false)), (8, (25, true)), (90, (22, false)), (7, (21, true)), (35, (3, false)), (56, (9, false)), (93, (31, false)), (10, (30, true)), (102, (55, false)), (18, (56, true)), (110, (33, false))], 133),
  ([], [(148, (57, false)), (153, (16, false)), (154, (53, false)), (156, (50, false)), (157, (20, true)), (46, (8, false)), (82, (38, false)), (158, (7, true)), (45, (19, false)), (48, (49, false)), (16, (48, true)), (47, (6, false)), (51, (52, false)), (17, (51, true)), (54, (55, false)), (77, (15, false)), (5, (17, true)), (73, (29, false)), (76, (41, false)), (83, (18, false)), (122, (36, false)), (12, (37, true)), (105, (28, false)), (9, (27, true)), (26, (0, false)), (120, (46, false)), (125, (39, false)), (13, (40, true)), (30, (1, false)), (0, (2, true)), (22, (14, false)), (25, (23, false)), (96, (25, false)), (128, (45, false)), (15, (47, true)), (100, (26, false)), (8, (24, true)), (89, (21, false)), (7, (22, true)), (36, (4, false)), (57, (10, false)), (92, (30, false)), (101, (54, false)), (18, (56, true)), (133, (59, false)), (19, (58, true)), (69, (13, false)), (4, (12, true)), (32, (3, false)), (1, (5, true)), (40, (44, false)), (65, (33, false)), (114, (31, false)), (10, (32, true)), (61, (11, false)), (3, (9, true)), (62, (42, false)), (14, (43, true)), (112, (35, false)), (11, (34, true))], 117)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : check db5 steps5 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27194

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27194 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 7), (0, 9), (0, 13), (1, 4), (1, 7), (1, 14), (2, 5), (2, 6), (2, 16), (2, 17), (2, 18), (3, 7), (3, 10), (3, 14), (4, 11), (4, 19), (5, 9), (5, 13), (5, 17), (6, 12), (6, 16), (6, 17), (7, 8), (8, 10), (8, 13), (8, 15), (8, 18), (9, 12), (9, 19), (10, 11), (10, 19), (11, 14), (12, 15), (12, 17), (13, 16), (15, 16), (15, 19), (18, 19)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27194.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] _ PEqualNP.Outside.L_lib_27194.db0 (PEqualNP.Outside.L_lib_27194.steps0 ++ (PEqualNP.Outside.L_lib_27194.steps1 ++ (PEqualNP.Outside.L_lib_27194.steps2 ++ (PEqualNP.Outside.L_lib_27194.steps3 ++ (PEqualNP.Outside.L_lib_27194.steps4 ++ PEqualNP.Outside.L_lib_27194.steps5))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27194.append_checked _ _ _ PEqualNP.Outside.L_lib_27194.pass0 ?_
  refine PEqualNP.Outside.L_lib_27194.append_checked _ _ _ PEqualNP.Outside.L_lib_27194.pass1 ?_
  refine PEqualNP.Outside.L_lib_27194.append_checked _ _ _ PEqualNP.Outside.L_lib_27194.pass2 ?_
  refine PEqualNP.Outside.L_lib_27194.append_checked _ _ _ PEqualNP.Outside.L_lib_27194.pass3 ?_
  refine PEqualNP.Outside.L_lib_27194.append_checked _ _ _ PEqualNP.Outside.L_lib_27194.pass4 ?_
  exact PEqualNP.Outside.L_lib_27194.pass5
