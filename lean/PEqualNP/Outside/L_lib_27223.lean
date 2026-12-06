import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27223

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
  [(0, false), (15, false)],
  [(1, false), (16, false)],
  [(2, false), (17, false)],
  [(0, false), (18, false)],
  [(1, false), (19, false)],
  [(2, false), (20, false)],
  [(0, false), (30, false)],
  [(1, false), (31, false)],
  [(2, false), (32, false)],
  [(3, false), (24, false)],
  [(4, false), (25, false)],
  [(5, false), (26, false)],
  [(3, false), (27, false)],
  [(4, false), (28, false)],
  [(5, false), (29, false)],
  [(3, false), (48, false)],
  [(4, false), (49, false)],
  [(5, false), (50, false)],
  [(3, false), (54, false)],
  [(4, false), (55, false)],
  [(5, false), (56, false)],
  [(6, false), (21, false)],
  [(7, false), (22, false)],
  [(8, false), (23, false)],
  [(6, false), (39, false)],
  [(7, false), (40, false)],
  [(8, false), (41, false)],
  [(6, false), (42, false)],
  [(7, false), (43, false)],
  [(8, false), (44, false)],
  [(6, false), (51, false)],
  [(7, false), (52, false)],
  [(8, false), (53, false)],
  [(9, false), (12, false)],
  [(10, false), (13, false)],
  [(11, false), (14, false)],
  [(9, false), (15, false)],
  [(10, false), (16, false)],
  [(11, false), (17, false)],
  [(9, false), (27, false)],
  [(10, false), (28, false)],
  [(11, false), (29, false)],
  [(9, false), (48, false)],
  [(10, false), (49, false)],
  [(11, false), (50, false)],
  [(12, false), (24, false)],
  [(13, false), (25, false)],
  [(14, false), (26, false)],
  [(12, false), (33, false)],
  [(13, false), (34, false)],
  [(14, false), (35, false)],
  [(15, false), (21, false)],
  [(16, false), (22, false)],
  [(17, false), (23, false)],
  [(15, false), (33, false)],
  [(16, false), (34, false)],
  [(17, false), (35, false)],
  [(15, false), (57, false)],
  [(16, false), (58, false)],
  [(17, false), (59, false)],
  [(18, false), (36, false)],
  [(19, false), (37, false)],
  [(20, false), (38, false)],
  [(18, false), (57, false)],
  [(19, false), (58, false)],
  [(20, false), (59, false)],
  [(21, false), (30, false)],
  [(22, false), (31, false)],
  [(23, false), (32, false)],
  [(21, false), (42, false)],
  [(22, false), (43, false)],
  [(23, false), (44, false)],
  [(24, false), (27, false)],
  [(25, false), (28, false)],
  [(26, false), (29, false)],
  [(24, false), (45, false)],
  [(25, false), (46, false)],
  [(26, false), (47, false)],
  [(27, false), (48, false)],
  [(28, false), (49, false)],
  [(29, false), (50, false)],
  [(30, false), (36, false)],
  [(31, false), (37, false)],
  [(32, false), (38, false)],
  [(30, false), (39, false)],
  [(31, false), (40, false)],
  [(32, false), (41, false)],
  [(33, false), (45, false)],
  [(34, false), (46, false)],
  [(35, false), (47, false)],
  [(36, false), (60, false)],
  [(37, false), (61, false)],
  [(38, false), (62, false)],
  [(39, false), (51, false)],
  [(40, false), (52, false)],
  [(41, false), (53, false)],
  [(39, false), (60, false)],
  [(40, false), (61, false)],
  [(41, false), (62, false)],
  [(42, false), (51, false)],
  [(43, false), (52, false)],
  [(44, false), (53, false)],
  [(42, false), (63, false)],
  [(43, false), (64, false)],
  [(44, false), (65, false)],
  [(45, false), (54, false)],
  [(46, false), (55, false)],
  [(47, false), (56, false)],
  [(48, false), (54, false)],
  [(49, false), (55, false)],
  [(50, false), (56, false)],
  [(51, false), (63, false)],
  [(52, false), (64, false)],
  [(53, false), (65, false)],
  [(54, false), (63, false)],
  [(55, false), (64, false)],
  [(56, false), (65, false)],
  [(57, false), (60, false)],
  [(58, false), (61, false)],
  [(59, false), (62, false)],
  [(60, false), (63, false)],
  [(61, false), (64, false)],
  [(62, false), (65, false)]
]

private def steps0 : List Step := [
  ([(52, false), (18, true), (37, true), (15, true), (42, true)], [(53, (7, false)), (116, (40, false)), (122, (43, false)), (14, (44, true)), (51, (8, false)), (2, (6, true)), (43, (21, false)), (46, (39, false)), (13, (41, true)), (52, (51, false)), (93, (23, false)), (7, (22, true)), (74, (16, false)), (5, (17, true)), (24, (2, false)), (60, (11, false)), (78, (35, false)), (81, (59, false)), (89, (31, false)), (108, (32, false)), (10, (30, true)), (28, (0, false)), (0, (1, true)), (26, (19, false)), (6, (20, true)), (84, (38, false)), (12, (36, true))], 103),
  ([(53, false), (40, true), (42, true)], [(54, (8, false)), (117, (41, false)), (13, (39, true)), (46, (6, false)), (2, (7, true)), (44, (22, false)), (50, (43, false)), (14, (44, true)), (53, (52, false)), (93, (23, false)), (7, (21, true)), (73, (15, false)), (88, (30, false)), (115, (51, false)), (118, (60, false))], 123),
  ([(29, false), (33, true), (54, true), (9, true)], [(36, (5, false)), (63, (11, false)), (3, (10, true)), (56, (13, false)), (59, (16, false)), (62, (28, false)), (65, (49, false)), (96, (26, false)), (102, (50, false)), (16, (48, true)), (37, (3, false)), (1, (4, true)), (32, (25, false)), (8, (24, true)), (41, (55, false)), (18, (56, true)), (67, (12, false)), (4, (14, true)), (72, (35, false)), (11, (34, true)), (94, (27, false)), (97, (45, false)), (110, (46, false)), (15, (47, true))], 129),
  ([(4, false), (50, true), (29, true)], [(32, (25, false)), (35, (28, false)), (9, (27, true)), (34, (3, false)), (38, (49, false)), (16, (48, true)), (41, (55, false)), (61, (9, false)), (94, (24, false)), (8, (26, true)), (33, (5, false)), (69, (14, false)), (99, (47, false))], 100)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(56, false), (29, true)], [(42, (5, false)), (129, (47, false)), (132, (50, false)), (138, (65, false)), (148, (4, false)), (1, (3, true)), (31, (24, false)), (34, (27, false)), (9, (28, true)), (37, (48, false)), (16, (49, true)), (40, (54, false)), (62, (10, false)), (95, (25, false)), (8, (26, true)), (69, (14, false))], 101),
  ([(50, false), (4, true), (9, true)], [(39, (5, false)), (1, (3, true)), (31, (24, false)), (34, (27, false)), (37, (48, false)), (40, (54, false)), (66, (11, false)), (3, (10, true)), (56, (13, false)), (59, (16, false)), (62, (28, false)), (9, (29, true)), (65, (49, false)), (96, (26, false)), (8, (25, true)), (98, (46, false))], 102),
  ([(15, false), (54, true)], [(22, (0, false)), (58, (9, false)), (73, (21, false)), (76, (33, false)), (79, (57, false)), (147, (29, false)), (149, (56, false)), (18, (55, true)), (41, (4, false)), (128, (46, false)), (131, (49, false)), (137, (64, false)), (150, (50, false)), (16, (48, true)), (37, (3, false)), (1, (5, true)), (33, (26, false)), (100, (27, false)), (9, (28, true)), (62, (10, false)), (3, (11, true)), (57, (14, false)), (60, (17, false)), (95, (25, false)), (8, (24, true)), (67, (12, false)), (4, (13, true)), (71, (34, false)), (11, (35, true)), (97, (45, false)), (15, (47, true))], 111),
  ([(44, false), (22, true), (51, true)], [(51, (8, false)), (93, (23, false)), (7, (21, true)), (43, (6, false)), (2, (7, true)), (47, (40, false)), (50, (43, false)), (53, (52, false)), (17, (53, true)), (73, (15, false)), (88, (30, false)), (91, (42, false)), (117, (41, false)), (13, (39, true)), (118, (60, false))], 123)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(16, false), (60, true), (42, true), (51, true)], [(23, (1, false)), (59, (10, false)), (74, (22, false)), (77, (34, false)), (80, (58, false)), (152, (44, false)), (14, (43, true)), (50, (7, false)), (122, (52, false)), (17, (53, true)), (54, (8, false)), (2, (6, true)), (43, (21, false)), (7, (23, true)), (46, (39, false)), (75, (17, false)), (90, (32, false)), (117, (41, false)), (13, (40, true)), (107, (31, false)), (10, (30, true)), (28, (0, false)), (0, (2, true)), (27, (20, false)), (103, (36, false)), (119, (61, false)), (20, (62, true)), (114, (38, false)), (12, (37, true)), (83, (19, false)), (6, (18, true)), (85, (57, false)), (19, (59, true)), (125, (64, false)), (135, (65, false)), (21, (63, true)), (136, (54, false))], 141),
  ([(6, false), (15, true), (60, true)], [(43, (21, false)), (46, (39, false)), (49, (42, false)), (52, (51, false)), (153, (16, false)), (5, (17, true)), (24, (2, false)), (60, (11, false)), (75, (23, false)), (7, (22, true)), (44, (7, false)), (78, (35, false)), (81, (59, false)), (89, (31, false)), (92, (43, false)), (14, (44, true)), (51, (8, false)), (123, (53, false)), (17, (52, true)), (116, (40, false)), (13, (41, true)), (108, (32, false)), (10, (30, true)), (28, (0, false)), (0, (1, true)), (26, (19, false)), (103, (36, false)), (120, (62, false)), (20, (61, true)), (113, (37, false)), (12, (38, true)), (84, (20, false)), (6, (18, true)), (85, (57, false)), (19, (58, true)), (126, (65, false)), (134, (64, false)), (21, (63, true)), (136, (54, false))], 140),
  ([(44, false), (6, true), (51, true)], [(51, (8, false)), (2, (7, true)), (44, (22, false)), (47, (40, false)), (50, (43, false)), (53, (52, false)), (17, (53, true)), (93, (23, false)), (7, (21, true)), (73, (15, false)), (88, (30, false)), (91, (42, false)), (117, (41, false)), (13, (39, true)), (118, (60, false))], 123),
  ([(63, false)], [(124, (42, false)), (133, (51, false)), (136, (54, false)), (142, (60, false)), (151, (15, false)), (153, (16, false)), (5, (17, true)), (24, (2, false)), (60, (11, false)), (75, (23, false)), (78, (35, false)), (81, (59, false)), (154, (6, false)), (155, (44, false)), (14, (43, true)), (50, (7, false)), (2, (8, true)), (48, (41, false)), (54, (53, false)), (17, (52, true)), (92, (22, false)), (7, (21, true)), (88, (30, false)), (116, (40, false)), (13, (39, true))], 122)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(48, false), (4, true), (11, true)], [(37, (3, false)), (1, (5, true)), (33, (26, false)), (36, (29, false)), (39, (50, false)), (42, (56, false)), (64, (9, false)), (3, (10, true)), (56, (13, false)), (59, (16, false)), (62, (28, false)), (9, (27, true)), (65, (49, false)), (94, (24, false)), (8, (25, true)), (98, (46, false))], 100),
  ([(55, false), (35, true), (11, true)], [(41, (4, false)), (128, (46, false)), (131, (49, false)), (137, (64, false)), (156, (63, false)), (21, (65, true)), (126, (44, false)), (135, (53, false)), (138, (56, false)), (144, (62, false)), (157, (48, false)), (16, (50, true)), (39, (5, false)), (1, (3, true)), (31, (24, false)), (34, (27, false)), (40, (54, false)), (102, (29, false)), (9, (28, true)), (62, (10, false)), (3, (9, true)), (55, (12, false)), (58, (15, false)), (95, (25, false)), (8, (26, true)), (69, (14, false)), (4, (13, true)), (71, (34, false)), (11, (33, true)), (99, (47, false)), (15, (45, true))], 109),
  ([(49, false), (29, true), (11, true)], [(38, (4, false)), (65, (10, false)), (3, (9, true)), (55, (12, false)), (58, (15, false)), (61, (27, false)), (9, (28, true)), (64, (48, false)), (95, (25, false))], 101),
  ([(29, true), (35, true), (45, true), (11, true), (3, true), (48, true)], [(149, (56, false)), (156, (63, false)), (158, (55, false)), (18, (54, true)), (159, (49, false)), (16, (50, true)), (39, (5, false)), (1, (4, true)), (32, (25, false)), (35, (28, false)), (9, (27, true)), (61, (9, false)), (3, (10, true)), (56, (13, false)), (59, (16, false)), (94, (24, false)), (8, (26, true)), (69, (14, false)), (4, (12, true)), (70, (33, false)), (11, (34, true)), (99, (47, false)), (15, (46, true))], 110)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(17, false), (56, true)], [(24, (2, false)), (60, (11, false)), (75, (23, false)), (78, (35, false)), (81, (59, false)), (156, (63, false)), (158, (55, false)), (18, (54, true)), (40, (3, false)), (127, (45, false)), (130, (48, false)), (160, (29, true)), (36, (5, false)), (1, (4, true)), (32, (25, false)), (35, (28, false)), (38, (49, false)), (16, (50, true)), (96, (26, false)), (8, (24, true)), (67, (12, false)), (94, (27, false))], 102),
  ([(8, false), (51, true)], [(45, (23, false)), (48, (41, false)), (51, (44, false)), (54, (53, false)), (17, (52, true)), (53, (7, false)), (116, (40, false)), (13, (39, true)), (46, (6, false)), (106, (30, false)), (118, (60, false)), (122, (43, false)), (14, (42, true)), (91, (21, false)), (7, (22, true)), (74, (16, false)), (89, (31, false)), (10, (32, true)), (30, (2, false)), (105, (38, false)), (124, (63, false)), (134, (64, false)), (21, (65, true)), (138, (56, false)), (144, (62, false)), (20, (61, true)), (113, (37, false)), (12, (36, true)), (82, (18, false)), (140, (58, false)), (161, (17, false)), (5, (15, true)), (22, (0, false)), (0, (1, true)), (26, (19, false)), (6, (20, true)), (58, (9, false)), (76, (33, false)), (79, (57, false)), (19, (59, true))], 87),
  ([(49, false), (5, true), (17, true), (26, true), (11, true)], [(38, (4, false)), (1, (3, true)), (31, (24, false)), (8, (25, true)), (34, (27, false)), (37, (48, false)), (40, (54, false)), (65, (10, false)), (3, (9, true)), (55, (12, false)), (58, (15, false)), (5, (16, true)), (23, (1, false)), (68, (13, false)), (4, (14, true)), (72, (35, false)), (74, (22, false)), (77, (34, false)), (11, (33, true)), (80, (58, false)), (95, (28, false)), (9, (29, true)), (98, (46, false)), (102, (50, false)), (109, (45, false)), (15, (47, true)), (129, (56, false)), (18, (55, true))], 131),
  ([(29, false), (17, true)], [(36, (5, false)), (63, (11, false)), (96, (26, false)), (102, (50, false)), (156, (63, false)), (163, (49, false)), (16, (48, true)), (37, (3, false)), (1, (4, true)), (32, (25, false)), (8, (24, true)), (35, (28, false)), (41, (55, false)), (64, (9, false)), (3, (10, true)), (56, (13, false)), (59, (16, false)), (5, (15, true)), (22, (0, false)), (67, (12, false)), (4, (14, true)), (72, (35, false)), (73, (21, false)), (76, (33, false)), (11, (34, true)), (79, (57, false)), (94, (27, false)), (97, (45, false)), (110, (46, false)), (15, (47, true)), (129, (56, false)), (18, (54, true))], 130)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(15, false), (18, true), (59, true), (1, true)], [(22, (0, false)), (0, (2, true)), (24, (17, false)), (27, (20, false)), (6, (19, true)), (30, (32, false)), (58, (9, false)), (73, (21, false)), (76, (33, false)), (79, (57, false)), (19, (58, true)), (80, (16, false)), (83, (37, false))], 86),
  ([(11, true), (3, true), (29, true), (48, true), (10, true)], [(3, (9, true)), (55, (12, false)), (58, (15, false)), (61, (27, false)), (9, (28, true)), (35, (4, false)), (1, (5, true)), (33, (26, false)), (39, (50, false)), (16, (49, true)), (42, (56, false)), (95, (25, false)), (8, (24, true)), (97, (45, false))], 101),
  ([(51, true), (44, true), (6, true)], [(156, (63, false)), (162, (8, false)), (2, (7, true)), (44, (22, false)), (47, (40, false)), (50, (43, false)), (14, (42, true)), (53, (52, false)), (17, (53, true)), (91, (21, false)), (7, (23, true)), (75, (17, false)), (90, (32, false)), (117, (41, false)), (13, (39, true)), (106, (30, false)), (10, (31, true)), (29, (1, false)), (104, (37, false)), (118, (60, false)), (135, (65, false)), (21, (64, true)), (137, (55, false)), (143, (61, false)), (20, (62, true)), (114, (38, false)), (12, (36, true)), (82, (18, false)), (141, (59, false)), (164, (29, false)), (149, (56, false)), (18, (54, true)), (40, (3, false)), (127, (45, false)), (130, (48, false)), (165, (15, false)), (5, (16, true)), (59, (10, false)), (77, (34, false)), (80, (58, false)), (19, (57, true)), (166, (11, true)), (57, (14, false)), (66, (50, false)), (16, (49, true)), (38, (4, false)), (1, (5, true)), (33, (26, false)), (101, (28, false)), (9, (27, true)), (61, (9, false)), (94, (24, false)), (8, (25, true)), (68, (13, false)), (4, (12, true)), (70, (33, false)), (11, (35, true)), (98, (46, false)), (15, (47, true))], 111),
  ([(44, true), (6, true)], [(156, (63, false)), (167, (51, true)), (115, (39, false)), (121, (42, false)), (14, (43, true)), (50, (7, false)), (2, (8, true)), (45, (23, false)), (48, (41, false)), (13, (40, true)), (54, (53, false)), (92, (22, false)), (7, (21, true)), (73, (15, false)), (88, (30, false)), (107, (31, false)), (10, (32, true)), (30, (2, false)), (105, (38, false)), (116, (52, false)), (119, (61, false)), (125, (64, false)), (21, (65, true)), (138, (56, false)), (144, (62, false)), (20, (60, true)), (112, (36, false)), (12, (37, true)), (83, (19, false)), (139, (57, false)), (161, (17, false)), (5, (16, true)), (23, (1, false)), (0, (0, true)), (25, (18, false)), (6, (20, true)), (59, (10, false)), (77, (34, false)), (80, (58, false)), (19, (59, true))], 87)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(11, false), (55, true), (15, true)], [(57, (14, false)), (60, (17, false)), (5, (16, true)), (23, (1, false)), (59, (10, false)), (63, (29, false)), (66, (50, false)), (74, (22, false)), (77, (34, false)), (80, (58, false)), (148, (4, false)), (149, (56, false)), (18, (54, true)), (40, (3, false)), (1, (5, true)), (33, (26, false)), (127, (45, false)), (130, (48, false)), (16, (49, true)), (101, (28, false)), (9, (27, true)), (61, (9, false)), (94, (24, false)), (8, (25, true)), (68, (13, false)), (4, (12, true)), (70, (33, false)), (11, (35, true)), (98, (46, false)), (15, (47, true))], 111),
  ([(56, true), (48, true), (15, true), (55, true)], [(18, (54, true)), (40, (3, false)), (127, (45, false)), (136, (63, false)), (161, (17, false)), (5, (16, true)), (23, (1, false)), (59, (10, false)), (74, (22, false)), (77, (34, false)), (80, (58, false)), (164, (29, false)), (166, (11, true)), (57, (14, false)), (66, (50, false)), (16, (49, true)), (38, (4, false)), (1, (5, true)), (33, (26, false)), (101, (28, false)), (9, (27, true)), (61, (9, false)), (94, (24, false)), (8, (25, true)), (68, (13, false)), (4, (12, true)), (70, (33, false)), (11, (35, true)), (98, (46, false)), (15, (47, true))], 111),
  ([(17, false), (20, true), (57, true), (1, true)], [(24, (2, false)), (0, (0, true)), (22, (15, false)), (25, (18, false)), (6, (19, true)), (28, (30, false)), (60, (11, false)), (75, (23, false)), (78, (35, false)), (81, (59, false)), (19, (58, true)), (80, (16, false)), (83, (37, false))], 86),
  ([(6, true)], [(156, (63, false)), (168, (44, true)), (51, (8, false)), (2, (7, true)), (44, (22, false)), (47, (40, false)), (50, (43, false)), (53, (52, false)), (93, (23, false)), (7, (21, true)), (73, (15, false)), (88, (30, false)), (91, (42, false)), (123, (53, false)), (17, (51, true)), (115, (39, false)), (13, (41, true)), (108, (32, false)), (10, (31, true)), (29, (1, false)), (104, (37, false)), (120, (62, false)), (126, (65, false)), (21, (64, true)), (137, (55, false)), (143, (61, false)), (20, (60, true)), (112, (36, false)), (12, (38, true)), (84, (20, false)), (139, (57, false)), (169, (11, false)), (171, (17, false)), (5, (16, true)), (59, (10, false)), (3, (9, true)), (55, (12, false)), (61, (27, false)), (64, (48, false)), (77, (34, false)), (80, (58, false)), (19, (59, true)), (164, (29, false)), (9, (28, true)), (35, (4, false)), (95, (25, false)), (101, (49, false)), (16, (50, true)), (39, (5, false)), (1, (3, true)), (31, (24, false)), (8, (26, true)), (40, (54, false)), (18, (56, true)), (69, (14, false)), (4, (13, true)), (99, (47, false))], 132)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(43, false)], [(50, (7, false)), (92, (22, false)), (122, (52, false)), (125, (64, false)), (156, (63, false)), (21, (65, true)), (126, (44, false)), (135, (53, false)), (17, (51, true)), (52, (6, false)), (2, (8, true)), (45, (23, false)), (7, (21, true)), (48, (41, false)), (73, (15, false)), (88, (30, false)), (91, (42, false)), (115, (39, false)), (13, (40, true)), (107, (31, false)), (10, (32, true)), (30, (2, false)), (105, (38, false)), (119, (61, false)), (138, (56, false)), (144, (62, false)), (20, (60, true)), (112, (36, false)), (12, (37, true)), (83, (19, false)), (139, (57, false)), (161, (17, false)), (5, (16, true)), (23, (1, false)), (0, (0, true)), (25, (18, false)), (6, (20, true)), (59, (10, false)), (77, (34, false)), (80, (58, false)), (19, (59, true))], 87),
  ([], [(156, (63, false)), (172, (6, true)), (43, (21, false)), (46, (39, false)), (49, (42, false)), (52, (51, false)), (162, (8, false)), (173, (43, false)), (14, (44, true)), (93, (23, false)), (7, (22, true)), (44, (7, false)), (74, (16, false)), (89, (31, false)), (123, (53, false)), (17, (52, true)), (116, (40, false)), (13, (41, true)), (108, (32, false)), (10, (30, true)), (28, (0, false)), (103, (36, false)), (120, (62, false)), (126, (65, false)), (21, (64, true))], 134)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : check db7 steps7 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27223

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27223 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 6), (0, 10), (1, 8), (1, 9), (1, 16), (1, 18), (2, 7), (2, 13), (2, 14), (2, 17), (3, 4), (3, 5), (3, 9), (3, 16), (4, 8), (4, 11), (5, 7), (5, 11), (5, 19), (6, 12), (6, 19), (7, 10), (7, 14), (8, 9), (8, 15), (9, 16), (10, 12), (10, 13), (11, 15), (12, 20), (13, 17), (13, 20), (14, 17), (14, 21), (15, 18), (16, 18), (17, 21), (18, 21), (19, 20), (20, 21)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27223.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] _ PEqualNP.Outside.L_lib_27223.db0 (PEqualNP.Outside.L_lib_27223.steps0 ++ (PEqualNP.Outside.L_lib_27223.steps1 ++ (PEqualNP.Outside.L_lib_27223.steps2 ++ (PEqualNP.Outside.L_lib_27223.steps3 ++ (PEqualNP.Outside.L_lib_27223.steps4 ++ (PEqualNP.Outside.L_lib_27223.steps5 ++ (PEqualNP.Outside.L_lib_27223.steps6 ++ PEqualNP.Outside.L_lib_27223.steps7))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27223.append_checked _ _ _ PEqualNP.Outside.L_lib_27223.pass0 ?_
  refine PEqualNP.Outside.L_lib_27223.append_checked _ _ _ PEqualNP.Outside.L_lib_27223.pass1 ?_
  refine PEqualNP.Outside.L_lib_27223.append_checked _ _ _ PEqualNP.Outside.L_lib_27223.pass2 ?_
  refine PEqualNP.Outside.L_lib_27223.append_checked _ _ _ PEqualNP.Outside.L_lib_27223.pass3 ?_
  refine PEqualNP.Outside.L_lib_27223.append_checked _ _ _ PEqualNP.Outside.L_lib_27223.pass4 ?_
  refine PEqualNP.Outside.L_lib_27223.append_checked _ _ _ PEqualNP.Outside.L_lib_27223.pass5 ?_
  refine PEqualNP.Outside.L_lib_27223.append_checked _ _ _ PEqualNP.Outside.L_lib_27223.pass6 ?_
  exact PEqualNP.Outside.L_lib_27223.pass7
