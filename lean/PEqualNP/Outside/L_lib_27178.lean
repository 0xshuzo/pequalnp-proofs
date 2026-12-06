import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27178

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
  [(0, false), (3, false)],
  [(1, false), (4, false)],
  [(2, false), (5, false)],
  [(0, false), (21, false)],
  [(1, false), (22, false)],
  [(2, false), (23, false)],
  [(0, false), (36, false)],
  [(1, false), (37, false)],
  [(2, false), (38, false)],
  [(0, false), (42, false)],
  [(1, false), (43, false)],
  [(2, false), (44, false)],
  [(0, false), (51, false)],
  [(1, false), (52, false)],
  [(2, false), (53, false)],
  [(3, false), (6, false)],
  [(4, false), (7, false)],
  [(5, false), (8, false)],
  [(3, false), (18, false)],
  [(4, false), (19, false)],
  [(5, false), (20, false)],
  [(6, false), (9, false)],
  [(7, false), (10, false)],
  [(8, false), (11, false)],
  [(6, false), (24, false)],
  [(7, false), (25, false)],
  [(8, false), (26, false)],
  [(6, false), (36, false)],
  [(7, false), (37, false)],
  [(8, false), (38, false)],
  [(9, false), (24, false)],
  [(10, false), (25, false)],
  [(11, false), (26, false)],
  [(9, false), (39, false)],
  [(10, false), (40, false)],
  [(11, false), (41, false)],
  [(9, false), (48, false)],
  [(10, false), (49, false)],
  [(11, false), (50, false)],
  [(12, false), (15, false)],
  [(13, false), (16, false)],
  [(14, false), (17, false)],
  [(12, false), (45, false)],
  [(13, false), (46, false)],
  [(14, false), (47, false)],
  [(12, false), (54, false)],
  [(13, false), (55, false)],
  [(14, false), (56, false)],
  [(15, false), (33, false)],
  [(16, false), (34, false)],
  [(17, false), (35, false)],
  [(15, false), (42, false)],
  [(16, false), (43, false)],
  [(17, false), (44, false)],
  [(18, false), (24, false)],
  [(19, false), (25, false)],
  [(20, false), (26, false)],
  [(18, false), (33, false)],
  [(19, false), (34, false)],
  [(20, false), (35, false)],
  [(18, false), (48, false)],
  [(19, false), (49, false)],
  [(20, false), (50, false)],
  [(21, false), (42, false)],
  [(22, false), (43, false)],
  [(23, false), (44, false)],
  [(21, false), (45, false)],
  [(22, false), (46, false)],
  [(23, false), (47, false)],
  [(24, false), (48, false)],
  [(25, false), (49, false)],
  [(26, false), (50, false)],
  [(27, false), (30, false)],
  [(28, false), (31, false)],
  [(29, false), (32, false)],
  [(27, false), (42, false)],
  [(28, false), (43, false)],
  [(29, false), (44, false)],
  [(27, false), (54, false)],
  [(28, false), (55, false)],
  [(29, false), (56, false)],
  [(30, false), (42, false)],
  [(31, false), (43, false)],
  [(32, false), (44, false)],
  [(30, false), (45, false)],
  [(31, false), (46, false)],
  [(32, false), (47, false)],
  [(30, false), (51, false)],
  [(31, false), (52, false)],
  [(32, false), (53, false)],
  [(33, false), (39, false)],
  [(34, false), (40, false)],
  [(35, false), (41, false)],
  [(36, false), (39, false)],
  [(37, false), (40, false)],
  [(38, false), (41, false)],
  [(39, false), (48, false)],
  [(40, false), (49, false)],
  [(41, false), (50, false)],
  [(42, false), (51, false)],
  [(43, false), (52, false)],
  [(44, false), (53, false)],
  [(42, false), (54, false)],
  [(43, false), (55, false)],
  [(44, false), (56, false)]
]

private def steps0 : List Step := [
  ([(43, false), (21, true), (0, true)], [(29, (1, false)), (0, (2, true)), (21, (5, false)), (24, (23, false)), (7, (22, true)), (27, (38, false)), (30, (44, false)), (33, (53, false)), (71, (16, false))], 83),
  ([(21, true), (0, true), (42, true)], [(124, (43, false)), (14, (44, true)), (30, (2, false)), (0, (1, true)), (20, (4, false)), (23, (22, false)), (7, (23, true)), (26, (37, false)), (32, (52, false)), (72, (17, false))], 84),
  ([(44, false), (30, true), (27, true)], [(30, (2, false)), (72, (17, false)), (84, (23, false)), (96, (29, false)), (9, (28, true)), (92, (31, false)), (10, (32, true)), (95, (43, false)), (98, (55, false))], 102),
  ([(30, true), (27, true), (42, true)], [(126, (44, false)), (14, (43, true)), (29, (1, false)), (71, (16, false)), (83, (22, false)), (95, (28, false)), (9, (29, true)), (93, (32, false)), (10, (31, true)), (99, (56, false))], 101)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(24, false), (11, true), (19, true)], [(43, (6, false)), (49, (9, false)), (3, (10, true)), (41, (7, false)), (2, (8, true)), (36, (5, false)), (45, (26, false)), (48, (38, false)), (50, (25, false)), (53, (40, false)), (56, (49, false)), (73, (18, false)), (6, (20, true)), (78, (35, false)), (81, (50, false)), (16, (48, true))], 88),
  ([(8, false), (19, true), (40, true)], [(36, (5, false)), (42, (11, false)), (45, (26, false)), (48, (38, false)), (128, (24, false)), (8, (25, true)), (44, (7, false)), (50, (10, false)), (3, (9, true)), (40, (6, false)), (52, (39, false)), (13, (41, true)), (55, (48, false)), (89, (49, false)), (16, (50, true)), (81, (20, false)), (6, (18, true)), (37, (3, false)), (1, (4, true)), (20, (1, false)), (76, (33, false)), (111, (35, false)), (11, (34, true)), (68, (16, false))], 117),
  ([(50, false), (24, true), (9, true)], [(57, (11, false)), (3, (10, true)), (41, (7, false)), (50, (25, false)), (8, (26, true)), (45, (8, false)), (2, (6, true)), (34, (3, false)), (46, (36, false)), (53, (40, false)), (56, (49, false)), (75, (20, false))], 90),
  ([(10, false), (19, true), (50, true), (24, true)], [(41, (7, false)), (50, (25, false)), (8, (26, true)), (45, (8, false)), (2, (6, true)), (34, (3, false)), (40, (9, false)), (46, (36, false)), (51, (11, false)), (53, (40, false)), (56, (49, false)), (16, (48, true)), (75, (20, false)), (6, (18, true)), (76, (33, false))], 79)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(19, true), (40, true), (7, true)], [(129, (8, false)), (2, (6, true)), (34, (3, false)), (40, (9, false)), (43, (24, false)), (46, (36, false)), (130, (50, false)), (131, (10, false)), (3, (11, true)), (51, (26, false)), (8, (25, true)), (54, (41, false)), (13, (39, true)), (89, (49, false)), (16, (48, true)), (79, (18, false)), (6, (20, true)), (39, (5, false)), (1, (4, true)), (20, (1, false)), (78, (35, false)), (109, (33, false)), (11, (34, true)), (68, (16, false))], 115),
  ([(37, false), (33, true), (3, true)], [(26, (1, false)), (47, (7, false)), (113, (40, false)), (132, (19, true)), (38, (4, false)), (1, (5, true)), (21, (2, false)), (0, (0, true)), (22, (21, false)), (25, (36, false)), (28, (42, false)), (31, (51, false)), (36, (8, false)), (2, (6, true)), (39, (20, false)), (40, (9, false)), (43, (24, false)), (74, (25, false)), (8, (26, true)), (51, (11, false)), (3, (10, true)), (56, (49, false)), (77, (34, false)), (11, (35, true)), (69, (17, false)), (90, (50, false)), (16, (48, true)), (79, (18, false)), (111, (41, false)), (13, (39, true))], 115),
  ([(48, false), (41, true), (33, true)], [(55, (9, false)), (79, (18, false)), (88, (24, false)), (115, (39, false)), (13, (40, true)), (53, (10, false)), (3, (11, true)), (42, (8, false)), (51, (26, false)), (8, (25, true)), (44, (7, false)), (2, (6, true)), (34, (3, false)), (46, (36, false)), (57, (50, false)), (74, (19, false)), (6, (20, true)), (39, (5, false)), (1, (4, true)), (20, (1, false)), (78, (35, false)), (11, (34, true)), (68, (16, false)), (89, (49, false))], 110),
  ([(19, false), (24, true), (48, true)], [(38, (4, false)), (74, (25, false)), (8, (26, true)), (45, (8, false)), (51, (11, false)), (75, (20, false)), (77, (34, false)), (80, (49, false)), (16, (50, true))], 90)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(50, false), (24, true), (8, true)], [(57, (11, false)), (81, (20, false)), (90, (26, false)), (8, (25, true)), (44, (7, false)), (2, (6, true)), (34, (3, false)), (40, (9, false)), (3, (10, true)), (46, (36, false))], 50),
  ([(24, true), (41, true), (48, true), (8, true)], [(135, (19, false)), (136, (50, false)), (16, (49, true)), (56, (10, false)), (89, (25, false)), (8, (26, true)), (51, (11, false)), (3, (9, true)), (40, (6, false)), (2, (7, true)), (35, (4, false)), (47, (37, false)), (52, (39, false)), (13, (40, true)), (75, (20, false)), (6, (18, true)), (37, (3, false)), (1, (5, true)), (21, (2, false)), (76, (33, false)), (110, (34, false)), (11, (35, true)), (69, (17, false))], 116),
  ([(43, false), (12, true), (45, true), (51, true)], [(29, (1, false)), (71, (16, false)), (83, (22, false)), (95, (28, false)), (101, (31, false)), (119, (52, false)), (17, (53, true)), (33, (2, false)), (0, (0, true)), (19, (3, false)), (22, (21, false)), (7, (23, true)), (25, (36, false)), (28, (42, false)), (84, (44, false)), (87, (47, false)), (15, (46, true)), (62, (13, false)), (4, (14, true)), (60, (17, false)), (5, (15, true)), (66, (56, false)), (67, (33, false)), (108, (32, false)), (10, (30, true)), (91, (27, false)), (9, (29, true)), (122, (55, false)), (18, (54, true)), (133, (37, false)), (12, (38, true)), (48, (8, false)), (114, (41, false)), (134, (48, false)), (137, (24, true)), (43, (6, false)), (2, (7, true)), (35, (4, false)), (1, (5, true)), (39, (20, false)), (41, (10, false)), (44, (25, false)), (49, (9, false)), (3, (11, true)), (51, (26, false)), (57, (50, false)), (16, (49, true)), (73, (18, false)), (6, (19, true)), (77, (34, false)), (11, (35, true))], 80),
  ([(54, false)], [(64, (12, false)), (97, (27, false)), (121, (42, false)), (127, (30, true)), (103, (45, false)), (106, (51, false)), (138, (43, false)), (14, (44, true)), (30, (2, false)), (72, (17, false)), (84, (23, false)), (96, (29, false)), (9, (28, true)), (92, (31, false)), (98, (55, false)), (102, (32, false)), (120, (53, false)), (17, (52, true)), (32, (1, false)), (0, (0, true)), (19, (3, false)), (22, (21, false)), (7, (22, true)), (25, (36, false)), (86, (46, false)), (15, (47, true)), (63, (14, false)), (4, (13, true)), (59, (16, false)), (5, (15, true)), (67, (33, false)), (123, (56, false)), (133, (37, false)), (12, (38, true)), (48, (8, false)), (114, (41, false)), (134, (48, false)), (137, (24, true)), (43, (6, false)), (2, (7, true)), (35, (4, false)), (1, (5, true)), (39, (20, false)), (41, (10, false)), (44, (25, false)), (49, (9, false)), (3, (11, true)), (51, (26, false)), (57, (50, false)), (16, (49, true)), (73, (18, false)), (6, (19, true)), (77, (34, false)), (11, (35, true))], 80)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(21, false), (52, true), (16, true), (43, true)], [(22, (0, false)), (82, (42, false)), (14, (44, true)), (30, (2, false)), (0, (1, true)), (20, (4, false)), (23, (22, false)), (26, (37, false)), (72, (17, false)), (5, (15, true)), (58, (12, false)), (67, (33, false)), (84, (23, false)), (85, (45, false)), (96, (29, false)), (102, (32, false)), (120, (53, false)), (17, (51, true)), (106, (30, false)), (10, (31, true)), (92, (28, false)), (9, (27, true)), (97, (54, false)), (104, (46, false)), (15, (47, true)), (63, (14, false)), (4, (13, true)), (65, (55, false)), (18, (56, true))], 123),
  ([(49, false), (18, true), (9, true)], [(56, (10, false)), (3, (11, true)), (42, (8, false)), (51, (26, false)), (54, (41, false)), (57, (50, false)), (80, (19, false)), (6, (20, true)), (39, (5, false)), (78, (35, false)), (89, (25, false)), (8, (24, true)), (43, (6, false)), (2, (7, true)), (35, (4, false)), (1, (3, true)), (19, (0, false)), (47, (37, false)), (88, (48, false)), (116, (40, false)), (13, (39, true)), (109, (33, false)), (11, (34, true)), (68, (16, false)), (112, (36, false)), (12, (38, true)), (27, (2, false)), (0, (1, true)), (23, (22, false)), (29, (43, false)), (32, (52, false)), (139, (54, false)), (140, (21, false)), (7, (23, true)), (84, (44, false)), (14, (42, true)), (70, (15, false)), (5, (17, true)), (60, (14, false)), (87, (47, false)), (94, (27, false)), (100, (30, false)), (118, (51, false)), (17, (53, true)), (108, (32, false)), (10, (31, true)), (92, (28, false)), (9, (29, true)), (99, (56, false)), (18, (55, true)), (65, (13, false)), (4, (12, true)), (61, (45, false)), (15, (46, true))], 104),
  ([(42, false), (53, true), (23, true), (17, true)], [(28, (0, false)), (70, (15, false)), (5, (16, true)), (59, (13, false)), (68, (34, false)), (71, (43, false)), (82, (21, false)), (7, (22, true)), (23, (1, false)), (0, (2, true)), (21, (5, false)), (27, (38, false)), (30, (44, false)), (86, (46, false)), (94, (27, false)), (100, (30, false)), (118, (51, false)), (17, (52, true)), (107, (31, false)), (10, (32, true)), (93, (29, false)), (9, (28, true)), (98, (55, false)), (105, (47, false)), (15, (45, true)), (61, (12, false)), (4, (14, true)), (66, (56, false)), (18, (54, true))], 121),
  ([(24, false)], [(43, (6, false)), (49, (9, false)), (73, (18, false)), (88, (48, false)), (139, (54, false)), (141, (49, false)), (16, (50, true)), (57, (11, false)), (3, (10, true)), (41, (7, false)), (2, (8, true)), (36, (5, false)), (45, (26, false)), (48, (38, false)), (50, (25, false)), (53, (40, false)), (81, (20, false)), (6, (19, true)), (38, (4, false)), (1, (3, true)), (19, (0, false)), (77, (34, false)), (117, (41, false)), (13, (39, true)), (109, (33, false)), (11, (35, true)), (69, (17, false)), (112, (36, false)), (12, (37, true)), (26, (1, false)), (0, (2, true)), (24, (23, false)), (30, (44, false)), (33, (53, false)), (142, (42, false)), (14, (43, true)), (71, (16, false)), (5, (15, true)), (58, (12, false)), (83, (22, false)), (7, (21, true)), (85, (45, false)), (95, (28, false)), (101, (31, false)), (119, (52, false)), (17, (51, true)), (106, (30, false)), (10, (32, true)), (93, (29, false)), (9, (27, true)), (105, (47, false)), (15, (46, true)), (62, (13, false)), (4, (14, true)), (66, (56, false)), (18, (55, true))], 122)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(13, false), (45, true), (42, true)], [(59, (16, false)), (62, (46, false)), (15, (47, true)), (63, (14, false)), (65, (55, false)), (87, (23, false)), (105, (32, false)), (139, (54, false)), (18, (56, true)), (99, (29, false)), (123, (44, false)), (14, (43, true)), (29, (1, false)), (83, (22, false)), (7, (21, true)), (22, (0, false)), (0, (2, true)), (21, (5, false)), (27, (38, false)), (33, (53, false)), (95, (28, false)), (9, (27, true)), (91, (30, false)), (10, (31, true))], 101),
  ([(56, false), (27, true), (42, true)], [(66, (14, false)), (99, (29, false)), (9, (28, true)), (92, (31, false)), (95, (43, false)), (14, (44, true)), (30, (2, false)), (72, (17, false)), (84, (23, false)), (98, (55, false)), (102, (32, false)), (10, (30, true)), (103, (45, false)), (106, (51, false)), (120, (53, false)), (17, (52, true)), (32, (1, false)), (0, (0, true)), (19, (3, false)), (22, (21, false)), (7, (22, true)), (25, (36, false)), (86, (46, false)), (15, (47, true))], 123),
  ([(27, true), (42, true)], [(127, (30, true)), (103, (45, false)), (106, (51, false)), (139, (54, false)), (143, (24, false)), (144, (13, false)), (145, (56, false)), (18, (55, true)), (98, (28, false)), (9, (29, true)), (93, (32, false)), (96, (44, false)), (14, (43, true)), (29, (1, false)), (71, (16, false)), (83, (22, false)), (101, (31, false)), (119, (52, false)), (17, (53, true)), (33, (2, false)), (0, (0, true)), (19, (3, false)), (22, (21, false)), (7, (23, true)), (25, (36, false)), (87, (47, false)), (15, (46, true))], 122),
  ([(19, false), (9, true), (37, true)], [(38, (4, false)), (74, (25, false)), (77, (34, false)), (80, (49, false)), (139, (54, false)), (143, (24, false)), (8, (26, true)), (45, (8, false)), (51, (11, false)), (3, (10, true)), (41, (7, false)), (2, (6, true)), (34, (3, false)), (1, (5, true)), (21, (2, false)), (39, (20, false)), (46, (36, false)), (12, (38, true)), (53, (40, false)), (90, (50, false)), (16, (48, true)), (79, (18, false)), (114, (41, false)), (13, (39, true)), (109, (33, false)), (11, (35, true)), (69, (17, false))], 115)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(9, true), (4, true), (37, true)], [(139, (54, false)), (143, (24, false)), (130, (50, false)), (147, (19, false)), (131, (10, false)), (3, (11, true)), (42, (8, false)), (51, (26, false)), (8, (25, true)), (44, (7, false)), (2, (6, true)), (34, (3, false)), (1, (5, true)), (21, (2, false)), (39, (20, false)), (6, (18, true)), (46, (36, false)), (12, (38, true)), (54, (41, false)), (76, (33, false)), (79, (48, false)), (16, (49, true))], 89),
  ([(41, true), (48, true), (4, true), (39, true)], [(13, (40, true)), (53, (10, false)), (110, (34, false)), (113, (37, false)), (116, (49, false)), (16, (50, true)), (57, (11, false)), (3, (9, true)), (40, (6, false)), (49, (24, false)), (81, (20, false)), (90, (26, false)), (8, (25, true)), (44, (7, false)), (2, (8, true)), (36, (5, false)), (1, (3, true)), (19, (0, false)), (37, (18, false)), (6, (19, true)), (48, (38, false)), (12, (36, true))], 74),
  ([(43, true), (42, true)], [(14, (44, true)), (30, (2, false)), (72, (17, false)), (84, (23, false)), (96, (29, false)), (102, (32, false)), (120, (53, false)), (123, (56, false)), (139, (54, false)), (18, (55, true)), (65, (13, false)), (98, (28, false)), (9, (27, true)), (91, (30, false)), (10, (31, true)), (104, (46, false)), (107, (52, false)), (17, (51, true)), (31, (0, false)), (0, (1, true)), (20, (4, false)), (23, (22, false)), (7, (21, true)), (26, (37, false)), (85, (45, false)), (15, (47, true)), (63, (14, false)), (4, (12, true)), (58, (15, false)), (5, (16, true)), (68, (34, false)), (143, (24, false)), (148, (9, true)), (40, (6, false)), (52, (39, false)), (55, (48, false)), (135, (19, false)), (149, (41, true)), (54, (11, false)), (111, (35, false)), (11, (33, true)), (76, (18, false)), (6, (20, true)), (39, (5, false)), (1, (3, true)), (75, (26, false)), (8, (25, true)), (44, (7, false)), (2, (8, true)), (48, (38, false)), (12, (36, true)), (50, (10, false)), (81, (50, false)), (16, (49, true))], 89),
  ([(49, false), (5, true)], [(56, (10, false)), (80, (19, false)), (89, (25, false)), (116, (40, false)), (129, (8, false)), (132, (7, true)), (35, (4, false)), (1, (3, true)), (19, (0, false)), (34, (6, false)), (37, (18, false)), (6, (20, true)), (47, (37, false)), (75, (26, false)), (8, (24, true)), (49, (9, false)), (3, (11, true)), (54, (41, false)), (13, (39, true)), (57, (50, false)), (78, (35, false)), (88, (48, false)), (109, (33, false)), (11, (34, true)), (68, (16, false)), (112, (36, false)), (12, (38, true)), (27, (2, false)), (0, (1, true)), (23, (22, false)), (29, (43, false)), (32, (52, false)), (139, (54, false)), (140, (21, false)), (7, (23, true)), (84, (44, false)), (14, (42, true)), (70, (15, false)), (5, (17, true)), (60, (14, false)), (87, (47, false)), (94, (27, false)), (100, (30, false)), (118, (51, false)), (17, (53, true)), (108, (32, false)), (10, (31, true)), (92, (28, false)), (9, (29, true)), (99, (56, false)), (18, (55, true)), (65, (13, false)), (4, (12, true)), (61, (45, false)), (15, (46, true))], 104)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(18, false), (19, true), (35, true), (5, true)], [(37, (3, false)), (1, (4, true)), (20, (1, false)), (35, (7, false)), (73, (24, false)), (76, (33, false)), (11, (34, true)), (68, (16, false)), (79, (48, false)), (110, (40, false)), (129, (8, false)), (2, (6, true)), (40, (9, false)), (46, (36, false)), (130, (50, false)), (16, (49, true)), (56, (10, false)), (3, (11, true)), (51, (26, false)), (8, (25, true)), (54, (41, false)), (13, (39, true))], 89),
  ([(19, true), (38, true), (35, true), (5, true)], [(139, (54, false)), (143, (24, false)), (151, (49, false)), (152, (18, false)), (6, (20, true)), (75, (26, false)), (8, (25, true)), (44, (7, false)), (50, (10, false)), (81, (50, false)), (16, (48, true)), (55, (9, false)), (3, (11, true)), (42, (8, false)), (2, (6, true)), (34, (3, false)), (1, (4, true)), (20, (1, false)), (46, (36, false)), (12, (37, true)), (54, (41, false)), (113, (40, false)), (13, (39, true)), (109, (33, false)), (11, (34, true)), (68, (16, false))], 115),
  ([(42, true)], [(139, (54, false)), (143, (24, false)), (146, (27, true)), (91, (30, false)), (150, (43, true)), (29, (1, false)), (71, (16, false)), (83, (22, false)), (95, (28, false)), (101, (31, false)), (10, (32, true)), (93, (29, false)), (102, (44, false)), (105, (47, false)), (108, (53, false)), (119, (52, false)), (17, (51, true)), (31, (0, false)), (0, (2, true)), (21, (5, false)), (24, (23, false)), (7, (21, true)), (27, (38, false)), (85, (45, false)), (15, (46, true)), (62, (13, false)), (122, (55, false)), (18, (56, true)), (66, (14, false)), (4, (12, true)), (58, (15, false)), (5, (17, true)), (69, (35, false)), (151, (49, false)), (153, (19, true)), (38, (4, false)), (1, (3, true)), (34, (6, false)), (37, (18, false)), (74, (25, false)), (8, (26, true)), (45, (8, false)), (2, (7, true)), (41, (10, false)), (47, (37, false)), (12, (36, true)), (51, (11, false)), (3, (9, true)), (52, (39, false)), (55, (48, false)), (16, (50, true)), (75, (20, false)), (77, (34, false)), (11, (33, true))], 90),
  ([(19, false)], [(38, (4, false)), (74, (25, false)), (77, (34, false)), (80, (49, false)), (139, (54, false)), (143, (24, false)), (8, (26, true)), (45, (8, false)), (51, (11, false)), (75, (20, false)), (90, (50, false)), (16, (48, true)), (55, (9, false)), (3, (10, true)), (41, (7, false)), (2, (6, true)), (34, (3, false)), (1, (5, true)), (21, (2, false)), (46, (36, false)), (53, (40, false)), (79, (18, false)), (115, (39, false)), (13, (41, true)), (111, (35, false)), (11, (33, true)), (67, (15, false)), (114, (38, false)), (12, (37, true)), (26, (1, false)), (0, (0, true)), (22, (21, false)), (28, (42, false)), (31, (51, false)), (146, (27, true)), (91, (30, false)), (150, (43, true)), (71, (16, false)), (5, (17, true)), (60, (14, false)), (72, (44, false)), (83, (22, false)), (7, (23, true)), (87, (47, false)), (95, (28, false)), (101, (31, false)), (10, (32, true)), (93, (29, false)), (108, (53, false)), (17, (52, true))], 119)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(4, true), (37, true), (5, true)], [(1, (3, true)), (19, (0, false)), (34, (6, false)), (37, (18, false)), (139, (54, false)), (143, (24, false)), (148, (9, true)), (52, (39, false)), (55, (48, false)), (135, (19, false)), (6, (20, true)), (75, (26, false)), (8, (25, true)), (44, (7, false)), (2, (8, true)), (42, (11, false)), (48, (38, false)), (12, (36, true)), (50, (10, false)), (78, (35, false)), (81, (50, false)), (16, (49, true))], 89),
  ([(2, false)], [(21, (5, false)), (24, (23, false)), (27, (38, false)), (30, (44, false)), (33, (53, false)), (139, (54, false)), (143, (24, false)), (151, (49, false)), (154, (42, true)), (28, (0, false)), (70, (15, false)), (82, (21, false)), (7, (22, true)), (23, (1, false)), (83, (43, false)), (86, (46, false)), (94, (27, false)), (100, (30, false)), (118, (51, false)), (17, (52, true)), (107, (31, false)), (10, (32, true)), (93, (29, false)), (9, (28, true)), (98, (55, false)), (18, (56, true)), (66, (14, false)), (105, (47, false)), (15, (45, true)), (61, (12, false)), (4, (13, true)), (59, (16, false)), (5, (17, true)), (69, (35, false)), (153, (19, true)), (38, (4, false)), (1, (3, true)), (34, (6, false)), (37, (18, false)), (74, (25, false)), (8, (26, true)), (45, (8, false)), (2, (7, true)), (41, (10, false)), (47, (37, false)), (12, (36, true)), (51, (11, false)), (3, (9, true)), (52, (39, false)), (55, (48, false)), (16, (50, true)), (75, (20, false)), (77, (34, false)), (11, (33, true))], 90),
  ([], [(139, (54, false)), (143, (24, false)), (154, (42, true)), (28, (0, false)), (70, (15, false)), (82, (21, false)), (94, (27, false)), (100, (30, false)), (118, (51, false)), (124, (43, false)), (126, (44, false)), (155, (19, false)), (157, (2, false)), (0, (1, true)), (20, (4, false)), (23, (22, false)), (7, (23, true)), (26, (37, false)), (32, (52, false)), (17, (53, true)), (87, (47, false)), (108, (32, false)), (10, (31, true)), (92, (28, false)), (9, (29, true)), (99, (56, false)), (18, (55, true)), (65, (13, false)), (104, (46, false)), (15, (45, true)), (61, (12, false)), (4, (14, true)), (60, (17, false)), (5, (16, true)), (68, (34, false)), (148, (9, true)), (40, (6, false)), (52, (39, false)), (55, (48, false)), (149, (41, true)), (54, (11, false)), (111, (35, false)), (11, (33, true)), (76, (18, false)), (6, (20, true)), (39, (5, false)), (1, (3, true)), (75, (26, false)), (8, (25, true)), (44, (7, false)), (2, (8, true)), (48, (38, false)), (12, (36, true)), (50, (10, false)), (81, (50, false)), (16, (49, true))], 89)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : check db8 steps8 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27178

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27178 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 7), (0, 12), (0, 14), (0, 17), (1, 2), (1, 6), (2, 3), (2, 8), (2, 12), (3, 8), (3, 13), (3, 16), (4, 5), (4, 15), (4, 18), (5, 11), (5, 14), (6, 8), (6, 11), (6, 16), (7, 14), (7, 15), (8, 16), (9, 10), (9, 14), (9, 18), (10, 14), (10, 15), (10, 17), (11, 13), (12, 13), (13, 16), (14, 17), (14, 18)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27178.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] _ PEqualNP.Outside.L_lib_27178.db0 (PEqualNP.Outside.L_lib_27178.steps0 ++ (PEqualNP.Outside.L_lib_27178.steps1 ++ (PEqualNP.Outside.L_lib_27178.steps2 ++ (PEqualNP.Outside.L_lib_27178.steps3 ++ (PEqualNP.Outside.L_lib_27178.steps4 ++ (PEqualNP.Outside.L_lib_27178.steps5 ++ (PEqualNP.Outside.L_lib_27178.steps6 ++ (PEqualNP.Outside.L_lib_27178.steps7 ++ PEqualNP.Outside.L_lib_27178.steps8)))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27178.append_checked _ _ _ PEqualNP.Outside.L_lib_27178.pass0 ?_
  refine PEqualNP.Outside.L_lib_27178.append_checked _ _ _ PEqualNP.Outside.L_lib_27178.pass1 ?_
  refine PEqualNP.Outside.L_lib_27178.append_checked _ _ _ PEqualNP.Outside.L_lib_27178.pass2 ?_
  refine PEqualNP.Outside.L_lib_27178.append_checked _ _ _ PEqualNP.Outside.L_lib_27178.pass3 ?_
  refine PEqualNP.Outside.L_lib_27178.append_checked _ _ _ PEqualNP.Outside.L_lib_27178.pass4 ?_
  refine PEqualNP.Outside.L_lib_27178.append_checked _ _ _ PEqualNP.Outside.L_lib_27178.pass5 ?_
  refine PEqualNP.Outside.L_lib_27178.append_checked _ _ _ PEqualNP.Outside.L_lib_27178.pass6 ?_
  refine PEqualNP.Outside.L_lib_27178.append_checked _ _ _ PEqualNP.Outside.L_lib_27178.pass7 ?_
  exact PEqualNP.Outside.L_lib_27178.pass8
