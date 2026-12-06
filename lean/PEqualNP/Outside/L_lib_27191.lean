import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27191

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
  [(0, false), (9, false)],
  [(1, false), (10, false)],
  [(2, false), (11, false)],
  [(0, false), (18, false)],
  [(1, false), (19, false)],
  [(2, false), (20, false)],
  [(0, false), (21, false)],
  [(1, false), (22, false)],
  [(2, false), (23, false)],
  [(0, false), (27, false)],
  [(1, false), (28, false)],
  [(2, false), (29, false)],
  [(0, false), (30, false)],
  [(1, false), (31, false)],
  [(2, false), (32, false)],
  [(0, false), (51, false)],
  [(1, false), (52, false)],
  [(2, false), (53, false)],
  [(3, false), (6, false)],
  [(4, false), (7, false)],
  [(5, false), (8, false)],
  [(3, false), (9, false)],
  [(4, false), (10, false)],
  [(5, false), (11, false)],
  [(3, false), (21, false)],
  [(4, false), (22, false)],
  [(5, false), (23, false)],
  [(3, false), (39, false)],
  [(4, false), (40, false)],
  [(5, false), (41, false)],
  [(6, false), (18, false)],
  [(7, false), (19, false)],
  [(8, false), (20, false)],
  [(6, false), (54, false)],
  [(7, false), (55, false)],
  [(8, false), (56, false)],
  [(9, false), (33, false)],
  [(10, false), (34, false)],
  [(11, false), (35, false)],
  [(9, false), (36, false)],
  [(10, false), (37, false)],
  [(11, false), (38, false)],
  [(12, false), (15, false)],
  [(13, false), (16, false)],
  [(14, false), (17, false)],
  [(12, false), (24, false)],
  [(13, false), (25, false)],
  [(14, false), (26, false)],
  [(12, false), (27, false)],
  [(13, false), (28, false)],
  [(14, false), (29, false)],
  [(12, false), (57, false)],
  [(13, false), (58, false)],
  [(14, false), (59, false)],
  [(15, false), (39, false)],
  [(16, false), (40, false)],
  [(17, false), (41, false)],
  [(15, false), (54, false)],
  [(16, false), (55, false)],
  [(17, false), (56, false)],
  [(18, false), (36, false)],
  [(19, false), (37, false)],
  [(20, false), (38, false)],
  [(18, false), (39, false)],
  [(19, false), (40, false)],
  [(20, false), (41, false)],
  [(21, false), (54, false)],
  [(22, false), (55, false)],
  [(23, false), (56, false)],
  [(24, false), (42, false)],
  [(25, false), (43, false)],
  [(26, false), (44, false)],
  [(24, false), (51, false)],
  [(25, false), (52, false)],
  [(26, false), (53, false)],
  [(27, false), (30, false)],
  [(28, false), (31, false)],
  [(29, false), (32, false)],
  [(27, false), (48, false)],
  [(28, false), (49, false)],
  [(29, false), (50, false)],
  [(30, false), (48, false)],
  [(31, false), (49, false)],
  [(32, false), (50, false)],
  [(30, false), (51, false)],
  [(31, false), (52, false)],
  [(32, false), (53, false)],
  [(33, false), (39, false)],
  [(34, false), (40, false)],
  [(35, false), (41, false)],
  [(33, false), (54, false)],
  [(34, false), (55, false)],
  [(35, false), (56, false)],
  [(36, false), (54, false)],
  [(37, false), (55, false)],
  [(38, false), (56, false)],
  [(42, false), (45, false)],
  [(43, false), (46, false)],
  [(44, false), (47, false)],
  [(42, false), (57, false)],
  [(43, false), (58, false)],
  [(44, false), (59, false)],
  [(45, false), (48, false)],
  [(46, false), (49, false)],
  [(47, false), (50, false)],
  [(45, false), (51, false)],
  [(46, false), (52, false)],
  [(47, false), (53, false)],
  [(48, false), (57, false)],
  [(49, false), (58, false)],
  [(50, false), (59, false)]
]

private def steps0 : List Step := [
  ([(39, false), (19, true), (6, true), (5, true)], [(47, (3, false)), (1, (4, true)), (39, (7, false)), (2, (8, true)), (42, (10, false)), (45, (22, false)), (48, (40, false)), (52, (20, false)), (6, (18, true)), (23, (0, false)), (55, (56, false)), (74, (15, false)), (80, (36, false))], 83),
  ([(49, false), (24, true), (6, true), (15, true), (12, true), (33, true), (21, true), (42, true), (0, true), (45, true), (30, true)], [(99, (28, false)), (102, (31, false)), (10, (32, true)), (34, (2, false)), (0, (1, true)), (21, (10, false)), (24, (19, false)), (27, (22, false)), (7, (23, true)), (36, (52, false)), (46, (5, false)), (88, (56, false)), (97, (29, false)), (9, (27, true)), (98, (48, false)), (103, (50, false)), (106, (53, false)), (17, (51, true)), (123, (46, false)), (15, (47, true)), (118, (44, false)), (14, (43, true)), (90, (25, false)), (8, (26, true)), (67, (14, false)), (4, (13, true)), (63, (16, false)), (5, (17, true)), (72, (58, false)), (76, (41, false)), (131, (39, false)), (13, (40, true)), (48, (4, false)), (1, (3, true)), (41, (9, false)), (3, (11, true)), (58, (35, false)), (11, (34, true)), (61, (38, false))], 108),
  ([(41, false), (11, true), (33, true), (4, true)], [(49, (5, false)), (1, (3, true)), (38, (6, false)), (41, (9, false)), (3, (10, true)), (21, (1, false)), (44, (21, false)), (47, (39, false)), (57, (34, false)), (11, (35, true)), (60, (37, false)), (76, (17, false)), (85, (20, false))], 109),
  ([(51, false), (6, true), (33, true), (15, true), (12, true), (21, true), (42, true), (48, true)], [(35, (0, false)), (92, (24, false)), (104, (30, false)), (125, (45, false)), (132, (49, false)), (16, (50, true)), (100, (29, false)), (103, (32, false)), (10, (31, true)), (33, (1, false)), (0, (2, true)), (22, (11, false)), (25, (20, false)), (28, (23, false)), (7, (22, true)), (37, (53, false)), (45, (4, false)), (87, (55, false)), (96, (28, false)), (9, (27, true)), (105, (52, false)), (124, (47, false)), (15, (46, true)), (117, (43, false)), (14, (44, true)), (91, (26, false)), (8, (25, true)), (66, (13, false)), (4, (14, true)), (64, (17, false)), (5, (16, true)), (73, (59, false)), (75, (40, false)), (133, (41, false)), (13, (39, true)), (47, (3, false)), (1, (5, true)), (40, (8, false)), (2, (7, true)), (51, (19, false)), (6, (18, true)), (80, (36, false))], 83)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(20, false), (11, true), (36, true), (1, true)], [(25, (2, false)), (0, (0, true)), (20, (9, false)), (3, (10, true)), (23, (18, false)), (26, (21, false)), (29, (27, false)), (32, (30, false)), (35, (51, false)), (42, (4, false)), (52, (8, false)), (57, (34, false)), (60, (37, false)), (12, (38, true))], 82),
  ([(5, false), (15, true), (12, true), (51, true), (36, true), (21, true), (6, true)], [(40, (8, false)), (2, (7, true)), (39, (4, false)), (43, (11, false)), (46, (23, false)), (7, (22, true)), (27, (1, false)), (49, (41, false)), (51, (19, false)), (54, (55, false)), (135, (20, false)), (6, (18, true)), (23, (0, false)), (0, (2, true)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (17, (52, true)), (83, (39, false)), (13, (40, true)), (75, (16, false)), (5, (17, true)), (64, (14, false)), (4, (13, true)), (66, (25, false)), (69, (28, false)), (9, (27, true)), (72, (58, false)), (79, (56, false)), (18, (54, true)), (95, (30, false)), (10, (31, true)), (98, (48, false)), (102, (49, false)), (16, (50, true))], 105),
  ([(2, false), (15, true), (12, true), (33, true), (21, true), (5, true), (51, true)], [(22, (11, false)), (25, (20, false)), (28, (23, false)), (7, (22, true)), (27, (1, false)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (17, (52, true)), (45, (4, false)), (1, (3, true)), (38, (6, false)), (41, (9, false)), (3, (10, true)), (47, (39, false)), (57, (34, false)), (11, (35, true)), (60, (37, false)), (87, (55, false)), (93, (25, false)), (105, (31, false)), (10, (30, true)), (32, (0, false)), (95, (27, false)), (9, (28, true)), (69, (13, false)), (4, (14, true)), (64, (17, false)), (5, (16, true)), (67, (26, false)), (8, (24, true)), (73, (59, false)), (75, (40, false)), (13, (41, true)), (89, (42, false)), (99, (49, false)), (101, (48, false)), (16, (50, true))], 109),
  ([(40, false), (11, true), (36, true), (2, true), (5, true)], [(48, (4, false)), (1, (3, true)), (38, (6, false)), (41, (9, false)), (3, (10, true)), (21, (1, false)), (0, (0, true)), (23, (18, false)), (26, (21, false)), (29, (27, false)), (32, (30, false)), (35, (51, false)), (47, (39, false)), (57, (34, false)), (60, (37, false)), (12, (38, true)), (75, (16, false)), (82, (20, false)), (6, (19, true)), (51, (7, false)), (2, (8, true)), (55, (56, false))], 84)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(3, false), (11, true), (33, true), (40, true)], [(38, (6, false)), (41, (9, false)), (3, (10, true)), (21, (1, false)), (42, (4, false)), (44, (21, false)), (47, (39, false)), (13, (41, true)), (49, (5, false)), (57, (34, false)), (11, (35, true)), (60, (37, false)), (76, (17, false)), (85, (20, false))], 109),
  ([(11, true), (15, true), (12, true), (51, true), (6, true), (5, true), (2, true), (33, true), (36, true)], [(138, (40, false)), (139, (3, false)), (1, (4, true)), (39, (7, false)), (2, (8, true)), (42, (10, false)), (3, (9, true)), (20, (0, false)), (0, (1, true)), (24, (19, false)), (27, (22, false)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (17, (53, true)), (52, (20, false)), (6, (18, true)), (55, (56, false)), (83, (39, false)), (13, (41, true)), (76, (17, false)), (5, (16, true)), (63, (13, false)), (4, (14, true)), (67, (26, false)), (70, (29, false)), (9, (27, true)), (73, (59, false)), (78, (55, false)), (18, (54, true)), (86, (21, false)), (7, (23, true)), (95, (30, false)), (10, (32, true)), (98, (48, false)), (103, (50, false)), (16, (49, true))], 106),
  ([(54, false), (12, true), (42, true), (48, true)], [(53, (6, false)), (77, (15, false)), (86, (21, false)), (110, (33, false)), (113, (36, false)), (134, (51, false)), (136, (5, false)), (137, (2, false)), (140, (11, true)), (58, (35, false)), (11, (34, true)), (57, (10, false)), (61, (38, false)), (12, (37, true)), (81, (19, false)), (108, (40, false)), (111, (55, false)), (131, (39, false)), (13, (41, true)), (76, (17, false)), (5, (16, true)), (63, (13, false)), (4, (14, true)), (67, (26, false)), (70, (29, false)), (73, (59, false)), (85, (20, false)), (6, (18, true)), (23, (0, false)), (0, (1, true)), (27, (22, false)), (7, (23, true)), (30, (28, false)), (9, (27, true)), (33, (31, false)), (36, (52, false)), (17, (53, true)), (88, (56, false)), (95, (30, false)), (10, (32, true)), (103, (50, false)), (16, (49, true))], 106),
  ([(1, false), (8, true), (5, true), (23, true), (20, true)], [(21, (10, false)), (24, (19, false)), (6, (18, true)), (23, (0, false)), (27, (22, false)), (7, (21, true)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (44, (3, false)), (1, (4, true)), (39, (7, false)), (2, (6, true)), (48, (40, false))], 50)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(56, false), (20, true), (5, true), (2, true)], [(55, (8, false)), (79, (17, false)), (88, (23, false)), (112, (35, false)), (115, (38, false)), (142, (1, false)), (0, (0, true)), (20, (9, false)), (23, (18, false)), (6, (19, true)), (26, (21, false)), (7, (22, true)), (29, (27, false)), (32, (30, false)), (35, (51, false)), (45, (4, false)), (1, (3, true)), (38, (6, false)), (2, (7, true)), (47, (39, false))], 51),
  ([(32, false), (27, true), (48, true)], [(34, (2, false)), (97, (29, false)), (9, (28, true)), (30, (1, false)), (0, (0, true)), (20, (9, false)), (23, (18, false)), (26, (21, false)), (32, (30, false)), (35, (51, false)), (69, (13, false)), (96, (31, false)), (99, (49, false)), (16, (50, true))], 103),
  ([(0, false), (48, true)], [(20, (9, false)), (23, (18, false)), (26, (21, false)), (29, (27, false)), (32, (30, false)), (35, (51, false)), (144, (32, false)), (10, (31, true)), (33, (1, false)), (96, (28, false)), (9, (29, true)), (31, (2, false)), (70, (14, false)), (100, (50, false)), (16, (49, true))], 102),
  ([(3, false), (19, true), (54, true), (22, true), (10, true)], [(38, (6, false)), (41, (9, false)), (3, (11, true)), (22, (2, false)), (43, (5, false)), (44, (21, false)), (7, (23, true)), (47, (39, false)), (58, (35, false)), (61, (38, false)), (88, (56, false)), (18, (55, true)), (54, (7, false)), (2, (8, true)), (52, (20, false)), (6, (18, true)), (23, (0, false)), (0, (1, true)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (78, (16, false)), (80, (36, false)), (12, (37, true)), (111, (34, false)), (11, (33, true))], 114)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(23, false), (36, true), (10, true), (39, true), (54, true), (3, true)], [(28, (2, false)), (46, (5, false)), (1, (4, true)), (39, (7, false)), (45, (22, false)), (48, (40, false)), (13, (41, true)), (76, (17, false)), (85, (20, false)), (88, (56, false)), (18, (55, true)), (78, (16, false)), (5, (15, true)), (62, (12, false)), (109, (35, false)), (111, (34, false)), (11, (33, true)), (56, (9, false)), (3, (11, true)), (61, (38, false)), (12, (37, true)), (81, (19, false)), (6, (18, true)), (23, (0, false)), (0, (1, true)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (50, (6, false)), (2, (8, true))], 114),
  ([(5, true), (33, true), (39, true), (54, true), (36, true), (2, true), (11, true), (20, true)], [(138, (40, false)), (13, (41, true)), (76, (17, false)), (109, (35, false)), (11, (34, true)), (57, (10, false)), (3, (9, true)), (20, (0, false)), (0, (1, true)), (24, (19, false)), (6, (18, true)), (27, (22, false)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (41, (3, false)), (1, (4, true)), (39, (7, false)), (50, (6, false)), (2, (8, true)), (55, (56, false)), (18, (55, true)), (78, (16, false)), (5, (15, true)), (62, (12, false))], 111),
  ([(11, true), (39, true), (54, true), (6, true), (36, true), (2, true), (20, true), (10, true)], [(3, (9, true)), (20, (0, false)), (0, (1, true)), (24, (19, false)), (6, (18, true)), (27, (22, false)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (41, (3, false)), (56, (33, false)), (147, (23, false)), (7, (21, true)), (148, (5, true)), (40, (8, false)), (2, (7, true)), (39, (4, false)), (49, (41, false)), (13, (40, true)), (54, (55, false)), (18, (56, true)), (75, (16, false)), (79, (17, false)), (5, (15, true)), (62, (12, false)), (108, (34, false)), (11, (35, true))], 112),
  ([(20, true), (6, true), (2, true), (54, true), (10, true), (19, true)], [(6, (18, true)), (23, (0, false)), (0, (1, true)), (27, (22, false)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (80, (36, false)), (83, (39, false)), (146, (3, false)), (147, (23, false)), (7, (21, true)), (149, (11, true)), (43, (5, false)), (1, (4, true)), (39, (7, false)), (2, (8, true)), (48, (40, false)), (13, (41, true)), (55, (56, false)), (18, (55, true)), (58, (35, false)), (61, (38, false)), (12, (37, true)), (76, (17, false)), (78, (16, false)), (5, (15, true)), (62, (12, false)), (111, (34, false)), (11, (33, true)), (56, (9, false))], 114)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(6, true), (16, true), (10, true), (54, true), (3, true), (2, true), (19, true)], [(150, (20, true)), (52, (8, false)), (2, (7, true)), (39, (4, false)), (1, (5, true)), (43, (11, false)), (3, (9, true)), (20, (0, false)), (0, (1, true)), (27, (22, false)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (46, (23, false)), (7, (21, true)), (49, (41, false)), (54, (55, false)), (18, (56, true)), (56, (33, false)), (59, (36, false)), (79, (17, false)), (5, (15, true)), (62, (12, false)), (74, (39, false)), (13, (40, true)), (82, (38, false)), (12, (37, true)), (108, (34, false)), (11, (35, true))], 112),
  ([(56, false), (10, true), (3, true), (41, true), (16, true)], [(55, (8, false)), (79, (17, false)), (5, (15, true)), (62, (12, false)), (74, (39, false)), (13, (40, true)), (48, (4, false)), (1, (5, true)), (43, (11, false)), (3, (9, true)), (20, (0, false)), (46, (23, false)), (56, (33, false)), (59, (36, false)), (77, (54, false)), (84, (19, false)), (108, (34, false)), (11, (35, true))], 112),
  ([(29, false), (54, true), (12, true), (0, true)], [(31, (2, false)), (0, (1, true)), (21, (10, false)), (24, (19, false)), (27, (22, false)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (70, (14, false)), (4, (13, true)), (63, (16, false)), (66, (25, false)), (72, (58, false)), (97, (32, false)), (10, (30, true)), (95, (27, false)), (100, (50, false)), (101, (48, false)), (16, (49, true)), (104, (51, false)), (17, (53, true)), (94, (26, false)), (8, (24, true)), (89, (42, false)), (123, (46, false)), (127, (47, false)), (15, (45, true)), (146, (3, false)), (151, (6, true)), (50, (18, false)), (6, (20, true)), (52, (8, false)), (82, (38, false)), (85, (41, false)), (152, (56, false)), (18, (55, true)), (54, (7, false)), (111, (34, false)), (114, (37, false)), (12, (36, true)), (59, (9, false)), (3, (11, true)), (43, (5, false)), (1, (4, true)), (48, (40, false)), (13, (39, true)), (58, (35, false)), (11, (33, true)), (74, (15, false)), (5, (17, true))], 107),
  ([(11, false), (22, true), (54, true), (37, true), (34, true), (0, true)], [(22, (2, false)), (0, (1, true)), (21, (10, false)), (24, (19, false)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (43, (5, false)), (58, (35, false)), (11, (33, true)), (56, (9, false)), (61, (38, false)), (12, (36, true)), (80, (18, false)), (6, (20, true)), (52, (8, false)), (85, (41, false)), (107, (39, false)), (13, (40, true)), (48, (4, false)), (1, (3, true)), (38, (6, false)), (2, (7, true)), (44, (21, false)), (7, (23, true)), (54, (55, false)), (18, (56, true)), (75, (16, false)), (79, (17, false)), (5, (15, true)), (62, (12, false))], 88)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(10, false), (5, true), (22, true), (0, true)], [(21, (1, false)), (0, (2, true)), (22, (11, false)), (25, (20, false)), (28, (23, false)), (7, (21, true)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (42, (4, false)), (1, (3, true)), (38, (6, false)), (41, (9, false))], 44),
  ([(5, true), (16, true), (48, true), (12, true), (42, true), (37, true), (34, true), (22, true)], [(141, (54, false)), (145, (0, false)), (153, (29, false)), (154, (11, false)), (155, (10, false)), (3, (9, true)), (41, (3, false)), (1, (4, true)), (39, (7, false)), (48, (40, false)), (56, (33, false)), (11, (35, true)), (59, (36, false)), (12, (38, true)), (82, (20, false)), (109, (41, false)), (13, (39, true)), (74, (15, false)), (5, (17, true)), (64, (14, false)), (4, (13, true)), (66, (25, false)), (69, (28, false)), (9, (27, true)), (72, (58, false)), (79, (56, false)), (18, (55, true)), (83, (18, false)), (6, (19, true)), (24, (1, false)), (0, (2, true)), (28, (23, false)), (7, (21, true)), (34, (32, false)), (37, (53, false)), (95, (30, false)), (10, (31, true)), (102, (49, false)), (16, (50, true)), (105, (52, false)), (17, (51, true)), (92, (24, false)), (8, (26, true)), (91, (44, false)), (14, (43, true)), (117, (46, false)), (124, (47, false)), (15, (45, true))], 125),
  ([(19, false), (16, true), (48, true), (12, true), (42, true), (41, true)], [(24, (1, false)), (51, (7, false)), (81, (37, false)), (84, (40, false)), (13, (39, true)), (47, (3, false)), (74, (15, false)), (5, (17, true)), (64, (14, false)), (4, (13, true)), (66, (25, false)), (69, (28, false)), (72, (58, false)), (79, (56, false)), (83, (18, false)), (107, (33, false)), (141, (54, false)), (18, (55, true)), (87, (22, false)), (111, (34, false)), (11, (35, true)), (58, (11, false)), (145, (0, false)), (0, (2, true)), (25, (20, false)), (28, (23, false)), (7, (21, true)), (31, (29, false)), (9, (27, true)), (34, (32, false)), (37, (53, false)), (95, (30, false)), (10, (31, true)), (102, (49, false)), (16, (50, true)), (105, (52, false)), (17, (51, true)), (92, (24, false)), (8, (26, true)), (91, (44, false)), (14, (43, true)), (117, (46, false)), (124, (47, false)), (15, (45, true))], 125),
  ([(55, false), (48, true), (12, true), (42, true)], [(54, (7, false)), (78, (16, false)), (87, (22, false)), (111, (34, false)), (114, (37, false)), (141, (54, false)), (145, (0, false)), (153, (29, false)), (154, (11, false)), (156, (5, true)), (40, (8, false)), (2, (6, true)), (38, (3, false)), (46, (23, false)), (7, (21, true)), (49, (41, false)), (50, (18, false)), (157, (19, false)), (6, (20, true)), (25, (2, false)), (0, (1, true)), (21, (10, false)), (3, (9, true)), (30, (28, false)), (9, (27, true)), (33, (31, false)), (36, (52, false)), (56, (33, false)), (11, (35, true)), (59, (36, false)), (12, (38, true))], 82)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(2, true), (12, true), (42, true), (48, true)], [(141, (54, false)), (145, (0, false)), (0, (1, true)), (21, (10, false)), (24, (19, false)), (27, (22, false)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (146, (3, false)), (153, (29, false)), (9, (27, true)), (95, (30, false)), (10, (32, true)), (103, (50, false)), (16, (49, true)), (106, (53, false)), (17, (51, true)), (92, (24, false)), (123, (46, false)), (125, (45, false)), (15, (47, true)), (118, (44, false)), (14, (43, true)), (90, (25, false)), (8, (26, true)), (67, (14, false)), (4, (13, true)), (63, (16, false)), (72, (58, false)), (151, (6, true)), (50, (18, false)), (6, (20, true)), (52, (8, false)), (82, (38, false)), (85, (41, false)), (152, (56, false)), (18, (55, true)), (54, (7, false)), (111, (34, false)), (114, (37, false)), (12, (36, true)), (59, (9, false)), (3, (11, true)), (43, (5, false)), (1, (4, true)), (48, (40, false)), (13, (39, true)), (58, (35, false)), (11, (33, true)), (74, (15, false)), (5, (17, true))], 107),
  ([(9, false), (5, true), (8, true), (38, true), (20, true)], [(20, (0, false)), (41, (3, false)), (1, (4, true)), (39, (7, false)), (2, (6, true)), (42, (10, false)), (45, (22, false)), (48, (40, false)), (50, (18, false)), (6, (19, true)), (24, (1, false)), (0, (2, true)), (22, (11, false)), (28, (23, false)), (7, (21, true)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (53, (54, false)), (56, (33, false)), (59, (36, false)), (12, (37, true))], 81),
  ([(5, true), (20, true), (8, true), (38, true), (11, true)], [(160, (9, false)), (3, (10, true)), (21, (1, false)), (42, (4, false)), (1, (3, true)), (38, (6, false)), (2, (7, true)), (44, (21, false)), (47, (39, false)), (51, (19, false)), (6, (18, true)), (23, (0, false)), (0, (2, true)), (28, (23, false)), (7, (22, true)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (54, (55, false)), (57, (34, false)), (60, (37, false)), (12, (36, true))], 80),
  ([(19, false), (35, true), (11, true), (41, true), (38, true)], [(24, (1, false)), (51, (7, false)), (81, (37, false)), (12, (36, true)), (59, (9, false)), (3, (10, true)), (42, (4, false)), (57, (34, false)), (11, (33, true)), (80, (18, false)), (84, (40, false)), (13, (39, true)), (47, (3, false)), (1, (5, true)), (40, (8, false)), (2, (6, true)), (46, (23, false)), (53, (54, false)), (74, (15, false))], 107)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(57, false)], [(71, (12, false)), (119, (42, false)), (128, (48, false)), (141, (54, false)), (145, (0, false)), (153, (29, false)), (158, (55, false)), (18, (56, true)), (55, (8, false)), (79, (17, false)), (88, (23, false)), (112, (35, false)), (115, (38, false)), (159, (2, true)), (22, (11, false)), (25, (20, false)), (34, (32, false)), (37, (53, false)), (161, (5, true)), (49, (41, false)), (162, (19, false)), (6, (18, true)), (50, (6, false)), (2, (7, true)), (39, (4, false)), (80, (36, false)), (12, (37, true)), (60, (10, false)), (3, (9, true)), (41, (3, false)), (56, (33, false)), (11, (34, true)), (83, (39, false)), (13, (40, true)), (75, (16, false)), (5, (15, true))], 108),
  ([(12, true), (29, true), (32, true), (14, true), (21, true), (15, true), (36, true), (5, false), (6, true)], [(4, (13, true)), (40, (8, false)), (2, (7, true)), (39, (4, false)), (43, (11, false)), (46, (23, false)), (7, (22, true)), (27, (1, false)), (49, (41, false)), (51, (19, false)), (54, (55, false)), (63, (16, false)), (5, (17, true)), (66, (25, false)), (69, (28, false)), (9, (27, true)), (29, (0, false)), (0, (2, true)), (25, (20, false)), (6, (18, true)), (37, (53, false)), (72, (58, false)), (79, (56, false)), (18, (54, true)), (83, (39, false)), (13, (40, true)), (95, (30, false)), (10, (31, true)), (98, (48, false)), (102, (49, false)), (16, (50, true)), (105, (52, false)), (17, (51, true)), (92, (24, false)), (8, (26, true)), (91, (44, false)), (108, (34, false)), (110, (33, false)), (11, (35, true)), (124, (47, false)), (125, (45, false)), (15, (46, true)), (117, (43, false)), (14, (42, true)), (119, (57, false)), (19, (59, true))], 130),
  ([(41, true), (6, true), (36, true), (0, true), (55, true), (3, true), (10, true), (39, true)], [(13, (40, true)), (48, (4, false)), (1, (5, true)), (40, (8, false)), (2, (7, true)), (43, (11, false)), (3, (9, true)), (46, (23, false)), (51, (19, false)), (56, (33, false)), (75, (16, false)), (108, (34, false)), (11, (35, true)), (112, (56, false)), (18, (54, true)), (77, (15, false)), (5, (17, true)), (64, (14, false)), (86, (21, false)), (7, (22, true)), (27, (1, false)), (0, (2, true)), (25, (20, false)), (6, (18, true)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (163, (57, false)), (164, (12, true)), (65, (24, false)), (68, (27, false)), (9, (28, true)), (69, (13, false)), (96, (31, false)), (10, (30, true)), (99, (49, false)), (101, (48, false)), (16, (50, true)), (104, (51, false)), (17, (52, true)), (93, (25, false)), (8, (26, true)), (91, (44, false)), (124, (47, false)), (126, (46, false)), (15, (45, true)), (116, (42, false)), (14, (43, true)), (120, (58, false)), (19, (59, true))], 130),
  ([(12, false), (52, true), (31, true), (28, true)], [(62, (15, false)), (65, (24, false)), (68, (27, false)), (9, (29, true)), (31, (2, false)), (70, (14, false)), (71, (57, false)), (97, (32, false)), (10, (30, true)), (32, (0, false)), (0, (1, true)), (21, (10, false)), (24, (19, false)), (27, (22, false)), (100, (50, false)), (101, (48, false)), (16, (49, true)), (104, (51, false)), (17, (53, true)), (94, (26, false)), (8, (25, true)), (66, (13, false)), (90, (43, false)), (123, (46, false)), (127, (47, false)), (15, (45, true)), (116, (42, false)), (14, (44, true)), (121, (59, false)), (19, (58, true))], 129)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(20, true), (38, true), (9, false), (55, true), (36, true), (10, true), (19, true)], [(6, (18, true)), (12, (37, true)), (20, (0, false)), (41, (3, false)), (50, (6, false)), (56, (33, false)), (83, (39, false)), (163, (57, false)), (165, (41, true)), (49, (5, false)), (1, (4, true)), (39, (7, false)), (2, (8, true)), (45, (22, false)), (48, (40, false)), (55, (56, false)), (18, (54, true)), (76, (17, false)), (77, (15, false)), (5, (16, true)), (63, (13, false)), (86, (21, false)), (7, (23, true)), (28, (2, false)), (0, (1, true)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (109, (35, false)), (11, (34, true)), (166, (12, false)), (4, (14, true)), (67, (26, false)), (70, (29, false)), (9, (27, true)), (73, (59, false)), (19, (58, true)), (95, (30, false)), (10, (32, true)), (98, (48, false)), (103, (50, false)), (16, (49, true)), (106, (53, false)), (17, (51, true)), (92, (24, false)), (8, (25, true)), (90, (43, false)), (123, (46, false)), (125, (45, false)), (15, (47, true)), (118, (44, false)), (14, (42, true))], 129),
  ([(54, true), (48, true), (12, true), (31, true), (3, true), (41, true), (10, true), (28, true), (55, true), (0, true)], [(18, (56, true)), (55, (8, false)), (79, (17, false)), (88, (23, false)), (112, (35, false)), (115, (38, false)), (152, (16, true)), (63, (13, false)), (4, (14, true)), (67, (26, false)), (70, (29, false)), (9, (27, true)), (73, (59, false)), (75, (40, false)), (13, (39, true)), (74, (15, false)), (83, (18, false)), (95, (30, false)), (10, (32, true)), (34, (2, false)), (0, (1, true)), (24, (19, false)), (6, (20, true)), (27, (22, false)), (7, (21, true)), (36, (52, false)), (103, (50, false)), (16, (49, true)), (106, (53, false)), (17, (51, true)), (92, (24, false)), (8, (25, true)), (90, (43, false)), (107, (33, false)), (11, (34, true)), (123, (46, false)), (125, (45, false)), (15, (47, true)), (118, (44, false)), (14, (42, true)), (119, (57, false)), (19, (58, true))], 129),
  ([(54, false), (22, true), (19, true), (36, true), (0, true), (55, true), (3, true), (10, true), (41, true)], [(53, (6, false)), (77, (15, false)), (86, (21, false)), (7, (23, true)), (28, (2, false)), (0, (1, true)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (46, (5, false)), (1, (4, true)), (39, (7, false)), (2, (8, true)), (48, (40, false)), (13, (39, true)), (52, (20, false)), (6, (18, true)), (55, (56, false))], 83),
  ([(20, false), (55, true), (10, true), (3, true), (0, true), (19, true), (36, true)], [(25, (2, false)), (0, (1, true)), (27, (22, false)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (52, (8, false)), (82, (38, false)), (12, (37, true)), (85, (41, false)), (163, (57, false)), (166, (12, false)), (169, (54, false)), (18, (56, true)), (79, (17, false)), (88, (23, false)), (7, (21, true)), (112, (35, false)), (152, (16, true)), (63, (13, false)), (4, (14, true)), (67, (26, false)), (70, (29, false)), (9, (27, true)), (73, (59, false)), (19, (58, true)), (75, (40, false)), (13, (39, true)), (74, (15, false)), (83, (18, false)), (95, (30, false)), (10, (32, true)), (98, (48, false)), (103, (50, false)), (16, (49, true)), (106, (53, false)), (17, (51, true)), (92, (24, false)), (8, (25, true)), (90, (43, false)), (107, (33, false)), (11, (34, true)), (123, (46, false)), (125, (45, false)), (15, (47, true)), (118, (44, false)), (14, (42, true))], 129)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(55, true), (9, false), (10, true), (36, true), (19, true)], [(20, (0, false)), (41, (3, false)), (56, (33, false)), (163, (57, false)), (170, (20, false)), (6, (18, true)), (50, (6, false)), (83, (39, false)), (165, (41, true)), (49, (5, false)), (1, (4, true)), (39, (7, false)), (2, (8, true)), (45, (22, false)), (48, (40, false)), (55, (56, false)), (18, (54, true)), (76, (17, false)), (77, (15, false)), (5, (16, true)), (63, (13, false)), (86, (21, false)), (7, (23, true)), (28, (2, false)), (0, (1, true)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (109, (35, false)), (11, (34, true)), (166, (12, false)), (4, (14, true)), (67, (26, false)), (70, (29, false)), (9, (27, true)), (73, (59, false)), (19, (58, true)), (95, (30, false)), (10, (32, true)), (98, (48, false)), (103, (50, false)), (16, (49, true)), (106, (53, false)), (17, (51, true)), (92, (24, false)), (8, (25, true)), (90, (43, false)), (123, (46, false)), (125, (45, false)), (15, (47, true)), (118, (44, false)), (14, (42, true))], 129),
  ([(9, false), (10, true), (19, true)], [(20, (0, false)), (41, (3, false)), (56, (33, false)), (59, (36, false)), (163, (57, false)), (171, (55, true)), (54, (7, false)), (78, (16, false)), (87, (22, false)), (111, (34, false)), (11, (35, true)), (58, (11, false)), (109, (41, false)), (112, (56, false)), (114, (37, false)), (12, (38, true)), (82, (20, false)), (6, (18, true)), (50, (6, false)), (2, (8, true)), (40, (5, false)), (1, (4, true)), (48, (40, false)), (13, (39, true)), (74, (15, false)), (5, (17, true)), (64, (14, false))], 83),
  ([(3, true), (12, true), (41, true), (10, true), (19, true)], [(163, (57, false)), (172, (9, false)), (3, (11, true)), (22, (2, false)), (43, (5, false)), (1, (4, true)), (39, (7, false)), (45, (22, false)), (48, (40, false)), (13, (39, true)), (58, (35, false)), (61, (38, false)), (74, (15, false)), (83, (18, false)), (6, (20, true)), (52, (8, false)), (2, (6, true)), (53, (54, false)), (107, (33, false)), (11, (34, true)), (111, (55, false)), (18, (56, true)), (79, (17, false)), (5, (16, true)), (63, (13, false)), (4, (14, true)), (67, (26, false)), (70, (29, false)), (73, (59, false)), (19, (58, true)), (88, (23, false)), (7, (21, true)), (26, (0, false)), (0, (1, true)), (30, (28, false)), (9, (27, true)), (33, (31, false)), (36, (52, false)), (95, (30, false)), (10, (32, true)), (98, (48, false)), (103, (50, false)), (16, (49, true)), (106, (53, false)), (17, (51, true)), (92, (24, false)), (8, (25, true)), (90, (43, false)), (123, (46, false)), (125, (45, false)), (15, (47, true)), (118, (44, false)), (14, (42, true))], 129),
  ([(28, false), (45, true), (51, true), (30, true), (12, true)], [(30, (1, false)), (69, (13, false)), (4, (14, true)), (64, (17, false)), (67, (26, false)), (70, (29, false)), (73, (59, false)), (96, (31, false)), (10, (32, true)), (34, (2, false)), (0, (0, true)), (20, (9, false)), (23, (18, false)), (26, (21, false)), (29, (27, false)), (99, (49, false)), (103, (50, false)), (16, (48, true)), (106, (53, false)), (17, (52, true)), (93, (25, false)), (8, (24, true)), (89, (42, false)), (126, (46, false)), (15, (47, true)), (118, (44, false)), (14, (43, true)), (120, (58, false)), (19, (57, true))], 128)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(12, true), (41, true), (10, true), (19, true)], [(163, (57, false)), (172, (9, false)), (3, (11, true)), (22, (2, false)), (43, (5, false)), (58, (35, false)), (61, (38, false)), (173, (3, true)), (38, (6, false)), (44, (21, false)), (47, (39, false)), (13, (40, true)), (48, (4, false)), (75, (16, false)), (108, (34, false)), (11, (33, true)), (110, (54, false)), (146, (22, true)), (27, (1, false)), (0, (0, true)), (23, (18, false)), (6, (20, true)), (29, (27, false)), (32, (30, false)), (35, (51, false)), (52, (8, false)), (2, (7, true)), (54, (55, false)), (18, (56, true)), (79, (17, false)), (5, (15, true)), (88, (23, false)), (145, (48, true)), (122, (45, false)), (174, (28, false)), (9, (29, true)), (70, (14, false)), (4, (13, true)), (66, (25, false)), (72, (58, false)), (19, (59, true)), (97, (32, false)), (10, (31, true)), (100, (50, false)), (102, (49, false)), (105, (52, false)), (17, (53, true)), (94, (26, false)), (8, (24, true)), (89, (42, false)), (121, (44, false)), (14, (43, true)), (117, (46, false)), (15, (47, true))], 127),
  ([(22, false), (15, true), (35, true), (41, true), (5, true)], [(27, (1, false)), (45, (4, false)), (1, (3, true)), (38, (6, false)), (41, (9, false)), (44, (21, false)), (47, (39, false)), (13, (40, true)), (75, (16, false)), (5, (17, true)), (64, (14, false)), (79, (56, false)), (84, (19, false)), (87, (55, false)), (18, (54, true)), (108, (34, false)), (11, (33, true))], 110),
  ([(3, false), (41, true), (19, true), (10, true)], [(38, (6, false)), (41, (9, false)), (3, (11, true)), (22, (2, false)), (43, (5, false)), (44, (21, false)), (47, (39, false)), (13, (40, true)), (48, (4, false)), (58, (35, false)), (61, (38, false)), (75, (16, false)), (108, (34, false)), (11, (33, true)), (110, (54, false)), (146, (22, true)), (27, (1, false)), (0, (0, true)), (23, (18, false)), (6, (20, true)), (29, (27, false)), (32, (30, false)), (35, (51, false)), (52, (8, false)), (2, (7, true)), (54, (55, false)), (18, (56, true)), (79, (17, false)), (5, (15, true)), (62, (12, false)), (88, (23, false)), (145, (48, true)), (122, (45, false)), (128, (57, false)), (174, (28, false)), (9, (29, true)), (70, (14, false)), (4, (13, true)), (66, (25, false)), (72, (58, false)), (19, (59, true)), (97, (32, false)), (10, (31, true)), (100, (50, false)), (102, (49, false)), (105, (52, false)), (17, (53, true)), (94, (26, false)), (8, (24, true)), (89, (42, false)), (121, (44, false)), (14, (43, true)), (117, (46, false)), (15, (47, true))], 127),
  ([(41, true), (10, true), (19, true)], [(163, (57, false)), (172, (9, false)), (3, (11, true)), (22, (2, false)), (43, (5, false)), (58, (35, false)), (61, (38, false)), (175, (12, true)), (62, (15, false)), (65, (24, false)), (68, (27, false)), (176, (22, false)), (177, (3, false)), (1, (4, true)), (39, (7, false)), (48, (40, false)), (13, (39, true)), (83, (18, false)), (6, (20, true)), (52, (8, false)), (2, (6, true)), (53, (54, false)), (107, (33, false)), (11, (34, true)), (111, (55, false)), (18, (56, true)), (79, (17, false)), (5, (16, true)), (63, (13, false)), (88, (23, false)), (7, (21, true)), (26, (0, false)), (0, (1, true)), (30, (28, false)), (9, (29, true)), (33, (31, false)), (36, (52, false)), (70, (14, false)), (97, (32, false)), (10, (30, true)), (100, (50, false)), (101, (48, false)), (16, (49, true)), (104, (51, false)), (17, (53, true)), (94, (26, false)), (8, (25, true)), (90, (43, false)), (123, (46, false)), (127, (47, false)), (15, (45, true)), (116, (42, false)), (14, (44, true)), (121, (59, false)), (19, (58, true))], 129)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([(10, true), (19, true)], [(163, (57, false)), (172, (9, false)), (3, (11, true)), (22, (2, false)), (43, (5, false)), (58, (35, false)), (61, (38, false)), (178, (41, true)), (76, (17, false)), (85, (20, false)), (6, (18, true)), (23, (0, false)), (0, (1, true)), (27, (22, false)), (30, (28, false)), (33, (31, false)), (36, (52, false)), (50, (6, false)), (80, (36, false)), (12, (37, true)), (83, (39, false)), (114, (55, false)), (143, (56, false)), (18, (54, true)), (77, (15, false)), (5, (16, true)), (63, (13, false)), (75, (40, false)), (86, (21, false)), (7, (23, true)), (110, (33, false)), (11, (34, true)), (166, (12, false)), (4, (14, true)), (67, (26, false)), (70, (29, false)), (9, (27, true)), (73, (59, false)), (19, (58, true)), (95, (30, false)), (10, (32, true)), (98, (48, false)), (103, (50, false)), (16, (49, true)), (106, (53, false)), (17, (51, true)), (92, (24, false)), (8, (25, true)), (90, (43, false)), (123, (46, false)), (125, (45, false)), (15, (47, true)), (118, (44, false)), (14, (42, true))], 129),
  ([(12, true), (21, true), (33, true), (15, true), (2, false), (14, true), (36, true), (6, true)], [(4, (13, true)), (22, (11, false)), (25, (20, false)), (28, (23, false)), (7, (22, true)), (27, (1, false)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (45, (4, false)), (63, (16, false)), (5, (17, true)), (66, (25, false)), (69, (28, false)), (9, (27, true)), (29, (0, false)), (72, (58, false)), (76, (41, false)), (79, (56, false)), (87, (55, false)), (18, (54, true)), (95, (30, false)), (10, (31, true)), (98, (48, false)), (102, (49, false)), (16, (50, true)), (105, (52, false)), (17, (51, true)), (92, (24, false)), (8, (26, true)), (91, (44, false)), (124, (47, false)), (125, (45, false)), (15, (46, true)), (117, (43, false)), (14, (42, true)), (119, (57, false)), (19, (59, true))], 130),
  ([(54, false), (19, true)], [(53, (6, false)), (77, (15, false)), (86, (21, false)), (110, (33, false)), (113, (36, false)), (163, (57, false)), (179, (10, true)), (21, (1, false)), (42, (4, false)), (57, (34, false)), (11, (35, true)), (58, (11, false)), (60, (37, false)), (12, (38, true)), (82, (20, false)), (6, (18, true)), (23, (0, false)), (0, (2, true)), (28, (23, false)), (7, (22, true)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (83, (39, false)), (87, (55, false)), (109, (41, false)), (13, (40, true)), (75, (16, false)), (5, (17, true)), (64, (14, false)), (79, (56, false)), (180, (12, true)), (65, (24, false)), (68, (27, false)), (9, (28, true)), (69, (13, false)), (96, (31, false)), (10, (30, true)), (99, (49, false)), (101, (48, false)), (16, (50, true)), (104, (51, false)), (17, (52, true)), (93, (25, false)), (8, (26, true)), (91, (44, false)), (124, (47, false)), (126, (46, false)), (15, (45, true)), (116, (42, false)), (14, (43, true)), (120, (58, false)), (19, (59, true))], 130),
  ([(48, true), (31, true), (24, true), (1, true), (27, true), (49, true)], [(16, (50, true)), (100, (29, false)), (9, (28, true)), (69, (13, false)), (103, (32, false)), (10, (30, true)), (32, (0, false)), (0, (2, true)), (22, (11, false)), (25, (20, false)), (28, (23, false)), (37, (53, false)), (104, (51, false)), (17, (52, true)), (93, (25, false)), (8, (26, true)), (67, (14, false)), (4, (12, true)), (62, (15, false)), (71, (57, false)), (91, (44, false)), (124, (47, false)), (126, (46, false)), (15, (45, true)), (116, (42, false)), (14, (43, true)), (120, (58, false)), (19, (59, true))], 130)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : prefixOK db12 steps12 = true := by decide +kernel

private def db13 : List Clause := extend db12 steps12

private def steps13 : List Step := [
  ([(56, false), (41, true), (34, true), (15, true)], [(55, (8, false)), (79, (17, false)), (5, (16, true)), (63, (13, false)), (75, (40, false)), (13, (39, true)), (47, (3, false)), (78, (55, false)), (83, (18, false)), (88, (23, false)), (107, (33, false)), (11, (35, true)), (58, (11, false))], 112),
  ([(0, false), (15, true), (19, true)], [(20, (9, false)), (23, (18, false)), (6, (20, true)), (25, (2, false)), (26, (21, false)), (29, (27, false)), (32, (30, false)), (35, (51, false)), (52, (8, false)), (82, (38, false)), (85, (41, false)), (145, (48, true)), (122, (45, false)), (128, (57, false)), (178, (10, true)), (21, (1, false)), (42, (4, false)), (57, (34, false)), (60, (37, false)), (12, (36, true)), (113, (54, false)), (183, (56, false)), (18, (55, true)), (54, (7, false)), (2, (6, true)), (38, (3, false)), (1, (5, true)), (43, (11, false)), (46, (23, false)), (7, (22, true)), (78, (16, false)), (5, (17, true)), (64, (14, false))], 87),
  ([(12, false), (19, true)], [(62, (15, false)), (65, (24, false)), (68, (27, false)), (71, (57, false)), (179, (10, true)), (21, (1, false)), (42, (4, false)), (57, (34, false)), (60, (37, false)), (181, (54, false)), (184, (0, false)), (0, (2, true)), (22, (11, false)), (25, (20, false)), (6, (18, true)), (28, (23, false)), (31, (29, false)), (9, (28, true)), (34, (32, false)), (37, (53, false)), (50, (6, false)), (69, (13, false)), (80, (36, false)), (12, (38, true)), (83, (39, false)), (96, (31, false)), (10, (30, true)), (99, (49, false)), (101, (48, false)), (16, (50, true)), (104, (51, false)), (17, (52, true)), (93, (25, false)), (8, (26, true)), (67, (14, false)), (91, (44, false)), (115, (56, false)), (18, (55, true)), (54, (7, false)), (2, (8, true)), (40, (5, false)), (1, (3, true)), (41, (9, false)), (44, (21, false)), (7, (22, true)), (78, (16, false)), (5, (17, true)), (76, (41, false)), (13, (40, true))], 87),
  ([(0, true), (19, true)], [(163, (57, false)), (179, (10, true)), (21, (1, false)), (0, (2, true)), (22, (11, false)), (25, (20, false)), (6, (18, true)), (28, (23, false)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (42, (4, false)), (50, (6, false)), (57, (34, false)), (60, (37, false)), (80, (36, false)), (12, (38, true)), (83, (39, false)), (115, (56, false)), (181, (54, false)), (18, (55, true)), (54, (7, false)), (2, (8, true)), (40, (5, false)), (1, (3, true)), (41, (9, false)), (44, (21, false)), (7, (22, true)), (78, (16, false))], 87)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass13 : prefixOK db13 steps13 = true := by decide +kernel

private def db14 : List Clause := extend db13 steps13

private def steps14 : List Step := [
  ([(19, true)], [(163, (57, false)), (179, (10, true)), (21, (1, false)), (42, (4, false)), (57, (34, false)), (60, (37, false)), (181, (54, false)), (185, (12, false)), (186, (0, true)), (20, (9, false)), (23, (18, false)), (6, (20, true)), (25, (2, false)), (26, (21, false)), (29, (27, false)), (32, (30, false)), (35, (51, false)), (52, (8, false)), (82, (38, false)), (12, (36, true)), (85, (41, false)), (145, (48, true)), (122, (45, false)), (174, (28, false)), (9, (29, true)), (70, (14, false)), (4, (13, true)), (63, (16, false)), (66, (25, false)), (72, (58, false)), (19, (59, true)), (97, (32, false)), (10, (31, true)), (100, (50, false)), (102, (49, false)), (105, (52, false)), (17, (53, true)), (94, (26, false)), (8, (24, true)), (89, (42, false)), (121, (44, false)), (14, (43, true)), (117, (46, false)), (15, (47, true))], 127),
  ([(13, false), (43, true), (26, true)], [(63, (16, false)), (66, (25, false)), (8, (24, true)), (65, (12, false)), (69, (28, false)), (72, (58, false)), (89, (42, false)), (14, (44, true)), (92, (51, false)), (118, (47, false)), (121, (59, false)), (19, (57, true)), (128, (48, false)), (141, (54, false)), (145, (0, false)), (153, (29, false)), (9, (27, true)), (95, (30, false)), (158, (55, false)), (18, (56, true)), (55, (8, false)), (79, (17, false)), (5, (15, true)), (74, (39, false)), (88, (23, false)), (112, (35, false)), (115, (38, false)), (159, (2, true)), (22, (11, false)), (25, (20, false)), (34, (32, false)), (10, (31, true)), (33, (1, false)), (37, (53, false)), (17, (52, true)), (102, (49, false)), (16, (50, true))], 105),
  ([(55, false), (5, true), (9, true), (15, true)], [(54, (7, false)), (78, (16, false)), (5, (17, true)), (64, (14, false)), (76, (41, false)), (79, (56, false)), (87, (22, false)), (111, (34, false)), (114, (37, false)), (163, (57, false)), (187, (19, true)), (24, (1, false)), (84, (40, false)), (13, (39, true)), (47, (3, false)), (1, (4, true)), (42, (10, false)), (3, (11, true)), (22, (2, false)), (0, (0, true)), (23, (18, false)), (26, (21, false)), (7, (23, true)), (29, (27, false)), (32, (30, false)), (35, (51, false)), (58, (35, false)), (11, (33, true)), (61, (38, false)), (12, (36, true))], 107),
  ([(8, false), (15, true), (9, true)], [(40, (5, false)), (52, (20, false)), (55, (56, false)), (163, (57, false)), (187, (19, true)), (24, (1, false)), (51, (7, false)), (81, (37, false)), (84, (40, false)), (189, (55, false)), (18, (54, true)), (53, (6, false)), (86, (21, false)), (110, (33, false)), (113, (36, false)), (12, (38, true)), (61, (11, false)), (3, (10, true)), (42, (4, false)), (1, (3, true)), (47, (39, false)), (13, (41, true)), (57, (34, false)), (11, (35, true)), (76, (17, false)), (5, (16, true)), (63, (13, false))], 109)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass14 : prefixOK db14 steps14 = true := by decide +kernel

private def db15 : List Clause := extend db14 steps14

private def steps15 : List Step := [
  ([(5, true), (15, true), (9, true), (21, true)], [(163, (57, false)), (187, (19, true)), (24, (1, false)), (51, (7, false)), (81, (37, false)), (84, (40, false)), (189, (55, false)), (190, (8, false)), (2, (6, true)), (38, (3, false)), (1, (4, true)), (42, (10, false)), (3, (11, true)), (22, (2, false)), (0, (0, true)), (23, (18, false)), (29, (27, false)), (32, (30, false)), (35, (51, false)), (45, (22, false)), (7, (23, true)), (53, (54, false)), (18, (56, true)), (58, (35, false)), (61, (38, false)), (12, (36, true)), (79, (17, false)), (5, (16, true)), (63, (13, false))], 88),
  ([(15, true), (21, true), (9, true)], [(163, (57, false)), (187, (19, true)), (24, (1, false)), (51, (7, false)), (81, (37, false)), (84, (40, false)), (190, (8, false)), (2, (6, true)), (38, (3, false)), (50, (18, false)), (53, (54, false)), (191, (5, true)), (43, (11, false)), (3, (10, true)), (42, (4, false)), (46, (23, false)), (7, (22, true)), (49, (41, false)), (13, (39, true)), (57, (34, false)), (87, (55, false)), (18, (56, true)), (79, (17, false)), (5, (16, true)), (63, (13, false)), (107, (33, false)), (11, (35, true))], 112),
  ([(0, false)], [(20, (9, false)), (23, (18, false)), (26, (21, false)), (29, (27, false)), (32, (30, false)), (35, (51, false)), (145, (48, true)), (122, (45, false)), (128, (57, false)), (187, (19, true)), (24, (1, false)), (51, (7, false)), (81, (37, false)), (84, (40, false)), (192, (15, true)), (62, (12, false)), (74, (39, false)), (13, (41, true)), (49, (5, false)), (76, (17, false)), (77, (54, false)), (85, (20, false)), (109, (35, false)), (174, (28, false)), (9, (29, true)), (31, (2, false)), (70, (14, false)), (4, (13, true)), (63, (16, false)), (66, (25, false)), (72, (58, false)), (19, (59, true)), (97, (32, false)), (10, (31, true)), (100, (50, false)), (102, (49, false)), (105, (52, false)), (17, (53, true)), (94, (26, false)), (8, (24, true)), (89, (42, false)), (121, (44, false)), (14, (43, true)), (117, (46, false)), (15, (47, true))], 127),
  ([(10, false), (54, true), (5, true)], [(21, (1, false)), (42, (4, false)), (1, (3, true)), (38, (6, false)), (41, (9, false)), (44, (21, false)), (47, (39, false)), (57, (34, false)), (60, (37, false)), (163, (57, false)), (187, (19, true)), (51, (7, false)), (2, (8, true)), (52, (20, false)), (55, (56, false)), (18, (55, true)), (78, (16, false)), (84, (40, false)), (13, (41, true)), (76, (17, false)), (5, (15, true)), (62, (12, false)), (87, (22, false)), (7, (23, true)), (28, (2, false)), (0, (0, true)), (23, (18, false)), (29, (27, false)), (32, (30, false)), (35, (51, false)), (109, (35, false)), (11, (33, true)), (145, (48, true)), (122, (45, false)), (174, (28, false)), (9, (29, true)), (70, (14, false)), (4, (13, true)), (66, (25, false)), (72, (58, false)), (19, (59, true)), (97, (32, false)), (10, (31, true)), (100, (50, false)), (102, (49, false)), (105, (52, false)), (17, (53, true)), (94, (26, false)), (8, (24, true)), (89, (42, false)), (121, (44, false)), (14, (43, true)), (117, (46, false)), (15, (47, true))], 127)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass15 : prefixOK db15 steps15 = true := by decide +kernel

private def db16 : List Clause := extend db15 steps15

private def steps16 : List Step := [
  ([(15, false)], [(62, (12, false)), (74, (39, false)), (77, (54, false)), (163, (57, false)), (187, (19, true)), (24, (1, false)), (51, (7, false)), (81, (37, false)), (84, (40, false)), (13, (41, true)), (49, (5, false)), (76, (17, false)), (85, (20, false)), (109, (35, false)), (193, (0, false)), (0, (2, true)), (22, (11, false)), (28, (23, false)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (194, (10, false)), (3, (9, true)), (41, (3, false)), (1, (4, true)), (45, (22, false)), (7, (21, true)), (56, (33, false)), (11, (34, true)), (59, (36, false)), (12, (38, true)), (111, (55, false)), (18, (56, true)), (55, (8, false)), (2, (6, true)), (50, (18, false))], 115),
  ([(54, false), (5, true)], [(53, (6, false)), (77, (15, false)), (86, (21, false)), (110, (33, false)), (113, (36, false)), (163, (57, false)), (181, (19, true)), (24, (1, false)), (51, (7, false)), (2, (8, true)), (52, (20, false)), (55, (56, false)), (81, (37, false)), (12, (38, true)), (61, (11, false)), (84, (40, false)), (139, (3, false)), (1, (4, true)), (42, (10, false)), (3, (9, true)), (20, (0, false)), (0, (2, true)), (28, (23, false)), (7, (22, true)), (31, (29, false)), (34, (32, false)), (37, (53, false))], 45),
  ([(31, false), (14, true)], [(33, (1, false)), (96, (28, false)), (102, (49, false)), (105, (52, false)), (163, (57, false)), (187, (19, true)), (51, (7, false)), (81, (37, false)), (84, (40, false)), (193, (0, false)), (0, (2, true)), (22, (11, false)), (25, (20, false)), (28, (23, false)), (31, (29, false)), (9, (27, true)), (34, (32, false)), (37, (53, false)), (17, (51, true)), (68, (12, false)), (4, (13, true)), (63, (16, false)), (66, (25, false)), (72, (58, false)), (19, (59, true)), (92, (24, false)), (8, (26, true)), (91, (44, false)), (95, (30, false)), (98, (48, false)), (16, (50, true)), (124, (47, false)), (125, (45, false)), (15, (46, true)), (117, (43, false)), (14, (42, true))], 130),
  ([(14, true)], [(163, (57, false)), (187, (19, true)), (24, (1, false)), (51, (7, false)), (81, (37, false)), (84, (40, false)), (193, (0, false)), (0, (2, true)), (22, (11, false)), (25, (20, false)), (28, (23, false)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (195, (15, false)), (197, (31, false)), (10, (30, true)), (95, (27, false)), (9, (28, true)), (69, (13, false)), (4, (12, true)), (65, (24, false)), (99, (49, false)), (101, (48, false)), (16, (50, true)), (104, (51, false)), (17, (52, true)), (93, (25, false)), (8, (26, true)), (91, (44, false)), (124, (47, false)), (126, (46, false)), (15, (45, true)), (116, (42, false)), (14, (43, true)), (120, (58, false)), (19, (59, true))], 130)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass16 : prefixOK db16 steps16 = true := by decide +kernel

private def db17 : List Clause := extend db16 steps16

private def steps17 : List Step := [
  ([(5, true)], [(163, (57, false)), (187, (19, true)), (24, (1, false)), (51, (7, false)), (81, (37, false)), (84, (40, false)), (193, (0, false)), (0, (2, true)), (22, (11, false)), (25, (20, false)), (28, (23, false)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (195, (15, false)), (196, (54, false)), (194, (10, false)), (3, (9, true)), (41, (3, false)), (1, (4, true)), (45, (22, false)), (7, (21, true)), (56, (33, false)), (59, (36, false)), (12, (38, true)), (115, (56, false)), (18, (55, true)), (78, (16, false)), (5, (17, true)), (64, (14, false)), (76, (41, false)), (13, (39, true)), (83, (18, false)), (111, (34, false)), (11, (35, true)), (197, (31, false)), (10, (30, true)), (95, (27, false)), (9, (28, true)), (69, (13, false)), (4, (12, true)), (65, (24, false)), (99, (49, false)), (101, (48, false)), (16, (50, true)), (104, (51, false)), (17, (52, true)), (93, (25, false)), (8, (26, true)), (91, (44, false)), (124, (47, false)), (126, (46, false)), (15, (45, true)), (116, (42, false)), (14, (43, true)), (120, (58, false)), (19, (59, true))], 130),
  ([], [(163, (57, false)), (187, (19, true)), (24, (1, false)), (51, (7, false)), (81, (37, false)), (84, (40, false)), (193, (0, false)), (0, (2, true)), (22, (11, false)), (25, (20, false)), (28, (23, false)), (31, (29, false)), (34, (32, false)), (37, (53, false)), (195, (15, false)), (198, (14, true)), (64, (17, false)), (5, (16, true)), (63, (13, false)), (67, (26, false)), (73, (59, false)), (19, (58, true)), (78, (55, false)), (120, (43, false)), (129, (49, false)), (199, (5, true)), (40, (8, false)), (2, (6, true)), (38, (3, false)), (49, (41, false)), (13, (39, true)), (50, (18, false)), (53, (54, false)), (18, (56, true)), (107, (33, false)), (112, (35, false)), (11, (34, true)), (57, (10, false)), (3, (9, true)), (59, (36, false)), (12, (38, true))], 115)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass17 : check db17 steps17 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27191

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27191 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 6), (0, 7), (0, 9), (0, 10), (0, 17), (1, 2), (1, 3), (1, 7), (1, 13), (2, 6), (2, 18), (3, 11), (3, 12), (4, 5), (4, 8), (4, 9), (4, 19), (5, 13), (5, 18), (6, 12), (6, 13), (7, 18), (8, 14), (8, 17), (9, 10), (9, 16), (10, 16), (10, 17), (11, 13), (11, 18), (12, 18), (14, 15), (14, 19), (15, 16), (15, 17), (16, 19)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27191.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] _ PEqualNP.Outside.L_lib_27191.db0 (PEqualNP.Outside.L_lib_27191.steps0 ++ (PEqualNP.Outside.L_lib_27191.steps1 ++ (PEqualNP.Outside.L_lib_27191.steps2 ++ (PEqualNP.Outside.L_lib_27191.steps3 ++ (PEqualNP.Outside.L_lib_27191.steps4 ++ (PEqualNP.Outside.L_lib_27191.steps5 ++ (PEqualNP.Outside.L_lib_27191.steps6 ++ (PEqualNP.Outside.L_lib_27191.steps7 ++ (PEqualNP.Outside.L_lib_27191.steps8 ++ (PEqualNP.Outside.L_lib_27191.steps9 ++ (PEqualNP.Outside.L_lib_27191.steps10 ++ (PEqualNP.Outside.L_lib_27191.steps11 ++ (PEqualNP.Outside.L_lib_27191.steps12 ++ (PEqualNP.Outside.L_lib_27191.steps13 ++ (PEqualNP.Outside.L_lib_27191.steps14 ++ (PEqualNP.Outside.L_lib_27191.steps15 ++ (PEqualNP.Outside.L_lib_27191.steps16 ++ PEqualNP.Outside.L_lib_27191.steps17))))))))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass0 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass1 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass2 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass3 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass4 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass5 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass6 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass7 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass8 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass9 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass10 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass11 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass12 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass13 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass14 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass15 ?_
  refine PEqualNP.Outside.L_lib_27191.append_checked _ _ _ PEqualNP.Outside.L_lib_27191.pass16 ?_
  exact PEqualNP.Outside.L_lib_27191.pass17
