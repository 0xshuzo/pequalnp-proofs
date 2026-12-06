import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27166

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
  [(0, false), (12, false)],
  [(1, false), (13, false)],
  [(2, false), (14, false)],
  [(0, false), (15, false)],
  [(1, false), (16, false)],
  [(2, false), (17, false)],
  [(0, false), (21, false)],
  [(1, false), (22, false)],
  [(2, false), (23, false)],
  [(0, false), (30, false)],
  [(1, false), (31, false)],
  [(2, false), (32, false)],
  [(3, false), (36, false)],
  [(4, false), (37, false)],
  [(5, false), (38, false)],
  [(3, false), (42, false)],
  [(4, false), (43, false)],
  [(5, false), (44, false)],
  [(3, false), (51, false)],
  [(4, false), (52, false)],
  [(5, false), (53, false)],
  [(6, false), (9, false)],
  [(7, false), (10, false)],
  [(8, false), (11, false)],
  [(6, false), (12, false)],
  [(7, false), (13, false)],
  [(8, false), (14, false)],
  [(6, false), (27, false)],
  [(7, false), (28, false)],
  [(8, false), (29, false)],
  [(6, false), (39, false)],
  [(7, false), (40, false)],
  [(8, false), (41, false)],
  [(9, false), (18, false)],
  [(10, false), (19, false)],
  [(11, false), (20, false)],
  [(9, false), (24, false)],
  [(10, false), (25, false)],
  [(11, false), (26, false)],
  [(12, false), (24, false)],
  [(13, false), (25, false)],
  [(14, false), (26, false)],
  [(15, false), (18, false)],
  [(16, false), (19, false)],
  [(17, false), (20, false)],
  [(15, false), (27, false)],
  [(16, false), (28, false)],
  [(17, false), (29, false)],
  [(15, false), (39, false)],
  [(16, false), (40, false)],
  [(17, false), (41, false)],
  [(18, false), (27, false)],
  [(19, false), (28, false)],
  [(20, false), (29, false)],
  [(18, false), (30, false)],
  [(19, false), (31, false)],
  [(20, false), (32, false)],
  [(21, false), (42, false)],
  [(22, false), (43, false)],
  [(23, false), (44, false)],
  [(21, false), (48, false)],
  [(22, false), (49, false)],
  [(23, false), (50, false)],
  [(24, false), (30, false)],
  [(25, false), (31, false)],
  [(26, false), (32, false)],
  [(27, false), (39, false)],
  [(28, false), (40, false)],
  [(29, false), (41, false)],
  [(33, false), (36, false)],
  [(34, false), (37, false)],
  [(35, false), (38, false)],
  [(33, false), (42, false)],
  [(34, false), (43, false)],
  [(35, false), (44, false)],
  [(33, false), (48, false)],
  [(34, false), (49, false)],
  [(35, false), (50, false)],
  [(36, false), (39, false)],
  [(37, false), (40, false)],
  [(38, false), (41, false)],
  [(36, false), (42, false)],
  [(37, false), (43, false)],
  [(38, false), (44, false)],
  [(39, false), (42, false)],
  [(40, false), (43, false)],
  [(41, false), (44, false)],
  [(39, false), (45, false)],
  [(40, false), (46, false)],
  [(41, false), (47, false)],
  [(42, false), (45, false)],
  [(43, false), (46, false)],
  [(44, false), (47, false)],
  [(45, false), (51, false)],
  [(46, false), (52, false)],
  [(47, false), (53, false)],
  [(48, false), (51, false)],
  [(49, false), (52, false)],
  [(50, false), (53, false)]
]

private def steps0 : List Step := [
  ([(30, false), (8, true), (29, true), (17, true), (2, true)], [(27, (0, false)), (0, (1, true)), (19, (13, false)), (22, (16, false)), (5, (15, true)), (25, (22, false)), (28, (31, false)), (60, (18, false)), (63, (27, false)), (9, (28, true)), (46, (7, false)), (2, (6, true)), (39, (9, false)), (42, (12, false)), (4, (14, true)), (48, (39, false)), (59, (26, false)), (70, (19, false)), (6, (20, true)), (53, (11, false)), (3, (10, true)), (55, (25, false)), (8, (24, true)), (74, (32, false))], 81),
  ([(28, false), (30, true), (2, true), (17, true)], [(46, (7, false)), (64, (16, false)), (5, (15, true)), (21, (0, false)), (0, (1, true)), (19, (13, false)), (25, (22, false)), (28, (31, false)), (10, (32, true)), (60, (18, false)), (63, (27, false)), (66, (39, false)), (70, (19, false)), (6, (20, true)), (53, (11, false)), (71, (29, false))], 74),
  ([(42, false), (40, true), (22, true)], [(33, (3, false)), (75, (21, false)), (7, (23, true)), (26, (2, false)), (77, (44, false)), (80, (50, false)), (90, (33, false)), (99, (36, false)), (102, (39, false)), (13, (41, true)), (50, (8, false)), (68, (17, false)), (86, (29, false)), (98, (38, false)), (12, (37, true)), (31, (4, false)), (1, (5, true)), (38, (53, false)), (88, (34, false)), (11, (35, true)), (100, (43, false)), (107, (47, false)), (108, (45, false)), (15, (46, true)), (112, (52, false)), (17, (51, true)), (114, (48, false)), (16, (49, true)), (117, (30, false)), (118, (28, false)), (9, (27, true)), (45, (6, false)), (2, (7, true)), (40, (10, false)), (43, (13, false)), (63, (15, false)), (5, (16, true)), (22, (1, false)), (0, (0, true)), (18, (12, false)), (4, (14, true)), (59, (26, false)), (61, (19, false)), (69, (18, false)), (6, (20, true)), (53, (11, false)), (3, (9, true)), (54, (24, false)), (8, (25, true)), (74, (32, false)), (10, (31, true))], 82),
  ([(44, false), (34, true), (3, true)], [(35, (5, false)), (1, (4, true)), (31, (37, false)), (34, (43, false)), (37, (52, false)), (77, (23, false)), (92, (35, false)), (11, (33, true)), (87, (36, false)), (12, (38, true)), (90, (42, false)), (93, (48, false)), (98, (41, false))], 101)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(20, false), (28, true), (44, true), (22, true), (45, true)], [(53, (11, false)), (62, (17, false)), (71, (29, false)), (9, (27, true)), (45, (6, false)), (63, (15, false)), (5, (16, true)), (22, (1, false)), (61, (19, false)), (67, (40, false)), (69, (18, false)), (74, (32, false)), (84, (39, false)), (13, (41, true)), (50, (8, false)), (2, (7, true)), (40, (10, false)), (3, (9, true)), (43, (13, false)), (54, (24, false)), (98, (38, false)), (107, (47, false)), (15, (46, true)), (109, (43, false)), (14, (42, true)), (33, (3, false)), (75, (21, false)), (7, (23, true)), (26, (2, false)), (0, (0, true)), (18, (12, false)), (4, (14, true)), (27, (30, false)), (10, (31, true)), (59, (26, false)), (8, (25, true)), (80, (50, false))], 82),
  ([(43, false), (45, true), (3, true)], [(34, (4, false)), (1, (5, true)), (32, (38, false)), (35, (44, false)), (38, (53, false)), (76, (22, false)), (91, (34, false)), (100, (37, false)), (12, (36, true)), (87, (33, false)), (11, (35, true)), (95, (50, false)), (96, (39, false)), (99, (42, false)), (103, (40, false)), (13, (41, true)), (50, (8, false)), (68, (17, false)), (86, (29, false)), (107, (47, false)), (15, (46, true))], 109),
  ([(39, false), (3, true), (43, true)], [(48, (6, false)), (66, (15, false)), (84, (27, false)), (96, (36, false)), (102, (42, false)), (14, (44, true)), (35, (5, false)), (1, (4, true)), (31, (37, false)), (12, (38, true)), (37, (52, false)), (77, (23, false)), (89, (35, false)), (98, (41, false))], 101),
  ([(44, false), (45, true), (39, true)], [(35, (5, false)), (77, (23, false)), (92, (35, false)), (101, (38, false)), (104, (41, false)), (13, (40, true)), (49, (7, false)), (67, (16, false)), (85, (28, false)), (97, (37, false)), (12, (36, true)), (30, (3, false)), (1, (4, true)), (34, (43, false)), (37, (52, false)), (87, (33, false)), (11, (34, true)), (94, (49, false)), (99, (42, false)), (106, (46, false)), (15, (47, true))], 110)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(15, false), (7, true), (28, true), (1, true)], [(21, (0, false)), (0, (2, true)), (20, (14, false)), (23, (17, false)), (26, (23, false)), (29, (32, false)), (60, (18, false)), (63, (27, false)), (9, (29, true)), (47, (8, false)), (2, (6, true)), (39, (9, false)), (42, (12, false)), (4, (13, true)), (48, (39, false)), (58, (25, false)), (71, (20, false)), (6, (19, true)), (52, (10, false)), (3, (11, true)), (56, (26, false)), (8, (24, true)), (61, (16, false)), (73, (31, false)), (10, (30, true))], 81),
  ([(40, false), (21, true), (48, true), (33, true), (36, true)], [(49, (7, false)), (67, (16, false)), (85, (28, false)), (97, (37, false)), (12, (38, true)), (32, (5, false)), (89, (35, false)), (11, (34, true)), (91, (43, false)), (94, (49, false)), (16, (50, true)), (80, (23, false)), (7, (22, true)), (25, (1, false)), (98, (41, false)), (101, (44, false)), (14, (42, true)), (33, (3, false)), (1, (4, true)), (37, (52, false)), (102, (39, false)), (106, (46, false)), (108, (45, false)), (15, (47, true)), (113, (53, false)), (17, (51, true)), (125, (15, false)), (5, (17, true)), (23, (2, false)), (0, (0, true)), (18, (12, false)), (27, (30, false)), (62, (20, false)), (65, (29, false)), (9, (27, true)), (45, (6, false)), (2, (8, true)), (41, (11, false)), (44, (14, false)), (4, (13, true)), (58, (25, false)), (69, (18, false)), (6, (19, true)), (52, (10, false)), (3, (9, true)), (54, (24, false)), (8, (26, true)), (73, (31, false)), (10, (32, true))], 83),
  ([(51, false)], [(36, (3, false)), (111, (45, false)), (114, (48, false)), (122, (43, false)), (123, (39, false)), (124, (44, false)), (14, (42, true)), (75, (21, false)), (90, (33, false)), (99, (36, false)), (126, (40, false)), (13, (41, true)), (50, (8, false)), (68, (17, false)), (86, (29, false)), (98, (38, false)), (12, (37, true)), (31, (4, false)), (1, (5, true)), (38, (53, false)), (88, (34, false)), (11, (35, true)), (95, (50, false)), (16, (49, true)), (79, (22, false)), (7, (23, true)), (26, (2, false)), (107, (47, false)), (15, (46, true)), (112, (52, false)), (117, (30, false)), (118, (28, false)), (9, (27, true)), (45, (6, false)), (2, (7, true)), (40, (10, false)), (43, (13, false)), (63, (15, false)), (5, (16, true)), (22, (1, false)), (0, (0, true)), (18, (12, false)), (4, (14, true)), (59, (26, false)), (61, (19, false)), (69, (18, false)), (6, (20, true)), (53, (11, false)), (3, (9, true)), (54, (24, false)), (8, (25, true)), (74, (32, false)), (10, (31, true))], 82),
  ([(41, false), (4, true), (43, true)], [(50, (8, false)), (68, (17, false)), (86, (29, false)), (98, (38, false)), (104, (44, false)), (14, (42, true)), (33, (3, false)), (1, (5, true)), (38, (53, false)), (75, (21, false)), (90, (33, false)), (99, (36, false)), (12, (37, true)), (88, (34, false)), (11, (35, true)), (95, (50, false)), (97, (40, false)), (102, (39, false)), (107, (47, false)), (108, (45, false)), (15, (46, true)), (112, (52, false)), (17, (51, true)), (114, (48, false)), (16, (49, true)), (79, (22, false)), (7, (23, true)), (26, (2, false)), (117, (30, false)), (118, (28, false)), (9, (27, true)), (45, (6, false)), (2, (7, true)), (40, (10, false)), (43, (13, false)), (63, (15, false)), (5, (16, true)), (22, (1, false)), (0, (0, true)), (18, (12, false)), (4, (14, true)), (59, (26, false)), (61, (19, false)), (69, (18, false)), (6, (20, true)), (53, (11, false)), (3, (9, true)), (54, (24, false)), (8, (25, true)), (74, (32, false)), (10, (31, true))], 82)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(29, false), (0, true), (15, true), (6, true)], [(47, (8, false)), (2, (7, true)), (40, (10, false)), (43, (13, false)), (46, (28, false)), (49, (40, false)), (65, (17, false)), (5, (16, true)), (22, (1, false)), (0, (2, true)), (20, (14, false)), (4, (12, true)), (26, (23, false)), (29, (32, false)), (57, (24, false)), (61, (19, false)), (71, (20, false)), (6, (18, true)), (51, (9, false)), (3, (11, true)), (56, (26, false)), (8, (25, true)), (69, (27, false)), (72, (30, false)), (10, (31, true))], 82),
  ([(37, false)], [(31, (4, false)), (88, (34, false)), (97, (40, false)), (100, (43, false)), (127, (51, false)), (128, (41, false)), (13, (39, true)), (48, (6, false)), (66, (15, false)), (84, (27, false)), (96, (36, false)), (102, (42, false)), (14, (44, true)), (35, (5, false)), (1, (3, true)), (77, (23, false)), (92, (35, false)), (11, (33, true)), (93, (48, false)), (101, (38, false)), (105, (45, false)), (110, (47, false)), (15, (46, true)), (112, (52, false)), (17, (53, true)), (116, (50, false)), (16, (49, true)), (79, (22, false)), (7, (21, true)), (24, (0, false)), (129, (29, false)), (9, (28, true)), (46, (7, false)), (2, (8, true)), (41, (11, false)), (44, (14, false)), (64, (16, false)), (5, (17, true)), (23, (2, false)), (0, (1, true)), (19, (13, false)), (4, (12, true)), (28, (31, false)), (57, (24, false)), (62, (20, false)), (70, (19, false)), (6, (18, true)), (51, (9, false)), (3, (10, true)), (55, (25, false)), (8, (26, true)), (72, (30, false)), (10, (32, true))], 83),
  ([(44, false), (20, true), (15, true)], [(35, (5, false)), (77, (23, false)), (92, (35, false)), (101, (38, false)), (104, (41, false)), (110, (47, false)), (127, (51, false)), (130, (37, false)), (12, (36, true)), (30, (3, false)), (1, (4, true)), (34, (43, false)), (37, (52, false)), (17, (53, true)), (87, (33, false)), (11, (34, true)), (94, (49, false)), (96, (39, false)), (13, (40, true)), (49, (7, false)), (67, (16, false)), (5, (17, true)), (23, (2, false)), (65, (29, false)), (85, (28, false)), (9, (27, true)), (45, (6, false)), (2, (8, true)), (41, (11, false)), (44, (14, false)), (69, (18, false)), (6, (19, true)), (52, (10, false)), (3, (9, true)), (54, (24, false)), (73, (31, false)), (99, (42, false)), (106, (46, false)), (15, (45, true)), (116, (50, false)), (16, (48, true)), (78, (21, false)), (7, (22, true)), (25, (1, false)), (0, (0, true)), (18, (12, false)), (4, (13, true)), (27, (30, false)), (10, (32, true)), (58, (25, false)), (8, (26, true))], 83),
  ([(42, false)], [(33, (3, false)), (75, (21, false)), (90, (33, false)), (99, (36, false)), (102, (39, false)), (108, (45, false)), (122, (43, false)), (124, (44, false)), (127, (51, false)), (130, (37, false)), (12, (38, true)), (32, (5, false)), (1, (4, true)), (37, (52, false)), (17, (53, true)), (89, (35, false)), (11, (34, true)), (94, (49, false)), (98, (41, false)), (13, (40, true)), (49, (7, false)), (67, (16, false)), (85, (28, false)), (106, (46, false)), (15, (47, true))], 113)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(40, false)], [(49, (7, false)), (67, (16, false)), (85, (28, false)), (97, (37, false)), (103, (43, false)), (106, (46, false)), (127, (51, false)), (132, (42, false)), (14, (44, true)), (35, (5, false)), (77, (23, false)), (92, (35, false)), (101, (38, false)), (12, (36, true)), (30, (3, false)), (1, (4, true)), (37, (52, false)), (17, (53, true)), (87, (33, false)), (11, (34, true)), (94, (49, false)), (96, (39, false)), (104, (41, false)), (110, (47, false)), (15, (45, true)), (116, (50, false)), (16, (48, true)), (78, (21, false)), (7, (22, true)), (25, (1, false)), (125, (15, false)), (5, (17, true)), (23, (2, false)), (0, (0, true)), (18, (12, false)), (27, (30, false)), (62, (20, false)), (65, (29, false)), (9, (27, true)), (45, (6, false)), (2, (8, true)), (41, (11, false)), (44, (14, false)), (4, (13, true)), (58, (25, false)), (69, (18, false)), (6, (19, true)), (52, (10, false)), (3, (9, true)), (54, (24, false)), (8, (26, true)), (73, (31, false)), (10, (32, true))], 83),
  ([(44, false)], [(35, (5, false)), (77, (23, false)), (92, (35, false)), (101, (38, false)), (104, (41, false)), (110, (47, false)), (127, (51, false)), (130, (37, false)), (12, (36, true)), (30, (3, false)), (1, (4, true)), (34, (43, false)), (37, (52, false)), (17, (53, true)), (87, (33, false)), (11, (34, true)), (94, (49, false)), (96, (39, false)), (13, (40, true)), (49, (7, false)), (67, (16, false)), (85, (28, false)), (99, (42, false)), (106, (46, false)), (15, (45, true)), (116, (50, false)), (16, (48, true)), (78, (21, false)), (7, (22, true)), (25, (1, false)), (125, (15, false)), (5, (17, true)), (23, (2, false)), (0, (0, true)), (18, (12, false)), (27, (30, false)), (62, (20, false)), (65, (29, false)), (9, (27, true)), (45, (6, false)), (2, (8, true)), (41, (11, false)), (44, (14, false)), (4, (13, true)), (58, (25, false)), (69, (18, false)), (6, (19, true)), (52, (10, false)), (3, (9, true)), (54, (24, false)), (8, (26, true)), (73, (31, false)), (10, (32, true))], 83),
  ([(36, false)], [(30, (3, false)), (87, (33, false)), (96, (39, false)), (99, (42, false)), (127, (51, false)), (130, (37, false)), (133, (40, false)), (13, (41, true)), (50, (8, false)), (68, (17, false)), (86, (29, false)), (98, (38, false)), (104, (44, false)), (14, (43, true)), (34, (4, false)), (1, (5, true)), (38, (53, false)), (17, (52, true)), (76, (22, false)), (91, (34, false)), (11, (35, true)), (95, (50, false)), (107, (47, false)), (109, (46, false)), (15, (45, true)), (115, (49, false)), (16, (48, true)), (78, (21, false)), (7, (23, true)), (26, (2, false)), (117, (30, false)), (118, (28, false)), (9, (27, true)), (45, (6, false)), (2, (7, true)), (40, (10, false)), (43, (13, false)), (63, (15, false)), (5, (16, true)), (22, (1, false)), (0, (0, true)), (18, (12, false)), (4, (14, true)), (59, (26, false)), (61, (19, false)), (69, (18, false)), (6, (20, true)), (53, (11, false)), (3, (9, true)), (54, (24, false)), (8, (25, true)), (74, (32, false)), (10, (31, true))], 82),
  ([], [(127, (51, false)), (130, (37, false)), (132, (42, false)), (133, (40, false)), (134, (44, false)), (14, (43, true)), (34, (4, false)), (76, (22, false)), (91, (34, false)), (109, (46, false)), (135, (36, false)), (12, (38, true)), (32, (5, false)), (1, (3, true)), (89, (35, false)), (11, (33, true)), (93, (48, false)), (98, (41, false)), (13, (39, true)), (48, (6, false)), (66, (15, false)), (84, (27, false)), (105, (45, false)), (15, (47, true)), (113, (53, false)), (17, (52, true)), (115, (49, false)), (16, (50, true)), (80, (23, false)), (7, (21, true)), (24, (0, false)), (129, (29, false)), (9, (28, true)), (46, (7, false)), (2, (8, true)), (41, (11, false)), (44, (14, false)), (64, (16, false)), (5, (17, true)), (23, (2, false)), (0, (1, true)), (19, (13, false)), (4, (12, true)), (28, (31, false)), (57, (24, false)), (62, (20, false)), (70, (19, false)), (6, (18, true)), (51, (9, false)), (3, (10, true)), (55, (25, false)), (8, (26, true)), (72, (30, false)), (10, (32, true))], 83)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : check db4 steps4 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27166

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27166 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 5), (0, 7), (0, 10), (1, 12), (1, 14), (1, 17), (2, 3), (2, 4), (2, 9), (2, 13), (3, 6), (3, 8), (4, 8), (5, 6), (5, 9), (5, 13), (6, 9), (6, 10), (7, 14), (7, 16), (8, 10), (9, 13), (11, 12), (11, 14), (11, 16), (12, 13), (12, 14), (13, 14), (13, 15), (14, 15), (15, 17), (16, 17)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27166.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] _ PEqualNP.Outside.L_lib_27166.db0 (PEqualNP.Outside.L_lib_27166.steps0 ++ (PEqualNP.Outside.L_lib_27166.steps1 ++ (PEqualNP.Outside.L_lib_27166.steps2 ++ (PEqualNP.Outside.L_lib_27166.steps3 ++ PEqualNP.Outside.L_lib_27166.steps4)))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27166.append_checked _ _ _ PEqualNP.Outside.L_lib_27166.pass0 ?_
  refine PEqualNP.Outside.L_lib_27166.append_checked _ _ _ PEqualNP.Outside.L_lib_27166.pass1 ?_
  refine PEqualNP.Outside.L_lib_27166.append_checked _ _ _ PEqualNP.Outside.L_lib_27166.pass2 ?_
  refine PEqualNP.Outside.L_lib_27166.append_checked _ _ _ PEqualNP.Outside.L_lib_27166.pass3 ?_
  exact PEqualNP.Outside.L_lib_27166.pass4
