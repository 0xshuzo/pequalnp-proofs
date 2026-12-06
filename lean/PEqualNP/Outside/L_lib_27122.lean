import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27122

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
  [(0, false), (12, false)],
  [(1, false), (13, false)],
  [(2, false), (14, false)],
  [(0, false), (18, false)],
  [(1, false), (19, false)],
  [(2, false), (20, false)],
  [(0, false), (24, false)],
  [(1, false), (25, false)],
  [(2, false), (26, false)],
  [(0, false), (30, false)],
  [(1, false), (31, false)],
  [(2, false), (32, false)],
  [(0, false), (39, false)],
  [(1, false), (40, false)],
  [(2, false), (41, false)],
  [(3, false), (6, false)],
  [(4, false), (7, false)],
  [(5, false), (8, false)],
  [(3, false), (12, false)],
  [(4, false), (13, false)],
  [(5, false), (14, false)],
  [(3, false), (15, false)],
  [(4, false), (16, false)],
  [(5, false), (17, false)],
  [(3, false), (30, false)],
  [(4, false), (31, false)],
  [(5, false), (32, false)],
  [(6, false), (21, false)],
  [(7, false), (22, false)],
  [(8, false), (23, false)],
  [(6, false), (24, false)],
  [(7, false), (25, false)],
  [(8, false), (26, false)],
  [(6, false), (36, false)],
  [(7, false), (37, false)],
  [(8, false), (38, false)],
  [(9, false), (33, false)],
  [(10, false), (34, false)],
  [(11, false), (35, false)],
  [(9, false), (36, false)],
  [(10, false), (37, false)],
  [(11, false), (38, false)],
  [(9, false), (39, false)],
  [(10, false), (40, false)],
  [(11, false), (41, false)],
  [(12, false), (21, false)],
  [(13, false), (22, false)],
  [(14, false), (23, false)],
  [(12, false), (27, false)],
  [(13, false), (28, false)],
  [(14, false), (29, false)],
  [(15, false), (33, false)],
  [(16, false), (34, false)],
  [(17, false), (35, false)],
  [(15, false), (36, false)],
  [(16, false), (37, false)],
  [(17, false), (38, false)],
  [(18, false), (33, false)],
  [(19, false), (34, false)],
  [(20, false), (35, false)],
  [(18, false), (42, false)],
  [(19, false), (43, false)],
  [(20, false), (44, false)],
  [(21, false), (33, false)],
  [(22, false), (34, false)],
  [(23, false), (35, false)],
  [(21, false), (42, false)],
  [(22, false), (43, false)],
  [(23, false), (44, false)],
  [(24, false), (33, false)],
  [(25, false), (34, false)],
  [(26, false), (35, false)],
  [(24, false), (42, false)],
  [(25, false), (43, false)],
  [(26, false), (44, false)],
  [(27, false), (33, false)],
  [(28, false), (34, false)],
  [(29, false), (35, false)],
  [(27, false), (39, false)],
  [(28, false), (40, false)],
  [(29, false), (41, false)],
  [(30, false), (33, false)],
  [(31, false), (34, false)],
  [(32, false), (35, false)],
  [(36, false), (42, false)],
  [(37, false), (43, false)],
  [(38, false), (44, false)],
  [(39, false), (42, false)],
  [(40, false), (43, false)],
  [(41, false), (44, false)]
]

private def steps0 : List Step := [
  ([(3, false), (14, true), (21, true), (7, true)], [(30, (6, false)), (2, (8, true)), (32, (5, false)), (33, (12, false)), (4, (13, true)), (16, (1, false)), (34, (4, false)), (36, (15, false)), (39, (30, false)), (44, (23, false)), (7, (22, true)), (47, (26, false)), (50, (38, false))], 61),
  ([(33, false), (16, true), (1, true), (7, true), (28, true)], [(51, (9, false)), (66, (15, false)), (5, (17, true)), (38, (5, false)), (68, (35, false)), (71, (38, false)), (72, (18, false)), (78, (21, false)), (84, (24, false)), (90, (27, false)), (9, (29, true)), (65, (14, false)), (95, (41, false)), (96, (30, false)), (105, (3, false)), (1, (4, true)), (34, (13, false)), (4, (12, true)), (15, (0, false)), (0, (2, true)), (20, (20, false)), (6, (19, true)), (23, (26, false)), (8, (25, true)), (26, (32, false)), (10, (31, true))], 40),
  ([(12, false), (33, true), (18, true), (28, true), (1, true)], [(15, (0, false)), (0, (2, true)), (17, (14, false)), (20, (20, false)), (6, (19, true)), (23, (26, false)), (26, (32, false)), (29, (41, false)), (33, (3, false)), (60, (21, false)), (63, (27, false)), (9, (29, true)), (73, (34, false)), (11, (35, true)), (53, (11, false)), (68, (17, false)), (76, (43, false)), (80, (23, false)), (7, (22, true)), (43, (7, false)), (61, (13, false))], 92),
  ([(2, false), (33, true), (21, true), (18, true), (12, true)], [(17, (14, false)), (4, (13, true)), (16, (1, false)), (20, (20, false)), (6, (19, true)), (23, (26, false)), (26, (32, false)), (29, (41, false)), (34, (4, false)), (61, (22, false)), (7, (23, true)), (44, (8, false)), (64, (28, false)), (73, (34, false)), (11, (35, true)), (53, (11, false)), (68, (17, false)), (76, (43, false))], 80)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(14, true), (33, true), (30, true), (21, true), (12, true), (7, true)], [(4, (13, true)), (16, (1, false)), (34, (4, false)), (61, (22, false)), (7, (23, true)), (44, (8, false)), (2, (6, true)), (30, (3, false)), (1, (5, true)), (38, (17, false)), (41, (32, false)), (10, (31, true)), (45, (24, false)), (48, (36, false)), (64, (28, false)), (80, (35, false)), (11, (34, true)), (52, (10, false)), (67, (16, false)), (5, (15, true)), (73, (19, false)), (83, (44, false)), (85, (25, false)), (8, (26, true)), (23, (2, false)), (0, (0, true)), (18, (18, false)), (6, (20, true)), (27, (39, false))], 97),
  ([(37, false), (1, true), (21, true), (18, true), (28, true)], [(49, (7, false)), (55, (10, false)), (70, (16, false)), (100, (43, false)), (106, (33, false)), (107, (12, false)), (108, (2, false)), (0, (0, true)), (21, (24, false)), (24, (30, false)), (27, (39, false)), (109, (14, true)), (35, (5, false)), (62, (23, false)), (7, (22, true)), (61, (13, false)), (65, (29, false)), (9, (27, true)), (79, (34, false)), (11, (35, true)), (53, (11, false)), (3, (9, true)), (54, (36, false)), (68, (17, false)), (5, (15, true)), (36, (3, false)), (1, (4, true)), (40, (31, false)), (10, (32, true)), (74, (20, false)), (6, (19, true)), (86, (26, false)), (8, (25, true))], 98),
  ([(14, false), (30, true), (33, true), (8, true), (21, true)], [(17, (2, false)), (35, (5, false)), (62, (23, false)), (7, (22, true)), (43, (7, false)), (2, (6, true)), (30, (3, false)), (1, (4, true)), (34, (13, false)), (37, (16, false)), (40, (31, false)), (10, (32, true)), (45, (24, false)), (48, (36, false)), (65, (29, false)), (79, (34, false)), (11, (35, true)), (53, (11, false)), (68, (17, false)), (5, (15, true)), (74, (20, false)), (82, (43, false)), (86, (26, false)), (8, (25, true)), (22, (1, false)), (0, (0, true)), (15, (12, false)), (18, (18, false)), (6, (19, true)), (27, (39, false))], 98),
  ([(40, false), (21, true), (18, true), (36, true)], [(28, (1, false)), (58, (10, false)), (94, (28, false)), (103, (43, false)), (110, (37, false)), (12, (38, true)), (50, (8, false)), (56, (11, false)), (3, (9, true)), (51, (33, false)), (57, (39, false)), (71, (17, false)), (101, (44, false)), (14, (42, true)), (87, (24, false)), (107, (12, false)), (108, (2, false)), (0, (0, true)), (24, (30, false)), (111, (14, false)), (4, (13, true)), (34, (4, false)), (61, (22, false)), (7, (23, true)), (80, (35, false)), (11, (34, true)), (67, (16, false)), (5, (15, true)), (36, (3, false)), (1, (5, true)), (41, (32, false)), (10, (31, true)), (73, (19, false)), (6, (20, true)), (85, (25, false)), (8, (26, true))], 97)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(34, false), (14, true), (2, true), (21, true), (18, true), (36, true), (29, true)], [(52, (10, false)), (67, (16, false)), (73, (19, false)), (6, (20, true)), (74, (35, false)), (77, (44, false)), (79, (22, false)), (7, (23, true)), (44, (8, false)), (85, (25, false)), (91, (28, false)), (9, (27, true)), (63, (12, false)), (4, (13, true)), (16, (1, false)), (0, (0, true)), (21, (24, false)), (8, (26, true)), (24, (30, false)), (27, (39, false)), (34, (4, false)), (90, (33, false)), (97, (31, false)), (10, (32, true)), (41, (5, false)), (1, (3, true)), (30, (6, false)), (2, (7, true)), (36, (15, false)), (5, (17, true)), (49, (37, false)), (12, (38, true)), (56, (11, false)), (3, (9, true))], 71),
  ([(14, true), (33, true), (21, true), (18, true), (2, true), (36, true), (29, true)], [(112, (40, false)), (113, (34, false)), (11, (35, true)), (53, (11, false)), (68, (17, false)), (74, (20, false)), (6, (19, true)), (19, (1, false)), (0, (0, true)), (15, (12, false)), (4, (13, true)), (21, (24, false)), (24, (30, false)), (27, (39, false)), (13, (41, true)), (34, (4, false)), (61, (22, false)), (7, (23, true)), (44, (8, false)), (64, (28, false)), (9, (27, true)), (76, (43, false))], 80),
  ([(33, true), (36, true), (21, true), (2, true), (18, true), (29, true)], [(112, (40, false)), (114, (14, true)), (35, (5, false)), (62, (23, false)), (7, (22, true)), (43, (7, false)), (61, (13, false)), (79, (34, false)), (11, (35, true)), (53, (11, false)), (68, (17, false)), (74, (20, false)), (6, (19, true)), (19, (1, false)), (0, (0, true)), (15, (12, false)), (21, (24, false)), (24, (30, false)), (27, (39, false)), (13, (41, true)), (76, (43, false)), (86, (26, false)), (8, (25, true)), (98, (32, false)), (10, (31, true)), (40, (4, false)), (1, (3, true)), (30, (6, false)), (2, (8, true)), (36, (15, false)), (5, (16, true)), (50, (38, false)), (12, (37, true)), (55, (10, false)), (3, (9, true))], 70),
  ([(14, false), (8, true), (21, true), (4, true)], [(17, (2, false)), (35, (5, false)), (1, (3, true)), (30, (6, false)), (2, (7, true)), (33, (12, false)), (36, (15, false)), (39, (30, false)), (43, (22, false)), (7, (23, true)), (46, (25, false)), (49, (37, false))], 62)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(42, false)], [(75, (18, false)), (81, (21, false)), (87, (24, false)), (99, (36, false)), (102, (39, false)), (112, (40, false)), (13, (41, true)), (29, (2, false)), (59, (11, false)), (95, (29, false)), (104, (44, false)), (115, (33, true)), (51, (9, false)), (3, (10, true)), (52, (34, false)), (55, (37, false)), (12, (38, true)), (50, (8, false)), (66, (15, false)), (71, (17, false)), (5, (16, true)), (37, (4, false)), (90, (27, false)), (9, (28, true)), (64, (13, false)), (96, (30, false)), (116, (14, false)), (4, (12, true)), (15, (0, false)), (0, (1, true)), (19, (19, false)), (6, (20, true)), (22, (25, false)), (8, (26, true)), (25, (31, false)), (10, (32, true)), (33, (3, false)), (1, (5, true))], 41),
  ([(0, false), (27, true), (21, true), (14, true)], [(15, (12, false)), (4, (13, true)), (16, (1, false)), (18, (18, false)), (21, (24, false)), (24, (30, false)), (27, (39, false)), (34, (4, false)), (61, (22, false)), (7, (23, true)), (44, (8, false)), (64, (28, false)), (9, (29, true)), (80, (35, false)), (83, (44, false)), (95, (41, false)), (13, (40, true)), (58, (10, false)), (103, (43, false)), (14, (42, true)), (99, (36, false)), (110, (37, false)), (12, (38, true)), (56, (11, false)), (3, (9, true)), (51, (33, false)), (11, (34, true)), (67, (16, false)), (71, (17, false)), (5, (15, true)), (36, (3, false)), (1, (5, true)), (41, (32, false)), (10, (31, true)), (73, (19, false)), (6, (20, true)), (20, (2, false)), (85, (25, false)), (8, (26, true))], 97),
  ([(33, false), (8, true), (17, true), (14, true), (32, true)], [(51, (9, false)), (66, (15, false)), (5, (16, true)), (37, (4, false)), (67, (34, false)), (70, (37, false)), (72, (18, false)), (78, (21, false)), (84, (24, false)), (90, (27, false)), (96, (30, false)), (10, (31, true)), (25, (1, false)), (117, (42, false)), (118, (0, false)), (0, (2, true)), (20, (20, false)), (6, (19, true)), (23, (26, false)), (8, (25, true)), (29, (41, false)), (46, (7, false)), (2, (6, true)), (30, (3, false)), (1, (5, true)), (48, (36, false)), (12, (38, true)), (56, (11, false)), (3, (10, true)), (58, (40, false)), (13, (39, true)), (76, (43, false)), (14, (44, true)), (83, (23, false)), (7, (22, true)), (61, (13, false)), (4, (12, true))], 101),
  ([(18, true), (2, false), (21, true), (33, true), (8, true)], [(17, (14, false)), (20, (20, false)), (6, (19, true)), (19, (1, false)), (23, (26, false)), (26, (32, false)), (29, (41, false)), (73, (34, false)), (11, (35, true)), (53, (11, false)), (68, (17, false)), (76, (43, false)), (80, (23, false)), (7, (22, true)), (43, (7, false)), (2, (6, true)), (30, (3, false)), (45, (24, false)), (8, (25, true)), (48, (36, false)), (61, (13, false)), (4, (12, true)), (15, (0, false)), (63, (27, false)), (92, (29, false)), (9, (28, true)), (94, (40, false)), (13, (39, true)), (57, (9, false)), (3, (10, true)), (55, (37, false)), (12, (38, true)), (101, (44, false)), (14, (42, true))], 102)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(28, false), (41, true), (21, true), (8, true), (33, true)], [(64, (13, false)), (91, (34, false)), (11, (35, true)), (53, (11, false)), (68, (17, false)), (74, (20, false)), (80, (23, false)), (7, (22, true)), (43, (7, false)), (2, (6, true)), (30, (3, false)), (45, (24, false)), (48, (36, false)), (82, (43, false)), (86, (26, false)), (8, (25, true)), (22, (1, false)), (92, (29, false)), (94, (40, false)), (13, (39, true)), (27, (0, false)), (0, (2, true)), (17, (14, false)), (4, (12, true)), (26, (32, false)), (57, (9, false)), (3, (10, true)), (55, (37, false)), (12, (38, true)), (63, (27, false)), (101, (44, false)), (14, (42, true)), (75, (18, false)), (6, (19, true))], 102),
  ([(22, false), (28, true), (33, true), (14, true)], [(43, (7, false)), (61, (13, false)), (4, (12, true)), (15, (0, false)), (33, (3, false)), (60, (21, false)), (63, (27, false)), (9, (29, true)), (79, (34, false)), (11, (35, true)), (53, (11, false)), (68, (17, false)), (74, (20, false)), (80, (23, false)), (82, (43, false)), (86, (26, false))], 92),
  ([(41, true), (17, true), (33, true), (21, true), (14, true), (8, true)], [(117, (42, false)), (121, (28, false)), (122, (22, false)), (7, (23, true)), (80, (35, false)), (11, (34, true)), (52, (10, false)), (67, (16, false)), (5, (15, true)), (36, (3, false)), (69, (36, false)), (73, (19, false)), (83, (44, false)), (14, (43, true)), (85, (25, false)), (97, (31, false)), (100, (37, false)), (12, (38, true)), (56, (11, false)), (3, (9, true)), (57, (39, false)), (13, (40, true)), (28, (1, false))], 103),
  ([(5, false), (21, true)], [(32, (8, false)), (35, (14, false)), (38, (17, false)), (41, (32, false)), (117, (42, false)), (119, (33, false)), (123, (41, true)), (29, (2, false)), (59, (11, false)), (95, (29, false)), (104, (44, false)), (14, (43, true)), (76, (19, false)), (82, (22, false)), (7, (23, true)), (80, (35, false)), (11, (34, true)), (52, (10, false)), (3, (9, true)), (54, (36, false)), (57, (39, false)), (67, (16, false)), (5, (15, true)), (36, (3, false)), (85, (25, false)), (91, (28, false)), (9, (27, true)), (63, (12, false)), (4, (13, true)), (16, (1, false)), (0, (0, true)), (18, (18, false)), (6, (20, true)), (21, (24, false)), (8, (26, true)), (24, (30, false)), (10, (31, true)), (34, (4, false))], 97)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(13, false), (40, true), (10, true), (37, true), (31, true), (16, true), (5, true)], [(16, (1, false)), (34, (4, false)), (1, (3, true)), (30, (6, false)), (33, (12, false)), (36, (15, false)), (5, (17, true)), (39, (30, false)), (10, (32, true)), (26, (2, false)), (0, (0, true)), (18, (18, false)), (21, (24, false)), (27, (39, false)), (13, (41, true)), (59, (11, false)), (3, (9, true)), (51, (33, false)), (54, (36, false)), (12, (38, true)), (50, (8, false)), (2, (7, true)), (43, (22, false)), (46, (25, false)), (8, (26, true)), (64, (28, false)), (68, (35, false)), (11, (34, true))], 71),
  ([(33, true), (28, true), (14, true), (21, true)], [(117, (42, false)), (122, (22, false)), (7, (23, true)), (44, (8, false)), (80, (35, false)), (11, (34, true)), (52, (10, false)), (67, (16, false)), (73, (19, false)), (83, (44, false)), (14, (43, true)), (85, (25, false)), (97, (31, false)), (100, (37, false)), (103, (40, false)), (124, (5, false)), (125, (13, false)), (4, (12, true)), (15, (0, false)), (33, (3, false)), (1, (4, true)), (31, (7, false)), (2, (6, true)), (45, (24, false)), (8, (26, true)), (23, (2, false)), (0, (1, true)), (48, (36, false)), (12, (38, true)), (56, (11, false)), (3, (9, true)), (57, (39, false)), (13, (41, true)), (63, (27, false)), (9, (29, true)), (71, (17, false)), (5, (15, true))], 95),
  ([(4, false), (33, false), (28, true)], [(31, (7, false)), (34, (13, false)), (37, (16, false)), (40, (31, false)), (51, (9, false)), (66, (15, false)), (5, (17, true)), (38, (5, false)), (68, (35, false)), (71, (38, false)), (72, (18, false)), (78, (21, false)), (84, (24, false)), (90, (27, false)), (9, (29, true)), (65, (14, false)), (4, (12, true)), (15, (0, false)), (33, (3, false)), (95, (41, false)), (96, (30, false)), (10, (32, true)), (26, (2, false)), (0, (1, true)), (19, (19, false)), (6, (20, true)), (22, (25, false)), (8, (26, true)), (28, (40, false)), (13, (39, true)), (47, (8, false)), (2, (6, true)), (48, (36, false)), (12, (37, true)), (55, (10, false)), (3, (11, true)), (77, (44, false)), (100, (43, false)), (14, (42, true))], 102),
  ([(28, true), (21, true), (14, true)], [(117, (42, false)), (124, (5, false)), (126, (33, true)), (51, (9, false)), (66, (15, false)), (72, (18, false)), (84, (24, false)), (90, (27, false)), (9, (29, true)), (92, (35, false)), (95, (41, false)), (96, (30, false)), (118, (0, false)), (127, (4, false)), (1, (3, true)), (30, (6, false)), (33, (12, false)), (4, (13, true)), (16, (1, false)), (0, (2, true)), (20, (20, false)), (6, (19, true)), (23, (26, false)), (8, (25, true)), (26, (32, false)), (10, (31, true)), (46, (7, false)), (2, (8, true)), (44, (23, false)), (7, (22, true)), (50, (38, false))], 61)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(33, false), (7, true), (0, true), (31, true), (16, true)], [(51, (9, false)), (66, (15, false)), (5, (17, true)), (38, (5, false)), (68, (35, false)), (71, (38, false)), (72, (18, false)), (78, (21, false)), (84, (24, false)), (90, (27, false)), (96, (30, false)), (10, (32, true)), (26, (2, false)), (0, (1, true)), (16, (13, false)), (19, (19, false)), (6, (20, true)), (22, (25, false)), (8, (26, true)), (28, (40, false)), (47, (8, false)), (2, (6, true)), (30, (3, false)), (1, (4, true)), (48, (36, false)), (12, (37, true)), (55, (10, false)), (3, (11, true)), (59, (41, false)), (13, (39, true)), (77, (44, false)), (100, (43, false)), (14, (42, true))], 102),
  ([(21, true), (14, true)], [(117, (42, false)), (124, (5, false)), (128, (28, true)), (64, (13, false)), (4, (12, true)), (15, (0, false)), (33, (3, false)), (1, (4, true)), (31, (7, false)), (37, (16, false)), (40, (31, false)), (63, (27, false)), (91, (34, false)), (94, (40, false)), (129, (33, false)), (11, (35, true)), (53, (11, false)), (68, (17, false)), (5, (15, true)), (69, (36, false)), (74, (20, false)), (80, (23, false)), (7, (22, true)), (82, (43, false)), (14, (44, true)), (86, (26, false)), (92, (29, false)), (98, (32, false)), (10, (30, true)), (101, (38, false)), (12, (37, true)), (55, (10, false)), (3, (9, true)), (57, (39, false)), (13, (41, true)), (29, (2, false)), (0, (1, true)), (19, (19, false)), (6, (18, true)), (22, (25, false)), (8, (24, true)), (45, (6, false)), (2, (8, true))], 104),
  ([(16, false), (38, true), (28, true), (1, true), (33, true)], [(37, (4, false)), (67, (34, false)), (11, (35, true)), (53, (11, false)), (68, (17, false)), (70, (37, false)), (12, (36, true)), (48, (6, false)), (54, (9, false)), (3, (10, true)), (58, (40, false)), (69, (15, false)), (74, (20, false)), (80, (23, false)), (86, (26, false)), (92, (29, false)), (9, (27, true)), (63, (12, false)), (93, (39, false)), (13, (41, true)), (29, (2, false)), (0, (0, true)), (18, (18, false)), (6, (19, true)), (21, (24, false)), (8, (25, true)), (24, (30, false)), (46, (7, false)), (2, (8, true)), (32, (5, false)), (1, (3, true)), (76, (43, false)), (98, (32, false)), (10, (31, true)), (99, (42, false)), (14, (44, true))], 104),
  ([(8, false), (1, true), (33, true), (28, true), (4, true)], [(32, (5, false)), (1, (3, true)), (30, (6, false)), (33, (12, false)), (36, (15, false)), (39, (30, false)), (44, (23, false)), (47, (26, false)), (50, (38, false)), (117, (42, false)), (131, (16, false)), (5, (17, true)), (68, (35, false)), (11, (34, true)), (52, (10, false)), (73, (19, false)), (79, (22, false)), (7, (21, true)), (85, (25, false)), (8, (24, true)), (21, (0, false)), (0, (2, true)), (17, (14, false)), (4, (13, true)), (20, (20, false)), (6, (18, true)), (26, (32, false)), (10, (31, true)), (29, (41, false))], 97)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(38, true), (13, false), (37, true), (33, true)], [(12, (36, true)), (16, (1, false)), (34, (4, false)), (48, (6, false)), (54, (9, false)), (61, (22, false)), (64, (28, false)), (69, (15, false)), (99, (42, false)), (131, (16, false)), (5, (17, true)), (38, (5, false)), (1, (3, true)), (33, (12, false)), (39, (30, false)), (68, (35, false)), (11, (34, true)), (52, (10, false)), (3, (11, true)), (59, (41, false)), (73, (19, false)), (85, (25, false)), (97, (31, false)), (10, (32, true)), (26, (2, false)), (0, (0, true)), (18, (18, false)), (6, (20, true)), (21, (24, false)), (8, (26, true)), (27, (39, false)), (13, (40, true)), (47, (8, false)), (2, (7, true)), (77, (44, false)), (14, (43, true))], 103),
  ([(0, false), (32, true), (33, true), (19, true)], [(15, (12, false)), (18, (18, false)), (6, (20, true)), (20, (2, false)), (21, (24, false)), (24, (30, false)), (10, (31, true)), (25, (1, false)), (27, (39, false)), (40, (4, false)), (74, (35, false)), (11, (34, true)), (52, (10, false)), (67, (16, false)), (77, (44, false)), (79, (22, false)), (85, (25, false)), (8, (26, true)), (47, (8, false)), (91, (28, false))], 97),
  ([(39, false), (33, true), (28, true), (11, true)], [(27, (0, false)), (57, (9, false)), (3, (10, true)), (52, (34, false)), (11, (35, true)), (55, (37, false)), (58, (40, false)), (68, (17, false)), (74, (20, false)), (80, (23, false)), (86, (26, false)), (92, (29, false)), (9, (27, true)), (63, (12, false))], 93),
  ([(14, true)], [(117, (42, false)), (130, (21, true)), (42, (6, false)), (60, (12, false)), (4, (13, true)), (16, (1, false)), (34, (4, false)), (61, (22, false)), (64, (28, false)), (78, (33, false)), (132, (8, false)), (2, (7, true)), (46, (25, false)), (49, (37, false)), (133, (38, true)), (56, (11, false)), (71, (17, false)), (101, (44, false)), (14, (43, true)), (76, (19, false)), (103, (40, false)), (135, (39, false)), (13, (41, true)), (29, (2, false)), (0, (0, true)), (18, (18, false)), (6, (20, true)), (21, (24, false)), (8, (26, true)), (24, (30, false)), (74, (35, false)), (11, (34, true)), (52, (10, false)), (3, (9, true)), (54, (36, false)), (67, (16, false)), (5, (15, true)), (36, (3, false)), (1, (5, true)), (41, (32, false)), (10, (31, true)), (95, (29, false)), (9, (27, true))], 97)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(0, false), (16, true), (10, true), (19, true), (6, true), (25, true)], [(15, (12, false)), (18, (18, false)), (6, (20, true)), (20, (2, false)), (21, (24, false)), (8, (26, true)), (24, (30, false)), (27, (39, false)), (47, (8, false)), (2, (7, true)), (31, (4, false)), (43, (22, false)), (49, (37, false)), (74, (35, false)), (77, (44, false)), (117, (42, false)), (14, (43, true)), (103, (40, false)), (13, (41, true)), (59, (11, false)), (3, (9, true)), (51, (33, false)), (11, (34, true)), (54, (36, false)), (12, (38, true)), (71, (17, false)), (5, (15, true)), (36, (3, false)), (1, (5, true)), (35, (14, false)), (4, (13, true)), (16, (1, false)), (41, (32, false)), (10, (31, true)), (64, (28, false)), (95, (29, false)), (9, (27, true))], 97),
  ([(34, false)], [(52, (10, false)), (67, (16, false)), (73, (19, false)), (79, (22, false)), (85, (25, false)), (91, (28, false)), (97, (31, false)), (117, (42, false)), (136, (14, true)), (17, (2, false)), (35, (5, false)), (62, (23, false)), (7, (21, true)), (42, (6, false)), (60, (12, false)), (65, (29, false)), (9, (27, true)), (78, (33, false)), (93, (39, false)), (137, (0, false)), (0, (1, true)), (16, (13, false)), (28, (40, false)), (13, (41, true)), (59, (11, false)), (3, (9, true)), (54, (36, false)), (104, (44, false)), (14, (43, true)), (100, (37, false)), (12, (38, true)), (50, (8, false)), (2, (7, true)), (31, (4, false)), (1, (3, true)), (36, (15, false)), (5, (17, true)), (39, (30, false)), (10, (32, true)), (68, (35, false))], 71),
  ([(38, false), (31, true)], [(50, (8, false)), (56, (11, false)), (71, (17, false)), (101, (44, false)), (117, (42, false)), (14, (43, true)), (76, (19, false)), (82, (22, false)), (88, (25, false)), (100, (37, false)), (103, (40, false)), (136, (14, true)), (17, (2, false)), (35, (5, false)), (62, (23, false)), (7, (21, true)), (42, (6, false)), (2, (7, true)), (31, (4, false)), (1, (3, true)), (33, (12, false)), (36, (15, false)), (5, (16, true)), (39, (30, false)), (10, (32, true)), (65, (29, false)), (67, (34, false)), (78, (33, false)), (11, (35, true)), (74, (20, false)), (6, (18, true)), (18, (0, false)), (0, (1, true)), (16, (13, false)), (86, (26, false)), (8, (24, true))], 98),
  ([(4, true), (25, true), (31, true)], [(117, (42, false)), (136, (14, true)), (17, (2, false)), (35, (5, false)), (1, (3, true)), (30, (6, false)), (33, (12, false)), (36, (15, false)), (39, (30, false)), (10, (32, true)), (62, (23, false)), (65, (29, false)), (98, (35, false)), (138, (34, false)), (11, (33, true)), (51, (9, false)), (72, (18, false)), (78, (21, false)), (7, (22, true)), (43, (7, false)), (2, (8, true)), (47, (26, false)), (8, (24, true)), (21, (0, false)), (0, (1, true)), (16, (13, false)), (19, (19, false)), (6, (20, true)), (28, (40, false)), (50, (38, false)), (77, (44, false)), (14, (43, true))], 82)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(0, true)], [(117, (42, false)), (136, (14, true)), (17, (2, false)), (0, (1, true)), (16, (13, false)), (19, (19, false)), (22, (25, false)), (25, (31, false)), (28, (40, false)), (35, (5, false)), (62, (23, false)), (65, (29, false)), (138, (34, false)), (139, (38, false)), (140, (4, true)), (31, (7, false)), (37, (16, false)), (129, (33, false)), (11, (35, true)), (53, (11, false)), (68, (17, false)), (5, (15, true)), (36, (3, false)), (69, (36, false)), (12, (37, true)), (55, (10, false)), (3, (9, true)), (57, (39, false)), (13, (41, true)), (74, (20, false)), (6, (18, true)), (86, (26, false)), (8, (24, true)), (45, (6, false)), (2, (8, true)), (98, (32, false)), (10, (30, true)), (100, (43, false)), (14, (44, true))], 104),
  ([(4, false)], [(31, (7, false)), (34, (13, false)), (37, (16, false)), (40, (31, false)), (117, (42, false)), (136, (14, true)), (17, (2, false)), (35, (5, false)), (62, (23, false)), (65, (29, false)), (138, (34, false)), (139, (38, false)), (141, (0, true)), (15, (12, false)), (18, (18, false)), (21, (24, false)), (24, (30, false)), (10, (32, true)), (27, (39, false)), (98, (35, false)), (11, (33, true)), (51, (9, false)), (66, (15, false)), (5, (17, true)), (78, (21, false)), (7, (22, true)), (82, (43, false)), (14, (44, true)), (77, (20, false)), (6, (19, true)), (19, (1, false)), (89, (26, false)), (8, (25, true)), (90, (27, false)), (9, (28, true)), (94, (40, false)), (13, (41, true)), (59, (11, false)), (3, (10, true)), (55, (37, false)), (12, (36, true)), (48, (6, false)), (2, (8, true))], 104),
  ([(33, false)], [(51, (9, false)), (66, (15, false)), (72, (18, false)), (78, (21, false)), (84, (24, false)), (90, (27, false)), (96, (30, false)), (117, (42, false)), (124, (5, false)), (130, (14, true)), (17, (2, false)), (62, (23, false)), (7, (22, true)), (43, (7, false)), (61, (13, false)), (65, (29, false)), (9, (28, true)), (79, (34, false)), (82, (43, false)), (14, (44, true)), (77, (20, false)), (6, (19, true)), (19, (1, false)), (0, (0, true)), (15, (12, false)), (27, (39, false)), (89, (26, false)), (8, (25, true)), (94, (40, false)), (13, (41, true)), (59, (11, false)), (3, (10, true)), (55, (37, false)), (101, (38, false)), (12, (36, true)), (48, (6, false)), (2, (8, true))], 104),
  ([], [(117, (42, false)), (136, (14, true)), (17, (2, false)), (35, (5, false)), (62, (23, false)), (65, (29, false)), (138, (34, false)), (141, (0, true)), (15, (12, false)), (18, (18, false)), (21, (24, false)), (24, (30, false)), (27, (39, false)), (142, (4, false)), (1, (3, true)), (30, (6, false)), (36, (15, false)), (143, (33, false)), (11, (35, true)), (53, (11, false)), (68, (17, false)), (5, (16, true)), (70, (37, false)), (74, (20, false)), (6, (19, true)), (19, (1, false)), (76, (43, false)), (14, (44, true)), (86, (26, false)), (8, (25, true)), (46, (7, false)), (2, (8, true)), (50, (38, false)), (12, (36, true)), (54, (9, false)), (3, (10, true)), (58, (40, false)), (13, (41, true)), (98, (32, false)), (10, (31, true))], 104)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : check db9 steps9 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27122

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27122 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 6), (0, 8), (0, 10), (0, 13), (1, 2), (1, 4), (1, 5), (1, 10), (2, 7), (2, 8), (2, 12), (3, 11), (3, 12), (3, 13), (4, 7), (4, 9), (5, 11), (5, 12), (6, 11), (6, 14), (7, 11), (7, 14), (8, 11), (8, 14), (9, 11), (9, 13), (10, 11), (12, 14), (13, 14)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27122.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] _ PEqualNP.Outside.L_lib_27122.db0 (PEqualNP.Outside.L_lib_27122.steps0 ++ (PEqualNP.Outside.L_lib_27122.steps1 ++ (PEqualNP.Outside.L_lib_27122.steps2 ++ (PEqualNP.Outside.L_lib_27122.steps3 ++ (PEqualNP.Outside.L_lib_27122.steps4 ++ (PEqualNP.Outside.L_lib_27122.steps5 ++ (PEqualNP.Outside.L_lib_27122.steps6 ++ (PEqualNP.Outside.L_lib_27122.steps7 ++ (PEqualNP.Outside.L_lib_27122.steps8 ++ PEqualNP.Outside.L_lib_27122.steps9))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27122.append_checked _ _ _ PEqualNP.Outside.L_lib_27122.pass0 ?_
  refine PEqualNP.Outside.L_lib_27122.append_checked _ _ _ PEqualNP.Outside.L_lib_27122.pass1 ?_
  refine PEqualNP.Outside.L_lib_27122.append_checked _ _ _ PEqualNP.Outside.L_lib_27122.pass2 ?_
  refine PEqualNP.Outside.L_lib_27122.append_checked _ _ _ PEqualNP.Outside.L_lib_27122.pass3 ?_
  refine PEqualNP.Outside.L_lib_27122.append_checked _ _ _ PEqualNP.Outside.L_lib_27122.pass4 ?_
  refine PEqualNP.Outside.L_lib_27122.append_checked _ _ _ PEqualNP.Outside.L_lib_27122.pass5 ?_
  refine PEqualNP.Outside.L_lib_27122.append_checked _ _ _ PEqualNP.Outside.L_lib_27122.pass6 ?_
  refine PEqualNP.Outside.L_lib_27122.append_checked _ _ _ PEqualNP.Outside.L_lib_27122.pass7 ?_
  refine PEqualNP.Outside.L_lib_27122.append_checked _ _ _ PEqualNP.Outside.L_lib_27122.pass8 ?_
  exact PEqualNP.Outside.L_lib_27122.pass9
