import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27123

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
  [(0, false), (21, false)],
  [(1, false), (22, false)],
  [(2, false), (23, false)],
  [(0, false), (42, false)],
  [(1, false), (43, false)],
  [(2, false), (44, false)],
  [(3, false), (6, false)],
  [(4, false), (7, false)],
  [(5, false), (8, false)],
  [(3, false), (18, false)],
  [(4, false), (19, false)],
  [(5, false), (20, false)],
  [(3, false), (33, false)],
  [(4, false), (34, false)],
  [(5, false), (35, false)],
  [(6, false), (15, false)],
  [(7, false), (16, false)],
  [(8, false), (17, false)],
  [(6, false), (27, false)],
  [(7, false), (28, false)],
  [(8, false), (29, false)],
  [(6, false), (36, false)],
  [(7, false), (37, false)],
  [(8, false), (38, false)],
  [(9, false), (21, false)],
  [(10, false), (22, false)],
  [(11, false), (23, false)],
  [(9, false), (30, false)],
  [(10, false), (31, false)],
  [(11, false), (32, false)],
  [(9, false), (39, false)],
  [(10, false), (40, false)],
  [(11, false), (41, false)],
  [(12, false), (30, false)],
  [(13, false), (31, false)],
  [(14, false), (32, false)],
  [(12, false), (36, false)],
  [(13, false), (37, false)],
  [(14, false), (38, false)],
  [(12, false), (39, false)],
  [(13, false), (40, false)],
  [(14, false), (41, false)],
  [(12, false), (42, false)],
  [(13, false), (43, false)],
  [(14, false), (44, false)],
  [(15, false), (24, false)],
  [(16, false), (25, false)],
  [(17, false), (26, false)],
  [(15, false), (33, false)],
  [(16, false), (34, false)],
  [(17, false), (35, false)],
  [(15, false), (36, false)],
  [(16, false), (37, false)],
  [(17, false), (38, false)],
  [(15, false), (42, false)],
  [(16, false), (43, false)],
  [(17, false), (44, false)],
  [(18, false), (24, false)],
  [(19, false), (25, false)],
  [(20, false), (26, false)],
  [(18, false), (36, false)],
  [(19, false), (37, false)],
  [(20, false), (38, false)],
  [(18, false), (42, false)],
  [(19, false), (43, false)],
  [(20, false), (44, false)],
  [(21, false), (30, false)],
  [(22, false), (31, false)],
  [(23, false), (32, false)],
  [(21, false), (33, false)],
  [(22, false), (34, false)],
  [(23, false), (35, false)],
  [(21, false), (42, false)],
  [(22, false), (43, false)],
  [(23, false), (44, false)],
  [(24, false), (27, false)],
  [(25, false), (28, false)],
  [(26, false), (29, false)],
  [(24, false), (36, false)],
  [(25, false), (37, false)],
  [(26, false), (38, false)],
  [(24, false), (42, false)],
  [(25, false), (43, false)],
  [(26, false), (44, false)],
  [(27, false), (36, false)],
  [(28, false), (37, false)],
  [(29, false), (38, false)],
  [(27, false), (42, false)],
  [(28, false), (43, false)],
  [(29, false), (44, false)],
  [(30, false), (42, false)],
  [(31, false), (43, false)],
  [(32, false), (44, false)],
  [(33, false), (39, false)],
  [(34, false), (40, false)],
  [(35, false), (41, false)]
]

private def steps0 : List Step := [
  ([(23, false), (9, true), (30, true)], [(17, (2, false)), (41, (11, false)), (3, (10, true)), (40, (22, false)), (43, (31, false)), (10, (32, true)), (46, (40, false)), (50, (14, false))], 83),
  ([(9, true), (30, true), (21, true)], [(111, (23, false)), (7, (22, true)), (16, (1, false)), (40, (10, false)), (3, (11, true)), (44, (32, false)), (10, (31, true)), (47, (41, false)), (49, (13, false))], 82),
  ([(11, false), (30, true), (21, true)], [(41, (23, false)), (7, (22, true)), (16, (1, false)), (40, (10, false)), (44, (32, false)), (10, (31, true)), (47, (41, false)), (49, (13, false))], 82),
  ([(28, false), (6, true), (3, true), (24, true), (18, true)], [(34, (7, false)), (2, (8, true)), (23, (5, false)), (1, (4, true)), (25, (19, false)), (6, (20, true)), (28, (34, false)), (32, (17, false)), (35, (29, false)), (38, (38, false)), (74, (26, false)), (8, (25, true)), (61, (16, false)), (5, (15, true)), (63, (33, false)), (11, (35, true)), (66, (36, false)), (12, (37, true)), (52, (13, false)), (69, (42, false)), (80, (44, false)), (14, (43, true)), (19, (1, false)), (86, (23, false)), (88, (22, false)), (7, (21, true)), (15, (0, false)), (0, (2, true)), (39, (9, false)), (81, (30, false))], 91)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(6, true), (3, true), (18, true), (24, true), (27, true)], [(114, (28, false)), (9, (29, true)), (35, (8, false)), (2, (7, true)), (22, (4, false)), (1, (5, true)), (26, (20, false)), (6, (19, true)), (29, (35, false)), (31, (16, false)), (37, (37, false)), (73, (25, false)), (8, (26, true)), (62, (17, false)), (5, (15, true)), (63, (33, false)), (11, (34, true)), (66, (36, false)), (12, (38, true)), (53, (14, false)), (69, (42, false)), (79, (43, false)), (14, (44, true)), (20, (2, false)), (85, (22, false)), (89, (23, false)), (7, (21, true)), (15, (0, false)), (0, (1, true)), (39, (9, false)), (81, (30, false))], 92),
  ([(37, false), (24, true), (15, true)], [(37, (7, false)), (52, (13, false)), (67, (16, false)), (5, (17, true)), (32, (8, false)), (2, (6, true)), (21, (3, false)), (33, (27, false)), (36, (36, false)), (62, (26, false)), (8, (25, true)), (65, (35, false)), (68, (38, false)), (71, (44, false)), (73, (19, false)), (91, (28, false)), (9, (29, true))], 94),
  ([(35, false), (12, true), (30, true), (21, true)], [(29, (5, false)), (65, (17, false)), (86, (23, false)), (7, (22, true)), (16, (1, false)), (40, (10, false)), (82, (31, false)), (10, (32, true)), (44, (11, false)), (3, (9, true)), (45, (39, false)), (50, (14, false)), (4, (13, true)), (52, (37, false)), (55, (40, false)), (13, (41, true)), (58, (43, false)), (85, (34, false)), (107, (44, false)), (14, (42, true)), (18, (0, false)), (0, (2, true)), (69, (15, false)), (5, (16, true)), (31, (7, false)), (61, (25, false)), (78, (18, false)), (96, (24, false)), (8, (26, true)), (74, (20, false)), (6, (19, true)), (25, (4, false)), (1, (3, true)), (21, (6, false)), (2, (8, true)), (27, (33, false)), (35, (29, false)), (38, (38, false)), (12, (36, true)), (99, (27, false)), (9, (28, true))], 110),
  ([(38, false), (24, true), (15, true)], [(38, (8, false)), (53, (14, false)), (68, (17, false)), (5, (16, true)), (31, (7, false)), (2, (6, true)), (21, (3, false)), (33, (27, false)), (36, (36, false)), (61, (25, false)), (8, (26, true)), (64, (34, false)), (67, (37, false)), (70, (43, false)), (74, (20, false)), (92, (29, false)), (9, (28, true))], 95)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(42, false)], [(18, (0, false)), (57, (12, false)), (69, (15, false)), (78, (18, false)), (87, (21, false)), (96, (24, false)), (102, (27, false)), (105, (30, false)), (112, (9, true)), (45, (39, false)), (113, (11, false)), (116, (37, false)), (117, (35, false)), (118, (38, false)), (12, (36, true)), (36, (6, false)), (115, (3, true)), (27, (33, false)), (11, (34, true)), (28, (4, false)), (64, (16, false)), (5, (17, true)), (32, (8, false)), (2, (7, true)), (34, (28, false)), (9, (29, true)), (62, (26, false)), (8, (25, true)), (71, (44, false)), (73, (19, false)), (6, (20, true)), (26, (5, false)), (85, (22, false)), (7, (23, true)), (17, (2, false)), (0, (1, true)), (19, (43, false)), (83, (32, false)), (10, (31, true)), (43, (10, false)), (49, (13, false)), (4, (14, true)), (56, (41, false)), (13, (40, true))], 109),
  ([(23, false), (15, true), (24, true)], [(17, (2, false)), (41, (11, false)), (83, (32, false)), (86, (35, false)), (89, (44, false)), (116, (37, false)), (118, (38, false)), (12, (36, true)), (36, (6, false)), (51, (12, false)), (75, (18, false)), (99, (27, false)), (115, (3, true)), (27, (33, false)), (11, (34, true)), (28, (4, false)), (64, (16, false)), (5, (17, true)), (32, (8, false)), (2, (7, true)), (34, (28, false)), (9, (29, true)), (62, (26, false)), (8, (25, true)), (73, (19, false)), (6, (20, true)), (26, (5, false)), (85, (22, false)), (97, (43, false)), (14, (42, true)), (18, (0, false)), (0, (1, true)), (87, (21, false)), (105, (30, false)), (10, (31, true)), (43, (10, false)), (3, (9, true)), (45, (39, false)), (49, (13, false)), (4, (14, true)), (56, (41, false)), (13, (40, true))], 109),
  ([(26, false), (15, true)], [(62, (17, false)), (5, (16, true)), (31, (7, false)), (61, (25, false)), (64, (34, false)), (67, (37, false)), (70, (43, false)), (74, (20, false)), (92, (29, false)), (95, (38, false)), (12, (36, true)), (36, (6, false)), (2, (8, true)), (23, (5, false)), (51, (12, false)), (75, (18, false)), (6, (19, true)), (25, (4, false)), (1, (3, true)), (27, (33, false)), (11, (35, true)), (86, (23, false)), (93, (24, false)), (98, (44, false)), (14, (42, true)), (18, (0, false)), (87, (21, false)), (7, (22, true)), (16, (1, false)), (0, (2, true)), (40, (10, false)), (82, (31, false)), (99, (27, false)), (9, (28, true)), (105, (30, false)), (10, (32, true)), (44, (11, false)), (3, (9, true)), (45, (39, false)), (50, (14, false)), (4, (13, true)), (55, (40, false)), (13, (41, true))], 110),
  ([(15, true), (24, true)], [(116, (37, false)), (118, (38, false)), (12, (36, true)), (36, (6, false)), (51, (12, false)), (75, (18, false)), (99, (27, false)), (115, (3, true)), (27, (33, false)), (119, (42, false)), (120, (23, false)), (121, (26, false)), (8, (25, true)), (61, (16, false)), (5, (17, true)), (32, (8, false)), (2, (7, true)), (22, (4, false)), (34, (28, false)), (9, (29, true)), (65, (35, false)), (11, (34, true)), (71, (44, false)), (14, (43, true)), (19, (1, false)), (58, (13, false)), (4, (14, true)), (50, (32, false)), (56, (41, false)), (73, (19, false)), (6, (20, true)), (26, (5, false)), (85, (22, false)), (7, (21, true)), (15, (0, false)), (0, (2, true)), (39, (9, false)), (81, (30, false)), (10, (31, true)), (43, (10, false)), (3, (11, true))], 97)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(25, false), (33, true), (6, true), (36, true)], [(61, (16, false)), (73, (19, false)), (91, (28, false)), (94, (37, false)), (12, (38, true)), (38, (8, false)), (2, (7, true)), (22, (4, false)), (53, (14, false)), (68, (17, false)), (5, (15, true)), (60, (24, false)), (69, (42, false)), (77, (20, false)), (6, (18, true)), (24, (3, false)), (1, (5, true)), (29, (35, false)), (11, (34, true)), (85, (22, false)), (95, (26, false)), (97, (43, false)), (14, (44, true)), (20, (2, false)), (89, (23, false)), (7, (21, true)), (15, (0, false)), (0, (1, true)), (39, (9, false)), (81, (30, false)), (101, (29, false)), (9, (27, true)), (107, (32, false)), (10, (31, true)), (43, (10, false)), (3, (11, true)), (47, (41, false)), (49, (13, false)), (4, (12, true)), (54, (39, false)), (13, (40, true))], 109),
  ([(24, true)], [(119, (42, false)), (122, (15, true)), (30, (6, false)), (63, (33, false)), (66, (36, false)), (123, (25, false)), (8, (26, true)), (62, (17, false)), (74, (20, false)), (92, (29, false)), (95, (38, false)), (12, (37, true)), (37, (7, false)), (2, (8, true)), (23, (5, false)), (52, (13, false)), (67, (16, false)), (76, (19, false)), (6, (18, true)), (24, (3, false)), (1, (4, true)), (28, (34, false)), (11, (35, true)), (86, (23, false)), (98, (44, false)), (14, (43, true)), (19, (1, false)), (88, (22, false)), (7, (21, true)), (15, (0, false)), (0, (2, true)), (39, (9, false)), (81, (30, false)), (100, (28, false)), (9, (27, true)), (106, (31, false)), (10, (32, true)), (44, (11, false)), (3, (10, true)), (46, (40, false)), (50, (14, false)), (4, (12, true)), (54, (39, false)), (13, (41, true))], 110),
  ([(43, false)], [(19, (1, false)), (58, (13, false)), (70, (16, false)), (79, (19, false)), (88, (22, false)), (97, (25, false)), (103, (28, false)), (106, (31, false)), (119, (42, false)), (124, (24, true)), (60, (15, false)), (5, (17, true)), (32, (8, false)), (62, (26, false)), (65, (35, false)), (68, (38, false)), (71, (44, false)), (72, (18, false)), (6, (20, true)), (26, (5, false)), (90, (27, false)), (9, (29, true)), (93, (36, false)), (12, (37, true)), (37, (7, false)), (2, (6, true)), (21, (3, false)), (1, (4, true)), (28, (34, false)), (11, (33, true)), (84, (21, false)), (7, (23, true)), (17, (2, false)), (0, (0, true)), (41, (11, false)), (83, (32, false)), (10, (30, true)), (42, (9, false)), (3, (10, true)), (46, (40, false)), (48, (12, false)), (4, (14, true)), (56, (41, false)), (13, (39, true))], 108),
  ([], [(119, (42, false)), (124, (24, true)), (60, (15, false)), (72, (18, false)), (90, (27, false)), (93, (36, false)), (121, (26, false)), (125, (43, false)), (14, (44, true)), (20, (2, false)), (59, (14, false)), (71, (17, false)), (5, (16, true)), (31, (7, false)), (61, (25, false)), (64, (34, false)), (67, (37, false)), (12, (38, true)), (38, (8, false)), (2, (6, true)), (21, (3, false)), (77, (20, false)), (6, (19, true)), (25, (4, false)), (1, (5, true)), (29, (35, false)), (11, (33, true)), (84, (21, false)), (89, (23, false)), (7, (22, true)), (16, (1, false)), (0, (0, true)), (40, (10, false)), (82, (31, false)), (101, (29, false)), (9, (28, true)), (107, (32, false)), (10, (30, true)), (42, (9, false)), (3, (11, true)), (47, (41, false)), (48, (12, false)), (4, (13, true)), (55, (40, false)), (13, (39, true))], 108)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : check db3 steps3 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27123

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27123 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 7), (0, 14), (1, 2), (1, 6), (1, 11), (2, 5), (2, 9), (2, 12), (3, 7), (3, 10), (3, 13), (4, 10), (4, 12), (4, 13), (4, 14), (5, 8), (5, 11), (5, 12), (5, 14), (6, 8), (6, 12), (6, 14), (7, 10), (7, 11), (7, 14), (8, 9), (8, 12), (8, 14), (9, 12), (9, 14), (10, 14), (11, 13)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27123.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] _ PEqualNP.Outside.L_lib_27123.db0 (PEqualNP.Outside.L_lib_27123.steps0 ++ (PEqualNP.Outside.L_lib_27123.steps1 ++ (PEqualNP.Outside.L_lib_27123.steps2 ++ PEqualNP.Outside.L_lib_27123.steps3))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27123.append_checked _ _ _ PEqualNP.Outside.L_lib_27123.pass0 ?_
  refine PEqualNP.Outside.L_lib_27123.append_checked _ _ _ PEqualNP.Outside.L_lib_27123.pass1 ?_
  refine PEqualNP.Outside.L_lib_27123.append_checked _ _ _ PEqualNP.Outside.L_lib_27123.pass2 ?_
  exact PEqualNP.Outside.L_lib_27123.pass3
