import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27150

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
  [(0, false), (6, false)],
  [(1, false), (7, false)],
  [(2, false), (8, false)],
  [(0, false), (9, false)],
  [(1, false), (10, false)],
  [(2, false), (11, false)],
  [(0, false), (18, false)],
  [(1, false), (19, false)],
  [(2, false), (20, false)],
  [(0, false), (21, false)],
  [(1, false), (22, false)],
  [(2, false), (23, false)],
  [(0, false), (48, false)],
  [(1, false), (49, false)],
  [(2, false), (50, false)],
  [(3, false), (18, false)],
  [(4, false), (19, false)],
  [(5, false), (20, false)],
  [(3, false), (27, false)],
  [(4, false), (28, false)],
  [(5, false), (29, false)],
  [(3, false), (36, false)],
  [(4, false), (37, false)],
  [(5, false), (38, false)],
  [(6, false), (12, false)],
  [(7, false), (13, false)],
  [(8, false), (14, false)],
  [(6, false), (21, false)],
  [(7, false), (22, false)],
  [(8, false), (23, false)],
  [(6, false), (39, false)],
  [(7, false), (40, false)],
  [(8, false), (41, false)],
  [(9, false), (15, false)],
  [(10, false), (16, false)],
  [(11, false), (17, false)],
  [(9, false), (27, false)],
  [(10, false), (28, false)],
  [(11, false), (29, false)],
  [(9, false), (33, false)],
  [(10, false), (34, false)],
  [(11, false), (35, false)],
  [(12, false), (24, false)],
  [(13, false), (25, false)],
  [(14, false), (26, false)],
  [(12, false), (39, false)],
  [(13, false), (40, false)],
  [(14, false), (41, false)],
  [(15, false), (18, false)],
  [(16, false), (19, false)],
  [(17, false), (20, false)],
  [(15, false), (36, false)],
  [(16, false), (37, false)],
  [(17, false), (38, false)],
  [(18, false), (30, false)],
  [(19, false), (31, false)],
  [(20, false), (32, false)],
  [(18, false), (42, false)],
  [(19, false), (43, false)],
  [(20, false), (44, false)],
  [(21, false), (24, false)],
  [(22, false), (25, false)],
  [(23, false), (26, false)],
  [(24, false), (48, false)],
  [(25, false), (49, false)],
  [(26, false), (50, false)],
  [(27, false), (42, false)],
  [(28, false), (43, false)],
  [(29, false), (44, false)],
  [(27, false), (45, false)],
  [(28, false), (46, false)],
  [(29, false), (47, false)],
  [(30, false), (33, false)],
  [(31, false), (34, false)],
  [(32, false), (35, false)],
  [(30, false), (45, false)],
  [(31, false), (46, false)],
  [(32, false), (47, false)],
  [(33, false), (36, false)],
  [(34, false), (37, false)],
  [(35, false), (38, false)],
  [(33, false), (42, false)],
  [(34, false), (43, false)],
  [(35, false), (44, false)],
  [(36, false), (45, false)],
  [(37, false), (46, false)],
  [(38, false), (47, false)],
  [(39, false), (45, false)],
  [(40, false), (46, false)],
  [(41, false), (47, false)],
  [(39, false), (48, false)],
  [(40, false), (49, false)],
  [(41, false), (50, false)]
]

private def steps0 : List Step := [
  ([(37, false), (18, true), (0, true), (30, true), (33, true)], [(39, (4, false)), (69, (16, false)), (96, (34, false)), (11, (35, true)), (58, (11, false)), (91, (32, false)), (10, (31, true)), (72, (19, false)), (6, (20, true)), (25, (2, false)), (0, (1, true)), (18, (7, false)), (21, (10, false)), (3, (9, true)), (27, (22, false)), (30, (49, false)), (34, (5, false)), (1, (3, true)), (35, (27, false)), (38, (36, false)), (50, (15, false)), (5, (17, true))], 67),
  ([(42, false), (30, true), (0, true), (36, true)], [(74, (18, false)), (83, (27, false)), (98, (33, false)), (110, (37, false)), (12, (38, true)), (40, (5, false)), (70, (17, false)), (97, (35, false)), (11, (34, true)), (57, (10, false)), (90, (31, false)), (10, (32, true)), (73, (20, false)), (6, (19, true)), (24, (1, false)), (0, (2, true)), (19, (8, false)), (22, (11, false)), (3, (9, true)), (28, (23, false)), (31, (50, false)), (33, (4, false)), (1, (3, true)), (50, (15, false)), (5, (16, true))], 66),
  ([(2, false), (18, true), (27, true), (42, true), (9, true)], [(19, (8, false)), (22, (11, false)), (3, (10, true)), (21, (1, false)), (25, (20, false)), (6, (19, true)), (28, (23, false)), (31, (50, false)), (33, (4, false)), (51, (16, false)), (54, (28, false)), (9, (29, true)), (37, (5, false)), (1, (3, true)), (38, (36, false)), (57, (34, false)), (72, (31, false)), (75, (43, false)), (14, (44, true))], 85),
  ([(18, true), (9, true), (27, true), (42, true), (0, true)], [(112, (2, false)), (0, (1, true)), (18, (7, false)), (21, (10, false)), (3, (11, true)), (24, (19, false)), (6, (20, true)), (27, (22, false)), (30, (49, false)), (34, (5, false)), (52, (17, false)), (55, (29, false)), (9, (28, true)), (36, (4, false)), (1, (3, true)), (38, (36, false)), (58, (35, false)), (73, (32, false)), (76, (44, false)), (14, (43, true))], 84)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(20, false), (9, true), (27, true), (3, true), (0, true)], [(25, (2, false)), (0, (1, true)), (18, (7, false)), (21, (10, false)), (3, (11, true)), (24, (19, false)), (27, (22, false)), (30, (49, false)), (34, (5, false)), (1, (4, true)), (36, (28, false)), (9, (29, true)), (39, (37, false)), (52, (17, false))], 55),
  ([(11, false), (3, true), (36, true), (27, true), (15, true)], [(22, (2, false)), (52, (17, false)), (5, (16, true)), (51, (10, false)), (55, (29, false)), (9, (28, true)), (36, (4, false)), (1, (5, true)), (34, (20, false)), (40, (38, false)), (12, (37, true)), (58, (35, false)), (66, (19, false)), (6, (18, true)), (23, (0, false)), (0, (1, true)), (18, (7, false)), (27, (22, false)), (30, (49, false))], 69),
  ([(9, true), (36, true), (27, true), (42, true), (0, true)], [(113, (18, true)), (32, (3, false)), (65, (15, false)), (71, (30, false)), (114, (20, false)), (115, (11, false)), (3, (10, true)), (21, (1, false)), (0, (2, true)), (19, (8, false)), (28, (23, false)), (31, (50, false)), (51, (16, false)), (5, (17, true)), (54, (28, false)), (9, (29, true)), (37, (5, false)), (1, (4, true)), (33, (19, false)), (39, (37, false)), (12, (38, true)), (57, (34, false))], 70),
  ([(29, false), (30, true), (0, true), (33, true), (36, true)], [(37, (5, false)), (55, (11, false)), (85, (44, false)), (88, (47, false)), (111, (42, false)), (14, (43, true)), (75, (19, false)), (84, (28, false)), (99, (34, false)), (11, (35, true)), (91, (32, false)), (10, (31, true)), (93, (46, false)), (15, (45, true)), (86, (27, false)), (97, (38, false)), (12, (37, true)), (39, (4, false)), (1, (3, true)), (32, (18, false)), (6, (20, true)), (25, (2, false)), (0, (1, true)), (18, (7, false)), (21, (10, false)), (3, (9, true)), (27, (22, false)), (30, (49, false)), (50, (15, false)), (67, (17, false)), (5, (16, true))], 69)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(45, false), (0, true)], [(86, (27, false)), (92, (30, false)), (101, (36, false)), (104, (39, false)), (111, (42, false)), (116, (9, true)), (50, (15, false)), (56, (33, false)), (117, (29, false)), (9, (28, true)), (36, (4, false)), (54, (10, false)), (84, (43, false)), (14, (44, true)), (76, (20, false)), (87, (46, false)), (100, (35, false)), (11, (34, true)), (90, (31, false)), (10, (32, true)), (94, (47, false)), (96, (37, false)), (12, (38, true)), (40, (5, false)), (1, (3, true)), (32, (18, false)), (6, (19, true)), (24, (1, false)), (0, (2, true)), (19, (8, false)), (22, (11, false)), (28, (23, false)), (31, (50, false)), (66, (16, false)), (5, (17, true))], 70),
  ([(42, true), (34, true), (43, true), (18, true), (27, true), (0, true)], [(14, (44, true)), (76, (20, false)), (6, (19, true)), (24, (1, false)), (0, (2, true)), (19, (8, false)), (22, (11, false)), (28, (23, false)), (31, (50, false)), (33, (4, false)), (66, (16, false)), (72, (31, false)), (85, (29, false)), (9, (28, true)), (54, (10, false)), (3, (9, true)), (50, (15, false)), (5, (17, true)), (56, (33, false)), (11, (35, true)), (70, (38, false)), (87, (46, false)), (91, (32, false)), (10, (30, true)), (92, (45, false)), (15, (47, true))], 100),
  ([(3, false), (29, true), (0, true), (24, true), (39, true)], [(32, (18, false)), (35, (27, false)), (9, (28, true)), (36, (4, false)), (38, (36, false)), (54, (10, false)), (84, (43, false)), (87, (46, false)), (118, (45, false)), (15, (47, true)), (94, (32, false)), (103, (38, false)), (12, (37, true)), (69, (16, false)), (96, (34, false)), (106, (41, false)), (13, (40, true)), (48, (7, false)), (63, (13, false)), (108, (49, false)), (119, (42, true)), (98, (33, false)), (11, (35, true)), (58, (11, false)), (3, (9, true)), (50, (15, false)), (5, (17, true)), (67, (20, false)), (6, (19, true)), (24, (1, false)), (0, (2, true)), (19, (8, false)), (2, (6, true)), (28, (23, false)), (31, (50, false)), (16, (48, true)), (41, (12, false)), (4, (14, true)), (44, (21, false)), (7, (22, true)), (61, (26, false)), (8, (25, true)), (72, (31, false)), (10, (30, true))], 78),
  ([(28, false), (18, true), (0, true), (39, true), (24, true), (3, true)], [(36, (4, false)), (1, (5, true)), (34, (20, false)), (6, (19, true)), (24, (1, false)), (0, (2, true)), (19, (8, false)), (22, (11, false)), (28, (23, false)), (31, (50, false)), (37, (29, false)), (40, (38, false)), (54, (10, false)), (3, (9, true)), (50, (15, false)), (53, (27, false)), (56, (33, false)), (66, (16, false)), (5, (17, true)), (72, (31, false)), (75, (43, false)), (87, (46, false)), (118, (45, false)), (15, (47, true)), (94, (32, false)), (10, (30, true)), (106, (41, false)), (13, (40, true)), (48, (7, false)), (2, (6, true)), (41, (12, false)), (44, (21, false)), (7, (22, true)), (63, (13, false)), (4, (14, true)), (61, (26, false)), (8, (25, true))], 78)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(19, false), (9, true), (42, true), (3, true), (0, true)], [(24, (1, false)), (0, (2, true)), (19, (8, false)), (22, (11, false)), (3, (10, true)), (25, (20, false)), (28, (23, false)), (31, (50, false)), (33, (4, false)), (1, (5, true)), (37, (29, false)), (40, (38, false)), (51, (16, false)), (54, (28, false)), (9, (27, true)), (57, (34, false)), (72, (31, false)), (75, (43, false)), (14, (44, true)), (86, (45, false)), (100, (35, false)), (11, (33, true)), (89, (30, false)), (10, (32, true)), (94, (47, false)), (15, (46, true)), (95, (36, false)), (12, (37, true))], 102),
  ([(18, true), (29, true), (0, true), (39, true), (24, true)], [(118, (45, false)), (120, (3, false)), (121, (28, false)), (9, (27, true)), (53, (9, false)), (83, (42, false)), (122, (19, false)), (6, (20, true)), (25, (2, false)), (0, (1, true)), (18, (7, false)), (21, (10, false)), (3, (11, true)), (27, (22, false)), (30, (49, false)), (34, (5, false)), (1, (4, true)), (39, (37, false)), (52, (17, false)), (58, (35, false)), (73, (32, false)), (76, (44, false)), (14, (43, true)), (99, (34, false)), (11, (33, true)), (89, (30, false)), (10, (31, true)), (93, (46, false)), (15, (47, true)), (95, (36, false)), (12, (38, true))], 103),
  ([(38, false), (9, true), (0, true), (39, true), (24, true), (15, true)], [(40, (5, false)), (70, (17, false)), (5, (16, true)), (51, (10, false)), (3, (11, true)), (22, (2, false)), (0, (1, true)), (18, (7, false)), (24, (19, false)), (27, (22, false)), (30, (49, false)), (55, (29, false)), (58, (35, false)), (69, (37, false)), (103, (47, false)), (118, (45, false)), (15, (46, true)), (87, (28, false)), (9, (27, true)), (35, (3, false)), (1, (4, true)), (83, (42, false)), (93, (31, false)), (105, (40, false)), (13, (41, true)), (49, (8, false)), (2, (6, true)), (41, (12, false)), (44, (21, false)), (7, (23, true)), (64, (14, false)), (4, (13, true)), (60, (25, false)), (8, (26, true))], 79),
  ([(1, false), (38, true), (39, true), (45, true), (30, true), (24, true), (15, true), (9, true)], [(18, (7, false)), (21, (10, false)), (3, (11, true)), (22, (2, false)), (24, (19, false)), (27, (22, false)), (30, (49, false)), (52, (17, false)), (5, (16, true)), (55, (29, false)), (58, (35, false)), (69, (37, false)), (12, (36, true)), (38, (3, false)), (95, (33, false)), (11, (34, true)), (90, (31, false)), (10, (32, true)), (73, (20, false)), (6, (18, true)), (23, (0, false)), (74, (42, false)), (94, (47, false)), (15, (46, true)), (87, (28, false)), (9, (27, true)), (99, (43, false)), (14, (44, true)), (105, (40, false)), (13, (41, true)), (49, (8, false)), (2, (6, true)), (41, (12, false)), (44, (21, false)), (7, (23, true)), (64, (14, false)), (4, (13, true)), (60, (25, false)), (8, (26, true))], 79)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(46, false), (34, true), (38, true), (30, true)], [(87, (28, false)), (93, (31, false)), (10, (32, true)), (73, (20, false)), (91, (35, false)), (11, (33, true)), (56, (9, false)), (94, (47, false)), (95, (36, false)), (12, (37, true)), (39, (4, false)), (69, (16, false)), (98, (42, false))], 102),
  ([(9, true), (30, true), (39, true), (24, true), (0, true), (15, true)], [(118, (45, false)), (124, (38, false)), (125, (1, false)), (0, (2, true)), (19, (8, false)), (22, (11, false)), (3, (10, true)), (25, (20, false)), (28, (23, false)), (31, (50, false)), (51, (16, false)), (5, (17, true)), (54, (28, false)), (57, (34, false)), (126, (46, false)), (15, (47, true)), (88, (29, false)), (9, (27, true)), (35, (3, false)), (83, (42, false)), (94, (32, false)), (10, (31, true)), (72, (19, false)), (6, (18, true)), (106, (41, false)), (13, (40, true)), (48, (7, false)), (2, (6, true)), (41, (12, false)), (44, (21, false)), (7, (22, true)), (63, (13, false)), (4, (14, true)), (61, (26, false)), (8, (25, true))], 78),
  ([(29, true), (39, true), (24, true), (0, true)], [(118, (45, false)), (120, (3, false)), (123, (18, true)), (65, (15, false)), (71, (30, false)), (74, (42, false)), (127, (9, true)), (53, (27, false)), (9, (28, true)), (36, (4, false)), (1, (5, true)), (34, (20, false)), (40, (38, false)), (54, (10, false)), (56, (33, false)), (84, (43, false)), (14, (44, true)), (87, (46, false)), (15, (47, true)), (94, (32, false)), (10, (31, true)), (72, (19, false)), (90, (34, false)), (11, (35, true)), (58, (11, false))], 100),
  ([(30, true), (42, false), (31, true), (0, true), (5, true)], [(10, (32, true)), (73, (20, false)), (74, (18, false)), (6, (19, true)), (24, (1, false)), (0, (2, true)), (19, (8, false)), (22, (11, false)), (28, (23, false)), (31, (50, false)), (33, (4, false)), (1, (3, true)), (35, (27, false)), (38, (36, false)), (66, (16, false)), (75, (43, false)), (91, (35, false)), (94, (47, false)), (98, (33, false)), (11, (34, true)), (57, (10, false)), (3, (9, true)), (50, (15, false)), (5, (17, true)), (70, (38, false)), (12, (37, true))], 96)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(19, false), (15, true), (37, true), (5, true)], [(24, (1, false)), (33, (4, false)), (1, (3, true)), (32, (18, false)), (35, (27, false)), (38, (36, false)), (12, (38, true)), (66, (16, false)), (5, (17, true)), (52, (11, false)), (67, (20, false))], 70),
  ([(1, false), (24, true), (14, true), (8, true)], [(18, (7, false)), (2, (6, true)), (17, (0, false)), (21, (10, false)), (24, (19, false)), (27, (22, false)), (30, (49, false)), (41, (12, false)), (4, (13, true)), (44, (21, false)), (7, (23, true)), (28, (2, false)), (47, (39, false)), (60, (25, false)), (8, (26, true)), (63, (40, false)), (13, (41, true))], 79),
  ([(30, false), (35, true), (37, true), (5, true), (11, true), (20, true)], [(71, (18, false)), (6, (19, true)), (24, (1, false)), (33, (4, false)), (1, (3, true)), (35, (27, false)), (38, (36, false)), (12, (38, true)), (66, (16, false)), (70, (17, false)), (5, (15, true)), (50, (9, false)), (3, (10, true)), (54, (28, false)), (9, (29, true)), (57, (34, false)), (11, (33, true)), (72, (31, false)), (75, (43, false)), (85, (44, false)), (14, (42, true)), (88, (47, false))], 89),
  ([(36, true), (0, true), (39, true), (24, true)], [(118, (45, false)), (128, (29, true)), (37, (5, false)), (55, (11, false)), (85, (44, false)), (88, (47, false)), (15, (46, true)), (87, (28, false)), (93, (31, false)), (102, (37, false)), (12, (38, true)), (70, (17, false)), (97, (35, false)), (105, (40, false)), (13, (41, true)), (49, (8, false)), (64, (14, false)), (109, (50, false)), (131, (1, false)), (0, (2, true)), (25, (20, false)), (28, (23, false)), (132, (30, false)), (10, (32, true)), (111, (42, false)), (14, (43, true)), (75, (19, false)), (6, (18, true)), (32, (3, false)), (1, (4, true)), (65, (15, false)), (5, (16, true)), (51, (10, false)), (3, (9, true)), (53, (27, false)), (56, (33, false)), (11, (34, true))], 99)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(48, false)], [(29, (0, false)), (80, (24, false)), (107, (39, false)), (118, (45, false)), (128, (29, true)), (37, (5, false)), (55, (11, false)), (85, (44, false)), (88, (47, false)), (15, (46, true)), (87, (28, false)), (93, (31, false)), (102, (37, false)), (105, (40, false)), (13, (41, true)), (49, (8, false)), (64, (14, false)), (109, (50, false)), (131, (1, false)), (0, (2, true)), (25, (20, false)), (28, (23, false)), (133, (36, true)), (38, (3, false)), (1, (4, true)), (33, (19, false)), (6, (18, true)), (65, (15, false)), (71, (30, false)), (10, (32, true)), (74, (42, false)), (14, (43, true)), (91, (35, false)), (95, (33, false)), (11, (34, true)), (57, (10, false)), (3, (9, true)), (53, (27, false))], 99),
  ([(34, false), (0, true), (28, true), (42, true), (30, true)], [(57, (10, false)), (90, (31, false)), (10, (32, true)), (73, (20, false)), (91, (35, false)), (94, (47, false)), (96, (37, false)), (99, (43, false)), (14, (44, true)), (85, (29, false)), (9, (27, true)), (35, (3, false)), (53, (9, false)), (3, (11, true)), (22, (2, false)), (0, (1, true)), (18, (7, false)), (24, (19, false)), (6, (18, true)), (27, (22, false)), (30, (49, false)), (52, (17, false)), (65, (15, false)), (5, (16, true)), (86, (45, false)), (15, (46, true)), (105, (40, false)), (134, (48, false)), (16, (50, true)), (82, (26, false)), (109, (41, false)), (13, (39, true)), (47, (6, false)), (2, (8, true)), (43, (14, false)), (46, (23, false)), (7, (21, true)), (62, (12, false)), (4, (13, true)), (60, (25, false)), (8, (24, true))], 77),
  ([(1, false), (12, true), (24, true), (6, true)], [(18, (7, false)), (2, (8, true)), (19, (2, false)), (21, (10, false)), (24, (19, false)), (27, (22, false)), (30, (49, false)), (43, (14, false)), (4, (13, true)), (46, (23, false)), (7, (21, true)), (26, (0, false)), (49, (41, false)), (60, (25, false)), (8, (26, true)), (63, (40, false)), (13, (39, true)), (82, (50, false)), (16, (48, true)), (104, (45, false))], 107),
  ([(39, false), (24, true), (0, true)], [(47, (6, false)), (62, (12, false)), (104, (45, false)), (107, (48, false)), (136, (1, false)), (0, (2, true)), (19, (8, false)), (2, (7, true)), (22, (11, false)), (25, (20, false)), (28, (23, false)), (31, (50, false)), (16, (49, true)), (42, (13, false)), (4, (14, true)), (45, (22, false)), (7, (21, true)), (48, (40, false)), (61, (26, false)), (8, (25, true)), (64, (41, false))], 81)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(24, true), (34, true), (30, true), (0, true), (15, true)], [(118, (45, false)), (134, (48, false)), (137, (39, false)), (127, (9, true)), (53, (27, false)), (56, (33, false)), (11, (35, true)), (58, (11, false)), (91, (32, false)), (10, (31, true)), (72, (19, false)), (93, (46, false)), (15, (47, true)), (88, (29, false)), (9, (28, true)), (36, (4, false)), (54, (10, false)), (84, (43, false)), (97, (38, false)), (100, (44, false)), (14, (42, true)), (74, (18, false)), (6, (20, true)), (25, (2, false)), (0, (1, true)), (18, (7, false)), (27, (22, false)), (30, (49, false)), (16, (50, true)), (34, (5, false)), (1, (3, true)), (38, (36, false)), (12, (37, true)), (67, (17, false)), (5, (16, true))], 69),
  ([(9, false), (34, true), (30, true), (45, true), (28, true)], [(20, (0, false)), (50, (15, false)), (53, (27, false)), (9, (29, true)), (37, (5, false)), (55, (11, false)), (56, (33, false)), (11, (35, true)), (85, (44, false)), (88, (47, false)), (15, (46, true)), (91, (32, false)), (10, (31, true)), (72, (19, false))], 93),
  ([(29, false), (34, true), (15, true), (30, true), (45, true), (9, true)], [(37, (5, false)), (55, (11, false)), (3, (10, true)), (21, (1, false)), (51, (16, false)), (5, (17, true)), (54, (28, false)), (67, (20, false)), (70, (38, false)), (85, (44, false)), (88, (47, false)), (15, (46, true)), (93, (31, false)), (10, (32, true)), (91, (35, false)), (11, (33, true)), (95, (36, false)), (12, (37, true)), (39, (4, false)), (1, (3, true)), (32, (18, false)), (6, (19, true)), (35, (27, false)), (75, (43, false)), (14, (42, true))], 98),
  ([(38, false), (21, true), (0, true), (9, true), (15, true)], [(40, (5, false)), (70, (17, false)), (5, (16, true)), (51, (10, false)), (3, (11, true)), (22, (2, false)), (0, (1, true)), (18, (7, false)), (24, (19, false)), (27, (22, false)), (7, (23, true)), (30, (49, false)), (46, (8, false)), (2, (6, true)), (41, (12, false)), (47, (39, false)), (55, (29, false)), (58, (35, false)), (69, (37, false)), (79, (26, false)), (103, (47, false)), (118, (45, false)), (15, (46, true)), (87, (28, false)), (9, (27, true)), (35, (3, false)), (1, (4, true)), (83, (42, false)), (93, (31, false)), (105, (40, false)), (13, (41, true)), (64, (14, false)), (4, (13, true)), (60, (25, false)), (8, (24, true)), (80, (48, false)), (16, (50, true))], 109)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(18, false), (37, true), (5, true)], [(23, (0, false)), (32, (3, false)), (1, (4, true)), (33, (19, false)), (36, (28, false)), (65, (15, false)), (71, (30, false)), (74, (42, false)), (118, (45, false)), (134, (48, false)), (135, (34, false)), (138, (24, true)), (59, (12, false)), (77, (21, false)), (139, (9, false)), (140, (29, false)), (9, (27, true)), (141, (38, false)), (12, (36, true)), (95, (33, false)), (11, (35, true)), (58, (11, false)), (3, (10, true)), (21, (1, false)), (0, (2, true)), (19, (8, false)), (25, (20, false)), (28, (23, false)), (7, (22, true)), (31, (50, false)), (16, (49, true)), (45, (7, false)), (2, (6, true)), (47, (39, false)), (51, (16, false)), (5, (17, true)), (78, (25, false)), (91, (32, false)), (10, (31, true)), (93, (46, false)), (15, (47, true)), (100, (44, false)), (14, (43, true)), (106, (41, false)), (13, (40, true)), (63, (13, false)), (4, (14, true)), (61, (26, false))], 108),
  ([(45, true), (10, true), (30, true), (34, true), (5, true), (37, true), (46, true)], [(15, (47, true)), (88, (29, false)), (94, (32, false)), (10, (31, true)), (72, (19, false)), (103, (38, false)), (12, (36, true)), (38, (3, false)), (1, (4, true)), (36, (28, false)), (9, (27, true)), (53, (9, false)), (3, (11, true)), (22, (2, false)), (52, (17, false)), (58, (35, false)), (11, (33, true)), (68, (15, false)), (5, (16, true)), (83, (42, false))], 95),
  ([(37, true), (5, true), (30, true), (15, true), (19, true)], [(134, (48, false)), (142, (18, false)), (6, (20, true)), (25, (2, false)), (67, (17, false)), (5, (16, true)), (51, (10, false)), (73, (32, false)), (10, (31, true)), (76, (44, false)), (90, (34, false)), (93, (46, false)), (143, (45, true)), (86, (27, false)), (101, (36, false)), (12, (38, true)), (97, (35, false)), (11, (33, true)), (56, (9, false)), (3, (11, true)), (55, (29, false)), (9, (28, true)), (36, (4, false)), (1, (3, true)), (84, (43, false)), (14, (42, true))], 98),
  ([(5, true), (19, true), (15, true), (30, true)], [(134, (48, false)), (144, (37, true)), (39, (4, false)), (1, (3, true)), (32, (18, false)), (6, (20, true)), (25, (2, false)), (35, (27, false)), (38, (36, false)), (67, (17, false)), (5, (16, true)), (51, (10, false))], 69)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(2, false), (41, true), (21, true)], [(19, (8, false)), (22, (11, false)), (25, (20, false)), (28, (23, false)), (7, (22, true)), (27, (1, false)), (31, (50, false)), (45, (7, false)), (2, (6, true)), (17, (0, false)), (41, (12, false)), (47, (39, false)), (13, (40, true)), (63, (13, false)), (4, (14, true)), (61, (26, false)), (78, (25, false)), (8, (24, true)), (80, (48, false)), (16, (49, true)), (105, (46, false))], 108),
  ([(47, false), (9, true), (15, true), (30, true), (0, true)], [(88, (29, false)), (94, (32, false)), (10, (31, true)), (72, (19, false)), (90, (34, false)), (93, (46, false)), (103, (38, false)), (106, (41, false)), (118, (45, false)), (134, (48, false)), (138, (24, true)), (59, (12, false)), (77, (21, false)), (145, (5, true)), (34, (20, false)), (6, (18, true)), (32, (3, false)), (74, (42, false)), (146, (2, false)), (0, (1, true)), (18, (7, false)), (21, (10, false)), (3, (11, true)), (27, (22, false)), (7, (23, true)), (30, (49, false)), (16, (50, true)), (46, (8, false)), (2, (6, true)), (47, (39, false)), (13, (40, true)), (52, (17, false)), (5, (16, true)), (58, (35, false)), (11, (33, true)), (63, (13, false)), (4, (14, true)), (61, (26, false)), (69, (37, false)), (12, (36, true))], 95),
  ([(46, false), (0, true), (42, true), (30, true), (38, true)], [(87, (28, false)), (93, (31, false)), (10, (32, true)), (73, (20, false)), (91, (35, false)), (94, (47, false)), (102, (37, false)), (12, (36, true)), (38, (3, false)), (68, (15, false)), (95, (33, false)), (11, (34, true)), (57, (10, false)), (99, (43, false)), (14, (44, true)), (85, (29, false)), (9, (27, true)), (53, (9, false)), (3, (11, true)), (22, (2, false)), (0, (1, true)), (18, (7, false)), (24, (19, false)), (6, (18, true)), (27, (22, false)), (30, (49, false)), (52, (17, false)), (5, (16, true)), (86, (45, false)), (105, (40, false)), (134, (48, false)), (16, (50, true)), (82, (26, false)), (109, (41, false)), (13, (39, true)), (47, (6, false)), (2, (8, true)), (43, (14, false)), (46, (23, false)), (7, (21, true)), (62, (12, false)), (4, (13, true)), (60, (25, false)), (8, (24, true))], 77),
  ([(19, true), (15, true), (30, true)], [(134, (48, false)), (145, (5, true)), (34, (20, false)), (6, (18, true)), (23, (0, false)), (32, (3, false)), (37, (29, false)), (40, (38, false)), (74, (42, false)), (118, (45, false)), (148, (46, false)), (15, (47, true)), (94, (32, false)), (10, (31, true)), (90, (34, false)), (106, (41, false)), (138, (24, true)), (59, (12, false)), (77, (21, false)), (146, (2, false)), (0, (1, true)), (18, (7, false)), (21, (10, false)), (27, (22, false)), (7, (23, true)), (30, (49, false)), (16, (50, true)), (46, (8, false)), (2, (6, true)), (47, (39, false)), (13, (40, true)), (63, (13, false)), (4, (14, true)), (61, (26, false)), (147, (9, true)), (53, (27, false)), (9, (28, true)), (36, (4, false)), (56, (33, false)), (11, (35, true)), (58, (11, false)), (84, (43, false)), (14, (44, true))], 100)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(46, false), (15, true), (30, true)], [(87, (28, false)), (93, (31, false)), (10, (32, true)), (73, (20, false)), (91, (35, false)), (94, (47, false)), (102, (37, false)), (105, (40, false)), (134, (48, false)), (149, (19, true)), (24, (1, false)), (33, (4, false)), (66, (16, false)), (5, (17, true)), (52, (11, false)), (70, (38, false)), (12, (36, true)), (38, (3, false)), (1, (5, true)), (37, (29, false)), (9, (27, true)), (53, (9, false)), (3, (10, true)), (57, (34, false)), (11, (33, true)), (75, (43, false)), (83, (42, false)), (14, (44, true)), (86, (45, false))], 95),
  ([(15, true), (30, true)], [(134, (48, false)), (149, (19, true)), (24, (1, false)), (33, (4, false)), (66, (16, false)), (5, (17, true)), (52, (11, false)), (67, (20, false)), (70, (38, false)), (72, (31, false)), (10, (32, true)), (75, (43, false)), (91, (35, false)), (94, (47, false)), (150, (46, false)), (15, (45, true)), (86, (27, false)), (101, (36, false)), (12, (37, true)), (96, (34, false)), (11, (33, true)), (56, (9, false)), (3, (10, true)), (54, (28, false)), (9, (29, true)), (37, (5, false)), (1, (3, true)), (32, (18, false)), (85, (44, false)), (14, (42, true))], 98),
  ([(19, false), (44, true), (34, true), (30, true)], [(24, (1, false)), (33, (4, false)), (66, (16, false)), (72, (31, false)), (10, (32, true)), (73, (20, false)), (75, (43, false)), (14, (42, true)), (74, (18, false)), (83, (27, false)), (91, (35, false)), (11, (33, true)), (56, (9, false)), (94, (47, false)), (95, (36, false))], 98),
  ([(40, false), (12, true), (6, true)], [(48, (7, false)), (2, (8, true)), (19, (2, false)), (43, (14, false)), (4, (13, true)), (46, (23, false)), (49, (41, false)), (60, (25, false))], 63)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(12, true), (6, true), (39, true)], [(134, (48, false)), (153, (40, false)), (13, (41, true)), (49, (8, false)), (2, (7, true)), (18, (1, false)), (42, (13, false)), (4, (14, true)), (45, (22, false)), (61, (26, false))], 64),
  ([(7, false), (24, true), (39, true), (21, true)], [(18, (1, false)), (42, (13, false)), (45, (22, false)), (7, (23, true)), (28, (2, false)), (0, (0, true)), (17, (6, false)), (20, (9, false)), (23, (18, false)), (29, (48, false)), (46, (8, false)), (48, (40, false)), (13, (41, true)), (64, (14, false)), (4, (12, true)), (79, (26, false)), (8, (25, true)), (81, (49, false)), (16, (50, true)), (106, (47, false))], 109),
  ([(45, false)], [(86, (27, false)), (92, (30, false)), (101, (36, false)), (104, (39, false)), (118, (0, true)), (17, (6, false)), (20, (9, false)), (23, (18, false)), (26, (21, false)), (29, (48, false)), (151, (15, true)), (154, (12, true)), (59, (24, false)), (155, (7, false)), (2, (8, true)), (19, (2, false)), (43, (14, false)), (46, (23, false)), (7, (22, true)), (27, (1, false)), (49, (41, false)), (13, (40, true)), (63, (13, false)), (78, (25, false)), (8, (26, true)), (82, (50, false)), (16, (49, true)), (105, (46, false))], 108),
  ([(8, false), (39, true), (26, true), (29, true), (13, true)], [(19, (2, false)), (43, (14, false)), (4, (12, true)), (41, (6, false)), (46, (23, false)), (49, (41, false)), (13, (40, true)), (48, (7, false)), (59, (24, false)), (8, (25, true)), (78, (22, false)), (7, (21, true)), (26, (0, false)), (0, (1, true)), (21, (10, false)), (24, (19, false)), (30, (49, false)), (105, (46, false)), (118, (45, false)), (15, (47, true)), (94, (32, false)), (103, (38, false)), (120, (3, false)), (123, (18, true)), (65, (15, false)), (71, (30, false)), (10, (31, true)), (74, (42, false)), (90, (34, false)), (125, (9, true)), (53, (27, false)), (9, (28, true)), (36, (4, false)), (1, (5, true)), (34, (20, false)), (56, (33, false)), (11, (35, true)), (58, (11, false)), (84, (43, false)), (14, (44, true))], 100)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([(30, true), (0, true), (38, true), (19, true)], [(118, (45, false)), (134, (48, false)), (149, (15, true)), (50, (9, false)), (65, (18, false)), (6, (20, true)), (25, (2, false)), (0, (1, true)), (18, (7, false)), (21, (10, false)), (3, (11, true)), (27, (22, false)), (30, (49, false)), (16, (50, true)), (34, (5, false)), (52, (17, false)), (55, (29, false)), (58, (35, false)), (68, (36, false)), (12, (37, true)), (39, (4, false)), (1, (3, true)), (35, (27, false)), (9, (28, true)), (69, (16, false)), (73, (32, false)), (10, (31, true)), (76, (44, false)), (82, (26, false)), (84, (43, false)), (14, (42, true)), (87, (46, false)), (15, (47, true)), (90, (34, false)), (11, (33, true))], 98),
  ([(15, false), (33, true), (38, true), (10, true)], [(50, (9, false)), (3, (11, true)), (22, (2, false)), (52, (17, false)), (55, (29, false)), (58, (35, false)), (11, (34, true)), (65, (18, false)), (68, (36, false)), (12, (37, true)), (39, (4, false)), (69, (16, false)), (90, (31, false))], 96),
  ([(0, true), (29, true), (38, true), (2, true)], [(0, (1, true)), (18, (7, false)), (21, (10, false)), (24, (19, false)), (27, (22, false)), (30, (49, false)), (118, (45, false)), (134, (48, false)), (16, (50, true)), (82, (26, false)), (109, (41, false)), (158, (30, true)), (71, (18, false)), (6, (20, true)), (34, (5, false)), (67, (17, false)), (73, (32, false)), (76, (44, false)), (89, (33, false)), (159, (15, false)), (5, (16, true)), (69, (37, false)), (12, (36, true)), (38, (3, false)), (1, (4, true)), (36, (28, false)), (9, (27, true)), (53, (9, false)), (3, (11, true)), (58, (35, false)), (11, (34, true)), (83, (42, false)), (14, (43, true)), (90, (31, false))], 99),
  ([(40, false)], [(48, (7, false)), (63, (13, false)), (105, (46, false)), (108, (49, false)), (134, (48, false)), (16, (50, true)), (31, (2, false)), (82, (26, false)), (109, (41, false)), (156, (45, false)), (15, (47, true)), (88, (29, false)), (94, (32, false)), (103, (38, false)), (160, (0, true)), (17, (6, false)), (2, (8, true)), (20, (9, false)), (23, (18, false)), (26, (21, false)), (43, (14, false)), (4, (12, true)), (46, (23, false)), (7, (22, true)), (27, (1, false)), (59, (24, false)), (8, (25, true)), (62, (39, false))], 78)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : prefixOK db12 steps12 = true := by decide +kernel

private def db13 : List Clause := extend db12 steps12

private def steps13 : List Step := [
  ([(35, false), (42, true), (15, true), (18, true), (9, true)], [(58, (11, false)), (3, (10, true)), (21, (1, false)), (51, (16, false)), (5, (17, true)), (54, (28, false)), (57, (34, false)), (67, (20, false)), (6, (19, true)), (33, (4, false)), (70, (38, false)), (72, (31, false)), (75, (43, false)), (14, (44, true)), (85, (29, false)), (9, (27, true)), (35, (3, false)), (1, (5, true)), (86, (45, false)), (91, (32, false)), (10, (30, true)), (89, (33, false))], 100),
  ([(42, true), (15, true), (18, true), (9, true)], [(134, (48, false)), (151, (30, true)), (89, (33, false)), (92, (45, false)), (161, (40, false)), (162, (35, false)), (11, (34, true)), (57, (10, false)), (3, (11, true)), (22, (2, false)), (52, (17, false)), (5, (16, true)), (55, (29, false)), (66, (19, false)), (6, (20, true)), (34, (5, false)), (69, (37, false)), (73, (32, false)), (76, (44, false)), (14, (43, true)), (84, (28, false)), (9, (27, true)), (35, (3, false)), (1, (4, true)), (90, (31, false))], 99),
  ([(34, false), (15, true), (18, true), (38, true), (9, true)], [(57, (10, false)), (3, (11, true)), (22, (2, false)), (52, (17, false)), (5, (16, true)), (55, (29, false)), (58, (35, false)), (66, (19, false)), (6, (20, true)), (34, (5, false)), (69, (37, false)), (12, (36, true)), (38, (3, false)), (1, (4, true)), (36, (28, false)), (9, (27, true)), (73, (32, false)), (76, (44, false)), (83, (42, false)), (14, (43, true)), (86, (45, false)), (90, (31, false)), (10, (30, true)), (89, (33, false))], 99),
  ([(15, true), (38, true), (9, true), (18, true)], [(134, (48, false)), (151, (30, true)), (89, (33, false)), (92, (45, false)), (161, (40, false)), (163, (42, true)), (83, (27, false)), (164, (34, false)), (11, (35, true)), (58, (11, false)), (3, (10, true)), (21, (1, false)), (51, (16, false)), (5, (17, true)), (54, (28, false)), (9, (29, true)), (37, (5, false)), (67, (20, false)), (6, (19, true)), (33, (4, false)), (1, (3, true)), (38, (36, false)), (12, (37, true)), (72, (31, false)), (75, (43, false)), (85, (44, false)), (88, (47, false)), (15, (46, true)), (91, (32, false))], 102)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass13 : prefixOK db13 steps13 = true := by decide +kernel

private def db14 : List Clause := extend db13 steps13

private def steps14 : List Step := [
  ([(19, false), (38, true), (15, false)], [(24, (1, false)), (33, (4, false)), (50, (9, false)), (65, (18, false)), (66, (16, false)), (68, (36, false)), (12, (37, true)), (72, (31, false)), (75, (43, false)), (96, (34, false)), (102, (46, false)), (134, (48, false)), (156, (45, false)), (15, (47, true)), (88, (29, false)), (94, (32, false)), (10, (30, true)), (89, (33, false)), (11, (35, true)), (58, (11, false)), (3, (10, true)), (54, (28, false)), (9, (27, true)), (35, (3, false)), (1, (5, true)), (34, (20, false)), (83, (42, false)), (14, (44, true))], 100),
  ([(38, true), (18, true), (9, true)], [(134, (48, false)), (156, (45, false)), (161, (40, false)), (165, (15, true)), (68, (36, false)), (12, (37, true)), (39, (4, false)), (69, (16, false)), (96, (34, false)), (102, (46, false)), (15, (47, true)), (88, (29, false)), (94, (32, false)), (106, (41, false)), (13, (39, true)), (47, (6, false)), (62, (12, false)), (166, (19, false)), (6, (20, true)), (25, (2, false)), (34, (5, false)), (1, (3, true)), (35, (27, false)), (9, (28, true)), (54, (10, false)), (3, (11, true)), (52, (17, false)), (58, (35, false)), (11, (33, true)), (76, (44, false)), (84, (43, false)), (14, (42, true)), (89, (30, false)), (10, (31, true))], 98),
  ([(33, false), (28, true), (5, true), (18, true), (31, true)], [(56, (9, false)), (89, (30, false)), (10, (32, true)), (73, (20, false)), (6, (19, true)), (24, (1, false)), (33, (4, false)), (1, (3, true)), (35, (27, false)), (9, (29, true)), (38, (36, false)), (55, (11, false)), (3, (10, true)), (51, (16, false)), (57, (34, false)), (75, (43, false)), (85, (44, false)), (14, (42, true)), (88, (47, false)), (91, (35, false))], 98),
  ([(0, false)], [(17, (6, false)), (20, (9, false)), (23, (18, false)), (26, (21, false)), (29, (48, false)), (156, (45, false)), (161, (40, false)), (167, (38, true)), (40, (5, false)), (70, (17, false)), (97, (35, false)), (103, (47, false)), (15, (46, true)), (87, (28, false)), (93, (31, false)), (102, (37, false)), (168, (33, false)), (11, (34, true)), (57, (10, false)), (3, (11, true)), (22, (2, false)), (55, (29, false)), (9, (27, true)), (35, (3, false)), (1, (4, true)), (33, (19, false)), (6, (20, true)), (73, (32, false)), (10, (30, true)), (76, (44, false)), (83, (42, false)), (14, (43, true))], 99)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass14 : prefixOK db14 steps14 = true := by decide +kernel

private def db15 : List Clause := extend db14 steps14

private def steps15 : List Step := [
  ([(18, true), (9, true), (33, true), (19, true), (42, true)], [(6, (20, true)), (25, (2, false)), (34, (5, false)), (67, (17, false)), (73, (32, false)), (76, (44, false)), (14, (43, true)), (84, (28, false)), (99, (34, false)), (11, (35, true)), (58, (11, false)), (3, (10, true)), (21, (1, false)), (0, (0, true)), (17, (6, false)), (26, (21, false)), (29, (48, false)), (51, (16, false)), (5, (15, true)), (68, (36, false)), (97, (38, false)), (12, (37, true)), (39, (4, false)), (1, (3, true)), (35, (27, false)), (9, (29, true)), (88, (47, false)), (102, (46, false)), (15, (45, true)), (92, (30, false)), (10, (31, true)), (104, (39, false)), (154, (12, true)), (59, (24, false)), (155, (7, false)), (2, (8, true)), (43, (14, false)), (46, (23, false)), (7, (22, true)), (49, (41, false)), (13, (40, true)), (63, (13, false)), (78, (25, false)), (8, (26, true)), (82, (50, false)), (16, (49, true))], 108),
  ([(18, false)], [(23, (0, false)), (32, (3, false)), (65, (15, false)), (71, (30, false)), (74, (42, false)), (118, (45, false)), (134, (48, false)), (149, (19, true)), (24, (1, false)), (0, (2, true)), (19, (8, false)), (22, (11, false)), (25, (20, false)), (28, (23, false)), (31, (50, false)), (16, (49, true)), (33, (4, false)), (1, (5, true)), (37, (29, false)), (40, (38, false)), (66, (16, false)), (5, (17, true)), (72, (31, false)), (10, (32, true)), (75, (43, false)), (14, (44, true)), (81, (25, false)), (91, (35, false)), (94, (47, false)), (15, (46, true)), (87, (28, false)), (9, (27, true)), (53, (9, false)), (3, (10, true)), (57, (34, false)), (11, (33, true)), (95, (36, false)), (12, (37, true))], 102),
  ([(1, false)], [(18, (7, false)), (21, (10, false)), (24, (19, false)), (27, (22, false)), (30, (49, false)), (134, (48, false)), (16, (50, true)), (31, (2, false)), (82, (26, false)), (109, (41, false)), (156, (45, false)), (161, (40, false)), (13, (39, true)), (47, (6, false)), (2, (8, true)), (43, (14, false)), (46, (23, false)), (7, (21, true)), (26, (0, false)), (62, (12, false)), (4, (13, true)), (60, (25, false)), (8, (24, true))], 77),
  ([(38, false)], [(40, (5, false)), (70, (17, false)), (97, (35, false)), (103, (47, false)), (134, (48, false)), (156, (45, false)), (15, (46, true)), (87, (28, false)), (93, (31, false)), (102, (37, false)), (105, (40, false)), (142, (18, false)), (168, (33, false)), (11, (34, true)), (57, (10, false)), (99, (43, false)), (169, (0, false)), (172, (1, false)), (0, (2, true)), (19, (8, false)), (22, (11, false)), (3, (9, true)), (25, (20, false)), (6, (19, true)), (28, (23, false)), (31, (50, false)), (16, (49, true)), (33, (4, false)), (1, (3, true)), (35, (27, false)), (9, (29, true)), (38, (36, false)), (50, (15, false)), (5, (16, true))], 66)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass15 : prefixOK db15 steps15 = true := by decide +kernel

private def db16 : List Clause := extend db15 steps15

private def steps16 : List Step := [
  ([(29, false)], [(37, (5, false)), (55, (11, false)), (85, (44, false)), (88, (47, false)), (134, (48, false)), (156, (45, false)), (15, (46, true)), (87, (28, false)), (93, (31, false)), (102, (37, false)), (105, (40, false)), (142, (18, false)), (168, (33, false)), (169, (0, false)), (172, (1, false)), (0, (2, true)), (19, (8, false)), (25, (20, false)), (6, (19, true)), (28, (23, false)), (31, (50, false)), (16, (49, true)), (33, (4, false)), (1, (3, true)), (35, (27, false)), (38, (36, false)), (12, (38, true)), (66, (16, false)), (70, (17, false)), (5, (15, true)), (50, (9, false)), (3, (10, true)), (57, (34, false)), (11, (35, true)), (75, (43, false)), (14, (42, true)), (81, (25, false)), (91, (32, false)), (10, (30, true))], 97),
  ([], [(134, (48, false)), (156, (45, false)), (161, (40, false)), (169, (0, false)), (171, (18, false)), (172, (1, false)), (0, (2, true)), (19, (8, false)), (22, (11, false)), (25, (20, false)), (6, (19, true)), (28, (23, false)), (31, (50, false)), (16, (49, true)), (33, (4, false)), (66, (16, false)), (72, (31, false)), (75, (43, false)), (81, (25, false)), (173, (38, false)), (166, (15, false)), (5, (17, true)), (151, (30, true)), (89, (33, false)), (165, (9, true)), (53, (27, false)), (174, (29, false)), (9, (28, true)), (54, (10, false)), (87, (46, false)), (15, (47, true)), (94, (32, false)), (106, (41, false)), (13, (39, true)), (47, (6, false)), (2, (7, true)), (42, (13, false)), (45, (22, false)), (7, (21, true)), (62, (12, false)), (4, (14, true)), (61, (26, false)), (8, (24, true))], 77)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass16 : check db16 steps16 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27150

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27150 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 3), (0, 6), (0, 7), (0, 16), (1, 6), (1, 9), (1, 12), (2, 4), (2, 7), (2, 13), (3, 5), (3, 9), (3, 11), (4, 8), (4, 13), (5, 6), (5, 12), (6, 10), (6, 14), (7, 8), (8, 16), (9, 14), (9, 15), (10, 11), (10, 15), (11, 12), (11, 14), (12, 15), (13, 15), (13, 16)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27150.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] _ PEqualNP.Outside.L_lib_27150.db0 (PEqualNP.Outside.L_lib_27150.steps0 ++ (PEqualNP.Outside.L_lib_27150.steps1 ++ (PEqualNP.Outside.L_lib_27150.steps2 ++ (PEqualNP.Outside.L_lib_27150.steps3 ++ (PEqualNP.Outside.L_lib_27150.steps4 ++ (PEqualNP.Outside.L_lib_27150.steps5 ++ (PEqualNP.Outside.L_lib_27150.steps6 ++ (PEqualNP.Outside.L_lib_27150.steps7 ++ (PEqualNP.Outside.L_lib_27150.steps8 ++ (PEqualNP.Outside.L_lib_27150.steps9 ++ (PEqualNP.Outside.L_lib_27150.steps10 ++ (PEqualNP.Outside.L_lib_27150.steps11 ++ (PEqualNP.Outside.L_lib_27150.steps12 ++ (PEqualNP.Outside.L_lib_27150.steps13 ++ (PEqualNP.Outside.L_lib_27150.steps14 ++ (PEqualNP.Outside.L_lib_27150.steps15 ++ PEqualNP.Outside.L_lib_27150.steps16)))))))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass0 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass1 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass2 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass3 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass4 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass5 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass6 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass7 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass8 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass9 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass10 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass11 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass12 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass13 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass14 ?_
  refine PEqualNP.Outside.L_lib_27150.append_checked _ _ _ PEqualNP.Outside.L_lib_27150.pass15 ?_
  exact PEqualNP.Outside.L_lib_27150.pass16
