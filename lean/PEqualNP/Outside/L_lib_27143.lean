import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27143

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
  [(0, false), (33, false)],
  [(1, false), (34, false)],
  [(2, false), (35, false)],
  [(0, false), (39, false)],
  [(1, false), (40, false)],
  [(2, false), (41, false)],
  [(0, false), (45, false)],
  [(1, false), (46, false)],
  [(2, false), (47, false)],
  [(3, false), (12, false)],
  [(4, false), (13, false)],
  [(5, false), (14, false)],
  [(3, false), (30, false)],
  [(4, false), (31, false)],
  [(5, false), (32, false)],
  [(3, false), (36, false)],
  [(4, false), (37, false)],
  [(5, false), (38, false)],
  [(3, false), (48, false)],
  [(4, false), (49, false)],
  [(5, false), (50, false)],
  [(6, false), (12, false)],
  [(7, false), (13, false)],
  [(8, false), (14, false)],
  [(6, false), (24, false)],
  [(7, false), (25, false)],
  [(8, false), (26, false)],
  [(6, false), (30, false)],
  [(7, false), (31, false)],
  [(8, false), (32, false)],
  [(9, false), (15, false)],
  [(10, false), (16, false)],
  [(11, false), (17, false)],
  [(9, false), (24, false)],
  [(10, false), (25, false)],
  [(11, false), (26, false)],
  [(9, false), (39, false)],
  [(10, false), (40, false)],
  [(11, false), (41, false)],
  [(12, false), (21, false)],
  [(13, false), (22, false)],
  [(14, false), (23, false)],
  [(12, false), (27, false)],
  [(13, false), (28, false)],
  [(14, false), (29, false)],
  [(15, false), (24, false)],
  [(16, false), (25, false)],
  [(17, false), (26, false)],
  [(15, false), (33, false)],
  [(16, false), (34, false)],
  [(17, false), (35, false)],
  [(15, false), (45, false)],
  [(16, false), (46, false)],
  [(17, false), (47, false)],
  [(18, false), (21, false)],
  [(19, false), (22, false)],
  [(20, false), (23, false)],
  [(18, false), (27, false)],
  [(19, false), (28, false)],
  [(20, false), (29, false)],
  [(18, false), (30, false)],
  [(19, false), (31, false)],
  [(20, false), (32, false)],
  [(18, false), (48, false)],
  [(19, false), (49, false)],
  [(20, false), (50, false)],
  [(21, false), (36, false)],
  [(22, false), (37, false)],
  [(23, false), (38, false)],
  [(21, false), (42, false)],
  [(22, false), (43, false)],
  [(23, false), (44, false)],
  [(24, false), (27, false)],
  [(25, false), (28, false)],
  [(26, false), (29, false)],
  [(24, false), (36, false)],
  [(25, false), (37, false)],
  [(26, false), (38, false)],
  [(24, false), (48, false)],
  [(25, false), (49, false)],
  [(26, false), (50, false)],
  [(30, false), (42, false)],
  [(31, false), (43, false)],
  [(32, false), (44, false)],
  [(33, false), (45, false)],
  [(34, false), (46, false)],
  [(35, false), (47, false)],
  [(39, false), (42, false)],
  [(40, false), (43, false)],
  [(41, false), (44, false)]
]

private def steps0 : List Step := [
  ([(31, false), (28, true), (21, true), (18, true), (3, true)], [(30, (4, false)), (1, (5, true)), (28, (14, false)), (31, (32, false)), (34, (38, false)), (37, (50, false)), (45, (7, false)), (78, (19, false)), (6, (20, true)), (73, (23, false)), (7, (22, true)), (57, (13, false)), (4, (12, true)), (38, (6, false)), (2, (8, true)), (43, (26, false)), (59, (27, false)), (9, (29, true))], 76),
  ([(25, false), (21, true), (18, true), (3, true), (30, true)], [(42, (7, false)), (51, (10, false)), (63, (16, false)), (90, (28, false)), (93, (37, false)), (96, (49, false)), (107, (31, false)), (10, (32, true)), (31, (5, false)), (1, (4, true)), (27, (13, false)), (46, (8, false)), (2, (6, true)), (38, (12, false)), (4, (14, true)), (41, (24, false)), (58, (23, false)), (7, (22, true)), (61, (29, false)), (9, (27, true)), (72, (19, false)), (6, (20, true))], 79),
  ([(14, false), (30, true), (18, true), (21, true), (3, true)], [(28, (5, false)), (1, (4, true)), (27, (13, false)), (30, (31, false)), (10, (32, true)), (33, (37, false)), (36, (49, false)), (40, (8, false)), (58, (23, false)), (7, (22, true)), (61, (29, false)), (72, (19, false)), (6, (20, true))], 79),
  ([(20, false), (8, true), (14, true), (30, true), (21, true)], [(73, (23, false)), (7, (22, true)), (57, (13, false)), (4, (12, true)), (26, (3, false)), (38, (6, false)), (2, (7, true)), (42, (25, false)), (45, (31, false)), (10, (32, true)), (31, (5, false)), (1, (4, true)), (33, (37, false)), (36, (49, false)), (59, (27, false)), (72, (19, false)), (76, (29, false)), (9, (28, true))], 79)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(42, false), (3, true), (18, true), (24, true)], [(86, (21, false)), (98, (30, false)), (104, (39, false)), (108, (25, false)), (8, (26, true)), (43, (8, false)), (52, (11, false)), (64, (17, false)), (91, (29, false)), (94, (38, false)), (97, (50, false)), (109, (14, false)), (110, (20, false)), (6, (19, true)), (72, (22, false)), (7, (23, true)), (75, (28, false)), (9, (27, true)), (59, (12, false)), (4, (13, true)), (27, (4, false)), (1, (5, true)), (31, (32, false)), (10, (31, true)), (39, (7, false)), (2, (6, true))], 78),
  ([(30, true), (21, true), (28, true), (3, true), (24, true), (18, true), (14, true), (31, true)], [(10, (32, true)), (31, (5, false)), (1, (4, true)), (27, (13, false)), (4, (12, true)), (33, (37, false)), (36, (49, false)), (38, (6, false)), (46, (8, false)), (2, (7, true)), (42, (25, false)), (8, (26, true)), (52, (11, false)), (59, (27, false)), (9, (29, true)), (64, (17, false)), (76, (20, false)), (6, (19, true)), (72, (22, false)), (7, (23, true)), (85, (38, false)), (12, (36, true)), (88, (44, false))], 91),
  ([(32, false), (6, true), (24, true), (14, true), (28, true), (3, true)], [(31, (5, false)), (1, (4, true)), (27, (13, false)), (4, (12, true)), (30, (31, false)), (33, (37, false)), (36, (49, false)), (46, (8, false)), (2, (7, true)), (42, (25, false)), (8, (26, true)), (52, (11, false)), (56, (21, false)), (59, (27, false)), (9, (29, true)), (64, (17, false)), (76, (20, false))], 91),
  ([(26, false), (6, true), (28, true), (14, true)], [(43, (8, false)), (2, (7, true)), (39, (13, false)), (4, (12, true)), (26, (3, false)), (42, (25, false)), (45, (31, false)), (52, (11, false)), (56, (21, false)), (59, (27, false)), (9, (29, true)), (64, (17, false)), (76, (20, false))], 91)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(34, false), (47, true), (2, true)], [(18, (1, false)), (0, (0, true)), (17, (33, false)), (20, (39, false)), (23, (45, false)), (15, (46, true)), (66, (16, false))], 102),
  ([(9, false), (40, true), (16, true)], [(47, (15, false)), (5, (17, true)), (49, (11, false)), (50, (24, false)), (53, (39, false)), (13, (41, true)), (22, (2, false)), (64, (26, false)), (8, (25, true)), (42, (7, false)), (51, (10, false)), (67, (35, false)), (70, (47, false)), (90, (28, false)), (93, (37, false)), (96, (49, false)), (106, (44, false)), (115, (34, false)), (11, (33, true)), (17, (0, false)), (0, (1, true)), (24, (46, false)), (15, (45, true))], 101),
  ([(1, false), (45, true), (33, true)], [(18, (34, false)), (11, (35, true)), (19, (2, false)), (21, (40, false)), (24, (46, false)), (15, (47, true)), (67, (17, false))], 103),
  ([(21, true), (28, true), (24, true), (14, true), (3, true), (18, true), (31, true), (22, true)], [(7, (23, true)), (73, (20, false)), (6, (19, true)), (81, (49, false)), (85, (38, false)), (88, (44, false)), (111, (42, false)), (14, (43, true)), (105, (40, false)), (112, (30, true)), (44, (6, false)), (113, (32, false)), (114, (26, false)), (8, (25, true)), (42, (7, false)), (2, (8, true)), (51, (10, false)), (63, (16, false)), (93, (37, false)), (12, (36, true)), (116, (9, false)), (3, (11, true)), (49, (17, false)), (5, (15, true)), (55, (41, false)), (13, (39, true)), (20, (0, false)), (65, (33, false)), (68, (45, false)), (117, (1, false)), (0, (2, true)), (19, (35, false)), (11, (34, true)), (25, (47, false)), (15, (46, true))], 102)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(19, false), (14, true), (24, true), (3, true), (18, true)], [(72, (22, false)), (75, (28, false)), (78, (31, false)), (81, (49, false)), (111, (42, false)), (118, (21, true)), (56, (12, false)), (4, (13, true)), (27, (4, false)), (1, (5, true)), (31, (32, false)), (10, (30, true)), (34, (38, false)), (37, (50, false)), (16, (48, true)), (39, (7, false)), (44, (6, false)), (2, (8, true)), (43, (26, false)), (8, (25, true)), (51, (10, false)), (63, (16, false)), (83, (36, false)), (12, (37, true))], 93),
  ([(25, false), (23, true), (3, true), (14, true), (29, true)], [(42, (7, false)), (51, (10, false)), (63, (16, false)), (90, (28, false)), (9, (27, true)), (59, (12, false)), (4, (13, true)), (27, (4, false)), (1, (5, true)), (31, (32, false)), (34, (38, false)), (37, (50, false)), (57, (22, false)), (7, (21, true)), (71, (18, false)), (83, (36, false)), (12, (37, true)), (86, (42, false)), (89, (24, false))], 93),
  ([(34, false), (41, true), (17, true), (11, true)], [(18, (1, false)), (66, (16, false)), (5, (15, true)), (47, (9, false)), (3, (10, true)), (51, (25, false)), (54, (40, false)), (13, (39, true)), (20, (0, false)), (0, (2, true)), (19, (35, false)), (25, (47, false)), (62, (24, false)), (8, (26, true)), (43, (8, false)), (65, (33, false)), (68, (45, false)), (15, (46, true)), (91, (29, false)), (94, (38, false)), (97, (50, false))], 102),
  ([(47, false), (1, true), (34, true)], [(25, (2, false)), (0, (0, true)), (17, (33, false)), (11, (35, true)), (20, (39, false)), (23, (45, false)), (67, (17, false))], 103)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(0, false), (47, true), (11, true), (17, true), (41, true)], [(17, (33, false)), (20, (39, false)), (13, (40, true)), (21, (1, false)), (23, (45, false)), (15, (46, true)), (54, (10, false)), (3, (9, true)), (47, (15, false)), (5, (16, true)), (50, (24, false)), (63, (25, false)), (8, (26, true)), (43, (8, false)), (66, (34, false)), (11, (35, true)), (19, (2, false))], 69),
  ([(1, true), (41, true), (11, true), (17, true)], [(121, (34, false)), (122, (47, false)), (123, (0, false)), (0, (2, true)), (19, (35, false)), (11, (33, true)), (65, (15, false)), (5, (16, true)), (48, (10, false)), (3, (9, true)), (50, (24, false)), (53, (39, false)), (13, (40, true)), (63, (25, false)), (8, (26, true)), (43, (8, false)), (69, (46, false)), (15, (45, true)), (91, (29, false)), (94, (38, false)), (97, (50, false))], 101),
  ([(41, true), (17, true), (11, true)], [(121, (34, false)), (124, (1, true)), (21, (40, false)), (13, (39, true)), (20, (0, false)), (24, (46, false)), (53, (9, false)), (3, (10, true)), (48, (16, false)), (5, (15, true)), (51, (25, false)), (62, (24, false)), (8, (26, true)), (43, (8, false)), (65, (33, false)), (11, (35, true)), (19, (2, false)), (68, (45, false)), (15, (47, true)), (91, (29, false)), (94, (38, false)), (97, (50, false))], 103),
  ([(14, true), (24, true), (3, true), (18, true)], [(111, (42, false)), (119, (19, false)), (6, (20, true)), (73, (23, false)), (76, (29, false)), (79, (32, false)), (82, (50, false)), (120, (25, false)), (8, (26, true)), (43, (8, false)), (52, (11, false)), (64, (17, false)), (94, (38, false)), (125, (41, true)), (22, (2, false)), (106, (44, false)), (14, (43, true)), (87, (22, false)), (7, (21, true)), (56, (12, false)), (4, (13, true)), (27, (4, false)), (1, (5, true)), (39, (7, false)), (2, (6, true)), (44, (30, false)), (10, (31, true)), (60, (28, false)), (9, (27, true)), (83, (36, false)), (12, (37, true))], 99)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(41, false), (24, true), (37, true), (23, true), (42, true)], [(22, (2, false)), (55, (11, false)), (106, (44, false)), (14, (43, true)), (87, (22, false)), (7, (21, true)), (56, (12, false)), (71, (18, false)), (83, (36, false)), (12, (38, true)), (34, (5, false)), (94, (26, false)), (8, (25, true)), (42, (7, false)), (51, (10, false)), (3, (9, true)), (47, (15, false)), (53, (39, false)), (63, (16, false)), (5, (17, true)), (67, (35, false)), (70, (47, false)), (90, (28, false)), (96, (49, false)), (99, (31, false)), (105, (40, false)), (115, (34, false)), (11, (33, true)), (17, (0, false)), (0, (1, true)), (24, (46, false)), (15, (45, true))], 101),
  ([(11, true), (42, true), (31, true), (8, true), (24, true), (41, true)], [(125, (17, true)), (64, (26, false)), (8, (25, true)), (42, (7, false)), (2, (6, true)), (38, (12, false)), (44, (30, false)), (10, (32, true)), (31, (5, false)), (51, (10, false)), (3, (9, true)), (47, (15, false)), (53, (39, false)), (13, (40, true)), (21, (1, false)), (63, (16, false)), (67, (35, false)), (70, (47, false)), (79, (20, false)), (90, (28, false)), (93, (37, false)), (96, (49, false)), (100, (44, false)), (14, (43, true)), (87, (22, false))], 105),
  ([(48, false)], [(35, (3, false)), (80, (18, false)), (95, (24, false)), (111, (42, false)), (126, (14, true)), (28, (5, false)), (1, (4, true)), (27, (13, false)), (30, (31, false)), (33, (37, false)), (36, (49, false)), (40, (8, false)), (58, (23, false)), (61, (29, false)), (127, (41, false)), (128, (11, true)), (49, (17, false)), (52, (26, false)), (8, (25, true)), (42, (7, false)), (2, (6, true)), (38, (12, false)), (44, (30, false)), (10, (32, true)), (51, (10, false)), (63, (16, false)), (5, (15, true)), (47, (9, false)), (65, (33, false)), (68, (45, false)), (79, (20, false)), (6, (19, true)), (72, (22, false)), (7, (21, true)), (75, (28, false)), (9, (27, true)), (83, (36, false)), (12, (38, true)), (100, (44, false)), (14, (43, true)), (105, (40, false)), (13, (39, true)), (20, (0, false)), (117, (1, false)), (0, (2, true)), (19, (35, false)), (11, (34, true)), (25, (47, false)), (15, (46, true))], 102),
  ([(2, false), (45, true), (33, true)], [(19, (35, false)), (11, (34, true)), (18, (1, false)), (22, (41, false)), (25, (47, false)), (15, (46, true)), (66, (16, false))], 102)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(6, false), (23, true), (28, true), (20, true), (32, true)], [(38, (12, false)), (41, (24, false)), (44, (30, false)), (10, (31, true)), (30, (4, false)), (45, (7, false)), (78, (19, false)), (6, (18, true)), (71, (21, false)), (7, (22, true)), (57, (13, false)), (4, (14, true)), (28, (5, false)), (1, (3, true)), (32, (36, false)), (35, (48, false)), (40, (8, false)), (61, (29, false)), (9, (27, true))], 74),
  ([(31, false), (23, true), (14, true), (20, true), (5, true)], [(30, (4, false)), (1, (3, true)), (26, (12, false)), (4, (13, true)), (29, (30, false)), (32, (36, false)), (35, (48, false)), (39, (7, false)), (57, (22, false)), (7, (21, true)), (60, (28, false)), (71, (18, false)), (6, (19, true))], 78),
  ([(44, false), (24, true), (20, true), (5, true), (7, true), (28, true)], [(88, (23, false)), (100, (32, false)), (106, (41, false)), (129, (48, false)), (131, (6, false)), (2, (8, true)), (40, (14, false)), (43, (26, false)), (8, (25, true)), (51, (10, false)), (63, (16, false)), (93, (37, false)), (96, (49, false)), (16, (50, true)), (132, (31, false)), (10, (30, true)), (29, (3, false)), (1, (4, true)), (27, (13, false)), (4, (12, true)), (56, (21, false)), (7, (22, true)), (59, (27, false)), (9, (29, true)), (72, (19, false)), (6, (18, true))], 77),
  ([(22, false), (12, true), (20, true), (28, true)], [(57, (13, false)), (4, (14, true)), (28, (5, false)), (40, (8, false)), (58, (23, false)), (61, (29, false)), (9, (27, true)), (72, (19, false)), (6, (18, true)), (71, (21, false))], 74)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(12, true), (5, true), (37, true), (21, true), (20, true), (28, true)], [(129, (48, false)), (134, (22, false)), (7, (23, true)), (58, (14, false)), (4, (13, true)), (27, (4, false)), (1, (3, true)), (29, (30, false)), (32, (36, false)), (12, (38, true)), (39, (7, false))], 85),
  ([(15, false), (26, true), (41, true)], [(47, (9, false)), (62, (24, false)), (8, (25, true)), (42, (7, false)), (51, (10, false)), (3, (11, true)), (49, (17, false)), (63, (16, false)), (65, (33, false)), (68, (45, false)), (90, (28, false)), (93, (37, false)), (96, (49, false)), (117, (1, false)), (129, (48, false)), (16, (50, true)), (37, (5, false)), (82, (20, false)), (130, (2, false)), (0, (0, true)), (20, (39, false)), (13, (40, true)), (105, (43, false)), (133, (44, false)), (14, (42, true)), (86, (21, false)), (98, (30, false)), (135, (12, true)), (26, (3, false)), (1, (4, true)), (27, (13, false)), (30, (31, false)), (10, (32, true)), (38, (6, false)), (2, (8, true)), (40, (14, false))], 46),
  ([(1, true), (34, true), (46, true)], [(122, (47, false)), (15, (45, true)), (23, (0, false)), (0, (2, true)), (19, (35, false)), (11, (33, true)), (22, (41, false)), (65, (15, false))], 101),
  ([(2, false), (46, true), (34, true)], [(19, (35, false)), (11, (33, true)), (17, (0, false)), (22, (41, false)), (25, (47, false)), (15, (45, true)), (65, (15, false))], 101)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(43, false), (20, true), (3, true), (36, true), (21, true)], [(87, (22, false)), (7, (23, true)), (58, (14, false)), (85, (38, false)), (12, (37, true)), (33, (4, false)), (1, (5, true)), (31, (32, false)), (37, (50, false)), (88, (44, false)), (93, (25, false)), (99, (31, false)), (10, (30, true)), (44, (6, false)), (77, (18, false)), (6, (19, true)), (75, (28, false)), (81, (49, false)), (16, (48, true)), (95, (24, false)), (8, (26, true)), (43, (8, false)), (2, (7, true)), (39, (13, false)), (4, (12, true)), (52, (11, false)), (59, (27, false)), (9, (29, true)), (64, (17, false))], 91),
  ([(20, true), (3, true), (36, true), (21, true), (42, true)], [(129, (48, false)), (139, (43, false)), (14, (44, true)), (88, (23, false)), (7, (22, true)), (57, (13, false)), (72, (19, false)), (6, (18, true)), (74, (27, false)), (77, (30, false)), (84, (37, false)), (12, (38, true)), (34, (5, false)), (1, (4, true)), (30, (31, false)), (10, (32, true)), (36, (49, false)), (16, (50, true)), (46, (8, false)), (94, (26, false))], 100),
  ([(12, false), (36, true), (42, true)], [(26, (3, false)), (38, (6, false)), (56, (21, false)), (59, (27, false)), (129, (48, false)), (140, (20, true)), (73, (23, false)), (7, (22, true)), (57, (13, false)), (72, (19, false)), (76, (29, false)), (9, (28, true)), (79, (32, false)), (82, (50, false)), (16, (49, true)), (36, (4, false)), (1, (5, true)), (28, (14, false)), (34, (38, false)), (12, (37, true))], 84),
  ([(20, false), (6, true), (12, true), (27, true)], [(73, (23, false)), (76, (29, false)), (9, (28, true)), (60, (13, false)), (4, (14, true)), (28, (5, false)), (40, (8, false)), (2, (7, true)), (42, (25, false)), (45, (31, false)), (75, (19, false)), (79, (32, false)), (10, (30, true)), (29, (3, false)), (1, (4, true)), (33, (37, false)), (36, (49, false)), (77, (18, false)), (82, (50, false)), (16, (48, true)), (95, (24, false)), (8, (26, true)), (52, (11, false)), (64, (17, false)), (94, (38, false)), (12, (36, true)), (83, (21, false)), (7, (22, true)), (87, (43, false)), (98, (42, false)), (14, (44, true)), (106, (41, false)), (121, (34, false)), (124, (1, true)), (21, (40, false)), (13, (39, true)), (20, (0, false)), (24, (46, false)), (53, (9, false)), (3, (10, true)), (48, (16, false)), (5, (15, true)), (65, (33, false)), (11, (35, true)), (19, (2, false)), (68, (45, false)), (15, (47, true))], 103)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(32, false), (27, true), (12, true), (42, true), (6, true)], [(31, (5, false)), (46, (8, false)), (2, (7, true)), (39, (13, false)), (4, (14, true)), (42, (25, false)), (45, (31, false)), (58, (23, false)), (61, (29, false)), (9, (28, true)), (75, (19, false)), (79, (20, false)), (6, (18, true)), (71, (21, false)), (7, (22, true)), (77, (30, false)), (80, (48, false)), (84, (37, false)), (87, (43, false)), (14, (44, true))], 100),
  ([(19, false), (12, true), (32, true), (27, true)], [(72, (22, false)), (75, (28, false)), (9, (29, true)), (61, (14, false)), (4, (13, true)), (27, (4, false)), (39, (7, false)), (76, (20, false)), (78, (31, false)), (10, (30, true)), (29, (3, false)), (1, (5, true)), (34, (38, false)), (37, (50, false)), (44, (6, false)), (2, (8, true)), (43, (26, false)), (77, (18, false)), (81, (49, false)), (16, (48, true)), (95, (24, false)), (8, (25, true)), (51, (10, false)), (63, (16, false)), (93, (37, false)), (12, (36, true)), (83, (21, false)), (7, (23, true)), (88, (44, false)), (98, (42, false)), (14, (43, true)), (105, (40, false)), (116, (9, false)), (3, (11, true)), (49, (17, false)), (5, (15, true)), (55, (41, false)), (13, (39, true)), (20, (0, false)), (65, (33, false)), (68, (45, false)), (117, (1, false)), (0, (2, true)), (19, (35, false)), (11, (34, true)), (25, (47, false)), (15, (46, true))], 102),
  ([(11, false)], [(49, (17, false)), (52, (26, false)), (55, (41, false)), (129, (48, false)), (136, (15, false)), (5, (16, true)), (48, (10, false)), (63, (25, false)), (8, (24, true)), (41, (6, false)), (50, (9, false)), (66, (34, false)), (69, (46, false)), (89, (27, false)), (92, (36, false)), (137, (1, true)), (21, (40, false)), (13, (39, true)), (20, (0, false)), (104, (42, false)), (138, (2, false)), (141, (12, false)), (142, (20, false)), (143, (32, false)), (144, (19, false)), (6, (18, true)), (71, (21, false)), (77, (30, false)), (10, (31, true)), (30, (4, false)), (45, (7, false)), (2, (8, true)), (40, (14, false)), (4, (13, true)), (57, (22, false)), (7, (23, true)), (60, (28, false)), (9, (29, true)), (85, (38, false)), (12, (37, true)), (88, (44, false)), (14, (43, true))], 99),
  ([(24, false), (39, true)], [(41, (6, false)), (50, (9, false)), (62, (15, false)), (89, (27, false)), (92, (36, false)), (95, (48, false)), (145, (11, false)), (3, (10, true)), (48, (16, false)), (5, (17, true)), (51, (25, false)), (54, (40, false)), (13, (41, true)), (22, (2, false)), (64, (26, false)), (67, (35, false)), (70, (47, false)), (106, (44, false)), (115, (34, false)), (11, (33, true)), (17, (0, false)), (0, (1, true)), (24, (46, false)), (15, (45, true))], 101)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(31, false), (28, true), (20, true), (12, true), (22, true)], [(30, (4, false)), (45, (7, false)), (78, (19, false)), (6, (18, true)), (71, (21, false)), (7, (23, true)), (58, (14, false)), (4, (13, true)), (74, (27, false)), (9, (29, true)), (77, (30, false)), (80, (48, false)), (85, (38, false)), (88, (44, false)), (91, (26, false)), (99, (43, false)), (14, (42, true)), (104, (39, false)), (145, (11, false)), (146, (24, false)), (8, (25, true)), (51, (10, false)), (3, (9, true)), (47, (15, false)), (63, (16, false)), (5, (17, true)), (67, (35, false)), (70, (47, false)), (93, (37, false)), (12, (36, true)), (32, (3, false)), (1, (5, true)), (31, (32, false)), (37, (50, false)), (16, (49, true))], 96),
  ([(14, true), (20, true), (32, true), (12, true)], [(4, (13, true)), (27, (4, false)), (39, (7, false)), (57, (22, false)), (60, (28, false)), (129, (48, false)), (145, (11, false)), (147, (31, false)), (10, (30, true)), (29, (3, false)), (1, (5, true)), (34, (38, false)), (37, (50, false)), (16, (49, true)), (44, (6, false)), (2, (8, true)), (43, (26, false)), (77, (18, false)), (6, (19, true))], 81),
  ([(24, false), (20, true), (32, true), (12, true)], [(41, (6, false)), (50, (9, false)), (62, (15, false)), (89, (27, false)), (92, (36, false)), (95, (48, false)), (144, (19, false)), (6, (18, true)), (71, (21, false)), (77, (30, false)), (10, (31, true)), (30, (4, false)), (45, (7, false)), (2, (8, true)), (40, (14, false)), (4, (13, true)), (43, (26, false)), (57, (22, false)), (7, (23, true)), (60, (28, false)), (9, (29, true)), (85, (38, false)), (12, (37, true)), (88, (44, false)), (93, (25, false)), (99, (43, false)), (14, (42, true)), (104, (39, false)), (145, (11, false)), (3, (10, true)), (48, (16, false)), (5, (17, true)), (54, (40, false)), (13, (41, true)), (22, (2, false)), (67, (35, false)), (70, (47, false)), (115, (34, false)), (11, (33, true)), (17, (0, false)), (0, (1, true)), (24, (46, false)), (15, (45, true))], 101),
  ([(18, false), (5, true), (24, true), (32, true), (29, true), (23, true)], [(71, (21, false)), (7, (22, true)), (57, (13, false)), (72, (19, false)), (74, (27, false)), (9, (28, true)), (77, (30, false)), (10, (31, true)), (30, (4, false)), (1, (3, true)), (26, (12, false)), (4, (14, true)), (32, (36, false)), (35, (48, false)), (40, (8, false)), (45, (7, false)), (2, (6, true)), (84, (37, false)), (12, (38, true)), (87, (43, false)), (90, (25, false)), (8, (26, true)), (52, (11, false)), (64, (17, false))], 94)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(20, true), (32, true), (12, true)], [(129, (48, false)), (145, (11, false)), (148, (14, true)), (28, (5, false)), (40, (8, false)), (58, (23, false)), (61, (29, false)), (149, (24, false)), (150, (18, false)), (6, (19, true)), (72, (22, false)), (7, (21, true)), (75, (28, false)), (9, (27, true)), (78, (31, false)), (10, (30, true)), (29, (3, false)), (1, (4, true)), (27, (13, false)), (33, (37, false)), (36, (49, false)), (16, (50, true)), (44, (6, false)), (2, (7, true)), (42, (25, false)), (8, (26, true)), (64, (17, false)), (83, (36, false)), (12, (38, true)), (86, (42, false))], 94),
  ([(3, false), (44, true), (23, true), (38, true), (32, true)], [(26, (12, false)), (29, (30, false)), (10, (31, true)), (30, (4, false)), (32, (36, false)), (12, (37, true)), (35, (48, false)), (45, (7, false)), (78, (19, false)), (84, (22, false)), (7, (21, true)), (71, (18, false)), (6, (20, true)), (76, (29, false)), (82, (50, false)), (16, (49, true)), (86, (42, false)), (14, (43, true)), (93, (25, false))], 99),
  ([(24, true), (32, true), (12, true)], [(129, (48, false)), (145, (11, false)), (151, (20, true)), (73, (23, false)), (76, (29, false)), (82, (50, false)), (16, (49, true)), (36, (4, false)), (81, (19, false)), (96, (25, false)), (8, (26, true)), (43, (8, false)), (64, (17, false)), (94, (38, false)), (125, (41, true)), (22, (2, false)), (106, (44, false)), (152, (3, false)), (1, (5, true)), (28, (14, false)), (4, (13, true)), (39, (7, false)), (2, (6, true)), (44, (30, false)), (10, (31, true)), (57, (22, false)), (7, (21, true)), (60, (28, false)), (9, (27, true)), (71, (18, false)), (83, (36, false)), (12, (37, true)), (86, (42, false)), (14, (43, true))], 99),
  ([(32, true), (12, true)], [(129, (48, false)), (145, (11, false)), (151, (20, true)), (73, (23, false)), (76, (29, false)), (82, (50, false)), (16, (49, true)), (36, (4, false)), (81, (19, false)), (96, (25, false)), (153, (24, true)), (41, (6, false)), (50, (9, false)), (3, (10, true)), (48, (16, false)), (54, (40, false)), (62, (15, false)), (5, (17, true)), (64, (26, false)), (67, (35, false)), (70, (47, false)), (89, (27, false)), (9, (28, true)), (60, (13, false)), (4, (14, true)), (28, (5, false)), (1, (3, true)), (29, (30, false)), (10, (31, true)), (32, (36, false)), (40, (8, false)), (2, (7, true))], 45)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([(24, false), (12, true)], [(41, (6, false)), (50, (9, false)), (62, (15, false)), (89, (27, false)), (92, (36, false)), (95, (48, false)), (142, (20, false)), (145, (11, false)), (3, (10, true)), (48, (16, false)), (5, (17, true)), (51, (25, false)), (54, (40, false)), (64, (26, false)), (67, (35, false)), (70, (47, false)), (146, (39, true)), (20, (0, false)), (104, (42, false)), (143, (32, false)), (144, (19, false)), (6, (18, true)), (71, (21, false)), (77, (30, false)), (10, (31, true)), (30, (4, false)), (45, (7, false)), (2, (8, true)), (40, (14, false)), (4, (13, true)), (57, (22, false)), (7, (23, true)), (60, (28, false)), (9, (29, true)), (85, (38, false)), (12, (37, true)), (88, (44, false)), (14, (43, true))], 99),
  ([(7, false), (21, true), (12, true)], [(39, (13, false)), (4, (14, true)), (28, (5, false)), (40, (8, false)), (42, (25, false)), (45, (31, false)), (58, (23, false)), (7, (22, true)), (61, (29, false)), (72, (19, false)), (84, (37, false)), (87, (43, false)), (129, (48, false)), (145, (11, false)), (154, (32, true)), (79, (20, false)), (6, (18, true)), (74, (27, false)), (9, (28, true)), (77, (30, false)), (100, (44, false)), (14, (42, true)), (104, (39, false)), (146, (24, false)), (8, (26, true)), (64, (17, false)), (94, (38, false)), (12, (36, true)), (32, (3, false)), (1, (4, true)), (36, (49, false)), (16, (50, true))], 97),
  ([(22, false), (12, true)], [(57, (13, false)), (4, (14, true)), (28, (5, false)), (40, (8, false)), (58, (23, false)), (61, (29, false)), (72, (19, false)), (84, (37, false)), (87, (43, false)), (129, (48, false)), (145, (11, false)), (154, (32, true)), (79, (20, false)), (6, (18, true)), (71, (21, false)), (74, (27, false)), (9, (28, true)), (77, (30, false)), (90, (25, false)), (100, (44, false)), (14, (42, true)), (104, (39, false)), (146, (24, false)), (8, (26, true)), (64, (17, false)), (94, (38, false)), (12, (36, true)), (32, (3, false)), (1, (4, true)), (30, (31, false)), (36, (49, false)), (16, (50, true))], 97),
  ([(4, false), (12, true)], [(27, (13, false)), (4, (14, true)), (28, (5, false)), (30, (31, false)), (33, (37, false)), (36, (49, false)), (40, (8, false)), (58, (23, false)), (61, (29, false)), (129, (48, false)), (16, (50, true)), (82, (20, false)), (97, (26, false)), (145, (11, false)), (151, (32, true)), (100, (44, false)), (155, (24, false)), (8, (25, true)), (42, (7, false)), (2, (6, true)), (44, (30, false)), (51, (10, false)), (3, (9, true)), (47, (15, false)), (53, (39, false)), (63, (16, false)), (5, (17, true)), (67, (35, false)), (70, (47, false)), (90, (28, false)), (9, (27, true)), (74, (18, false)), (6, (19, true)), (72, (22, false)), (7, (21, true)), (83, (36, false)), (12, (38, true)), (86, (42, false)), (14, (43, true)), (105, (40, false)), (13, (41, true)), (22, (2, false)), (115, (34, false)), (11, (33, true)), (17, (0, false)), (0, (1, true)), (24, (46, false)), (15, (45, true))], 101)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : prefixOK db12 steps12 = true := by decide +kernel

private def db13 : List Clause := extend db12 steps12

private def steps13 : List Step := [
  ([(37, true), (12, true)], [(129, (48, false)), (145, (11, false)), (154, (32, true)), (31, (5, false)), (46, (8, false)), (79, (20, false)), (100, (44, false)), (155, (24, false)), (157, (22, false)), (158, (4, false)), (1, (3, true)), (29, (30, false)), (32, (36, false)), (12, (38, true)), (85, (23, false)), (7, (21, true)), (71, (18, false)), (6, (19, true)), (75, (28, false)), (78, (31, false)), (81, (49, false)), (16, (50, true)), (86, (42, false)), (14, (43, true)), (94, (26, false)), (8, (25, true)), (42, (7, false)), (2, (6, true)), (51, (10, false)), (3, (9, true)), (47, (15, false)), (53, (39, false)), (63, (16, false)), (5, (17, true)), (67, (35, false)), (70, (47, false)), (105, (40, false)), (13, (41, true)), (22, (2, false)), (115, (34, false)), (11, (33, true)), (17, (0, false)), (0, (1, true)), (24, (46, false)), (15, (45, true))], 101),
  ([(12, true)], [(129, (48, false)), (145, (11, false)), (154, (32, true)), (31, (5, false)), (46, (8, false)), (79, (20, false)), (100, (44, false)), (155, (24, false)), (157, (22, false)), (158, (4, false)), (1, (3, true)), (29, (30, false)), (32, (36, false)), (159, (37, true)), (93, (25, false)), (8, (26, true)), (64, (17, false)), (91, (29, false)), (94, (38, false)), (97, (50, false)), (16, (49, true)), (81, (19, false)), (6, (18, true)), (71, (21, false)), (7, (23, true)), (58, (14, false)), (4, (13, true)), (39, (7, false)), (2, (6, true)), (60, (28, false)), (9, (27, true))], 74),
  ([(37, false), (30, true), (24, true)], [(33, (4, false)), (84, (22, false)), (93, (25, false)), (8, (26, true)), (43, (8, false)), (52, (11, false)), (64, (17, false)), (91, (29, false)), (94, (38, false)), (97, (50, false)), (125, (41, true)), (22, (2, false)), (106, (44, false)), (129, (48, false)), (16, (49, true)), (81, (19, false)), (160, (12, true)), (26, (3, false)), (1, (5, true)), (28, (14, false)), (31, (32, false)), (10, (31, true)), (38, (6, false)), (2, (7, true)), (39, (13, false))], 45),
  ([(26, false), (30, true)], [(43, (8, false)), (52, (11, false)), (64, (17, false)), (91, (29, false)), (94, (38, false)), (97, (50, false)), (125, (41, true)), (22, (2, false)), (106, (44, false)), (129, (48, false)), (16, (49, true)), (36, (4, false)), (81, (19, false)), (96, (25, false)), (160, (12, true)), (26, (3, false)), (1, (5, true)), (28, (14, false)), (31, (32, false)), (10, (31, true)), (38, (6, false)), (2, (7, true)), (39, (13, false))], 45)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass13 : prefixOK db13 steps13 = true := by decide +kernel

private def db14 : List Clause := extend db13 steps13

private def steps14 : List Step := [
  ([(14, true), (24, true)], [(129, (48, false)), (145, (11, false)), (160, (12, true)), (26, (3, false)), (38, (6, false)), (56, (21, false)), (59, (27, false)), (126, (18, true)), (77, (30, false)), (161, (37, false)), (162, (26, false)), (8, (25, true)), (42, (7, false)), (2, (8, true)), (46, (32, false)), (10, (31, true)), (30, (4, false)), (1, (5, true)), (34, (38, false)), (12, (36, true)), (37, (50, false)), (16, (49, true)), (51, (10, false)), (3, (9, true)), (47, (15, false)), (53, (39, false)), (63, (16, false)), (5, (17, true)), (67, (35, false)), (70, (47, false)), (78, (19, false)), (90, (28, false)), (9, (29, true)), (76, (20, false))], 96),
  ([(24, true)], [(129, (48, false)), (145, (11, false)), (160, (12, true)), (26, (3, false)), (38, (6, false)), (56, (21, false)), (59, (27, false)), (163, (14, true)), (28, (5, false)), (1, (4, true)), (27, (13, false)), (30, (31, false)), (33, (37, false)), (36, (49, false)), (16, (50, true)), (40, (8, false)), (2, (7, true)), (42, (25, false)), (8, (26, true)), (58, (23, false)), (7, (22, true)), (61, (29, false)), (9, (28, true)), (64, (17, false)), (72, (19, false)), (82, (20, false)), (6, (18, true)), (77, (30, false)), (10, (32, true)), (87, (43, false)), (94, (38, false)), (12, (36, true))], 97),
  ([], [(129, (48, false)), (145, (11, false)), (160, (12, true)), (26, (3, false)), (38, (6, false)), (56, (21, false)), (59, (27, false)), (164, (24, true)), (50, (9, false)), (3, (10, true)), (48, (16, false)), (51, (25, false)), (54, (40, false)), (62, (15, false)), (5, (17, true)), (64, (26, false)), (67, (35, false)), (70, (47, false)), (92, (36, false)), (141, (42, true)), (98, (30, false)), (104, (39, false)), (13, (41, true)), (22, (2, false)), (106, (44, false)), (115, (34, false)), (11, (33, true)), (17, (0, false)), (0, (1, true)), (24, (46, false)), (15, (45, true))], 101)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass14 : check db14 steps14 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27143

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27143 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 11), (0, 13), (0, 15), (1, 4), (1, 10), (1, 12), (1, 16), (2, 4), (2, 8), (2, 10), (3, 5), (3, 8), (3, 13), (4, 7), (4, 9), (5, 8), (5, 11), (5, 15), (6, 7), (6, 9), (6, 10), (6, 16), (7, 12), (7, 14), (8, 9), (8, 12), (8, 16), (10, 14), (11, 15), (13, 14)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27143.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] _ PEqualNP.Outside.L_lib_27143.db0 (PEqualNP.Outside.L_lib_27143.steps0 ++ (PEqualNP.Outside.L_lib_27143.steps1 ++ (PEqualNP.Outside.L_lib_27143.steps2 ++ (PEqualNP.Outside.L_lib_27143.steps3 ++ (PEqualNP.Outside.L_lib_27143.steps4 ++ (PEqualNP.Outside.L_lib_27143.steps5 ++ (PEqualNP.Outside.L_lib_27143.steps6 ++ (PEqualNP.Outside.L_lib_27143.steps7 ++ (PEqualNP.Outside.L_lib_27143.steps8 ++ (PEqualNP.Outside.L_lib_27143.steps9 ++ (PEqualNP.Outside.L_lib_27143.steps10 ++ (PEqualNP.Outside.L_lib_27143.steps11 ++ (PEqualNP.Outside.L_lib_27143.steps12 ++ (PEqualNP.Outside.L_lib_27143.steps13 ++ PEqualNP.Outside.L_lib_27143.steps14)))))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass0 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass1 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass2 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass3 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass4 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass5 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass6 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass7 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass8 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass9 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass10 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass11 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass12 ?_
  refine PEqualNP.Outside.L_lib_27143.append_checked _ _ _ PEqualNP.Outside.L_lib_27143.pass13 ?_
  exact PEqualNP.Outside.L_lib_27143.pass14
