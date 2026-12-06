import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26363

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
  [(0, false), (6, false)],
  [(1, false), (7, false)],
  [(2, false), (8, false)],
  [(0, false), (12, false)],
  [(1, false), (13, false)],
  [(2, false), (14, false)],
  [(0, false), (21, false)],
  [(1, false), (22, false)],
  [(2, false), (23, false)],
  [(0, false), (24, false)],
  [(1, false), (25, false)],
  [(2, false), (26, false)],
  [(3, false), (6, false)],
  [(4, false), (7, false)],
  [(5, false), (8, false)],
  [(3, false), (9, false)],
  [(4, false), (10, false)],
  [(5, false), (11, false)],
  [(3, false), (21, false)],
  [(4, false), (22, false)],
  [(5, false), (23, false)],
  [(3, false), (27, false)],
  [(4, false), (28, false)],
  [(5, false), (29, false)],
  [(6, false), (15, false)],
  [(7, false), (16, false)],
  [(8, false), (17, false)],
  [(6, false), (21, false)],
  [(7, false), (22, false)],
  [(8, false), (23, false)],
  [(6, false), (27, false)],
  [(7, false), (28, false)],
  [(8, false), (29, false)],
  [(9, false), (24, false)],
  [(10, false), (25, false)],
  [(11, false), (26, false)],
  [(9, false), (27, false)],
  [(10, false), (28, false)],
  [(11, false), (29, false)],
  [(12, false), (18, false)],
  [(13, false), (19, false)],
  [(14, false), (20, false)],
  [(12, false), (27, false)],
  [(13, false), (28, false)],
  [(14, false), (29, false)],
  [(15, false), (18, false)],
  [(16, false), (19, false)],
  [(17, false), (20, false)],
  [(15, false), (24, false)],
  [(16, false), (25, false)],
  [(17, false), (26, false)],
  [(18, false), (27, false)],
  [(19, false), (28, false)],
  [(20, false), (29, false)]
]

private def steps0 : List Step := [
  ([(19, false), (0, true), (6, true), (15, true), (12, true)], [(50, (13, false)), (4, (14, true)), (15, (2, false)), (0, (1, true)), (11, (7, false)), (2, (8, true)), (17, (22, false)), (20, (25, false)), (24, (5, false)), (36, (17, false)), (5, (16, true)), (39, (23, false)), (7, (21, true)), (28, (3, false)), (1, (4, true)), (26, (10, false)), (32, (28, false)), (42, (29, false)), (9, (27, true)), (46, (9, false)), (3, (11, true)), (45, (26, false)), (8, (24, true)), (51, (20, false))], 56),
  ([(24, false), (6, true), (12, true), (18, true)], [(19, (0, false)), (43, (9, false)), (58, (15, false)), (64, (19, false)), (6, (20, true)), (51, (14, false)), (4, (13, true)), (14, (1, false)), (0, (2, true)), (12, (8, false)), (2, (7, true)), (18, (23, false)), (21, (26, false)), (23, (4, false)), (35, (16, false)), (5, (17, true)), (38, (22, false)), (7, (21, true)), (28, (3, false)), (1, (5, true)), (27, (11, false)), (3, (10, true)), (33, (29, false)), (41, (28, false)), (9, (27, true)), (44, (25, false))], 57),
  ([(2, false), (9, true), (3, true), (24, true), (6, true)], [(12, (8, false)), (2, (7, true)), (11, (1, false)), (15, (14, false)), (18, (23, false)), (21, (26, false)), (8, (25, true)), (23, (4, false)), (1, (5, true)), (27, (11, false)), (3, (10, true)), (33, (29, false)), (35, (16, false)), (38, (22, false)), (7, (21, true)), (16, (0, false)), (41, (28, false)), (9, (27, true))], 44),
  ([(7, false), (3, true), (2, true)], [(11, (1, false)), (0, (0, true)), (10, (6, false)), (13, (12, false)), (16, (21, false)), (19, (24, false)), (23, (4, false)), (1, (5, true)), (24, (8, false)), (27, (11, false)), (30, (23, false)), (7, (22, true)), (33, (29, false)), (35, (16, false))], 38)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(27, false)], [(31, (3, false)), (40, (6, false)), (46, (9, false)), (52, (12, false)), (61, (18, false)), (65, (24, false)), (66, (2, false)), (67, (7, false)), (2, (8, true)), (24, (5, false)), (1, (4, true)), (26, (10, false)), (3, (11, true)), (29, (22, false)), (32, (28, false)), (36, (17, false)), (39, (23, false)), (7, (21, true)), (16, (0, false)), (0, (1, true)), (14, (13, false)), (4, (14, true)), (20, (25, false)), (8, (26, true)), (42, (29, false))], 45),
  ([(8, false), (22, true)], [(12, (2, false)), (24, (5, false)), (36, (17, false)), (39, (23, false)), (7, (21, true)), (16, (0, false)), (0, (1, true)), (11, (7, false)), (14, (13, false)), (20, (25, false)), (28, (3, false)), (1, (4, true)), (26, (10, false)), (32, (28, false)), (37, (6, false)), (42, (29, false)), (9, (27, true)), (46, (9, false)), (3, (11, true)), (45, (26, false)), (8, (24, true)), (52, (12, false)), (4, (14, true)), (51, (20, false)), (58, (15, false)), (5, (16, true)), (56, (19, false)), (6, (18, true))], 61),
  ([(1, false)], [(11, (7, false)), (14, (13, false)), (17, (22, false)), (20, (25, false)), (68, (27, false)), (69, (8, false)), (2, (6, true)), (10, (0, false)), (22, (3, false)), (34, (15, false)), (37, (21, false)), (7, (23, true)), (18, (2, false)), (30, (5, false)), (1, (4, true)), (26, (10, false)), (32, (28, false)), (9, (29, true)), (48, (11, false)), (3, (9, true)), (43, (24, false)), (8, (26, true)), (54, (14, false)), (4, (12, true)), (49, (18, false)), (60, (17, false)), (5, (16, true)), (56, (19, false)), (6, (20, true))], 63),
  ([(4, false), (8, true)], [(23, (7, false)), (2, (6, true)), (10, (0, false)), (22, (3, false)), (26, (10, false)), (29, (22, false)), (32, (28, false)), (34, (15, false)), (37, (21, false)), (7, (23, true)), (18, (2, false)), (0, (1, true)), (14, (13, false)), (20, (25, false)), (30, (5, false)), (40, (27, false)), (9, (29, true)), (48, (11, false)), (3, (9, true)), (43, (24, false)), (8, (26, true)), (54, (14, false)), (4, (12, true)), (49, (18, false)), (60, (17, false)), (5, (16, true)), (56, (19, false)), (6, (20, true))], 63)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(6, false), (4, true)], [(10, (0, false)), (22, (3, false)), (1, (5, true)), (24, (8, false)), (27, (11, false)), (30, (23, false)), (33, (29, false)), (34, (15, false)), (37, (21, false)), (7, (22, true)), (17, (1, false)), (0, (2, true)), (15, (14, false)), (21, (26, false)), (38, (7, false)), (40, (27, false)), (9, (28, true)), (47, (10, false)), (3, (9, true)), (43, (24, false)), (8, (25, true)), (53, (13, false)), (4, (12, true)), (49, (18, false)), (59, (16, false)), (5, (17, true)), (57, (20, false)), (6, (19, true))], 62),
  ([(8, true)], [(68, (27, false)), (70, (1, false)), (71, (4, false)), (72, (6, false)), (2, (7, true)), (35, (16, false)), (38, (22, false)), (41, (28, false)), (9, (29, true)), (33, (5, false)), (1, (3, true)), (25, (9, false)), (28, (21, false)), (7, (23, true)), (18, (2, false)), (0, (0, true)), (13, (12, false)), (19, (24, false)), (48, (11, false)), (3, (10, true)), (44, (25, false)), (8, (26, true)), (54, (14, false)), (4, (13, true)), (50, (19, false)), (60, (17, false)), (5, (15, true)), (55, (18, false)), (6, (20, true))], 63),
  ([], [(68, (27, false)), (70, (1, false)), (73, (8, true)), (12, (2, false)), (0, (0, true)), (10, (6, false)), (13, (12, false)), (16, (21, false)), (19, (24, false)), (24, (5, false)), (36, (17, false)), (39, (23, false)), (7, (22, true)), (29, (4, false)), (1, (3, true)), (25, (9, false)), (38, (7, false)), (42, (29, false)), (9, (28, true)), (47, (10, false)), (3, (11, true)), (45, (26, false)), (8, (25, true)), (53, (13, false)), (4, (14, true)), (51, (20, false)), (59, (16, false)), (5, (15, true)), (55, (18, false)), (6, (19, true))], 62)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : check db2 steps2 = true := by decide +kernel

end PEqualNP.Outside.L_lib_26363

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_26363 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 4), (0, 7), (0, 8), (1, 2), (1, 3), (1, 7), (1, 9), (2, 5), (2, 7), (2, 9), (3, 8), (3, 9), (4, 6), (4, 9), (5, 6), (5, 8), (6, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_26363.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] _ PEqualNP.Outside.L_lib_26363.db0 (PEqualNP.Outside.L_lib_26363.steps0 ++ (PEqualNP.Outside.L_lib_26363.steps1 ++ PEqualNP.Outside.L_lib_26363.steps2)) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_26363.append_checked _ _ _ PEqualNP.Outside.L_lib_26363.pass0 ?_
  refine PEqualNP.Outside.L_lib_26363.append_checked _ _ _ PEqualNP.Outside.L_lib_26363.pass1 ?_
  exact PEqualNP.Outside.L_lib_26363.pass2
