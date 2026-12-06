import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27789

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

private def anchor (e : ℕ × ℕ) : List Clause :=
  [[(3 * e.1, true)], [(3 * e.2 + 1, true)]]

private theorem normalized (edges : List (ℕ × ℕ)) (e : ℕ × ℕ) (he : e ∈ edges)
    (col : ℕ → Fin 3) (proper : ∀ e ∈ edges, col e.1 ≠ col e.2) :
    ∃ c : ℕ → Fin 3, (∀ e ∈ edges, c e.1 ≠ c e.2) ∧ c e.1 = 0 ∧ c e.2 = 1 := by
  let p := Equiv.swap (col e.1) (0 : Fin 3)
  have hp : p (col e.1) = 0 := Equiv.swap_apply_left _ _
  have hn : p (col e.2) ≠ 0 := fun h => proper e he (p.injective (hp.trans h.symm))
  let q := Equiv.swap (p (col e.2)) (1 : Fin 3)
  refine ⟨fun v => q (p (col v)), ?_, ?_, ?_⟩
  · exact fun x hx h => proper x hx (p.injective (q.injective h))
  · change q (p (col e.1)) = 0
    rw [hp]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hn) (by decide)
  · exact Equiv.swap_apply_left _ _

private theorem not_colorable (vertices : List ℕ) (edges : List (ℕ × ℕ))
    (e : ℕ × ℕ) (he : e ∈ edges)
    (db : List Clause) (steps : List Step) (hdb : db = encode vertices edges ++ anchor e)
    (hcheck : check db steps = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ edges, col e.1 ≠ col e.2 := by
  rintro ⟨col, proper⟩
  obtain ⟨c, hc, h0, h1⟩ := normalized edges e he col proper
  refine check_sound (A := assign c) steps db ?_ hcheck
  intro cl hm
  rw [hdb] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact encode_sat vertices edges c hc _ hm
  · simp only [anchor, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · refine ⟨(3 * e.1, true), by simp, ?_⟩
      change assign c (3 * e.1 + (0 : Fin 3).val) = true
      rw [assign_var, h0]
      rfl
    · refine ⟨(3 * e.2 + 1, true), by simp, ?_⟩
      change assign c (3 * e.2 + (1 : Fin 3).val) = true
      rw [assign_var, h1]
      rfl

private def db0 : List Clause := [
  [(72, true), (73, true), (74, true)],
  [(126, true), (127, true), (128, true)],
  [(42, true), (43, true), (44, true)],
  [(45, true), (46, true), (47, true)],
  [(30, true), (31, true), (32, true)],
  [(141, true), (142, true), (143, true)],
  [(33, true), (34, true), (35, true)],
  [(48, true), (49, true), (50, true)],
  [(99, true), (100, true), (101, true)],
  [(84, true), (85, true), (86, true)],
  [(135, true), (136, true), (137, true)],
  [(93, true), (94, true), (95, true)],
  [(87, true), (88, true), (89, true)],
  [(24, true), (25, true), (26, true)],
  [(0, true), (1, true), (2, true)],
  [(120, true), (121, true), (122, true)],
  [(57, true), (58, true), (59, true)],
  [(36, true), (37, true), (38, true)],
  [(63, true), (64, true), (65, true)],
  [(117, true), (118, true), (119, true)],
  [(138, true), (139, true), (140, true)],
  [(66, true), (67, true), (68, true)],
  [(144, true), (145, true), (146, true)],
  [(90, true), (91, true), (92, true)],
  [(114, true), (115, true), (116, true)],
  [(54, true), (55, true), (56, true)],
  [(3, true), (4, true), (5, true)],
  [(108, true), (109, true), (110, true)],
  [(51, true), (52, true), (53, true)],
  [(105, true), (106, true), (107, true)],
  [(21, true), (22, true), (23, true)],
  [(129, true), (130, true), (131, true)],
  [(78, true), (79, true), (80, true)],
  [(81, true), (82, true), (83, true)],
  [(15, true), (16, true), (17, true)],
  [(6, true), (7, true), (8, true)],
  [(39, true), (40, true), (41, true)],
  [(96, true), (97, true), (98, true)],
  [(132, true), (133, true), (134, true)],
  [(111, true), (112, true), (113, true)],
  [(69, true), (70, true), (71, true)],
  [(18, true), (19, true), (20, true)],
  [(102, true), (103, true), (104, true)],
  [(12, true), (13, true), (14, true)],
  [(9, true), (10, true), (11, true)],
  [(123, true), (124, true), (125, true)],
  [(75, true), (76, true), (77, true)],
  [(27, true), (28, true), (29, true)],
  [(60, true), (61, true), (62, true)],
  [(0, false), (18, false)],
  [(1, false), (19, false)],
  [(2, false), (20, false)],
  [(0, false), (36, false)],
  [(1, false), (37, false)],
  [(2, false), (38, false)],
  [(0, false), (69, false)],
  [(1, false), (70, false)],
  [(2, false), (71, false)],
  [(0, false), (84, false)],
  [(1, false), (85, false)],
  [(2, false), (86, false)],
  [(3, false), (6, false)],
  [(4, false), (7, false)],
  [(5, false), (8, false)],
  [(3, false), (81, false)],
  [(4, false), (82, false)],
  [(5, false), (83, false)],
  [(3, false), (120, false)],
  [(4, false), (121, false)],
  [(5, false), (122, false)],
  [(3, false), (129, false)],
  [(4, false), (130, false)],
  [(5, false), (131, false)],
  [(6, false), (12, false)],
  [(7, false), (13, false)],
  [(8, false), (14, false)],
  [(6, false), (42, false)],
  [(7, false), (43, false)],
  [(8, false), (44, false)],
  [(6, false), (105, false)],
  [(7, false), (106, false)],
  [(8, false), (107, false)],
  [(9, false), (57, false)],
  [(10, false), (58, false)],
  [(11, false), (59, false)],
  [(9, false), (63, false)],
  [(10, false), (64, false)],
  [(11, false), (65, false)],
  [(9, false), (78, false)],
  [(10, false), (79, false)],
  [(11, false), (80, false)],
  [(12, false), (54, false)],
  [(13, false), (55, false)],
  [(14, false), (56, false)],
  [(12, false), (126, false)],
  [(13, false), (127, false)],
  [(14, false), (128, false)],
  [(12, false), (129, false)],
  [(13, false), (130, false)],
  [(14, false), (131, false)],
  [(15, false), (30, false)],
  [(16, false), (31, false)],
  [(17, false), (32, false)],
  [(15, false), (36, false)],
  [(16, false), (37, false)],
  [(17, false), (38, false)],
  [(15, false), (51, false)],
  [(16, false), (52, false)],
  [(17, false), (53, false)],
  [(15, false), (54, false)],
  [(16, false), (55, false)],
  [(17, false), (56, false)],
  [(15, false), (69, false)],
  [(16, false), (70, false)],
  [(17, false), (71, false)],
  [(15, false), (114, false)],
  [(16, false), (115, false)],
  [(17, false), (116, false)],
  [(15, false), (120, false)],
  [(16, false), (121, false)],
  [(17, false), (122, false)],
  [(15, false), (129, false)],
  [(16, false), (130, false)],
  [(17, false), (131, false)],
  [(15, false), (132, false)],
  [(16, false), (133, false)],
  [(17, false), (134, false)],
  [(18, false), (93, false)],
  [(19, false), (94, false)],
  [(20, false), (95, false)],
  [(18, false), (123, false)],
  [(19, false), (124, false)],
  [(20, false), (125, false)],
  [(18, false), (126, false)],
  [(19, false), (127, false)],
  [(20, false), (128, false)],
  [(21, false), (30, false)],
  [(22, false), (31, false)],
  [(23, false), (32, false)],
  [(21, false), (39, false)],
  [(22, false), (40, false)],
  [(23, false), (41, false)],
  [(21, false), (51, false)],
  [(22, false), (52, false)],
  [(23, false), (53, false)],
  [(21, false), (105, false)],
  [(22, false), (106, false)],
  [(23, false), (107, false)],
  [(24, false), (48, false)],
  [(25, false), (49, false)],
  [(26, false), (50, false)],
  [(24, false), (57, false)],
  [(25, false), (58, false)],
  [(26, false), (59, false)],
  [(24, false), (135, false)],
  [(25, false), (136, false)],
  [(26, false), (137, false)],
  [(27, false), (57, false)],
  [(28, false), (58, false)],
  [(29, false), (59, false)],
  [(27, false), (78, false)],
  [(28, false), (79, false)],
  [(29, false), (80, false)],
  [(27, false), (135, false)],
  [(28, false), (136, false)],
  [(29, false), (137, false)],
  [(30, false), (123, false)],
  [(31, false), (124, false)],
  [(32, false), (125, false)],
  [(33, false), (39, false)],
  [(34, false), (40, false)],
  [(35, false), (41, false)],
  [(33, false), (48, false)],
  [(34, false), (49, false)],
  [(35, false), (50, false)],
  [(33, false), (111, false)],
  [(34, false), (112, false)],
  [(35, false), (113, false)],
  [(33, false), (135, false)],
  [(34, false), (136, false)],
  [(35, false), (137, false)],
  [(36, false), (123, false)],
  [(37, false), (124, false)],
  [(38, false), (125, false)],
  [(39, false), (60, false)],
  [(40, false), (61, false)],
  [(41, false), (62, false)],
  [(39, false), (81, false)],
  [(40, false), (82, false)],
  [(41, false), (83, false)],
  [(39, false), (96, false)],
  [(40, false), (97, false)],
  [(41, false), (98, false)],
  [(39, false), (117, false)],
  [(40, false), (118, false)],
  [(41, false), (119, false)],
  [(42, false), (75, false)],
  [(43, false), (76, false)],
  [(44, false), (77, false)],
  [(42, false), (78, false)],
  [(43, false), (79, false)],
  [(44, false), (80, false)],
  [(42, false), (135, false)],
  [(43, false), (136, false)],
  [(44, false), (137, false)],
  [(45, false), (63, false)],
  [(46, false), (64, false)],
  [(47, false), (65, false)],
  [(45, false), (66, false)],
  [(46, false), (67, false)],
  [(47, false), (68, false)],
  [(45, false), (75, false)],
  [(46, false), (76, false)],
  [(47, false), (77, false)],
  [(45, false), (78, false)],
  [(46, false), (79, false)],
  [(47, false), (80, false)],
  [(48, false), (66, false)],
  [(49, false), (67, false)],
  [(50, false), (68, false)],
  [(48, false), (72, false)],
  [(49, false), (73, false)],
  [(50, false), (74, false)],
  [(51, false), (117, false)],
  [(52, false), (118, false)],
  [(53, false), (119, false)],
  [(54, false), (87, false)],
  [(55, false), (88, false)],
  [(56, false), (89, false)],
  [(57, false), (72, false)],
  [(58, false), (73, false)],
  [(59, false), (74, false)],
  [(57, false), (108, false)],
  [(58, false), (109, false)],
  [(59, false), (110, false)],
  [(57, false), (141, false)],
  [(58, false), (142, false)],
  [(59, false), (143, false)],
  [(57, false), (144, false)],
  [(58, false), (145, false)],
  [(59, false), (146, false)],
  [(60, false), (75, false)],
  [(61, false), (76, false)],
  [(62, false), (77, false)],
  [(60, false), (141, false)],
  [(61, false), (142, false)],
  [(62, false), (143, false)],
  [(60, false), (144, false)],
  [(61, false), (145, false)],
  [(62, false), (146, false)],
  [(63, false), (108, false)],
  [(64, false), (109, false)],
  [(65, false), (110, false)],
  [(63, false), (111, false)],
  [(64, false), (112, false)],
  [(65, false), (113, false)],
  [(66, false), (111, false)],
  [(67, false), (112, false)],
  [(68, false), (113, false)],
  [(66, false), (138, false)],
  [(67, false), (139, false)],
  [(68, false), (140, false)],
  [(69, false), (102, false)],
  [(70, false), (103, false)],
  [(71, false), (104, false)],
  [(72, false), (138, false)],
  [(73, false), (139, false)],
  [(74, false), (140, false)],
  [(75, false), (138, false)],
  [(76, false), (139, false)],
  [(77, false), (140, false)],
  [(81, false), (90, false)],
  [(82, false), (91, false)],
  [(83, false), (92, false)],
  [(81, false), (102, false)],
  [(82, false), (103, false)],
  [(83, false), (104, false)],
  [(84, false), (90, false)],
  [(85, false), (91, false)],
  [(86, false), (92, false)],
  [(84, false), (93, false)],
  [(85, false), (94, false)],
  [(86, false), (95, false)],
  [(84, false), (102, false)],
  [(85, false), (103, false)],
  [(86, false), (104, false)],
  [(87, false), (93, false)],
  [(88, false), (94, false)],
  [(89, false), (95, false)],
  [(87, false), (126, false)],
  [(88, false), (127, false)],
  [(89, false), (128, false)],
  [(87, false), (132, false)],
  [(88, false), (133, false)],
  [(89, false), (134, false)],
  [(90, false), (99, false)],
  [(91, false), (100, false)],
  [(92, false), (101, false)],
  [(90, false), (117, false)],
  [(91, false), (118, false)],
  [(92, false), (119, false)],
  [(93, false), (99, false)],
  [(94, false), (100, false)],
  [(95, false), (101, false)],
  [(96, false), (108, false)],
  [(97, false), (109, false)],
  [(98, false), (110, false)],
  [(96, false), (111, false)],
  [(97, false), (112, false)],
  [(98, false), (113, false)],
  [(96, false), (141, false)],
  [(97, false), (142, false)],
  [(98, false), (143, false)],
  [(99, false), (114, false)],
  [(100, false), (115, false)],
  [(101, false), (116, false)],
  [(99, false), (132, false)],
  [(100, false), (133, false)],
  [(101, false), (134, false)],
  [(102, false), (120, false)],
  [(103, false), (121, false)],
  [(104, false), (122, false)],
  [(105, false), (123, false)],
  [(106, false), (124, false)],
  [(107, false), (125, false)],
  [(105, false), (126, false)],
  [(106, false), (127, false)],
  [(107, false), (128, false)],
  [(114, false), (117, false)],
  [(115, false), (118, false)],
  [(116, false), (119, false)],
  [(138, false), (144, false)],
  [(139, false), (145, false)],
  [(140, false), (146, false)],
  [(15, true)],
  [(133, true)]
]

private def steps0 : List Step := [
  ([(111, false), (98, true), (144, true), (57, true), (141, true), (135, true), (139, true), (35, true)], [(175, (33, false)), (6, (34, true)), (173, (49, false)), (179, (136, false)), (10, (137, true)), (156, (26, false)), (307, (96, false)), (37, (97, true)), (311, (142, false)), (5, (143, true)), (237, (59, false)), (16, (58, true)), (152, (25, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (222, (74, false)), (230, (73, false)), (0, (72, true)), (239, (145, false)), (22, (146, true)), (265, (138, false)), (20, (140, true))], 333),
  ([(73, false), (35, true), (111, true), (46, true), (63, true), (98, true), (141, true), (57, true)], [(221, (49, false)), (230, (58, false)), (16, (59, true)), (234, (110, false)), (237, (143, false)), (5, (142, true)), (311, (97, false)), (37, (96, true)), (304, (108, false)), (27, (109, true)), (251, (64, false)), (18, (65, true)), (207, (47, false)), (3, (45, true)), (208, (66, false)), (255, (113, false)), (39, (112, true)), (176, (34, false)), (6, (33, true)), (172, (48, false)), (7, (50, true)), (219, (68, false)), (21, (67, true))], 257),
  ([(142, false), (67, true), (46, true), (63, true), (139, true), (73, true), (98, true), (57, true)], [(236, (58, false)), (16, (59, true)), (231, (74, false)), (0, (72, true)), (234, (110, false)), (265, (138, false)), (20, (140, true)), (261, (68, false)), (21, (66, true)), (208, (45, false)), (3, (47, true)), (207, (65, false)), (18, (64, true)), (251, (109, false)), (27, (108, true)), (304, (96, false)), (37, (97, true))], 311),
  ([(67, true), (98, true), (63, true), (111, true), (139, true), (144, true), (57, true), (141, true), (46, true), (73, true)], [(338, (142, false)), (5, (143, true)), (237, (59, false)), (16, (58, true)), (233, (109, false)), (239, (145, false)), (22, (146, true)), (333, (140, false)), (20, (138, true)), (259, (66, false)), (21, (68, true)), (258, (113, false)), (39, (112, true)), (254, (64, false)), (18, (65, true)), (252, (110, false)), (27, (108, true)), (304, (96, false)), (37, (97, true))], 308)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(58, false), (35, true), (135, true), (49, true), (144, true), (139, true)], [(152, (25, false)), (230, (73, false)), (239, (145, false)), (22, (146, true)), (333, (140, false)), (20, (138, true)), (265, (72, false)), (0, (74, true)), (222, (50, false)), (7, (48, true)), (148, (24, false)), (13, (26, true)), (156, (137, false)), (10, (136, true)), (172, (33, false)), (6, (34, true))], 179),
  ([(41, false), (63, true), (57, true), (135, true), (144, true), (139, true), (141, true), (46, true)], [(171, (35, false)), (192, (98, false)), (336, (111, false)), (337, (73, false)), (339, (67, true)), (218, (49, false)), (257, (112, false)), (39, (113, true)), (255, (65, false)), (18, (64, true)), (251, (109, false)), (340, (58, false)), (16, (59, true)), (234, (110, false)), (27, (108, true)), (237, (143, false)), (5, (142, true)), (304, (96, false)), (37, (97, true))], 311),
  ([(98, true), (73, true), (110, true), (46, true), (139, true), (142, false), (63, true), (57, true), (97, true)], [(37, (96, true)), (236, (58, false)), (16, (59, true)), (231, (74, false)), (0, (72, true)), (265, (138, false)), (20, (140, true)), (261, (68, false)), (304, (108, false)), (27, (109, true)), (251, (64, false)), (18, (65, true)), (207, (47, false)), (3, (45, true)), (208, (66, false)), (21, (67, true)), (255, (113, false)), (257, (112, false)), (39, (111, true))], 307),
  ([(67, false), (113, true), (34, true), (48, true)], [(218, (49, false)), (7, (50, true)), (174, (35, false)), (6, (33, true)), (175, (111, false)), (39, (112, true))], 257)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(73, true), (110, true), (46, true), (34, true), (63, true), (139, true), (142, false), (57, true), (97, true), (74, true)], [(0, (72, true)), (220, (48, false)), (265, (138, false)), (20, (140, true)), (261, (68, false)), (342, (98, true)), (309, (113, false)), (343, (67, false)), (21, (66, true)), (208, (45, false)), (3, (47, true)), (207, (65, false)), (18, (64, true)), (254, (112, false)), (39, (111, true))], 256),
  ([(48, false), (26, true), (34, true), (135, true)], [(148, (24, false)), (13, (25, true)), (155, (136, false)), (10, (137, true)), (172, (33, false)), (6, (35, true))], 180),
  ([(59, false), (63, true), (46, true), (34, true), (141, true), (57, true), (135, true), (139, true), (97, true)], [(153, (26, false)), (231, (74, false)), (234, (110, false)), (237, (143, false)), (5, (142, true)), (344, (73, true)), (221, (49, false)), (345, (48, false)), (7, (50, true)), (174, (35, false)), (6, (33, true)), (175, (111, false)), (219, (68, false)), (337, (98, true)), (309, (113, false)), (39, (112, true)), (254, (64, false)), (18, (65, true)), (207, (47, false)), (3, (45, true)), (208, (66, false)), (21, (67, true))], 257),
  ([(63, true), (139, true), (144, true), (135, true), (57, true), (141, true), (46, true), (39, true)], [(341, (41, false)), (36, (40, true)), (170, (34, false)), (191, (97, false)), (346, (59, false)), (16, (58, true)), (230, (73, false)), (233, (109, false)), (236, (142, false)), (5, (143, true)), (239, (145, false)), (22, (146, true)), (312, (98, false)), (37, (96, true)), (304, (108, false)), (27, (110, true)), (252, (65, false)), (18, (64, true)), (254, (112, false)), (307, (111, false)), (39, (113, true)), (177, (35, false)), (6, (33, true)), (172, (48, false)), (258, (68, false)), (333, (140, false)), (20, (138, true)), (259, (66, false)), (21, (67, true)), (218, (49, false)), (7, (50, true)), (222, (74, false)), (0, (72, true))], 265)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(76, false), (135, true), (144, true), (57, true), (78, true), (141, true), (39, true)], [(212, (46, false)), (269, (139, false)), (347, (63, true)), (85, (9, false)), (205, (45, false)), (3, (47, true)), (210, (68, false)), (216, (80, false)), (32, (79, true)), (89, (10, false)), (44, (11, true)), (84, (59, false)), (16, (58, true)), (152, (25, false)), (230, (73, false)), (239, (145, false)), (22, (146, true)), (253, (111, false)), (333, (140, false)), (20, (138, true)), (259, (66, false)), (21, (67, true)), (218, (49, false)), (257, (112, false)), (39, (113, true)), (177, (35, false)), (265, (72, false)), (0, (74, true)), (222, (50, false)), (7, (48, true)), (148, (24, false)), (13, (26, true)), (156, (137, false)), (10, (136, true)), (172, (33, false)), (6, (34, true))], 179),
  ([(67, false), (135, true), (144, true), (57, true), (141, true), (39, true), (47, true)], [(209, (46, false)), (3, (45, true)), (205, (63, false)), (218, (49, false)), (257, (112, false)), (260, (139, false)), (341, (41, false)), (36, (40, true)), (170, (34, false)), (191, (97, false)), (346, (59, false)), (16, (58, true)), (230, (73, false)), (236, (142, false)), (5, (143, true)), (239, (145, false)), (22, (146, true)), (312, (98, false)), (37, (96, true)), (307, (111, false)), (39, (113, true)), (177, (35, false)), (6, (33, true)), (172, (48, false)), (7, (50, true)), (222, (74, false)), (0, (72, true)), (265, (138, false)), (20, (140, true))], 333),
  ([(63, false), (135, true), (67, true), (140, true), (144, true), (57, true), (78, true), (47, true)], [(85, (9, false)), (205, (45, false)), (3, (46, true)), (215, (79, false)), (32, (80, true)), (90, (11, false)), (44, (10, true)), (83, (58, false)), (16, (59, true)), (153, (26, false)), (231, (74, false)), (240, (146, false)), (22, (145, true)), (253, (111, false)), (332, (139, false)), (20, (138, true)), (259, (66, false)), (21, (68, true)), (219, (50, false)), (258, (113, false)), (39, (112, true)), (176, (34, false)), (265, (72, false)), (0, (73, true)), (221, (49, false)), (7, (48, true)), (148, (24, false)), (13, (25, true)), (155, (136, false)), (10, (137, true)), (172, (33, false)), (6, (35, true))], 180),
  ([(34, false), (139, true), (57, true), (141, true), (135, true), (144, true), (113, true), (39, true)], [(170, (40, false)), (36, (41, true)), (173, (49, false)), (176, (112, false)), (39, (111, true)), (179, (136, false)), (10, (137, true)), (156, (26, false)), (192, (98, false)), (307, (96, false)), (37, (97, true)), (311, (142, false)), (5, (143, true)), (237, (59, false)), (16, (58, true)), (152, (25, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (222, (74, false)), (230, (73, false)), (0, (72, true)), (239, (145, false)), (22, (146, true)), (265, (138, false)), (20, (140, true))], 333)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(59, false), (50, true), (72, true), (34, true), (135, true)], [(153, (26, false)), (231, (74, false)), (0, (73, true)), (221, (49, false)), (7, (48, true)), (148, (24, false)), (13, (25, true)), (155, (136, false)), (10, (137, true)), (172, (33, false)), (6, (35, true))], 180),
  ([(139, true), (113, true), (57, true), (141, true), (135, true), (144, true), (39, true), (110, true), (67, true), (140, true)], [(20, (138, true)), (259, (66, false)), (21, (68, true)), (219, (50, false)), (265, (72, false)), (351, (34, false)), (352, (59, false)), (16, (58, true)), (233, (109, false)), (27, (108, true)), (236, (142, false)), (5, (143, true)), (304, (96, false)), (312, (98, false)), (37, (97, true)), (191, (40, false)), (36, (41, true)), (171, (35, false)), (6, (33, true)), (175, (111, false)), (39, (112, true))], 308),
  ([(65, false), (135, true), (67, true), (39, true), (141, true), (57, true), (144, true), (140, true)], [(252, (110, false)), (255, (113, false)), (353, (139, true)), (332, (145, false)), (22, (146, true)), (240, (59, false)), (16, (58, true)), (152, (25, false)), (233, (109, false)), (27, (108, true)), (236, (142, false)), (5, (143, true)), (304, (96, false)), (312, (98, false)), (37, (97, true)), (191, (40, false)), (36, (41, true)), (171, (35, false)), (308, (112, false)), (39, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (179, (136, false)), (10, (137, true)), (156, (26, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (219, (68, false)), (21, (66, true))], 256),
  ([(27, false), (39, true), (141, true), (144, true), (75, true)], [(157, (57, false)), (160, (78, false)), (163, (135, false)), (348, (76, false)), (46, (77, true)), (213, (47, false)), (270, (140, false)), (349, (67, false)), (350, (63, false)), (354, (65, false)), (18, (64, true)), (206, (46, false)), (3, (45, true)), (208, (66, false)), (21, (68, true)), (219, (50, false)), (254, (112, false)), (258, (113, false)), (39, (111, true)), (175, (33, false)), (307, (96, false)), (347, (139, true)), (332, (145, false)), (22, (146, true)), (240, (59, false)), (16, (58, true)), (152, (25, false)), (236, (142, false)), (5, (143, true)), (312, (98, false)), (37, (97, true)), (191, (40, false)), (36, (41, true)), (171, (35, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (148, (24, false)), (13, (26, true)), (156, (137, false)), (10, (136, true))], 179)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(139, false), (9, true), (79, true), (108, true), (98, true), (112, true), (49, true), (75, true), (72, true)], [(260, (67, false)), (266, (73, false)), (0, (74, true)), (222, (50, false)), (7, (48, true)), (217, (66, false)), (21, (68, true)), (210, (47, false)), (258, (113, false)), (39, (111, true)), (253, (63, false)), (307, (96, false)), (37, (97, true)), (305, (109, false)), (27, (110, true)), (252, (65, false)), (18, (64, true)), (86, (10, false)), (44, (11, true)), (90, (80, false)), (32, (78, true)), (206, (46, false)), (3, (45, true))], 214),
  ([(111, false), (67, true), (9, true), (108, true), (98, true), (79, true)], [(253, (63, false)), (256, (66, false)), (21, (68, true)), (210, (47, false)), (307, (96, false)), (37, (97, true)), (305, (109, false)), (27, (110, true)), (252, (65, false)), (18, (64, true)), (86, (10, false)), (44, (11, true)), (90, (80, false)), (32, (78, true)), (206, (46, false)), (3, (45, true))], 214),
  ([(67, true), (66, true), (112, true), (9, true), (108, true), (98, true), (79, true)], [(21, (68, true)), (210, (47, false)), (258, (113, false)), (39, (111, true)), (253, (63, false)), (307, (96, false)), (37, (97, true)), (305, (109, false)), (27, (110, true)), (252, (65, false)), (18, (64, true)), (86, (10, false)), (44, (11, true)), (90, (80, false)), (32, (78, true)), (206, (46, false)), (3, (45, true))], 214),
  ([(47, false), (44, true), (79, true), (75, true)], [(213, (77, false)), (46, (76, true)), (197, (43, false)), (2, (42, true)), (199, (78, false)), (32, (80, true))], 216)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(108, false), (64, true), (135, true), (39, true), (141, true), (67, true), (144, true), (140, true)], [(232, (57, false)), (250, (63, false)), (18, (65, true)), (252, (110, false)), (255, (113, false)), (304, (96, false)), (353, (139, true)), (332, (145, false)), (22, (146, true)), (240, (59, false)), (16, (58, true)), (152, (25, false)), (236, (142, false)), (5, (143, true)), (312, (98, false)), (37, (97, true)), (191, (40, false)), (36, (41, true)), (171, (35, false)), (308, (112, false)), (39, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (179, (136, false)), (10, (137, true)), (156, (26, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (219, (68, false)), (21, (66, true))], 256),
  ([(78, false), (58, true), (144, true), (79, true), (98, true), (112, true), (49, true), (75, true), (44, true), (135, true), (39, true), (141, true)], [(88, (9, false)), (199, (42, false)), (2, (43, true)), (197, (76, false)), (46, (77, true)), (213, (47, false)), (214, (45, false)), (3, (46, true)), (206, (64, false)), (209, (67, false)), (270, (140, false)), (360, (108, false)), (357, (111, false)), (39, (113, true)), (258, (68, false)), (21, (66, true)), (217, (48, false)), (7, (50, true)), (222, (74, false)), (259, (138, false)), (20, (139, true)), (266, (73, false)), (0, (72, true)), (229, (57, false)), (16, (59, true)), (240, (146, false)), (22, (145, true))], 332),
  ([(66, false), (78, true), (135, true), (144, true), (75, true), (112, true), (49, true), (44, true), (79, true)], [(32, (80, true)), (90, (11, false)), (208, (45, false)), (216, (47, false)), (3, (46, true)), (206, (64, false)), (212, (76, false)), (46, (77, true)), (217, (48, false)), (7, (50, true)), (222, (74, false)), (256, (111, false)), (39, (113, true)), (255, (65, false)), (18, (63, true)), (85, (9, false)), (44, (10, true)), (83, (58, false)), (259, (138, false)), (270, (140, false)), (20, (139, true)), (266, (73, false)), (0, (72, true)), (229, (57, false)), (16, (59, true)), (240, (146, false)), (22, (145, true))], 332),
  ([(67, true), (112, true), (66, true), (98, true), (79, true), (58, true), (141, true)], [(21, (68, true)), (210, (47, false)), (258, (113, false)), (39, (111, true)), (253, (63, false)), (307, (96, false)), (37, (97, true)), (305, (109, false)), (311, (142, false)), (5, (143, true)), (237, (59, false)), (16, (57, true)), (82, (9, false)), (232, (108, false)), (27, (110, true)), (252, (65, false)), (18, (64, true)), (86, (10, false)), (44, (11, true)), (90, (80, false)), (32, (78, true)), (206, (46, false)), (3, (45, true))], 214)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(34, false), (135, true), (144, true), (141, true), (39, true), (75, true)], [(170, (40, false)), (36, (41, true)), (173, (49, false)), (176, (112, false)), (179, (136, false)), (10, (137, true)), (165, (29, false)), (192, (98, false)), (204, (44, false)), (355, (27, false)), (47, (28, true)), (158, (58, false)), (161, (79, false)), (359, (47, false)), (361, (78, false)), (32, (80, true)), (90, (11, false)), (362, (66, false)), (363, (67, true)), (209, (46, false)), (3, (45, true)), (205, (63, false)), (260, (139, false)), (341, (57, true)), (82, (9, false)), (44, (10, true)), (86, (64, false)), (18, (65, true)), (232, (108, false)), (252, (110, false)), (27, (109, true)), (255, (113, false)), (39, (111, true)), (305, (97, false)), (37, (96, true))], 307),
  ([(65, false), (67, false), (135, true), (79, true), (34, true), (27, true)], [(207, (47, false)), (209, (46, false)), (3, (45, true)), (214, (78, false)), (32, (80, true)), (162, (29, false)), (47, (28, true)), (164, (136, false)), (10, (137, true)), (180, (35, false)), (6, (33, true)), (175, (111, false)), (255, (113, false)), (39, (112, true))], 257),
  ([(47, true), (65, true), (79, true), (144, true), (135, true), (141, true), (39, true), (67, false)], [(209, (46, false)), (3, (45, true)), (205, (63, false)), (18, (64, true)), (86, (10, false)), (214, (78, false)), (32, (80, true)), (90, (11, false)), (44, (9, true)), (82, (57, false)), (218, (49, false)), (254, (112, false)), (260, (139, false)), (341, (41, false)), (36, (40, true)), (170, (34, false)), (191, (97, false)), (346, (59, false)), (16, (58, true)), (230, (73, false)), (236, (142, false)), (5, (143, true)), (239, (145, false)), (22, (146, true)), (312, (98, false)), (37, (96, true)), (307, (111, false)), (39, (113, true)), (177, (35, false)), (6, (33, true)), (172, (48, false)), (7, (50, true)), (222, (74, false)), (0, (72, true)), (265, (138, false)), (20, (140, true))], 333),
  ([(57, false), (65, true), (112, true), (39, true), (34, true), (49, true), (25, true)], [(151, (24, false)), (13, (26, true)), (150, (50, false)), (7, (48, true)), (172, (33, false)), (6, (35, true)), (171, (41, false)), (36, (40, true)), (177, (113, false)), (39, (111, true)), (191, (97, false)), (232, (108, false)), (253, (63, false)), (18, (64, true)), (251, (109, false)), (27, (110, true)), (306, (98, false)), (37, (96, true))], 307)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(67, false), (79, true), (144, true), (141, true), (39, true), (135, true), (75, true)], [(218, (49, false)), (257, (112, false)), (260, (139, false)), (355, (27, false)), (364, (34, false)), (365, (65, false)), (366, (47, true)), (213, (77, false)), (46, (76, true)), (197, (43, false)), (216, (80, false)), (32, (78, true)), (199, (42, false)), (2, (44, true)), (204, (137, false)), (10, (136, true)), (155, (25, false)), (164, (28, false)), (47, (29, true)), (159, (59, false)), (367, (57, false)), (16, (58, true)), (230, (73, false)), (236, (142, false)), (5, (143, true)), (239, (145, false)), (22, (146, true)), (312, (98, false)), (333, (140, false)), (20, (138, true)), (265, (72, false)), (0, (74, true)), (222, (50, false)), (7, (48, true)), (172, (33, false)), (6, (35, true)), (171, (41, false)), (36, (40, true)), (177, (113, false)), (39, (111, true)), (191, (97, false)), (37, (96, true))], 307),
  ([(29, false), (47, true), (75, true), (135, true), (79, true)], [(162, (80, false)), (32, (78, true)), (165, (137, false)), (10, (136, true)), (199, (42, false)), (203, (43, false)), (2, (44, true)), (198, (77, false)), (46, (76, true)), (212, (46, false)), (3, (45, true))], 214),
  ([(79, true), (66, true), (135, true), (39, true), (144, true), (75, true), (141, true)], [(355, (27, false)), (364, (34, false)), (368, (67, false)), (21, (68, true)), (210, (47, false)), (219, (50, false)), (261, (140, false)), (369, (29, false)), (47, (28, true)), (158, (58, false)), (164, (136, false)), (10, (137, true)), (156, (26, false)), (180, (35, false)), (6, (33, true)), (172, (48, false)), (7, (49, true)), (149, (25, false)), (13, (24, true)), (151, (57, false)), (16, (59, true)), (221, (73, false)), (231, (74, false)), (0, (72, true)), (240, (146, false)), (22, (145, true)), (265, (138, false)), (20, (139, true))], 332),
  ([(111, false), (98, true), (39, true), (34, true)], [(175, (33, false)), (6, (35, true)), (171, (41, false)), (36, (40, true)), (191, (97, false)), (37, (96, true))], 307)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(67, true), (111, true), (46, true), (135, true), (39, true), (141, true), (57, true), (144, true), (140, true), (66, true)], [(21, (68, true)), (210, (47, false)), (3, (45, true)), (205, (63, false)), (258, (113, false)), (39, (112, true)), (254, (64, false)), (18, (65, true)), (252, (110, false)), (308, (97, false)), (347, (139, true)), (332, (145, false)), (22, (146, true)), (240, (59, false)), (16, (58, true)), (233, (109, false)), (27, (108, true)), (236, (142, false)), (5, (143, true)), (304, (96, false)), (37, (98, true))], 312),
  ([(57, true), (46, true), (144, true), (135, true), (39, true), (141, true), (66, true), (34, true), (59, true)], [(16, (58, true)), (230, (73, false)), (236, (142, false)), (5, (143, true)), (239, (145, false)), (22, (146, true)), (312, (98, false)), (333, (140, false)), (371, (111, false)), (372, (67, true)), (218, (49, false)), (257, (112, false)), (39, (113, true)), (177, (35, false)), (6, (33, true)), (172, (48, false)), (7, (50, true)), (222, (74, false)), (0, (72, true)), (260, (139, false)), (20, (138, true))], 265),
  ([(67, false), (57, false), (39, true), (34, true), (65, true), (25, true)], [(151, (24, false)), (13, (26, true)), (150, (50, false)), (218, (49, false)), (7, (48, true)), (172, (33, false)), (6, (35, true)), (171, (41, false)), (36, (40, true)), (177, (113, false)), (191, (97, false)), (232, (108, false)), (257, (112, false)), (39, (111, true)), (253, (63, false)), (18, (64, true)), (251, (109, false)), (27, (110, true)), (306, (98, false)), (37, (96, true))], 307),
  ([(66, true), (135, true), (144, true), (39, true), (141, true), (75, true)], [(355, (27, false)), (364, (34, false)), (370, (79, true)), (89, (10, false)), (161, (28, false)), (47, (29, true)), (159, (59, false)), (165, (137, false)), (10, (136, true)), (155, (25, false)), (215, (46, false)), (373, (57, true)), (82, (9, false)), (44, (11, true)), (87, (65, false)), (232, (108, false)), (374, (67, false)), (21, (68, true)), (210, (47, false)), (3, (45, true)), (205, (63, false)), (18, (64, true)), (251, (109, false)), (27, (110, true)), (254, (112, false)), (258, (113, false)), (39, (111, true)), (175, (33, false)), (6, (35, true)), (171, (41, false)), (36, (40, true)), (191, (97, false)), (306, (98, false)), (37, (96, true))], 307)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(26, false), (72, true), (135, true), (45, true), (138, true), (27, true), (75, true), (48, true)], [(150, (50, false)), (7, (49, true)), (156, (137, false)), (10, (136, true)), (164, (28, false)), (47, (29, true)), (162, (80, false)), (203, (43, false)), (221, (73, false)), (0, (74, true)), (267, (140, false)), (20, (139, true)), (269, (76, false)), (46, (77, true)), (198, (44, false)), (2, (42, true)), (199, (78, false)), (32, (79, true)), (213, (47, false)), (3, (46, true))], 215),
  ([(57, false), (66, false), (75, true), (135, true)], [(151, (24, false)), (157, (27, false)), (208, (45, false)), (217, (48, false)), (229, (72, false)), (259, (138, false)), (376, (26, false)), (13, (25, true)), (149, (49, false)), (7, (50, true)), (155, (136, false)), (10, (137, true)), (165, (29, false)), (47, (28, true)), (161, (79, false)), (204, (44, false)), (222, (74, false)), (0, (73, true)), (266, (139, false)), (20, (140, true)), (270, (77, false)), (46, (76, true)), (197, (43, false)), (2, (42, true)), (199, (78, false)), (32, (80, true)), (212, (46, false)), (3, (47, true))], 216),
  ([(137, false), (79, true), (57, true), (66, false), (75, true), (144, true), (27, true)], [(165, (29, false)), (47, (28, true)), (158, (58, false)), (16, (59, true)), (204, (44, false)), (208, (45, false)), (240, (146, false)), (22, (145, true)), (259, (138, false)), (332, (139, false)), (20, (140, true)), (270, (77, false)), (46, (76, true)), (197, (43, false)), (2, (42, true)), (199, (78, false)), (32, (80, true)), (212, (46, false)), (3, (47, true))], 216),
  ([(79, true), (135, true), (75, true), (144, true), (27, true), (66, false)], [(259, (138, false)), (377, (57, false)), (378, (137, false)), (10, (136, true)), (164, (28, false)), (47, (29, true)), (159, (59, false)), (16, (58, true)), (162, (80, false)), (32, (78, true)), (199, (42, false)), (203, (43, false)), (2, (44, true)), (198, (77, false)), (46, (76, true)), (239, (145, false)), (22, (146, true)), (269, (139, false)), (20, (140, true))], 333)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(135, true), (144, true), (75, true), (39, true), (141, true)], [(355, (27, false)), (375, (66, true)), (208, (45, false)), (259, (138, false)), (377, (57, false)), (379, (79, true)), (161, (28, false)), (47, (29, true)), (159, (59, false)), (16, (58, true)), (215, (46, false)), (3, (47, true)), (213, (77, false)), (46, (76, true)), (239, (145, false)), (22, (146, true)), (269, (139, false)), (20, (140, true))], 333),
  ([(124, false), (20, true), (1, true)], [(131, (19, false)), (41, (18, true)), (49, (0, false)), (14, (2, true)), (54, (38, false)), (182, (37, false)), (17, (36, true)), (103, (15, false))], 334),
  ([(4, false), (103, true), (83, true)], [(65, (82, false)), (33, (81, true)), (68, (121, false)), (274, (102, false)), (42, (104, true)), (321, (122, false)), (15, (120, true)), (118, (15, false))], 334),
  ([(105, false), (124, true), (23, true)], [(145, (21, false)), (30, (22, true)), (137, (31, false)), (322, (123, false)), (45, (125, true)), (168, (32, false)), (4, (30, true)), (100, (15, false))], 334)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([(128, false), (105, true), (8, true), (4, true)], [(96, (14, false)), (327, (107, false)), (29, (106, true)), (80, (7, false)), (35, (6, true)), (61, (3, false)), (26, (5, true)), (72, (131, false)), (73, (12, false)), (43, (13, true)), (98, (130, false)), (31, (129, true)), (121, (15, false))], 334),
  ([(95, false), (4, true), (8, true), (23, true), (1, true)], [(129, (20, false)), (288, (89, false)), (335, (133, true)), (293, (88, false)), (12, (87, true)), (289, (126, false)), (381, (124, false)), (383, (105, false)), (384, (128, false)), (1, (127, true)), (134, (19, false)), (41, (18, true)), (130, (123, false)), (45, (125, true)), (324, (107, false)), (29, (106, true))], 326),
  ([(70, false), (86, true), (23, true), (8, true), (93, true), (83, true)], [(56, (1, false)), (263, (103, false)), (334, (15, true)), (100, (30, false)), (103, (36, false)), (121, (129, false)), (382, (4, false)), (385, (95, false)), (11, (94, true)), (128, (19, false)), (281, (85, false)), (9, (84, true)), (58, (0, false)), (14, (2, true)), (51, (20, false)), (41, (18, true)), (54, (38, false)), (17, (37, true)), (130, (123, false)), (133, (126, false)), (182, (124, false)), (45, (125, true)), (168, (32, false)), (4, (31, true)), (137, (22, false)), (30, (21, true)), (145, (105, false)), (324, (107, false)), (29, (106, true)), (80, (7, false)), (35, (6, true)), (61, (3, false)), (26, (5, true)), (72, (131, false)), (31, (130, true)), (73, (12, false)), (98, (13, false)), (43, (14, true)), (96, (128, false)), (1, (127, true))], 326),
  ([(103, false), (4, true), (83, true)], [(275, (82, false)), (33, (81, true)), (64, (3, false)), (26, (5, true)), (69, (122, false)), (320, (121, false)), (15, (120, true)), (118, (15, false))], 334)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : prefixOK db12 steps12 = true := by decide +kernel

private def db13 : List Clause := extend db12 steps12

private def steps13 : List Step := [
  ([(4, true), (93, true), (8, true), (23, true), (86, true), (83, true)], [(334, (15, true)), (112, (69, false)), (121, (129, false)), (335, (133, true)), (293, (88, false)), (386, (70, false)), (40, (71, true)), (57, (2, false)), (264, (104, false)), (387, (103, false)), (42, (102, true)), (283, (84, false)), (9, (85, true)), (59, (1, false)), (14, (0, true)), (49, (18, false)), (281, (94, false)), (11, (95, true)), (129, (20, false)), (41, (19, true)), (131, (124, false)), (134, (127, false)), (288, (89, false)), (12, (87, true)), (289, (126, false)), (1, (128, true)), (96, (14, false)), (327, (107, false)), (383, (105, false)), (29, (106, true)), (80, (7, false)), (35, (6, true)), (61, (3, false)), (26, (5, true)), (72, (131, false)), (31, (130, true)), (73, (12, false)), (43, (13, true))], 98),
  ([(92, false), (23, true), (8, true)], [(273, (83, false)), (279, (86, false)), (297, (101, false)), (334, (15, true)), (103, (36, false)), (109, (54, false)), (112, (69, false)), (121, (129, false)), (335, (133, true)), (293, (88, false)), (317, (100, false)), (8, (99, true)), (301, (93, false)), (386, (70, false)), (40, (71, true)), (57, (2, false)), (264, (104, false)), (388, (4, true)), (62, (7, false)), (35, (6, true)), (65, (82, false)), (33, (81, true)), (71, (130, false)), (31, (131, true)), (73, (12, false)), (79, (105, false)), (99, (14, false)), (43, (13, true)), (92, (55, false)), (25, (56, true)), (95, (127, false)), (228, (89, false)), (12, (87, true)), (274, (102, false)), (42, (103, true)), (284, (85, false)), (9, (84, true)), (58, (0, false)), (14, (1, true)), (50, (19, false)), (53, (37, false)), (17, (38, true)), (183, (125, false)), (289, (126, false)), (1, (128, true)), (135, (20, false)), (41, (18, true)), (130, (123, false)), (45, (124, true)), (323, (106, false)), (29, (107, true))], 327),
  ([(1, false), (124, true), (20, true)], [(50, (19, false)), (41, (18, true)), (53, (37, false)), (130, (123, false)), (45, (125, true)), (183, (38, false)), (17, (36, true)), (103, (15, false))], 334),
  ([(4, false), (83, true), (8, true)], [(62, (7, false)), (35, (6, true)), (65, (82, false)), (33, (81, true)), (68, (121, false)), (71, (130, false)), (73, (12, false)), (79, (105, false)), (274, (102, false)), (334, (15, true)), (109, (54, false)), (112, (69, false)), (118, (120, false)), (15, (122, true)), (121, (129, false)), (31, (131, true)), (99, (14, false)), (43, (13, true)), (92, (55, false)), (25, (56, true)), (95, (127, false)), (228, (89, false)), (321, (104, false)), (42, (103, true)), (263, (70, false)), (40, (71, true)), (57, (2, false)), (284, (85, false)), (335, (133, true)), (293, (88, false)), (12, (87, true)), (286, (93, false)), (289, (126, false)), (1, (128, true)), (135, (20, false)), (327, (107, false)), (29, (106, true)), (323, (124, false)), (390, (1, false)), (14, (0, true)), (49, (18, false)), (41, (19, true)), (58, (84, false)), (9, (86, true)), (128, (94, false)), (11, (95, true))], 282)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass13 : prefixOK db13 steps13 = true := by decide +kernel

private def db14 : List Clause := extend db13 steps13

private def steps14 : List Step := [
  ([(93, false), (103, true), (83, true), (92, true), (119, true)], [(280, (84, false)), (301, (99, false)), (334, (15, true)), (115, (114, false)), (335, (133, true)), (317, (100, false)), (8, (101, true)), (315, (116, false)), (24, (115, true)), (329, (118, false)), (19, (117, true)), (298, (90, false)), (23, (91, true)), (272, (82, false)), (33, (81, true)), (274, (102, false)), (42, (104, true)), (278, (85, false)), (9, (86, true))], 285),
  ([(41, false), (8, true)], [(141, (23, false)), (189, (83, false)), (195, (119, false)), (334, (15, true)), (115, (114, false)), (335, (133, true)), (317, (100, false)), (389, (92, false)), (391, (4, false)), (387, (103, false)), (392, (93, false)), (388, (86, true)), (285, (104, false)), (42, (102, true)), (274, (81, false)), (33, (82, true)), (272, (91, false)), (23, (90, true)), (295, (99, false)), (8, (101, true)), (298, (117, false)), (19, (118, true)), (315, (116, false)), (24, (115, true))], 329),
  ([(57, true), (46, true), (139, true), (144, true), (141, true), (39, true), (34, true), (33, true), (59, true)], [(6, (35, true)), (16, (58, true)), (171, (41, false)), (36, (40, true)), (177, (113, false)), (191, (97, false)), (233, (109, false)), (236, (142, false)), (5, (143, true)), (239, (145, false)), (22, (146, true)), (312, (98, false)), (37, (96, true)), (304, (108, false)), (27, (110, true)), (252, (65, false)), (307, (111, false)), (39, (112, true)), (254, (64, false)), (18, (63, true)), (205, (45, false)), (3, (47, true)), (210, (68, false)), (257, (67, false)), (21, (66, true)), (259, (138, false)), (20, (140, true))], 333),
  ([(64, false), (34, true), (39, true), (33, true), (108, true)], [(6, (35, true)), (171, (41, false)), (36, (40, true)), (177, (113, false)), (191, (97, false)), (251, (109, false)), (27, (110, true)), (254, (112, false)), (39, (111, true)), (306, (98, false)), (37, (96, true))], 307)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass14 : prefixOK db14 steps14 = true := by decide +kernel

private def db15 : List Clause := extend db14 steps14

private def steps15 : List Step := [
  ([(79, false), (39, true), (144, true), (141, true), (75, true)], [(89, (10, false)), (161, (28, false)), (200, (43, false)), (215, (46, false)), (355, (27, false)), (47, (29, true)), (159, (59, false)), (380, (135, true)), (178, (33, false)), (202, (42, false)), (2, (44, true)), (78, (8, false)), (198, (77, false)), (46, (76, true)), (269, (139, false)), (393, (41, false)), (36, (40, true)), (170, (34, false)), (6, (35, true)), (174, (50, false)), (177, (113, false)), (394, (57, true)), (82, (9, false)), (44, (11, true)), (87, (65, false)), (229, (72, false)), (232, (108, false)), (395, (64, false)), (18, (63, true)), (205, (45, false)), (3, (47, true)), (210, (68, false)), (253, (111, false)), (39, (112, true)), (257, (67, false)), (21, (66, true)), (217, (48, false)), (7, (49, true)), (221, (73, false)), (0, (74, true)), (259, (138, false)), (20, (140, true))], 267),
  ([(66, false), (139, true), (72, true), (50, true)], [(217, (48, false)), (7, (49, true)), (221, (73, false)), (0, (74, true)), (259, (138, false)), (20, (140, true))], 267),
  ([(93, true), (1, true), (86, true), (105, true), (8, true), (4, true), (83, true)], [(335, (133, true)), (293, (88, false)), (384, (128, false)), (388, (23, true)), (147, (107, false)), (29, (106, true)), (326, (127, false)), (1, (126, true)), (133, (18, false)), (289, (87, false)), (12, (89, true)), (288, (95, false)), (11, (94, true)), (128, (19, false)), (41, (20, true)), (51, (2, false)), (14, (0, true)), (58, (84, false)), (9, (85, true))], 281),
  ([(44, false), (67, true), (141, true), (39, true), (34, true), (144, true), (75, true)], [(198, (77, false)), (46, (76, true)), (201, (80, false)), (212, (46, false)), (269, (139, false)), (380, (135, true)), (154, (24, false)), (178, (33, false)), (6, (35, true)), (174, (50, false)), (396, (79, false)), (32, (78, true)), (214, (45, false)), (3, (47, true)), (210, (68, false)), (21, (66, true)), (217, (48, false)), (7, (49, true)), (149, (25, false)), (13, (26, true)), (153, (59, false)), (221, (73, false)), (259, (138, false)), (20, (140, true)), (267, (74, false)), (0, (72, true)), (229, (57, false)), (16, (58, true)), (239, (145, false)), (22, (146, true))], 333)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass15 : prefixOK db15 steps15 = true := by decide +kernel

private def db16 : List Clause := extend db15 steps15

private def steps16 : List Step := [
  ([(4, true), (6, false), (8, true), (82, true)], [(61, (3, false)), (26, (5, true)), (66, (83, false)), (33, (81, true)), (69, (122, false)), (79, (105, false)), (271, (90, false)), (274, (102, false)), (334, (15, true)), (112, (69, false)), (118, (120, false)), (15, (121, true)), (320, (103, false)), (42, (104, true)), (264, (71, false)), (40, (70, true)), (56, (1, false)), (285, (86, false)), (335, (133, true)), (317, (100, false)), (398, (93, true)), (280, (84, false)), (9, (85, true)), (278, (91, false)), (23, (92, true)), (297, (101, false)), (8, (99, true))], 301),
  ([(103, false), (93, true), (20, true), (1, true)], [(263, (70, false)), (284, (85, false)), (334, (15, true)), (112, (69, false)), (40, (71, true)), (57, (2, false)), (14, (0, true)), (49, (18, false)), (41, (19, true)), (58, (84, false)), (9, (86, true)), (128, (94, false)), (11, (95, true))], 282),
  ([(86, false), (20, true), (93, true), (1, true)], [(60, (2, false)), (14, (0, true)), (49, (18, false)), (41, (19, true)), (128, (94, false)), (11, (95, true))], 282),
  ([(6, false), (8, true), (82, true)], [(73, (12, false)), (79, (105, false)), (334, (15, true)), (109, (54, false)), (118, (120, false)), (121, (129, false)), (335, (133, true)), (293, (88, false)), (317, (100, false)), (400, (4, true)), (68, (121, false)), (15, (122, true)), (71, (130, false)), (31, (131, true)), (99, (14, false)), (43, (13, true)), (92, (55, false)), (25, (56, true)), (95, (127, false)), (228, (89, false)), (12, (87, true)), (286, (93, false)), (289, (126, false)), (1, (128, true)), (135, (20, false)), (321, (104, false)), (327, (107, false)), (29, (106, true)), (323, (124, false)), (390, (1, false)), (391, (83, true)), (273, (92, false)), (401, (103, false)), (42, (102, true)), (283, (84, false)), (402, (86, false)), (9, (85, true)), (278, (91, false)), (23, (90, true)), (281, (94, false)), (11, (95, true)), (295, (99, false)), (8, (101, true))], 303)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass16 : prefixOK db16 steps16 = true := by decide +kernel

private def db17 : List Clause := extend db16 steps16

private def steps17 : List Step := [
  ([(8, true), (144, true), (141, true), (39, true), (75, true)], [(380, (135, true)), (178, (33, false)), (202, (42, false)), (393, (41, false)), (36, (40, true)), (170, (34, false)), (6, (35, true)), (177, (113, false)), (188, (82, false)), (191, (97, false)), (396, (79, false)), (403, (6, false)), (35, (7, true)), (77, (43, false)), (2, (44, true)), (198, (77, false)), (46, (76, true)), (201, (80, false)), (32, (78, true)), (88, (9, false)), (212, (46, false)), (214, (45, false)), (3, (47, true)), (207, (65, false)), (399, (67, true)), (257, (112, false)), (39, (111, true)), (253, (63, false)), (18, (64, true)), (86, (10, false)), (44, (11, true)), (84, (59, false)), (251, (109, false)), (307, (96, false)), (37, (98, true)), (306, (110, false)), (27, (108, true)), (232, (57, false)), (16, (58, true)), (236, (142, false)), (5, (143, true))], 312),
  ([(85, false), (92, true), (93, true)], [(278, (91, false)), (23, (90, true)), (281, (94, false)), (11, (95, true)), (295, (99, false)), (303, (101, false)), (8, (100, true)), (317, (133, false))], 335),
  ([(83, false), (1, true), (93, true), (86, true)], [(273, (92, false)), (276, (104, false)), (334, (15, true)), (112, (69, false)), (405, (85, false)), (9, (84, true)), (58, (0, false)), (14, (2, true)), (57, (71, false)), (40, (70, true)), (263, (103, false)), (42, (102, true))], 283),
  ([(126, false), (14, true)], [(94, (12, false)), (43, (13, true)), (92, (55, false)), (289, (87, false)), (334, (15, true)), (109, (54, false)), (25, (56, true)), (228, (89, false)), (12, (88, true)), (293, (133, false))], 335)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass17 : prefixOK db17 steps17 = true := by decide +kernel

private def db18 : List Clause := extend db17 steps17

private def steps18 : List Step := [
  ([(58, false), (66, true), (98, true), (112, true), (79, true), (47, true), (27, true)], [(83, (10, false)), (158, (28, false)), (47, (29, true)), (162, (80, false)), (32, (78, true)), (88, (9, false)), (44, (11, true)), (87, (65, false)), (214, (45, false)), (3, (46, true)), (206, (64, false)), (18, (63, true)), (209, (67, false)), (21, (68, true)), (253, (111, false)), (39, (113, true))], 258),
  ([(66, true), (59, true), (112, true), (79, true), (47, true), (141, true), (98, true), (27, true)], [(408, (58, false)), (16, (57, true)), (82, (9, false)), (232, (108, false)), (358, (67, true)), (209, (46, false)), (3, (45, true)), (205, (63, false)), (214, (78, false)), (32, (80, true)), (90, (11, false)), (44, (10, true)), (86, (64, false)), (18, (65, true)), (252, (110, false)), (27, (109, true)), (255, (113, false)), (39, (111, true)), (305, (97, false)), (37, (96, true))], 307),
  ([(59, true), (49, true), (24, true), (44, true), (75, true), (79, true), (112, true), (141, true), (98, true), (27, true)], [(359, (47, false)), (409, (66, true)), (208, (45, false)), (3, (46, true)), (212, (76, false)), (46, (77, true)), (217, (48, false)), (7, (50, true)), (150, (26, false)), (13, (25, true)), (152, (58, false)), (16, (57, true)), (222, (74, false)), (229, (72, false)), (0, (73, true)), (259, (138, false)), (266, (139, false)), (20, (140, true))], 270),
  ([(41, false), (79, true), (141, true), (44, true), (75, true), (144, true), (24, true), (27, true), (33, true)], [(171, (35, false)), (6, (34, true)), (173, (49, false)), (176, (112, false)), (192, (98, false)), (359, (47, false)), (410, (59, true)), (234, (110, false)), (237, (143, false)), (5, (142, true)), (240, (146, false)), (22, (145, true)), (311, (97, false)), (37, (96, true)), (304, (108, false)), (27, (109, true)), (251, (64, false)), (307, (111, false)), (39, (113, true)), (255, (65, false)), (18, (63, true)), (205, (45, false)), (3, (46, true)), (209, (67, false)), (212, (76, false)), (46, (77, true)), (258, (68, false)), (21, (66, true)), (259, (138, false)), (270, (140, false)), (20, (139, true))], 332)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass18 : prefixOK db18 steps18 = true := by decide +kernel

private def db19 : List Clause := extend db18 steps18

private def steps19 : List Step := [
  ([(20, false), (22, true), (107, true), (126, true)], [(132, (125, false)), (135, (128, false)), (1, (127, true)), (326, (106, false)), (29, (105, true)), (145, (21, false)), (30, (23, true)), (138, (32, false)), (322, (123, false)), (45, (124, true)), (167, (31, false)), (4, (30, true)), (100, (15, false))], 334),
  ([(93, true), (1, true), (5, true), (82, true), (20, true)], [(334, (15, true)), (118, (120, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (33, (81, true)), (64, (3, false)), (26, (4, true)), (68, (121, false)), (15, (122, true)), (274, (102, false)), (42, (104, true))], 321),
  ([(93, false), (126, true), (20, true)], [(127, (18, false)), (41, (19, true)), (134, (127, false)), (1, (128, true)), (286, (87, false)), (291, (89, false)), (12, (88, true)), (293, (133, false))], 335),
  ([(60, false)], [(184, (39, false)), (241, (75, false)), (244, (141, false)), (247, (144, false)), (334, (15, true)), (100, (30, false)), (103, (36, false)), (355, (27, false)), (380, (135, true)), (154, (24, false)), (178, (33, false)), (396, (79, false)), (404, (8, true)), (63, (5, false)), (75, (14, false)), (78, (44, false)), (81, (107, false)), (407, (126, false)), (411, (41, false)), (36, (40, true)), (140, (22, false)), (188, (82, false)), (412, (20, false)), (414, (93, false)), (413, (1, true)), (50, (19, false)), (41, (18, true)), (53, (37, false)), (17, (38, true)), (130, (123, false)), (183, (125, false)), (45, (124, true)), (167, (31, false)), (4, (32, true)), (138, (23, false)), (30, (21, true)), (145, (105, false)), (29, (106, true))], 323)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass19 : prefixOK db19 steps19 = true := by decide +kernel

private def db20 : List Clause := extend db19 steps19

private def steps20 : List Step := [
  ([(39, false), (119, true), (90, true), (82, true)], [(187, (81, false)), (33, (83, true)), (193, (117, false)), (19, (118, true)), (273, (92, false)), (23, (91, true))], 299),
  ([(34, false), (98, true), (44, true), (75, true), (79, true), (24, true), (141, true), (59, true), (27, true)], [(173, (49, false)), (176, (112, false)), (359, (47, false)), (409, (66, true)), (208, (45, false)), (3, (46, true)), (212, (76, false)), (46, (77, true)), (217, (48, false)), (7, (50, true)), (150, (26, false)), (13, (25, true)), (152, (58, false)), (16, (57, true)), (222, (74, false)), (229, (72, false)), (0, (73, true)), (259, (138, false)), (266, (139, false)), (20, (140, true))], 270),
  ([(22, false), (90, true), (75, true), (79, true), (141, true), (44, true), (24, true), (27, true), (82, true)], [(140, (40, false)), (143, (52, false)), (334, (15, true)), (106, (51, false)), (28, (53, true)), (225, (119, false)), (359, (47, false)), (415, (60, false)), (416, (39, false)), (36, (41, true)), (171, (35, false)), (186, (62, false)), (48, (61, true)), (192, (98, false)), (242, (76, false)), (46, (77, true)), (245, (142, false)), (5, (143, true)), (237, (59, false)), (270, (140, false)), (417, (34, false)), (6, (33, true)), (172, (48, false)), (175, (111, false)), (178, (135, false)), (369, (29, false)), (47, (28, true)), (158, (58, false)), (16, (57, true)), (82, (9, false)), (164, (136, false)), (10, (137, true)), (156, (26, false)), (13, (25, true)), (149, (49, false)), (7, (50, true)), (219, (68, false)), (222, (74, false)), (229, (72, false)), (0, (73, true)), (266, (139, false)), (20, (138, true)), (259, (66, false)), (21, (67, true)), (209, (46, false)), (3, (45, true)), (205, (63, false)), (214, (78, false)), (32, (80, true)), (90, (11, false)), (44, (10, true)), (86, (64, false)), (18, (65, true)), (255, (113, false)), (39, (112, true))], 257),
  ([(21, false), (47, true), (141, true), (75, true), (44, true), (82, true), (106, true)], [(139, (39, false)), (145, (105, false)), (29, (107, true)), (81, (8, false)), (393, (41, false)), (36, (40, true)), (170, (34, false)), (185, (61, false)), (191, (97, false)), (403, (6, false)), (35, (7, true)), (77, (43, false)), (2, (42, true)), (202, (135, false)), (380, (144, true)), (238, (57, false)), (247, (60, false)), (48, (62, true)), (243, (77, false)), (46, (76, true)), (212, (46, false)), (3, (45, true)), (205, (63, false)), (208, (66, false)), (246, (143, false)), (5, (142, true)), (236, (58, false)), (16, (59, true)), (153, (26, false)), (234, (110, false)), (269, (139, false)), (331, (138, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (218, (49, false)), (257, (112, false)), (345, (48, false)), (7, (50, true)), (174, (35, false)), (6, (33, true)), (175, (111, false)), (39, (113, true)), (255, (65, false)), (18, (64, true)), (251, (109, false)), (27, (108, true)), (304, (96, false)), (37, (98, true))], 309)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass20 : prefixOK db20 steps20 = true := by decide +kernel

private def db21 : List Clause := extend db20 steps20

private def steps21 : List Step := [
  ([(39, false), (119, true), (82, true)], [(187, (81, false)), (33, (83, true)), (193, (117, false)), (19, (118, true)), (273, (92, false)), (299, (91, false)), (23, (90, true)), (295, (99, false)), (329, (115, false)), (334, (15, true)), (115, (114, false)), (24, (116, true)), (315, (101, false)), (8, (100, true)), (317, (133, false))], 335),
  ([(44, true), (75, true), (79, true), (141, true), (27, true), (82, true), (23, true), (106, true)], [(334, (15, true)), (106, (51, false)), (359, (47, false)), (415, (60, false)), (419, (21, false)), (30, (22, true)), (140, (40, false)), (143, (52, false)), (28, (53, true)), (225, (119, false)), (420, (39, false)), (36, (41, true)), (186, (62, false)), (48, (61, true)), (189, (83, false)), (33, (81, true)), (245, (142, false)), (5, (143, true)), (237, (59, false)), (271, (90, false)), (418, (24, true)), (151, (57, false)), (16, (58, true)), (154, (135, false)), (158, (28, false)), (47, (29, true)), (162, (80, false)), (32, (78, true)), (165, (137, false)), (10, (136, true)), (199, (42, false)), (2, (43, true))], 203),
  ([(39, true), (68, true), (137, true), (65, true), (27, true), (9, true), (58, true), (141, true), (8, true), (75, true)], [(393, (41, false)), (36, (40, true)), (170, (34, false)), (404, (144, true)), (238, (57, false)), (16, (59, true)), (84, (11, false)), (44, (10, true)), (86, (64, false)), (18, (63, true)), (153, (26, false)), (159, (29, false)), (47, (28, true)), (164, (136, false)), (10, (135, true)), (154, (24, false)), (13, (25, true)), (149, (49, false)), (178, (33, false)), (6, (35, true)), (174, (50, false)), (7, (48, true)), (177, (113, false)), (217, (66, false)), (21, (67, true)), (253, (111, false)), (39, (112, true))], 257),
  ([(39, false), (82, true), (23, true)], [(139, (21, false)), (30, (22, true)), (143, (52, false)), (187, (81, false)), (33, (83, true)), (193, (117, false)), (273, (92, false)), (334, (15, true)), (106, (51, false)), (28, (53, true)), (115, (114, false)), (225, (119, false)), (19, (118, true)), (299, (91, false)), (23, (90, true)), (295, (99, false)), (329, (115, false)), (24, (116, true)), (315, (101, false)), (8, (100, true)), (317, (133, false))], 335)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass21 : prefixOK db21 steps21 = true := by decide +kernel

private def db22 : List Clause := extend db21 steps21

private def steps22 : List Step := [
  ([(75, true), (58, true), (27, true), (141, true), (8, true), (138, true), (79, true), (77, true), (82, true), (23, true), (106, true)], [(46, (76, true)), (212, (46, false)), (269, (139, false)), (20, (140, true)), (261, (68, false)), (334, (15, true)), (106, (51, false)), (115, (114, false)), (335, (133, true)), (317, (100, false)), (389, (92, false)), (421, (44, true)), (201, (80, false)), (32, (78, true)), (88, (9, false)), (204, (137, false)), (214, (45, false)), (3, (47, true)), (207, (65, false)), (422, (39, true)), (139, (21, false)), (30, (22, true)), (143, (52, false)), (28, (53, true)), (193, (117, false)), (225, (119, false)), (19, (118, true)), (299, (91, false)), (23, (90, true)), (295, (99, false)), (8, (101, true)), (315, (116, false)), (24, (115, true))], 329),
  ([(40, false), (24, true), (79, true), (27, true), (141, true), (82, true), (23, true), (106, true), (138, true), (57, true)], [(140, (22, false)), (30, (21, true)), (145, (105, false)), (29, (107, true)), (81, (8, false)), (170, (34, false)), (185, (61, false)), (403, (6, false)), (35, (7, true)), (77, (43, false)), (415, (60, false)), (48, (62, true)), (243, (77, false)), (246, (143, false)), (5, (142, true)), (236, (58, false)), (16, (59, true)), (84, (11, false)), (153, (26, false)), (13, (25, true)), (149, (49, false)), (155, (136, false)), (231, (74, false)), (424, (75, true)), (196, (42, false)), (2, (44, true)), (201, (80, false)), (32, (78, true)), (88, (9, false)), (44, (10, true)), (86, (64, false)), (204, (137, false)), (10, (135, true)), (178, (33, false)), (6, (35, true)), (174, (50, false)), (7, (48, true)), (177, (113, false)), (211, (45, false)), (217, (66, false)), (220, (72, false)), (0, (73, true)), (266, (139, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (209, (46, false)), (3, (47, true)), (207, (65, false)), (18, (63, true)), (253, (111, false)), (39, (112, true))], 257),
  ([(24, true), (138, true), (79, true), (27, true), (57, true), (141, true), (82, true), (23, true), (106, true)], [(415, (60, false)), (423, (39, false)), (425, (40, false)), (36, (41, true)), (171, (35, false)), (186, (62, false)), (48, (61, true)), (245, (142, false)), (5, (143, true)), (237, (59, false)), (16, (58, true)), (83, (10, false)), (152, (25, false)), (13, (26, true)), (150, (50, false)), (156, (137, false)), (158, (28, false)), (47, (29, true)), (162, (80, false)), (32, (78, true)), (88, (9, false)), (44, (11, true)), (87, (65, false)), (199, (42, false)), (214, (45, false)), (230, (73, false)), (393, (8, true)), (78, (44, false)), (2, (43, true)), (203, (136, false)), (10, (135, true)), (178, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (176, (112, false)), (217, (66, false)), (220, (72, false)), (0, (74, true)), (267, (140, false)), (20, (139, true)), (260, (67, false)), (21, (68, true)), (210, (47, false)), (3, (46, true)), (206, (64, false)), (18, (63, true)), (253, (111, false)), (39, (113, true))], 258),
  ([(43, false), (135, true), (106, true), (23, true), (141, true), (57, true), (27, true), (82, true)], [(77, (7, false)), (203, (136, false)), (10, (137, true)), (165, (29, false)), (47, (28, true)), (158, (58, false)), (16, (59, true)), (237, (143, false)), (5, (142, true)), (245, (61, false)), (334, (15, true)), (109, (54, false)), (121, (129, false)), (335, (133, true)), (293, (88, false)), (415, (60, false)), (48, (62, true)), (186, (41, false)), (423, (39, false)), (36, (40, true)), (140, (22, false)), (30, (21, true)), (145, (105, false)), (29, (107, true)), (81, (8, false)), (35, (6, true)), (73, (12, false)), (327, (128, false)), (400, (4, true)), (71, (130, false)), (31, (131, true)), (99, (14, false)), (43, (13, true)), (92, (55, false)), (25, (56, true)), (95, (127, false)), (1, (126, true)), (228, (89, false)), (12, (87, true))], 289)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass22 : prefixOK db22 steps22 = true := by decide +kernel

private def db23 : List Clause := extend db22 steps22

private def steps23 : List Step := [
  ([(44, false), (135, true), (57, true), (27, true), (39, true), (141, true)], [(78, (8, false)), (198, (77, false)), (204, (137, false)), (10, (136, true)), (164, (28, false)), (47, (29, true)), (159, (59, false)), (16, (58, true)), (179, (34, false)), (230, (73, false)), (236, (142, false)), (5, (143, true)), (239, (145, false)), (246, (62, false)), (312, (98, false)), (371, (111, false)), (393, (41, false)), (36, (40, true)), (185, (61, false)), (48, (60, true)), (241, (75, false)), (46, (76, true)), (212, (46, false)), (247, (144, false)), (22, (146, true)), (269, (139, false)), (333, (140, false)), (20, (138, true)), (259, (66, false)), (265, (72, false)), (0, (74, true)), (222, (50, false)), (347, (63, true)), (205, (45, false)), (3, (47, true)), (210, (68, false)), (21, (67, true)), (218, (49, false)), (7, (48, true)), (172, (33, false)), (6, (35, true)), (177, (113, false)), (39, (112, true))], 257),
  ([(135, true), (57, true), (141, true), (27, true), (82, true), (23, true), (106, true), (79, true)], [(415, (60, false)), (423, (39, false)), (427, (43, false)), (428, (44, false)), (2, (42, true)), (196, (75, false)), (199, (78, false)), (32, (80, true)), (162, (29, false)), (47, (28, true)), (158, (58, false)), (16, (59, true)), (164, (136, false)), (10, (137, true)), (180, (35, false)), (216, (47, false)), (231, (74, false)), (234, (110, false)), (237, (143, false)), (5, (142, true)), (245, (61, false)), (48, (62, true)), (186, (41, false)), (36, (40, true)), (170, (34, false)), (6, (33, true)), (172, (48, false)), (175, (111, false)), (191, (97, false)), (243, (77, false)), (46, (76, true)), (212, (46, false)), (3, (45, true)), (205, (63, false)), (208, (66, false)), (269, (139, false)), (344, (73, true)), (221, (49, false)), (7, (50, true)), (219, (68, false)), (21, (67, true)), (257, (112, false)), (39, (113, true)), (255, (65, false)), (18, (64, true)), (251, (109, false)), (27, (108, true)), (304, (96, false)), (37, (98, true))], 309),
  ([(138, false), (82, true), (79, true), (27, true), (141, true), (23, true), (106, true)], [(259, (66, false)), (268, (75, false)), (331, (144, false)), (415, (60, false)), (421, (44, true)), (78, (8, false)), (198, (77, false)), (46, (76, true)), (201, (80, false)), (32, (78, true)), (88, (9, false)), (212, (46, false)), (214, (45, false)), (3, (47, true)), (207, (65, false)), (210, (68, false)), (21, (67, true)), (242, (61, false)), (48, (62, true)), (246, (143, false)), (5, (142, true)), (236, (58, false)), (257, (112, false)), (311, (97, false)), (404, (39, true)), (190, (96, false)), (37, (98, true)), (306, (110, false)), (309, (113, false)), (39, (111, true)), (253, (63, false)), (18, (64, true)), (86, (10, false)), (44, (11, true)), (84, (59, false)), (16, (57, true)), (232, (108, false)), (27, (109, true))], 251),
  ([(57, true), (82, true), (27, true), (141, true), (79, true), (23, true), (106, true)], [(415, (60, false)), (423, (39, false)), (429, (135, true)), (154, (24, false)), (178, (33, false)), (202, (42, false)), (426, (138, true)), (259, (66, false)), (268, (75, false)), (331, (144, false)), (404, (8, true)), (78, (44, false)), (2, (43, true)), (81, (107, false)), (29, (105, true)), (145, (21, false)), (30, (22, true)), (140, (40, false)), (36, (41, true)), (171, (35, false)), (6, (34, true)), (176, (112, false)), (186, (62, false)), (48, (61, true)), (197, (76, false)), (46, (77, true)), (213, (47, false)), (245, (142, false)), (5, (143, true)), (237, (59, false)), (16, (58, true)), (83, (10, false)), (158, (28, false)), (47, (29, true)), (162, (80, false)), (32, (78, true)), (88, (9, false)), (44, (11, true)), (87, (65, false)), (214, (45, false)), (3, (46, true)), (206, (64, false)), (18, (63, true)), (209, (67, false)), (21, (68, true)), (253, (111, false)), (39, (113, true))], 258)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass23 : prefixOK db23 steps23 = true := by decide +kernel

private def db24 : List Clause := extend db23 steps23

private def steps24 : List Step := [
  ([(33, true), (45, true), (68, true), (72, true), (139, true), (39, true), (108, true), (34, true)], [(6, (35, true)), (174, (50, false)), (177, (113, false)), (395, (64, false)), (397, (66, false)), (21, (67, true)), (209, (46, false)), (3, (47, true)), (207, (65, false)), (18, (63, true)), (253, (111, false)), (39, (112, true))], 257),
  ([(44, false), (24, true), (72, true), (39, true), (108, true), (138, true), (144, true), (141, true)], [(78, (8, false)), (204, (137, false)), (393, (41, false)), (36, (40, true)), (170, (34, false)), (185, (61, false)), (404, (75, true)), (211, (45, false)), (241, (60, false)), (48, (62, true)), (249, (146, false)), (22, (145, true)), (332, (139, false)), (20, (140, true)), (261, (68, false)), (267, (74, false)), (0, (73, true)), (221, (49, false)), (432, (33, true)), (172, (48, false)), (7, (50, true)), (150, (26, false)), (13, (25, true)), (155, (136, false)), (10, (135, true))], 178),
  ([(8, true), (7, true), (82, true)], [(35, (6, true)), (73, (12, false)), (79, (105, false)), (334, (15, true)), (109, (54, false)), (118, (120, false)), (121, (129, false)), (335, (133, true)), (293, (88, false)), (317, (100, false)), (400, (4, true)), (68, (121, false)), (15, (122, true)), (71, (130, false)), (31, (131, true)), (99, (14, false)), (43, (13, true)), (92, (55, false)), (25, (56, true)), (95, (127, false)), (228, (89, false)), (12, (87, true)), (286, (93, false)), (289, (126, false)), (1, (128, true)), (135, (20, false)), (321, (104, false)), (327, (107, false)), (29, (106, true)), (323, (124, false)), (390, (1, false)), (391, (83, true)), (273, (92, false)), (401, (103, false)), (42, (102, true)), (283, (84, false)), (402, (86, false)), (9, (85, true)), (278, (91, false)), (23, (90, true)), (281, (94, false)), (11, (95, true)), (295, (99, false)), (8, (101, true))], 303),
  ([(135, true), (108, true), (79, true), (9, true), (98, true), (67, true), (50, true), (24, true), (136, true)], [(10, (137, true)), (156, (26, false)), (13, (25, true)), (149, (49, false)), (7, (48, true)), (172, (33, false)), (180, (35, false)), (6, (34, true)), (176, (112, false)), (217, (66, false)), (21, (68, true)), (210, (47, false)), (258, (113, false)), (39, (111, true)), (253, (63, false)), (307, (96, false)), (37, (97, true)), (305, (109, false)), (27, (110, true)), (252, (65, false)), (18, (64, true)), (86, (10, false)), (44, (11, true)), (90, (80, false)), (32, (78, true)), (206, (46, false)), (3, (45, true))], 214)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass24 : prefixOK db24 steps24 = true := by decide +kernel

private def db25 : List Clause := extend db24 steps24

private def steps25 : List Step := [
  ([(82, true), (23, true), (79, true), (106, true), (141, true), (27, true)], [(415, (60, false)), (423, (39, false)), (430, (138, false)), (431, (57, true)), (82, (9, false)), (151, (24, false)), (229, (72, false)), (232, (108, false)), (238, (144, false)), (433, (44, false)), (421, (75, true)), (196, (42, false)), (2, (43, true)), (77, (7, false)), (203, (136, false)), (434, (8, true)), (81, (107, false)), (29, (105, true)), (145, (21, false)), (30, (22, true)), (140, (40, false)), (36, (41, true)), (171, (35, false)), (186, (62, false)), (48, (61, true)), (192, (98, false)), (248, (145, false)), (22, (146, true)), (333, (140, false)), (20, (139, true)), (260, (67, false)), (266, (73, false)), (0, (74, true)), (222, (50, false)), (357, (111, false)), (435, (135, true)), (178, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (176, (112, false)), (39, (113, true)), (217, (66, false)), (21, (68, true))], 258),
  ([(1, false), (141, true), (79, true), (27, true), (20, true)], [(50, (19, false)), (41, (18, true)), (53, (37, false)), (56, (70, false)), (59, (85, false)), (130, (123, false)), (334, (15, true)), (100, (30, false)), (103, (36, false)), (17, (38, true)), (106, (51, false)), (112, (69, false)), (40, (71, true)), (115, (114, false)), (183, (125, false)), (45, (124, true)), (167, (31, false)), (4, (32, true)), (138, (23, false)), (264, (104, false)), (323, (106, false)), (335, (133, true)), (317, (100, false)), (436, (82, true)), (188, (40, false)), (272, (91, false)), (275, (103, false)), (42, (102, true)), (283, (84, false)), (9, (86, true)), (279, (92, false)), (23, (90, true)), (295, (99, false)), (8, (101, true)), (298, (117, false)), (315, (116, false)), (24, (115, true)), (329, (118, false)), (19, (119, true)), (195, (41, false)), (36, (39, true)), (139, (21, false)), (30, (22, true)), (143, (52, false)), (28, (53, true))], 225),
  ([(34, false), (138, true), (141, true), (96, true), (24, true), (111, true), (48, true)], [(170, (40, false)), (173, (49, false)), (7, (50, true)), (150, (26, false)), (13, (25, true)), (152, (58, false)), (176, (112, false)), (39, (113, true)), (222, (74, false)), (309, (98, false)), (37, (97, true)), (311, (142, false)), (5, (143, true)), (237, (59, false)), (16, (57, true)), (229, (72, false)), (0, (73, true)), (238, (144, false)), (246, (62, false)), (266, (139, false)), (20, (140, true)), (270, (77, false)), (333, (146, false)), (22, (145, true)), (248, (61, false)), (48, (60, true)), (184, (39, false)), (36, (41, true)), (141, (23, false)), (189, (83, false)), (195, (119, false)), (241, (75, false)), (46, (76, true)), (197, (43, false)), (334, (15, true)), (115, (114, false)), (335, (133, true)), (317, (100, false)), (364, (135, true)), (202, (42, false)), (2, (44, true)), (78, (8, false)), (389, (92, false)), (391, (4, false)), (387, (103, false)), (392, (93, false)), (388, (86, true)), (285, (104, false)), (42, (102, true)), (274, (81, false)), (33, (82, true)), (272, (91, false)), (23, (90, true)), (295, (99, false)), (8, (101, true)), (298, (117, false)), (19, (118, true)), (315, (116, false)), (24, (115, true))], 329),
  ([(66, false), (24, true), (96, true), (141, true), (33, true)], [(217, (48, false)), (256, (111, false)), (259, (138, false)), (415, (60, false)), (438, (34, false)), (6, (35, true)), (174, (50, false)), (7, (49, true)), (149, (25, false)), (13, (26, true)), (153, (59, false)), (177, (113, false)), (39, (112, true)), (221, (73, false)), (308, (97, false)), (37, (98, true)), (312, (143, false)), (5, (142, true)), (236, (58, false)), (16, (57, true)), (229, (72, false)), (0, (74, true)), (238, (144, false)), (245, (61, false)), (48, (62, true)), (249, (146, false)), (22, (145, true)), (267, (140, false)), (20, (139, true))], 332)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass25 : prefixOK db25 steps25 = true := by decide +kernel

private def db26 : List Clause := extend db25 steps25

private def steps26 : List Step := [
  ([(142, false), (59, true), (145, true)], [(236, (58, false)), (16, (57, true)), (151, (24, false)), (157, (27, false)), (235, (141, false)), (238, (144, false)), (22, (146, true)), (245, (61, false)), (249, (62, false)), (48, (60, true)), (184, (39, false)), (241, (75, false)), (334, (15, true)), (100, (30, false)), (103, (36, false)), (380, (135, true)), (178, (33, false)), (396, (79, false)), (404, (8, true)), (63, (5, false)), (75, (14, false)), (78, (44, false)), (81, (107, false)), (407, (126, false)), (411, (41, false)), (36, (40, true)), (140, (22, false)), (188, (82, false)), (412, (20, false)), (414, (93, false)), (413, (1, true)), (50, (19, false)), (41, (18, true)), (53, (37, false)), (17, (38, true)), (130, (123, false)), (183, (125, false)), (45, (124, true)), (167, (31, false)), (4, (32, true)), (138, (23, false)), (30, (21, true)), (145, (105, false)), (29, (106, true))], 323),
  ([(59, true), (47, true), (79, true), (66, true), (141, true), (27, true), (96, true), (145, true)], [(440, (142, false)), (5, (143, true)), (312, (98, false)), (37, (97, true)), (305, (109, false)), (308, (112, false)), (408, (58, false)), (16, (57, true)), (82, (9, false)), (232, (108, false)), (27, (110, true)), (252, (65, false)), (358, (67, true)), (209, (46, false)), (3, (45, true)), (205, (63, false)), (18, (64, true)), (86, (10, false)), (44, (11, true)), (90, (80, false)), (32, (78, true))], 214),
  ([(139, false), (24, true), (79, true), (66, true), (141, true), (27, true), (96, true)], [(260, (67, false)), (21, (68, true)), (210, (47, false)), (219, (50, false)), (266, (73, false)), (332, (145, false)), (441, (59, true)), (153, (26, false)), (13, (25, true)), (149, (49, false)), (7, (48, true)), (220, (72, false)), (0, (74, true))], 231),
  ([(45, false), (77, true), (79, true), (42, true)], [(211, (75, false)), (46, (76, true)), (197, (43, false)), (2, (44, true)), (201, (80, false)), (32, (78, true))], 214)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass26 : prefixOK db26 steps26 = true := by decide +kernel

private def db27 : List Clause := extend db26 steps26

private def steps27 : List Step := [
  ([(59, false), (145, true), (42, true), (66, true), (139, true), (96, true), (79, true), (141, true)], [(84, (11, false)), (237, (143, false)), (5, (142, true)), (240, (146, false)), (22, (144, true)), (245, (61, false)), (247, (60, false)), (48, (62, true)), (243, (77, false)), (311, (97, false)), (37, (98, true)), (309, (113, false)), (331, (138, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (209, (46, false)), (257, (112, false)), (39, (111, true)), (253, (63, false)), (443, (45, false)), (3, (47, true)), (207, (65, false)), (18, (64, true)), (86, (10, false)), (44, (9, true)), (88, (78, false)), (32, (80, true))], 216),
  ([(145, true), (24, true), (66, true), (141, true), (79, true), (27, true), (96, true), (42, true)], [(415, (60, false)), (442, (139, false)), (444, (59, false)), (440, (142, false)), (5, (143, true)), (246, (62, false)), (48, (61, true)), (242, (76, false)), (312, (98, false)), (37, (97, true)), (308, (112, false)), (409, (47, true)), (210, (68, false)), (21, (67, true)), (213, (77, false)), (46, (75, true)), (218, (49, false)), (268, (138, false)), (20, (140, true)), (267, (74, false)), (333, (146, false)), (22, (144, true)), (238, (57, false)), (16, (58, true)), (152, (25, false)), (13, (26, true)), (150, (50, false)), (7, (48, true)), (220, (72, false)), (0, (73, true))], 230),
  ([(47, false), (64, true), (66, true), (113, true)], [(207, (65, false)), (18, (63, true)), (210, (68, false)), (21, (67, true)), (253, (111, false)), (39, (112, true))], 257),
  ([(46, false), (139, true), (77, true), (66, true)], [(209, (67, false)), (21, (68, true)), (212, (76, false)), (46, (75, true)), (261, (140, false)), (20, (138, true))], 268)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass27 : prefixOK db27 steps27 = true := by decide +kernel

private def db28 : List Clause := extend db27 steps27

private def steps28 : List Step := [
  ([(135, false), (96, true), (79, true), (141, true)], [(154, (24, false)), (163, (27, false)), (178, (33, false)), (202, (42, false)), (415, (60, false)), (439, (66, false)), (442, (139, false)), (445, (145, true)), (239, (58, false)), (248, (61, false)), (48, (62, true)), (243, (77, false)), (246, (143, false)), (5, (142, true)), (311, (97, false)), (37, (98, true)), (306, (110, false)), (309, (113, false)), (443, (45, false)), (447, (46, false)), (3, (47, true)), (207, (65, false)), (210, (68, false)), (21, (67, true)), (216, (80, false)), (32, (78, true)), (88, (9, false)), (257, (112, false)), (39, (111, true)), (253, (63, false)), (18, (64, true)), (86, (10, false)), (44, (11, true)), (84, (59, false)), (16, (57, true)), (232, (108, false)), (27, (109, true))], 251),
  ([(92, true), (91, true), (86, true), (93, true)], [(23, (90, true)), (277, (84, false)), (9, (85, true)), (281, (94, false)), (11, (95, true)), (295, (99, false)), (303, (101, false)), (8, (100, true)), (317, (133, false))], 335),
  ([(39, false), (124, true), (93, true), (86, true), (4, true), (83, true)], [(139, (21, false)), (187, (81, false)), (33, (82, true)), (193, (117, false)), (272, (91, false)), (275, (103, false)), (334, (15, true)), (100, (30, false)), (106, (51, false)), (112, (69, false)), (335, (133, true)), (293, (88, false)), (449, (92, true)), (300, (119, false)), (19, (118, true)), (224, (52, false)), (28, (53, true)), (144, (23, false)), (30, (22, true)), (137, (31, false)), (4, (32, true)), (146, (106, false)), (168, (125, false)), (45, (123, true)), (130, (18, false)), (322, (105, false)), (29, (107, true)), (81, (8, false)), (327, (128, false)), (386, (70, false)), (40, (71, true)), (264, (104, false)), (42, (102, true)), (283, (84, false)), (9, (85, true)), (281, (94, false)), (11, (95, true)), (129, (20, false)), (41, (19, true)), (134, (127, false)), (1, (126, true)), (288, (89, false)), (12, (87, true))], 289),
  ([(107, false), (86, true), (93, true), (4, true), (83, true)], [(81, (8, false)), (147, (23, false)), (327, (128, false)), (334, (15, true)), (112, (69, false)), (335, (133, true)), (293, (88, false)), (386, (70, false)), (40, (71, true)), (57, (2, false)), (264, (104, false)), (387, (103, false)), (42, (102, true)), (283, (84, false)), (9, (85, true)), (59, (1, false)), (14, (0, true)), (49, (18, false)), (281, (94, false)), (11, (95, true)), (129, (20, false)), (41, (19, true)), (134, (127, false)), (1, (126, true)), (288, (89, false)), (12, (87, true))], 289)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass28 : prefixOK db28 steps28 = true := by decide +kernel

private def db29 : List Clause := extend db28 steps28

private def steps29 : List Step := [
  ([(45, false), (46, true), (141, true), (39, true), (8, true), (79, true)], [(205, (63, false)), (208, (66, false)), (211, (75, false)), (214, (78, false)), (32, (80, true)), (201, (44, false)), (393, (41, false)), (36, (40, true)), (170, (34, false)), (185, (61, false)), (188, (82, false)), (191, (97, false)), (403, (6, false)), (35, (7, true)), (77, (43, false)), (2, (42, true)), (202, (135, false)), (370, (144, true)), (238, (57, false)), (247, (60, false)), (48, (62, true)), (243, (77, false)), (46, (76, true)), (246, (143, false)), (5, (142, true)), (236, (58, false)), (16, (59, true)), (153, (26, false)), (234, (110, false)), (269, (139, false)), (331, (138, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (218, (49, false)), (257, (112, false)), (345, (48, false)), (7, (50, true)), (174, (35, false)), (6, (33, true)), (175, (111, false)), (39, (113, true)), (255, (65, false)), (18, (64, true)), (251, (109, false)), (27, (108, true)), (304, (96, false)), (37, (98, true))], 309),
  ([(64, false), (8, true), (141, true), (27, true), (39, true), (43, true), (79, true)], [(86, (10, false)), (206, (46, false)), (251, (109, false)), (254, (112, false)), (393, (41, false)), (36, (40, true)), (170, (34, false)), (185, (61, false)), (191, (97, false)), (415, (60, false)), (48, (62, true)), (246, (143, false)), (5, (142, true)), (236, (58, false)), (249, (146, false)), (452, (45, false)), (3, (47, true)), (210, (68, false)), (216, (80, false)), (32, (78, true)), (88, (9, false)), (44, (11, true)), (84, (59, false)), (16, (57, true)), (151, (24, false)), (199, (42, false)), (2, (44, true)), (204, (137, false)), (229, (72, false)), (232, (108, false)), (27, (110, true)), (238, (144, false)), (22, (145, true)), (306, (98, false)), (37, (96, true)), (307, (111, false)), (39, (113, true)), (177, (35, false)), (6, (33, true)), (172, (48, false)), (178, (135, false)), (10, (136, true)), (155, (25, false)), (13, (26, true)), (150, (50, false)), (7, (49, true)), (218, (67, false)), (21, (66, true)), (221, (73, false)), (0, (74, true)), (259, (138, false)), (267, (140, false)), (20, (139, true))], 332),
  ([(57, false), (8, true), (39, true), (43, true)], [(151, (24, false)), (229, (72, false)), (232, (108, false)), (235, (141, false)), (238, (144, false)), (393, (41, false)), (36, (40, true)), (170, (34, false)), (185, (61, false)), (404, (75, true)), (196, (42, false)), (2, (44, true)), (204, (137, false)), (211, (45, false)), (241, (60, false)), (48, (62, true)), (249, (146, false)), (22, (145, true)), (268, (138, false)), (332, (139, false)), (20, (140, true)), (261, (68, false)), (267, (74, false)), (0, (73, true)), (221, (49, false)), (432, (33, true)), (172, (48, false)), (7, (50, true)), (150, (26, false)), (13, (25, true)), (155, (136, false)), (10, (135, true))], 178),
  ([(75, false), (77, true), (58, true), (79, true), (34, true), (57, true), (27, true), (39, true), (141, true), (43, true)], [(16, (59, true)), (84, (11, false)), (153, (26, false)), (159, (29, false)), (47, (28, true)), (164, (136, false)), (196, (42, false)), (2, (44, true)), (201, (80, false)), (32, (78, true)), (88, (9, false)), (44, (10, true)), (86, (64, false)), (204, (137, false)), (10, (135, true)), (154, (24, false)), (13, (25, true)), (149, (49, false)), (178, (33, false)), (6, (35, true)), (174, (50, false)), (7, (48, true)), (177, (113, false)), (211, (45, false)), (217, (66, false)), (220, (72, false)), (231, (74, false)), (0, (73, true)), (266, (139, false)), (268, (138, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (209, (46, false)), (3, (47, true)), (207, (65, false)), (18, (63, true)), (253, (111, false)), (39, (112, true))], 257)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass29 : prefixOK db29 steps29 = true := by decide +kernel

private def db30 : List Clause := extend db29 steps29

private def steps30 : List Step := [
  ([(8, true), (39, true), (27, true), (141, true), (79, true), (93, true), (86, true), (1, true), (4, true)], [(393, (41, false)), (36, (40, true)), (170, (34, false)), (185, (61, false)), (188, (82, false)), (400, (6, false)), (35, (7, true)), (77, (43, false)), (415, (60, false)), (48, (62, true)), (243, (77, false)), (246, (143, false)), (5, (142, true)), (236, (58, false)), (453, (64, false)), (454, (57, false)), (16, (59, true)), (153, (26, false)), (159, (29, false)), (47, (28, true)), (164, (136, false)), (455, (75, false)), (46, (76, true)), (212, (46, false)), (269, (139, false)), (404, (144, true)), (331, (138, false)), (20, (140, true)), (261, (68, false)), (452, (45, false)), (3, (47, true)), (207, (65, false)), (18, (63, true)), (216, (80, false)), (32, (78, true)), (199, (42, false)), (2, (44, true)), (204, (137, false)), (10, (135, true)), (154, (24, false)), (13, (25, true)), (149, (49, false)), (178, (33, false)), (6, (35, true)), (174, (50, false)), (7, (48, true)), (177, (113, false)), (217, (66, false)), (21, (67, true)), (253, (111, false)), (39, (112, true))], 257),
  ([(58, false), (44, true), (59, true), (79, true), (141, true), (98, true), (27, true), (35, true)], [(152, (25, false)), (158, (28, false)), (47, (29, true)), (162, (80, false)), (32, (78, true)), (165, (137, false)), (199, (42, false)), (2, (43, true)), (197, (76, false)), (203, (136, false)), (10, (135, true)), (154, (24, false)), (13, (26, true)), (150, (50, false)), (178, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (176, (112, false)), (217, (66, false)), (220, (72, false)), (230, (73, false)), (0, (74, true)), (267, (140, false)), (408, (47, true)), (210, (68, false)), (21, (67, true)), (213, (77, false)), (46, (75, true)), (260, (139, false)), (20, (138, true))], 268),
  ([(75, false), (98, true), (79, true), (58, true), (141, true), (35, true), (9, true), (108, true), (24, true), (72, true), (140, true), (44, true)], [(196, (42, false)), (2, (43, true)), (203, (136, false)), (268, (138, false)), (20, (139, true)), (260, (67, false)), (266, (73, false)), (0, (74, true)), (222, (50, false)), (357, (111, false)), (435, (135, true)), (178, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (176, (112, false)), (39, (113, true)), (217, (66, false)), (21, (68, true))], 258),
  ([(141, true), (27, true), (79, true), (93, true), (20, true)], [(415, (60, false)), (437, (1, false)), (381, (124, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (382, (4, false)), (450, (39, false)), (456, (8, true)), (63, (5, false)), (26, (3, true)), (64, (81, false)), (33, (82, true)), (78, (44, false)), (188, (40, false)), (36, (41, true)), (171, (35, false)), (186, (62, false)), (48, (61, true)), (192, (98, false)), (242, (76, false)), (245, (142, false)), (5, (143, true)), (237, (59, false)), (248, (145, false)), (457, (58, false)), (16, (57, true)), (82, (9, false)), (151, (24, false)), (229, (72, false)), (232, (108, false)), (238, (144, false)), (22, (146, true)), (333, (140, false)), (458, (75, false)), (46, (77, true)), (213, (47, false)), (380, (135, true)), (178, (33, false)), (6, (34, true)), (173, (49, false)), (176, (112, false)), (356, (139, false)), (20, (138, true)), (259, (66, false)), (358, (67, true)), (209, (46, false)), (3, (45, true)), (205, (63, false)), (214, (78, false)), (32, (80, true)), (90, (11, false)), (44, (10, true)), (86, (64, false)), (18, (65, true)), (252, (110, false)), (27, (109, true)), (255, (113, false)), (39, (111, true)), (305, (97, false)), (37, (96, true))], 307)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass30 : prefixOK db30 steps30 = true := by decide +kernel

private def db31 : List Clause := extend db30 steps30

private def steps31 : List Step := [
  ([(66, false), (112, true), (96, true), (110, true), (47, true)], [(208, (45, false)), (3, (46, true)), (206, (64, false)), (256, (111, false)), (39, (113, true)), (255, (65, false)), (18, (63, true)), (250, (108, false)), (27, (109, true)), (305, (97, false)), (37, (98, true))], 309),
  ([(77, false), (139, true), (146, true)], [(198, (44, false)), (243, (62, false)), (270, (140, false)), (20, (138, true)), (259, (66, false)), (268, (75, false)), (331, (144, false)), (22, (145, true)), (248, (61, false)), (48, (60, true)), (184, (39, false)), (244, (141, false)), (334, (15, true)), (100, (30, false)), (103, (36, false)), (355, (27, false)), (375, (135, true)), (154, (24, false)), (178, (33, false)), (202, (42, false)), (2, (43, true)), (200, (79, false)), (404, (8, true)), (63, (5, false)), (75, (14, false)), (81, (107, false)), (407, (126, false)), (411, (41, false)), (36, (40, true)), (140, (22, false)), (188, (82, false)), (412, (20, false)), (414, (93, false)), (413, (1, true)), (50, (19, false)), (41, (18, true)), (53, (37, false)), (17, (38, true)), (130, (123, false)), (183, (125, false)), (45, (124, true)), (167, (31, false)), (4, (32, true)), (138, (23, false)), (30, (21, true)), (145, (105, false)), (29, (106, true))], 323),
  ([(83, true), (86, true), (20, true), (93, true), (39, false)], [(139, (21, false)), (187, (81, false)), (33, (82, true)), (65, (4, false)), (193, (117, false)), (272, (91, false)), (275, (103, false)), (334, (15, true)), (100, (30, false)), (103, (36, false)), (106, (51, false)), (112, (69, false)), (449, (92, true)), (300, (119, false)), (19, (118, true)), (224, (52, false)), (28, (53, true)), (144, (23, false)), (30, (22, true)), (137, (31, false)), (4, (32, true)), (146, (106, false)), (168, (125, false)), (388, (8, true)), (81, (107, false)), (29, (105, true)), (322, (123, false)), (45, (124, true)), (131, (19, false)), (41, (18, true)), (49, (0, false)), (182, (37, false)), (17, (38, true)), (54, (2, false)), (14, (1, true)), (56, (70, false)), (40, (71, true)), (59, (85, false)), (9, (84, true)), (264, (104, false)), (42, (102, true))], 283),
  ([(86, true), (39, false), (20, true), (93, true)], [(139, (21, false)), (193, (117, false)), (334, (15, true)), (100, (30, false)), (103, (36, false)), (106, (51, false)), (112, (69, false)), (462, (83, true)), (273, (92, false)), (276, (104, false)), (405, (85, false)), (9, (84, true)), (58, (0, false)), (277, (90, false)), (23, (91, true)), (283, (102, false)), (42, (103, true)), (263, (70, false)), (40, (71, true)), (57, (2, false)), (14, (1, true)), (50, (19, false)), (41, (18, true)), (53, (37, false)), (17, (38, true)), (130, (123, false)), (183, (125, false)), (45, (124, true)), (167, (31, false)), (4, (32, true)), (138, (23, false)), (30, (22, true)), (143, (52, false)), (28, (53, true)), (225, (119, false)), (19, (118, true))], 299)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass31 : prefixOK db31 steps31 = true := by decide +kernel

private def db32 : List Clause := extend db31 steps31

private def steps32 : List Step := [
  ([(39, false), (93, true), (20, true)], [(139, (21, false)), (193, (117, false)), (334, (15, true)), (100, (30, false)), (103, (36, false)), (106, (51, false)), (115, (114, false)), (335, (133, true)), (317, (100, false)), (463, (86, true)), (60, (2, false)), (279, (92, false)), (282, (95, false)), (11, (94, true)), (128, (19, false)), (41, (18, true)), (49, (0, false)), (14, (1, true)), (53, (37, false)), (17, (38, true)), (130, (123, false)), (183, (125, false)), (45, (124, true)), (167, (31, false)), (4, (32, true)), (138, (23, false)), (30, (22, true)), (143, (52, false)), (28, (53, true)), (225, (119, false)), (19, (118, true)), (299, (91, false)), (23, (90, true)), (295, (99, false)), (8, (101, true)), (315, (116, false)), (24, (115, true))], 329),
  ([(82, false), (85, true), (104, true), (39, true)], [(188, (40, false)), (36, (41, true)), (195, (119, false)), (272, (91, false)), (275, (103, false)), (42, (102, true)), (283, (84, false)), (9, (86, true)), (279, (92, false)), (23, (90, true)), (295, (99, false)), (298, (117, false)), (19, (118, true)), (329, (115, false)), (334, (15, true)), (115, (114, false)), (24, (116, true)), (315, (101, false)), (8, (100, true)), (317, (133, false))], 335),
  ([(135, true), (113, true), (66, true), (34, true), (59, false), (72, true)], [(153, (26, false)), (231, (74, false)), (0, (73, true)), (221, (49, false)), (345, (48, false)), (7, (50, true)), (174, (35, false)), (6, (33, true)), (175, (111, false)), (39, (112, true)), (219, (68, false)), (21, (67, true))], 257),
  ([(138, false), (146, true), (39, true), (8, true), (34, true), (97, true), (57, true)], [(259, (66, false)), (265, (72, false)), (268, (75, false)), (331, (144, false)), (22, (145, true)), (239, (58, false)), (16, (59, true)), (84, (11, false)), (159, (29, false)), (248, (61, false)), (393, (41, false)), (36, (40, true)), (188, (82, false)), (403, (6, false)), (35, (7, true)), (77, (43, false)), (404, (141, true)), (244, (60, false)), (48, (62, true)), (243, (77, false)), (46, (76, true)), (212, (46, false)), (310, (96, false)), (37, (98, true)), (309, (113, false)), (466, (135, true)), (163, (27, false)), (47, (28, true)), (161, (79, false)), (202, (42, false)), (2, (44, true)), (201, (80, false)), (32, (78, true)), (88, (9, false)), (44, (10, true)), (86, (64, false)), (214, (45, false)), (3, (47, true)), (207, (65, false)), (18, (63, true)), (210, (68, false)), (21, (67, true)), (253, (111, false)), (39, (112, true))], 257)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass32 : prefixOK db32 steps32 = true := by decide +kernel

private def db33 : List Clause := extend db32 steps32

private def steps33 : List Step := [
  ([(48, true), (80, true), (110, true), (77, true), (57, true), (138, true), (24, true), (66, true), (113, true), (34, true), (50, true)], [(7, (49, true)), (149, (25, false)), (13, (26, true)), (153, (59, false)), (16, (58, true)), (83, (10, false)), (218, (67, false)), (21, (68, true)), (210, (47, false)), (233, (109, false)), (27, (108, true)), (250, (63, false)), (261, (140, false)), (20, (139, true)), (269, (76, false)), (46, (75, true)), (211, (45, false)), (3, (46, true)), (206, (64, false)), (18, (65, true)), (87, (11, false)), (44, (9, true)), (88, (78, false)), (32, (79, true))], 215),
  ([(68, false), (80, true), (110, true), (57, true), (77, true), (72, true), (138, true)], [(210, (47, false)), (261, (140, false)), (20, (139, true)), (266, (73, false)), (0, (74, true)), (231, (59, false)), (16, (58, true)), (83, (10, false)), (233, (109, false)), (27, (108, true)), (250, (63, false)), (269, (76, false)), (46, (75, true)), (211, (45, false)), (3, (46, true)), (206, (64, false)), (18, (65, true)), (87, (11, false)), (44, (9, true)), (88, (78, false)), (32, (79, true))], 215),
  ([(135, false), (113, true), (77, true), (110, true), (66, true), (57, true), (72, true), (138, true), (43, true)], [(163, (27, false)), (202, (42, false)), (2, (44, true)), (201, (80, false)), (469, (68, false)), (21, (67, true)), (209, (46, false)), (257, (112, false)), (39, (111, true)), (253, (63, false)), (260, (139, false)), (20, (140, true)), (267, (74, false)), (0, (73, true)), (230, (58, false)), (16, (59, true)), (84, (11, false)), (159, (29, false)), (47, (28, true)), (161, (79, false)), (32, (78, true)), (88, (9, false)), (44, (10, true)), (86, (64, false)), (18, (65, true)), (207, (47, false)), (3, (45, true))], 214),
  ([(98, false), (72, true), (57, true), (77, true), (43, true), (138, true), (66, true), (34, true)], [(306, (110, false)), (309, (113, false)), (470, (135, false)), (466, (59, false)), (16, (58, true)), (83, (10, false)), (230, (73, false)), (0, (74, true)), (233, (109, false)), (27, (108, true)), (250, (63, false)), (267, (140, false)), (20, (139, true)), (260, (67, false)), (21, (68, true)), (210, (47, false)), (269, (76, false)), (46, (75, true)), (196, (42, false)), (2, (44, true)), (201, (80, false)), (211, (45, false)), (3, (46, true)), (206, (64, false)), (18, (65, true)), (87, (11, false)), (44, (9, true)), (88, (78, false)), (32, (79, true))], 215)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass33 : prefixOK db33 steps33 = true := by decide +kernel

private def db34 : List Clause := extend db33 steps33

private def steps34 : List Step := [
  ([(72, true), (66, true), (20, true), (34, true), (57, true), (97, true), (39, true), (1, false), (138, true), (77, true), (143, true), (43, true)], [(471, (98, false)), (37, (96, true)), (304, (108, false)), (307, (111, false)), (310, (141, false)), (5, (142, true)), (236, (58, false)), (16, (59, true)), (84, (11, false)), (159, (29, false)), (231, (74, false)), (0, (73, true)), (234, (110, false)), (27, (109, true)), (251, (64, false)), (266, (139, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (209, (46, false)), (257, (112, false)), (39, (113, true)), (177, (35, false)), (6, (33, true)), (178, (135, false)), (255, (65, false)), (18, (63, true)), (85, (9, false)), (44, (10, true)), (89, (79, false)), (205, (45, false)), (3, (47, true)), (216, (80, false)), (32, (78, true)), (160, (27, false)), (47, (28, true)), (164, (136, false)), (10, (137, true)), (199, (42, false)), (2, (44, true))], 204),
  ([(67, false), (59, false), (1, false), (20, true), (34, true), (80, true), (57, true), (97, true), (48, true)], [(50, (19, false)), (41, (18, true)), (53, (37, false)), (56, (70, false)), (84, (11, false)), (130, (123, false)), (133, (126, false)), (159, (29, false)), (209, (46, false)), (218, (49, false)), (7, (50, true)), (174, (35, false)), (6, (33, true)), (169, (39, false)), (175, (111, false)), (178, (135, false)), (234, (110, false)), (237, (143, false)), (257, (112, false)), (39, (113, true)), (255, (65, false)), (309, (98, false)), (37, (96, true)), (304, (108, false)), (27, (109, true)), (251, (64, false)), (18, (63, true)), (85, (9, false)), (44, (10, true)), (89, (79, false)), (32, (78, true)), (160, (27, false)), (47, (28, true)), (164, (136, false)), (10, (137, true)), (199, (42, false)), (204, (44, false)), (2, (43, true)), (77, (7, false)), (197, (76, false)), (205, (45, false)), (3, (47, true)), (213, (77, false)), (46, (75, true)), (241, (60, false)), (310, (141, false)), (5, (142, true)), (245, (61, false)), (48, (62, true)), (186, (41, false)), (36, (40, true)), (140, (22, false)), (188, (82, false)), (334, (15, true)), (100, (30, false)), (103, (36, false)), (17, (38, true)), (112, (69, false)), (40, (71, true)), (118, (120, false)), (121, (129, false)), (183, (125, false)), (45, (124, true)), (167, (31, false)), (4, (32, true)), (138, (23, false)), (30, (21, true)), (145, (105, false)), (264, (104, false)), (323, (106, false)), (29, (107, true)), (81, (8, false)), (35, (6, true)), (61, (3, false)), (73, (12, false)), (327, (128, false)), (1, (127, true)), (95, (13, false)), (43, (14, true)), (99, (131, false)), (31, (130, true)), (71, (4, false)), (26, (5, true)), (66, (83, false)), (33, (81, true)), (69, (122, false)), (15, (121, true)), (274, (102, false)), (42, (103, true))], 320),
  ([(59, false), (80, true), (43, true), (77, true), (138, true), (57, true), (48, true), (66, true), (34, true), (1, false), (20, true), (97, true)], [(153, (26, false)), (159, (29, false)), (473, (67, false)), (21, (68, true)), (210, (47, false)), (219, (50, false)), (7, (49, true)), (149, (25, false)), (13, (24, true)), (154, (135, false)), (261, (140, false)), (20, (139, true)), (269, (76, false)), (46, (75, true)), (196, (42, false)), (2, (44, true)), (204, (137, false)), (10, (136, true)), (164, (28, false)), (47, (27, true)), (160, (78, false)), (32, (79, true)), (211, (45, false)), (3, (46, true))], 215),
  ([(80, true), (66, true), (138, true), (77, true), (48, true), (34, true), (97, true), (143, true), (57, true), (43, true), (1, false), (20, true)], [(474, (59, false)), (16, (58, true)), (83, (10, false)), (233, (109, false)), (236, (142, false)), (5, (141, true)), (310, (96, false)), (37, (98, true)), (306, (110, false)), (27, (108, true)), (250, (63, false)), (309, (113, false)), (343, (67, false)), (21, (68, true)), (210, (47, false)), (261, (140, false)), (20, (139, true)), (269, (76, false)), (46, (75, true)), (211, (45, false)), (3, (46, true)), (206, (64, false)), (18, (65, true)), (87, (11, false)), (44, (9, true)), (88, (78, false)), (32, (79, true))], 215)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass34 : prefixOK db34 steps34 = true := by decide +kernel

private def db35 : List Clause := extend db34 steps34

private def steps35 : List Step := [
  ([(66, true), (34, true), (97, true), (138, true), (21, false), (106, true), (77, true), (143, true), (1, false), (20, true), (39, true)], [(145, (105, false)), (29, (107, true)), (81, (8, false)), (393, (41, false)), (36, (40, true)), (188, (82, false)), (403, (6, false)), (35, (7, true)), (77, (43, false)), (454, (57, false)), (472, (72, true)), (220, (48, false)), (475, (80, true)), (201, (44, false)), (2, (42, true)), (196, (75, false)), (46, (76, true)), (212, (46, false)), (216, (47, false)), (3, (45, true)), (205, (63, false)), (269, (139, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (218, (49, false)), (7, (50, true)), (174, (35, false)), (6, (33, true)), (175, (111, false)), (257, (112, false)), (39, (113, true)), (255, (65, false)), (18, (64, true)), (251, (109, false)), (309, (98, false)), (37, (96, true)), (304, (108, false)), (27, (110, true)), (234, (59, false)), (16, (58, true)), (236, (142, false)), (5, (141, true))], 310),
  ([(113, false), (21, false), (82, true), (106, true), (1, false), (20, true), (57, true), (143, true), (97, true)], [(139, (39, false)), (145, (105, false)), (29, (107, true)), (81, (8, false)), (147, (23, false)), (177, (35, false)), (255, (65, false)), (309, (98, false)), (37, (96, true)), (304, (108, false)), (310, (141, false)), (5, (142, true)), (236, (58, false)), (16, (59, true)), (84, (11, false)), (234, (110, false)), (27, (109, true)), (245, (61, false)), (251, (64, false)), (18, (63, true)), (85, (9, false)), (44, (10, true)), (89, (79, false)), (205, (45, false)), (393, (41, false)), (36, (40, true)), (170, (34, false)), (6, (33, true)), (178, (135, false)), (403, (6, false)), (35, (7, true)), (77, (43, false)), (415, (60, false)), (48, (62, true)), (243, (77, false)), (429, (27, true)), (160, (78, false)), (32, (80, true)), (201, (44, false)), (2, (42, true)), (196, (75, false)), (46, (76, true)), (212, (46, false)), (3, (47, true))], 216),
  ([(80, false), (77, true), (45, true), (43, true)], [(201, (44, false)), (2, (42, true)), (196, (75, false)), (46, (76, true)), (212, (46, false)), (3, (47, true))], 216),
  ([(59, false), (137, true), (34, true), (48, true), (27, true)], [(153, (26, false)), (159, (29, false)), (47, (28, true)), (164, (136, false)), (10, (135, true)), (154, (24, false)), (13, (25, true)), (149, (49, false)), (7, (50, true)), (174, (35, false)), (6, (33, true))], 178)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass35 : prefixOK db35 steps35 = true := by decide +kernel

private def db36 : List Clause := extend db35 steps35

private def steps36 : List Step := [
  ([(46, false), (77, true), (57, true), (34, true), (48, true), (97, true), (93, true), (20, true), (43, true), (80, true)], [(206, (64, false)), (212, (76, false)), (46, (75, true)), (196, (42, false)), (2, (44, true)), (204, (137, false)), (215, (79, false)), (32, (78, true)), (88, (9, false)), (160, (27, false)), (459, (141, true)), (310, (96, false)), (37, (98, true)), (306, (110, false)), (479, (59, false)), (16, (58, true)), (83, (10, false)), (44, (11, true)), (87, (65, false)), (18, (63, true)), (233, (109, false)), (27, (108, true))], 250),
  ([(58, false), (97, true), (143, true), (108, true)], [(233, (109, false)), (27, (110, true)), (236, (142, false)), (5, (141, true)), (306, (98, false)), (37, (96, true))], 310),
  ([(40, false), (106, true), (20, true), (93, true), (1, false), (23, true)], [(140, (22, false)), (30, (21, true)), (139, (39, false)), (145, (105, false)), (29, (107, true)), (81, (8, false)), (170, (34, false)), (185, (61, false)), (188, (82, false)), (191, (97, false)), (403, (6, false)), (35, (7, true)), (77, (43, false)), (415, (60, false)), (48, (62, true)), (243, (77, false)), (246, (143, false)), (249, (146, false)), (454, (57, false)), (467, (138, false)), (476, (66, true)), (208, (45, false)), (217, (48, false)), (256, (111, false)), (477, (113, false)), (39, (112, true)), (254, (64, false)), (478, (80, false)), (480, (46, false)), (3, (47, true)), (207, (65, false)), (18, (63, true)), (85, (9, false)), (250, (108, false)), (481, (58, false)), (16, (59, true)), (84, (11, false)), (44, (10, true)), (89, (79, false)), (32, (78, true)), (153, (26, false)), (159, (29, false)), (160, (27, false)), (47, (28, true)), (164, (136, false)), (199, (42, false)), (2, (44, true)), (204, (137, false)), (10, (135, true)), (154, (24, false)), (13, (25, true)), (149, (49, false)), (7, (50, true)), (174, (35, false)), (6, (33, true))], 178),
  ([(78, false), (74, true), (138, true), (39, true), (98, true), (96, true), (110, true), (11, true)], [(37, (97, true)), (88, (9, false)), (44, (10, true)), (86, (64, false)), (191, (40, false)), (36, (41, true)), (171, (35, false)), (214, (45, false)), (305, (109, false)), (27, (108, true)), (250, (63, false)), (18, (65, true)), (207, (47, false)), (3, (46, true)), (209, (67, false)), (255, (113, false)), (308, (112, false)), (39, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (256, (66, false)), (21, (68, true)), (219, (50, false)), (7, (48, true)), (220, (72, false)), (0, (73, true)), (261, (140, false)), (20, (139, true))], 266)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass36 : prefixOK db36 steps36 = true := by decide +kernel

private def db37 : List Clause := extend db36 steps36

private def steps37 : List Step := [
  ([(59, false), (80, true), (98, true), (76, true), (44, true), (39, true), (145, true), (142, true)], [(84, (11, false)), (231, (74, false)), (234, (110, false)), (237, (143, false)), (5, (141, true)), (240, (146, false)), (22, (144, true)), (310, (96, false)), (37, (97, true)), (191, (40, false)), (36, (41, true)), (171, (35, false)), (308, (112, false)), (331, (138, false)), (483, (78, false)), (32, (79, true)), (200, (43, false)), (2, (42, true)), (196, (75, false)), (46, (77, true)), (213, (47, false)), (215, (46, false)), (3, (45, true)), (208, (66, false)), (270, (140, false)), (20, (139, true)), (260, (67, false)), (21, (68, true)), (219, (50, false)), (258, (113, false)), (39, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (220, (72, false)), (0, (73, true))], 266),
  ([(140, false), (26, true), (136, true), (80, true), (59, true), (44, true), (145, true), (76, true)], [(270, (77, false)), (46, (75, true)), (196, (42, false)), (2, (43, true)), (200, (79, false)), (32, (78, true)), (160, (27, false)), (333, (146, false)), (22, (144, true)), (238, (57, false)), (16, (58, true)), (152, (25, false)), (13, (24, true)), (154, (135, false)), (10, (137, true)), (158, (28, false)), (47, (29, true))], 165),
  ([(50, false), (49, true), (44, true), (59, true), (39, true), (112, true), (98, true), (136, true), (80, true), (145, true), (76, true), (66, true)], [(150, (26, false)), (219, (68, false)), (21, (67, true)), (209, (46, false)), (222, (74, false)), (260, (139, false)), (485, (140, false)), (20, (138, true)), (265, (72, false)), (0, (73, true)), (230, (58, false)), (16, (57, true)), (157, (27, false)), (268, (75, false)), (46, (77, true)), (213, (47, false)), (3, (45, true)), (214, (78, false)), (32, (79, true)), (161, (28, false)), (47, (29, true)), (165, (137, false)), (10, (135, true)), (200, (43, false)), (2, (42, true))], 202),
  ([(79, false), (24, true), (59, true), (136, true), (44, true)], [(161, (28, false)), (200, (43, false)), (2, (42, true)), (202, (135, false)), (10, (137, true)), (156, (26, false)), (13, (25, true)), (152, (58, false)), (16, (57, true)), (157, (27, false)), (47, (29, true))], 165)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass37 : prefixOK db37 steps37 = true := by decide +kernel

private def db38 : List Clause := extend db37 steps37

private def steps38 : List Step := [
  ([(34, false), (66, true), (44, true), (98, true), (59, true), (93, true), (20, true), (80, true), (145, true), (76, true)], [(173, (49, false)), (176, (112, false)), (179, (136, false)), (464, (39, false)), (486, (50, false)), (7, (48, true)), (148, (24, false)), (220, (72, false)), (487, (79, false)), (32, (78, true)), (160, (27, false)), (459, (141, true)), (235, (57, false)), (16, (58, true)), (230, (73, false)), (0, (74, true)), (267, (140, false)), (408, (47, true)), (210, (68, false)), (21, (67, true)), (213, (77, false)), (46, (75, true)), (260, (139, false)), (20, (138, true))], 268),
  ([(79, true), (135, true), (59, true), (44, true), (93, true), (20, true), (80, true)], [(32, (78, true)), (160, (27, false)), (199, (42, false)), (2, (43, true)), (203, (136, false)), (10, (137, true)), (156, (26, false)), (165, (29, false)), (47, (28, true)), (158, (58, false)), (16, (57, true)), (151, (24, false)), (13, (25, true)), (149, (49, false)), (180, (35, false)), (214, (45, false)), (229, (72, false)), (232, (108, false)), (235, (141, false)), (238, (144, false)), (415, (60, false)), (437, (1, false)), (381, (124, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (382, (4, false)), (450, (39, false)), (380, (75, true)), (268, (138, false)), (456, (8, true)), (63, (5, false)), (26, (3, true)), (64, (81, false)), (33, (82, true)), (188, (40, false)), (36, (41, true)), (186, (62, false)), (48, (61, true)), (192, (98, false)), (248, (145, false)), (22, (146, true)), (333, (140, false)), (20, (139, true)), (260, (67, false)), (266, (73, false)), (0, (74, true)), (222, (50, false)), (7, (48, true)), (172, (33, false)), (6, (34, true)), (176, (112, false)), (217, (66, false)), (21, (68, true)), (210, (47, false)), (3, (46, true)), (206, (64, false)), (258, (113, false)), (39, (111, true)), (253, (63, false)), (18, (65, true)), (252, (110, false)), (27, (109, true)), (305, (97, false)), (37, (96, true))], 307),
  ([(141, false), (140, true), (135, true), (35, true), (66, true), (111, true), (98, true), (59, true)], [(235, (57, false)), (16, (58, true)), (152, (25, false)), (230, (73, false)), (310, (96, false)), (37, (97, true)), (308, (112, false)), (39, (113, true)), (258, (68, false)), (21, (67, true)), (218, (49, false)), (260, (139, false)), (20, (138, true)), (265, (72, false)), (0, (74, true)), (222, (50, false)), (7, (48, true)), (148, (24, false)), (13, (26, true)), (156, (137, false)), (10, (136, true)), (172, (33, false)), (6, (34, true))], 179),
  ([(66, true), (59, true), (98, true), (35, true), (76, true), (44, true), (93, true), (20, true), (80, true), (145, true)], [(464, (39, false)), (488, (34, false)), (6, (33, true)), (175, (111, false)), (178, (135, false)), (489, (79, true)), (200, (43, false)), (2, (42, true)), (196, (75, false)), (46, (77, true)), (213, (47, false)), (215, (46, false)), (3, (45, true)), (205, (63, false)), (270, (140, false)), (490, (141, false)), (375, (144, true)), (238, (57, false)), (16, (58, true)), (233, (109, false)), (331, (138, false)), (20, (139, true)), (260, (67, false)), (21, (68, true)), (258, (113, false)), (39, (112, true)), (254, (64, false)), (18, (65, true)), (252, (110, false)), (27, (108, true)), (304, (96, false)), (37, (97, true))], 308)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass38 : prefixOK db38 steps38 = true := by decide +kernel

private def db39 : List Clause := extend db38 steps38

private def steps39 : List Step := [
  ([(79, false), (45, true), (76, true), (44, true)], [(200, (43, false)), (2, (42, true)), (196, (75, false)), (46, (77, true)), (213, (47, false)), (3, (46, true))], 215),
  ([(80, true), (35, true), (93, true), (20, true), (44, true), (76, true), (98, true), (145, true), (142, true)], [(464, (39, false)), (484, (59, false)), (491, (66, true)), (208, (45, false)), (217, (48, false)), (492, (79, false)), (32, (78, true)), (160, (27, false)), (199, (42, false)), (2, (43, true)), (203, (136, false)), (459, (141, true)), (235, (57, false)), (16, (58, true)), (152, (25, false)), (158, (28, false)), (47, (29, true)), (165, (137, false)), (10, (135, true)), (154, (24, false)), (13, (26, true)), (150, (50, false)), (7, (49, true)), (173, (34, false)), (6, (33, true))], 178),
  ([(66, false), (63, true), (47, true), (96, true), (112, true)], [(208, (45, false)), (3, (46, true)), (206, (64, false)), (18, (65, true)), (255, (113, false)), (39, (111, true))], 256),
  ([(46, false), (25, true), (135, true), (39, true), (98, true), (112, true), (66, true), (63, true)], [(206, (64, false)), (18, (65, true)), (209, (67, false)), (21, (68, true)), (219, (50, false)), (255, (113, false)), (39, (111, true)), (175, (33, false)), (307, (96, false)), (37, (97, true)), (191, (40, false)), (36, (41, true)), (171, (35, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (148, (24, false)), (13, (26, true)), (156, (137, false)), (10, (136, true))], 179)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass39 : prefixOK db39 steps39 = true := by decide +kernel

private def db40 : List Clause := extend db39 steps39

private def steps40 : List Step := [
  ([(59, true), (141, false), (98, true), (39, true), (35, true), (76, true), (47, true), (29, true), (11, true)], [(235, (57, false)), (16, (58, true)), (83, (10, false)), (44, (9, true)), (85, (63, false)), (152, (25, false)), (158, (28, false)), (47, (27, true)), (163, (135, false)), (230, (73, false)), (310, (96, false)), (37, (97, true)), (308, (112, false)), (494, (66, false)), (495, (46, false)), (3, (45, true)), (211, (75, false)), (46, (77, true)), (270, (140, false)), (490, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (179, (136, false)), (10, (137, true)), (156, (26, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (219, (68, false)), (21, (67, true)), (222, (74, false)), (0, (72, true)), (260, (139, false)), (20, (138, true))], 265),
  ([(139, false), (49, true), (74, true), (66, true)], [(260, (67, false)), (21, (68, true)), (219, (50, false)), (7, (48, true)), (220, (72, false)), (0, (73, true))], 266),
  ([(139, true), (66, true), (47, true), (76, true), (146, true)], [(461, (77, false)), (46, (75, true)), (211, (45, false)), (3, (46, true)), (209, (67, false)), (21, (68, true)), (261, (140, false)), (20, (138, true))], 268),
  ([(141, false), (98, true), (39, true), (47, true), (76, true), (35, true), (29, true), (11, true)], [(310, (96, false)), (37, (97, true)), (308, (112, false)), (496, (59, true)), (231, (74, false)), (234, (110, false)), (240, (146, false)), (460, (66, false)), (498, (139, true)), (260, (67, false)), (21, (68, true)), (219, (50, false)), (258, (113, false)), (39, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (220, (72, false)), (0, (73, true))], 266)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass40 : prefixOK db40 steps40 = true := by decide +kernel

private def db41 : List Clause := extend db40 steps40

private def steps41 : List Step := [
  ([(45, false), (108, true), (59, true), (39, true), (141, true), (135, true), (64, true)], [(205, (63, false)), (18, (65, true)), (87, (11, false)), (208, (66, false)), (211, (75, false)), (214, (78, false)), (252, (110, false)), (27, (109, true)), (233, (58, false)), (16, (57, true)), (82, (9, false)), (44, (10, true)), (89, (79, false)), (32, (80, true)), (151, (24, false)), (157, (27, false)), (162, (29, false)), (47, (28, true)), (164, (136, false)), (10, (137, true)), (156, (26, false)), (13, (25, true)), (149, (49, false)), (180, (35, false)), (238, (144, false)), (255, (113, false)), (364, (34, false)), (6, (33, true)), (172, (48, false)), (7, (50, true)), (175, (111, false)), (39, (112, true)), (219, (68, false)), (21, (67, true))], 257),
  ([(49, false), (66, true), (59, true), (1, false), (141, true), (20, true), (76, true), (44, true), (39, true), (98, true), (11, true), (35, true)], [(50, (19, false)), (41, (18, true)), (53, (37, false)), (56, (70, false)), (59, (85, false)), (130, (123, false)), (173, (34, false)), (6, (33, true)), (175, (111, false)), (178, (135, false)), (218, (67, false)), (21, (68, true)), (210, (47, false)), (258, (113, false)), (39, (112, true)), (254, (64, false)), (308, (97, false)), (37, (96, true)), (304, (108, false)), (334, (15, true)), (100, (30, false)), (103, (36, false)), (17, (38, true)), (112, (69, false)), (40, (71, true)), (183, (125, false)), (45, (124, true)), (167, (31, false)), (4, (32, true)), (138, (23, false)), (264, (104, false)), (323, (106, false)), (465, (82, false)), (500, (45, false)), (3, (46, true)), (215, (79, false)), (436, (27, true)), (157, (57, false)), (16, (58, true)), (83, (10, false)), (44, (9, true)), (85, (63, false)), (18, (65, true)), (233, (109, false)), (27, (110, true))], 252),
  ([(27, false), (49, true), (35, true), (66, true), (140, true), (59, true), (39, true), (141, true), (75, true)], [(157, (57, false)), (16, (58, true)), (152, (25, false)), (163, (135, false)), (355, (144, true)), (331, (138, false)), (20, (139, true)), (260, (67, false)), (21, (68, true)), (219, (50, false)), (7, (48, true)), (148, (24, false)), (13, (26, true)), (156, (137, false)), (10, (136, true)), (172, (33, false)), (6, (34, true))], 179),
  ([(27, true), (29, true), (141, true), (93, true), (20, true)], [(47, (28, true)), (158, (58, false)), (161, (79, false)), (415, (60, false)), (437, (1, false)), (381, (124, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (382, (4, false)), (450, (39, false)), (456, (8, true)), (63, (5, false)), (26, (3, true)), (64, (81, false)), (33, (82, true)), (78, (44, false)), (188, (40, false)), (36, (41, true)), (171, (35, false)), (186, (62, false)), (48, (61, true)), (192, (98, false)), (242, (76, false)), (245, (142, false)), (5, (143, true)), (237, (59, false)), (16, (57, true)), (82, (9, false)), (151, (24, false)), (229, (72, false)), (232, (108, false)), (238, (144, false)), (248, (145, false)), (22, (146, true)), (333, (140, false)), (458, (75, false)), (46, (77, true)), (213, (47, false)), (380, (135, true)), (178, (33, false)), (6, (34, true)), (173, (49, false)), (176, (112, false)), (356, (139, false)), (20, (138, true)), (259, (66, false)), (358, (67, true)), (209, (46, false)), (3, (45, true)), (205, (63, false)), (214, (78, false)), (32, (80, true)), (90, (11, false)), (44, (10, true)), (86, (64, false)), (18, (65, true)), (252, (110, false)), (27, (109, true)), (255, (113, false)), (39, (111, true)), (305, (97, false)), (37, (96, true))], 307)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass41 : prefixOK db41 steps41 = true := by decide +kernel

private def db42 : List Clause := extend db41 steps41

private def steps42 : List Step := [
  ([(45, false), (35, true), (27, false), (59, true), (39, true), (141, true), (76, true), (1, false), (20, true), (44, true), (98, true), (11, true)], [(157, (57, false)), (16, (58, true)), (152, (25, false)), (163, (135, false)), (208, (66, false)), (211, (75, false)), (46, (77, true)), (270, (140, false)), (355, (144, true)), (331, (138, false)), (20, (139, true)), (260, (67, false)), (21, (68, true)), (219, (50, false)), (501, (49, false)), (7, (48, true)), (148, (24, false)), (13, (26, true)), (156, (137, false)), (10, (136, true)), (172, (33, false)), (6, (34, true))], 179),
  ([(124, false), (93, true), (20, true)], [(131, (19, false)), (41, (18, true)), (49, (0, false)), (167, (31, false)), (182, (37, false)), (323, (106, false)), (334, (15, true)), (100, (30, false)), (4, (32, true)), (103, (36, false)), (17, (38, true)), (54, (2, false)), (14, (1, true)), (56, (70, false)), (59, (85, false)), (112, (69, false)), (40, (71, true)), (118, (120, false)), (138, (23, false)), (264, (104, false)), (415, (60, false)), (464, (39, false)), (465, (82, false)), (482, (40, false)), (36, (41, true)), (171, (35, false)), (186, (62, false)), (48, (61, true)), (189, (83, false)), (33, (81, true)), (64, (3, false)), (192, (98, false)), (242, (76, false)), (245, (142, false)), (248, (145, false)), (274, (102, false)), (42, (103, true)), (320, (121, false)), (15, (122, true)), (69, (5, false)), (26, (4, true)), (391, (8, true)), (78, (44, false)), (493, (80, true)), (90, (11, false)), (162, (29, false)), (216, (47, false)), (499, (141, false)), (5, (143, true)), (237, (59, false)), (503, (27, true)), (157, (57, false)), (16, (58, true)), (83, (10, false)), (44, (9, true)), (85, (63, false)), (152, (25, false)), (163, (135, false)), (233, (109, false)), (504, (45, false)), (3, (46, true)), (206, (64, false)), (18, (65, true)), (209, (67, false)), (252, (110, false)), (27, (108, true)), (255, (113, false)), (304, (96, false)), (37, (97, true)), (308, (112, false)), (39, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (179, (136, false)), (10, (137, true)), (156, (26, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (219, (68, false)), (21, (66, true))], 256),
  ([(58, false), (111, true), (45, true), (93, true), (20, true), (141, true)], [(83, (10, false)), (233, (109, false)), (236, (142, false)), (5, (143, true)), (237, (59, false)), (246, (62, false)), (312, (98, false)), (415, (60, false)), (48, (61, true)), (185, (40, false)), (242, (76, false)), (464, (39, false)), (36, (41, true)), (171, (35, false)), (393, (8, true)), (78, (44, false)), (492, (79, false)), (457, (27, true)), (160, (78, false)), (32, (80, true)), (90, (11, false)), (44, (9, true)), (85, (63, false)), (216, (47, false)), (3, (46, true)), (206, (64, false)), (18, (65, true)), (252, (110, false)), (27, (108, true)), (255, (113, false)), (39, (112, true)), (304, (96, false)), (37, (97, true))], 308),
  ([(66, false), (141, true), (78, true), (93, true), (20, true), (57, true)], [(208, (45, false)), (256, (111, false)), (415, (60, false)), (464, (39, false)), (505, (124, false)), (390, (1, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (382, (4, false)), (506, (58, false)), (16, (59, true)), (84, (11, false)), (234, (110, false)), (237, (143, false)), (5, (142, true)), (245, (61, false)), (48, (62, true)), (186, (41, false)), (36, (40, true)), (188, (82, false)), (33, (81, true)), (64, (3, false)), (26, (5, true)), (63, (8, false)), (191, (97, false)), (243, (77, false)), (398, (105, true)), (79, (6, false)), (35, (7, true)), (77, (43, false)), (478, (80, false)), (32, (79, true)), (89, (10, false)), (44, (9, true)), (85, (63, false)), (215, (46, false)), (3, (47, true)), (207, (65, false)), (18, (64, true)), (251, (109, false)), (27, (108, true)), (254, (112, false)), (39, (113, true)), (304, (96, false)), (37, (98, true))], 309)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass42 : prefixOK db42 steps42 = true := by decide +kernel

private def db43 : List Clause := extend db42 steps42

private def steps43 : List Step := [
  ([(40, false), (10, true), (141, true), (135, true), (139, true), (57, true), (46, true)], [(170, (34, false)), (185, (61, false)), (191, (97, false)), (415, (60, false)), (48, (62, true)), (246, (143, false)), (5, (142, true)), (236, (58, false)), (16, (59, true)), (84, (11, false)), (44, (9, true)), (85, (63, false)), (153, (26, false)), (231, (74, false)), (234, (110, false)), (344, (73, true)), (221, (49, false)), (345, (48, false)), (7, (50, true)), (174, (35, false)), (6, (33, true)), (175, (111, false)), (219, (68, false)), (337, (98, true)), (309, (113, false)), (39, (112, true)), (254, (64, false)), (18, (65, true)), (207, (47, false)), (3, (45, true)), (208, (66, false)), (21, (67, true))], 257),
  ([(79, false), (45, true), (39, true), (141, true), (135, true), (57, true), (66, true)], [(89, (10, false)), (200, (43, false)), (215, (46, false)), (3, (47, true)), (210, (68, false)), (21, (67, true)), (213, (77, false)), (260, (139, false)), (334, (15, true)), (115, (114, false)), (335, (133, true)), (317, (100, false)), (415, (60, false)), (508, (40, false)), (36, (41, true)), (141, (23, false)), (186, (62, false)), (48, (61, true)), (189, (83, false)), (195, (119, false)), (242, (76, false)), (46, (75, true)), (196, (42, false)), (2, (44, true)), (78, (8, false)), (389, (92, false)), (391, (4, false)), (387, (103, false)), (392, (93, false)), (388, (86, true)), (285, (104, false)), (42, (102, true)), (274, (81, false)), (33, (82, true)), (272, (91, false)), (23, (90, true)), (295, (99, false)), (8, (101, true)), (298, (117, false)), (19, (118, true)), (315, (116, false)), (24, (115, true))], 329),
  ([(41, false), (46, false), (135, true), (66, true), (45, true), (93, true), (20, true), (141, true), (57, true)], [(171, (35, false)), (186, (62, false)), (192, (98, false)), (206, (64, false)), (209, (67, false)), (21, (68, true)), (215, (79, false)), (219, (50, false)), (258, (113, false)), (393, (8, true)), (78, (44, false)), (415, (60, false)), (48, (61, true)), (245, (142, false)), (5, (143, true)), (237, (59, false)), (16, (58, true)), (83, (10, false)), (152, (25, false)), (233, (109, false)), (457, (27, true)), (160, (78, false)), (32, (80, true)), (90, (11, false)), (44, (9, true)), (85, (63, false)), (18, (65, true)), (252, (110, false)), (27, (108, true)), (304, (96, false)), (37, (97, true)), (308, (112, false)), (39, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (148, (24, false)), (13, (26, true)), (156, (137, false)), (10, (136, true))], 179),
  ([(45, true), (141, true), (20, true), (135, true), (93, true), (57, true), (78, true)], [(334, (15, true)), (121, (129, false)), (335, (133, true)), (293, (88, false)), (415, (60, false)), (464, (39, false)), (505, (124, false)), (390, (1, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (382, (4, false)), (451, (107, false)), (507, (66, false)), (509, (79, false)), (32, (80, true)), (201, (44, false)), (216, (47, false)), (3, (46, true)), (212, (76, false)), (510, (41, false)), (36, (40, true)), (185, (61, false)), (48, (62, true)), (188, (82, false)), (33, (81, true)), (64, (3, false)), (26, (5, true)), (63, (8, false)), (72, (131, false)), (31, (130, true)), (98, (13, false)), (243, (77, false)), (46, (75, true)), (196, (42, false)), (2, (43, true)), (77, (7, false)), (35, (6, true)), (73, (12, false)), (43, (14, true)), (79, (105, false)), (29, (106, true)), (96, (128, false)), (326, (127, false)), (1, (126, true)), (133, (18, false)), (41, (19, true)), (128, (94, false)), (11, (95, true)), (288, (89, false)), (12, (87, true))], 289)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass43 : prefixOK db43 steps43 = true := by decide +kernel

private def db44 : List Clause := extend db43 steps43

private def steps44 : List Step := [
  ([(61, false), (45, false), (39, true), (141, true), (66, true), (27, false)], [(157, (57, false)), (185, (40, false)), (36, (41, true)), (171, (35, false)), (192, (98, false)), (205, (63, false)), (211, (75, false)), (242, (76, false)), (46, (77, true)), (245, (142, false)), (5, (143, true)), (237, (59, false)), (16, (58, true)), (233, (109, false)), (270, (140, false)), (355, (144, true)), (331, (138, false)), (20, (139, true)), (260, (67, false)), (21, (68, true)), (258, (113, false)), (502, (49, true)), (173, (34, false)), (6, (33, true)), (175, (111, false)), (39, (112, true)), (254, (64, false)), (18, (65, true)), (252, (110, false)), (27, (108, true)), (304, (96, false)), (37, (97, true))], 308),
  ([(141, true), (27, false), (20, true), (93, true)], [(157, (57, false)), (160, (78, false)), (163, (135, false)), (415, (60, false)), (464, (39, false)), (507, (66, false)), (511, (45, true)), (205, (63, false)), (211, (75, false)), (355, (144, true)), (331, (138, false)), (512, (61, false)), (48, (62, true)), (186, (41, false)), (36, (40, true)), (170, (34, false)), (191, (97, false)), (243, (77, false)), (46, (76, true)), (246, (143, false)), (5, (142, true)), (236, (58, false)), (16, (59, true)), (153, (26, false)), (234, (110, false)), (269, (139, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (218, (49, false)), (257, (112, false)), (345, (48, false)), (7, (50, true)), (174, (35, false)), (6, (33, true)), (175, (111, false)), (39, (113, true)), (255, (65, false)), (18, (64, true)), (251, (109, false)), (27, (108, true)), (304, (96, false)), (37, (98, true))], 309),
  ([(62, false), (66, true), (57, true), (96, true), (145, true), (75, true), (39, true)], [(186, (41, false)), (36, (40, true)), (170, (34, false)), (191, (97, false)), (37, (98, true)), (243, (77, false)), (46, (76, true)), (197, (43, false)), (212, (46, false)), (249, (146, false)), (22, (144, true)), (269, (139, false)), (309, (113, false)), (331, (138, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (218, (49, false)), (257, (112, false)), (39, (111, true)), (175, (33, false)), (6, (35, true)), (174, (50, false)), (7, (48, true)), (148, (24, false)), (180, (137, false)), (220, (72, false)), (253, (63, false)), (267, (74, false)), (0, (73, true)), (230, (58, false)), (16, (59, true)), (84, (11, false)), (153, (26, false)), (13, (25, true)), (155, (136, false)), (10, (135, true)), (159, (29, false)), (163, (27, false)), (47, (28, true)), (161, (79, false)), (202, (42, false)), (2, (44, true)), (201, (80, false)), (32, (78, true)), (88, (9, false)), (44, (10, true)), (86, (64, false)), (18, (65, true)), (207, (47, false)), (3, (45, true))], 214),
  ([(45, false), (59, true), (141, false), (93, true), (20, true), (57, true)], [(16, (58, true)), (152, (25, false)), (158, (28, false)), (208, (66, false)), (211, (75, false)), (230, (73, false)), (239, (145, false)), (244, (60, false)), (310, (96, false)), (464, (39, false)), (514, (62, false)), (48, (61, true)), (185, (40, false)), (36, (41, true)), (171, (35, false)), (192, (98, false)), (242, (76, false)), (46, (77, true)), (198, (44, false)), (270, (140, false)), (491, (80, true)), (162, (29, false)), (47, (27, true)), (163, (135, false)), (490, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (179, (136, false)), (10, (137, true)), (156, (26, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (219, (68, false)), (21, (67, true)), (222, (74, false)), (0, (72, true)), (260, (139, false)), (20, (138, true))], 265)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass44 : prefixOK db44 steps44 = true := by decide +kernel

private def db45 : List Clause := extend db44 steps44

private def steps45 : List Step := [
  ([(41, false), (59, true), (141, false), (93, true), (20, true), (145, true), (142, true)], [(171, (35, false)), (186, (62, false)), (192, (98, false)), (235, (57, false)), (16, (58, true)), (83, (10, false)), (152, (25, false)), (158, (28, false)), (230, (73, false)), (244, (60, false)), (48, (61, true)), (242, (76, false)), (310, (96, false)), (37, (97, true)), (308, (112, false)), (393, (8, true)), (78, (44, false)), (464, (39, false)), (493, (80, true)), (90, (11, false)), (44, (9, true)), (85, (63, false)), (162, (29, false)), (47, (27, true)), (163, (135, false)), (216, (47, false)), (494, (66, false)), (495, (46, false)), (3, (45, true)), (211, (75, false)), (46, (77, true)), (270, (140, false)), (490, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (179, (136, false)), (10, (137, true)), (156, (26, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (219, (68, false)), (21, (67, true)), (222, (74, false)), (0, (72, true)), (260, (139, false)), (20, (138, true))], 265),
  ([(59, true), (57, true), (78, true), (93, true), (20, true), (141, false)], [(16, (58, true)), (230, (73, false)), (233, (109, false)), (236, (142, false)), (239, (145, false)), (244, (60, false)), (310, (96, false)), (464, (39, false)), (505, (124, false)), (390, (1, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (382, (4, false)), (515, (45, false)), (516, (41, false)), (36, (40, true)), (170, (34, false)), (185, (61, false)), (48, (62, true)), (188, (82, false)), (33, (81, true)), (64, (3, false)), (26, (5, true)), (63, (8, false)), (191, (97, false)), (37, (98, true)), (243, (77, false)), (249, (146, false)), (22, (144, true)), (306, (110, false)), (27, (108, true)), (250, (63, false)), (309, (113, false)), (331, (138, false)), (398, (105, true)), (79, (6, false)), (35, (7, true)), (77, (43, false)), (478, (80, false)), (32, (79, true)), (215, (46, false)), (3, (47, true)), (207, (65, false)), (18, (64, true)), (210, (68, false)), (254, (112, false)), (39, (111, true)), (175, (33, false)), (6, (35, true)), (174, (50, false)), (256, (66, false)), (21, (67, true)), (218, (49, false)), (7, (48, true)), (220, (72, false)), (0, (74, true)), (260, (139, false)), (20, (140, true))], 267),
  ([(66, true), (62, false), (96, true), (57, true), (39, true), (138, true), (46, true), (67, true)], [(21, (68, true)), (210, (47, false)), (3, (45, true)), (211, (75, false)), (243, (77, false)), (46, (76, true)), (261, (140, false)), (20, (139, true))], 269),
  ([(40, false), (63, true), (46, true), (96, true), (57, true), (146, true), (93, true), (20, true), (135, true), (26, true)], [(170, (34, false)), (185, (61, false)), (188, (82, false)), (191, (97, false)), (37, (98, true)), (309, (113, false)), (334, (15, true)), (118, (120, false)), (345, (48, false)), (343, (67, false)), (415, (60, false)), (48, (62, true)), (464, (39, false)), (505, (124, false)), (390, (1, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (33, (81, true)), (64, (3, false)), (274, (102, false)), (42, (104, true)), (321, (122, false)), (15, (121, true)), (68, (4, false)), (26, (5, true)), (63, (8, false)), (467, (138, false)), (518, (66, true)), (208, (45, false)), (3, (47, true)), (207, (65, false)), (18, (64, true)), (254, (112, false)), (39, (111, true))], 256)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass45 : prefixOK db45 steps45 = true := by decide +kernel

private def db46 : List Clause := extend db45 steps45

private def steps46 : List Step := [
  ([(80, true), (96, true), (20, true), (93, true), (57, true), (146, true), (135, true), (26, true), (11, true), (78, true)], [(32, (79, true)), (89, (10, false)), (44, (9, true)), (85, (63, false)), (200, (43, false)), (215, (46, false)), (415, (60, false)), (464, (39, false)), (505, (124, false)), (390, (1, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (382, (4, false)), (519, (40, false)), (36, (41, true)), (141, (23, false)), (171, (35, false)), (186, (62, false)), (48, (61, true)), (192, (98, false)), (37, (97, true)), (242, (76, false)), (248, (145, false)), (22, (144, true)), (308, (112, false)), (331, (138, false)), (388, (8, true)), (78, (44, false)), (2, (42, true)), (196, (75, false)), (46, (77, true)), (213, (47, false)), (3, (45, true)), (208, (66, false)), (270, (140, false)), (20, (139, true)), (260, (67, false)), (21, (68, true)), (219, (50, false)), (258, (113, false)), (39, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (148, (24, false)), (13, (25, true)), (152, (58, false)), (16, (59, true)), (220, (72, false)), (231, (74, false)), (0, (73, true))], 266),
  ([(61, false), (141, false), (39, true), (11, true), (29, true), (47, true)], [(185, (40, false)), (36, (41, true)), (171, (35, false)), (192, (98, false)), (242, (76, false)), (310, (96, false)), (37, (97, true)), (308, (112, false)), (496, (59, true)), (231, (74, false)), (234, (110, false)), (240, (146, false)), (460, (66, false)), (498, (139, true)), (260, (67, false)), (21, (68, true)), (219, (50, false)), (258, (113, false)), (39, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (220, (72, false)), (0, (73, true))], 266),
  ([(27, false), (93, true), (20, true)], [(157, (57, false)), (160, (78, false)), (163, (135, false)), (415, (60, false)), (464, (39, false)), (505, (124, false)), (390, (1, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (382, (4, false)), (513, (141, true)), (310, (96, false)), (517, (59, true)), (84, (11, false)), (153, (26, false)), (159, (29, false)), (231, (74, false)), (240, (146, false)), (520, (80, true)), (201, (44, false)), (216, (47, false)), (521, (61, false)), (48, (62, true)), (186, (41, false)), (36, (40, true)), (170, (34, false)), (188, (82, false)), (33, (81, true)), (64, (3, false)), (26, (5, true)), (63, (8, false)), (191, (97, false)), (37, (98, true)), (243, (77, false)), (309, (113, false)), (345, (48, false)), (343, (67, false)), (398, (105, true)), (79, (6, false)), (35, (7, true)), (77, (43, false)), (2, (42, true)), (196, (75, false)), (46, (76, true)), (212, (46, false)), (3, (45, true)), (208, (66, false)), (21, (68, true)), (219, (50, false)), (7, (49, true)), (221, (73, false)), (0, (72, true)), (261, (140, false)), (265, (138, false)), (20, (139, true))], 269),
  ([(98, false), (67, false), (34, true), (66, true), (43, true), (57, true), (77, true), (138, true)], [(209, (46, false)), (218, (49, false)), (257, (112, false)), (260, (139, false)), (20, (140, true)), (267, (74, false)), (309, (113, false)), (39, (111, true)), (175, (33, false)), (6, (35, true)), (174, (50, false)), (7, (48, true)), (148, (24, false)), (180, (137, false)), (220, (72, false)), (0, (73, true)), (230, (58, false)), (16, (59, true)), (84, (11, false)), (153, (26, false)), (13, (25, true)), (155, (136, false)), (10, (135, true)), (159, (29, false)), (163, (27, false)), (47, (28, true)), (161, (79, false)), (202, (42, false)), (2, (44, true)), (201, (80, false)), (32, (78, true)), (88, (9, false)), (44, (10, true)), (86, (64, false)), (214, (45, false)), (3, (47, true)), (207, (65, false)), (18, (63, true))], 253)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass46 : prefixOK db46 steps46 = true := by decide +kernel

private def db47 : List Clause := extend db46 steps46

private def steps47 : List Step := [
  ([(45, false), (57, true), (34, true), (97, true), (143, true), (39, true), (43, true), (77, true), (138, true)], [(205, (63, false)), (208, (66, false)), (211, (75, false)), (46, (76, true)), (269, (139, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (257, (112, false)), (523, (98, false)), (37, (96, true)), (304, (108, false)), (307, (111, false)), (39, (113, true)), (255, (65, false)), (18, (64, true)), (251, (109, false)), (27, (110, true)), (234, (59, false)), (16, (58, true)), (236, (142, false)), (5, (141, true))], 310),
  ([(96, false), (57, true), (93, true), (20, true), (143, true), (97, true)], [(190, (39, false)), (304, (108, false)), (307, (111, false)), (310, (141, false)), (5, (142, true)), (236, (58, false)), (16, (59, true)), (159, (29, false)), (234, (110, false)), (27, (109, true)), (240, (146, false)), (245, (61, false)), (251, (64, false)), (334, (15, true)), (118, (120, false)), (415, (60, false)), (48, (62, true)), (186, (41, false)), (36, (40, true)), (170, (34, false)), (188, (82, false)), (243, (77, false)), (503, (27, true)), (160, (78, false)), (163, (135, false)), (505, (124, false)), (390, (1, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (33, (81, true)), (64, (3, false)), (274, (102, false)), (42, (104, true)), (321, (122, false)), (15, (121, true)), (68, (4, false)), (26, (5, true)), (63, (8, false)), (467, (138, false)), (507, (66, false)), (511, (45, true)), (205, (63, false)), (18, (65, true)), (211, (75, false)), (46, (76, true)), (255, (113, false)), (39, (112, true)), (257, (67, false)), (21, (68, true)), (261, (140, false)), (20, (139, true))], 269),
  ([(59, false), (80, true), (77, true), (57, true), (113, true), (138, true), (43, true), (27, true), (34, true)], [(84, (11, false)), (153, (26, false)), (159, (29, false)), (47, (28, true)), (161, (79, false)), (32, (78, true)), (88, (9, false)), (44, (10, true)), (86, (64, false)), (164, (136, false)), (199, (42, false)), (2, (44, true)), (204, (137, false)), (10, (135, true)), (154, (24, false)), (13, (25, true)), (149, (49, false)), (178, (33, false)), (6, (35, true)), (174, (50, false)), (7, (48, true)), (214, (45, false)), (217, (66, false)), (220, (72, false)), (231, (74, false)), (0, (73, true)), (266, (139, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (209, (46, false)), (3, (47, true)), (207, (65, false)), (18, (63, true)), (253, (111, false)), (39, (112, true))], 257),
  ([(62, false), (93, true), (20, true)], [(186, (41, false)), (243, (77, false)), (246, (143, false)), (249, (146, false)), (334, (15, true)), (118, (120, false)), (464, (39, false)), (36, (40, true)), (170, (34, false)), (188, (82, false)), (191, (97, false)), (505, (124, false)), (390, (1, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (33, (81, true)), (64, (3, false)), (274, (102, false)), (42, (104, true)), (321, (122, false)), (15, (121, true)), (68, (4, false)), (26, (5, true)), (63, (8, false)), (398, (105, true)), (79, (6, false)), (35, (7, true)), (77, (43, false)), (454, (57, false)), (467, (138, false)), (522, (27, false)), (524, (45, false)), (478, (80, false)), (525, (96, false)), (37, (98, true)), (306, (110, false)), (309, (113, false)), (526, (59, false)), (16, (58, true)), (83, (10, false)), (230, (73, false)), (233, (109, false)), (27, (108, true)), (236, (142, false)), (5, (141, true)), (250, (63, false)), (517, (78, true)), (88, (9, false)), (44, (11, true)), (87, (65, false)), (18, (64, true)), (206, (46, false)), (3, (47, true)), (210, (68, false)), (254, (112, false)), (39, (111, true)), (175, (33, false)), (6, (35, true)), (174, (50, false)), (256, (66, false)), (21, (67, true)), (218, (49, false)), (7, (48, true)), (220, (72, false)), (0, (74, true)), (260, (139, false)), (20, (140, true))], 267)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass47 : prefixOK db47 steps47 = true := by decide +kernel

private def db48 : List Clause := extend db47 steps47

private def steps48 : List Step := [
  ([(93, true), (20, true)], [(415, (60, false)), (464, (39, false)), (505, (124, false)), (390, (1, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (382, (4, false)), (522, (27, false)), (527, (62, false)), (48, (61, true)), (185, (40, false)), (36, (41, true)), (141, (23, false)), (171, (35, false)), (192, (98, false)), (242, (76, false)), (245, (142, false)), (248, (145, false)), (388, (8, true)), (78, (44, false)), (493, (80, true)), (162, (29, false)), (47, (28, true)), (158, (58, false)), (161, (79, false)), (216, (47, false)), (459, (141, true)), (235, (57, false)), (16, (59, true)), (231, (74, false)), (234, (110, false)), (240, (146, false)), (310, (96, false)), (37, (97, true)), (308, (112, false)), (460, (66, false)), (498, (139, true)), (260, (67, false)), (21, (68, true)), (219, (50, false)), (258, (113, false)), (39, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (220, (72, false)), (0, (73, true))], 266),
  ([(39, true), (57, true), (80, false), (8, true)], [(201, (44, false)), (216, (47, false)), (393, (41, false)), (36, (40, true)), (170, (34, false)), (185, (61, false)), (188, (82, false)), (191, (97, false)), (403, (6, false)), (35, (7, true)), (77, (43, false)), (2, (42, true)), (196, (75, false)), (415, (60, false)), (48, (62, true)), (243, (77, false)), (46, (76, true)), (212, (46, false)), (3, (45, true)), (205, (63, false)), (208, (66, false)), (246, (143, false)), (249, (146, false)), (269, (139, false)), (467, (138, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (257, (112, false)), (523, (98, false)), (37, (96, true)), (304, (108, false)), (307, (111, false)), (39, (113, true)), (255, (65, false)), (18, (64, true)), (251, (109, false)), (27, (110, true)), (234, (59, false)), (16, (58, true)), (236, (142, false)), (5, (141, true))], 310),
  ([(74, false), (26, true), (57, true), (49, true)], [(222, (50, false)), (7, (48, true)), (148, (24, false)), (13, (25, true)), (152, (58, false)), (16, (59, true))], 231),
  ([(66, false), (57, true), (11, true), (47, true), (96, true), (112, true)], [(208, (45, false)), (3, (46, true)), (206, (64, false)), (256, (111, false)), (39, (113, true)), (255, (65, false)), (18, (63, true)), (85, (9, false)), (44, (10, true)), (83, (58, false)), (16, (59, true)), (234, (110, false)), (250, (108, false)), (27, (109, true)), (305, (97, false)), (37, (98, true))], 309)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass48 : prefixOK db48 steps48 = true := by decide +kernel

private def db49 : List Clause := extend db48 steps48

private def steps49 : List Step := [
  ([(57, true), (80, false), (8, true), (105, true), (118, true), (141, true)], [(90, (11, false)), (201, (44, false)), (216, (47, false)), (334, (15, true)), (106, (51, false)), (529, (39, true)), (139, (21, false)), (169, (33, false)), (190, (96, false)), (193, (117, false)), (19, (119, true)), (225, (53, false)), (28, (52, true)), (143, (22, false)), (30, (23, true)), (147, (107, false)), (29, (106, true)), (80, (7, false)), (35, (6, true)), (76, (42, false)), (2, (43, true)), (197, (76, false)), (200, (79, false)), (203, (136, false)), (448, (135, false)), (10, (137, true)), (156, (26, false)), (180, (35, false)), (6, (34, true)), (173, (49, false)), (176, (112, false)), (530, (74, false)), (531, (66, false)), (497, (139, false)), (498, (146, true)), (240, (59, false)), (16, (58, true)), (152, (25, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (219, (68, false)), (21, (67, true)), (209, (46, false)), (3, (45, true)), (211, (75, false)), (46, (77, true)), (230, (73, false)), (0, (72, true)), (265, (138, false)), (20, (140, true))], 270),
  ([(138, false), (24, true), (141, true), (27, true), (79, true), (44, true), (8, true), (105, true), (118, true)], [(259, (66, false)), (268, (75, false)), (331, (144, false)), (334, (15, true)), (106, (51, false)), (359, (47, false)), (404, (39, true)), (139, (21, false)), (184, (60, false)), (190, (96, false)), (193, (117, false)), (19, (119, true)), (225, (53, false)), (28, (52, true)), (143, (22, false)), (30, (23, true)), (147, (107, false)), (29, (106, true)), (80, (7, false)), (35, (6, true)), (76, (42, false)), (2, (43, true)), (197, (76, false)), (46, (77, true)), (243, (62, false)), (48, (61, true)), (245, (142, false)), (5, (143, true)), (237, (59, false)), (312, (98, false)), (37, (97, true)), (305, (109, false)), (308, (112, false)), (408, (58, false)), (16, (57, true)), (82, (9, false)), (232, (108, false)), (27, (110, true)), (252, (65, false)), (358, (67, true)), (209, (46, false)), (3, (45, true)), (205, (63, false)), (18, (64, true)), (86, (10, false)), (44, (11, true)), (90, (80, false)), (32, (78, true))], 214),
  ([(39, true), (57, false), (8, true)], [(151, (24, false)), (229, (72, false)), (232, (108, false)), (235, (141, false)), (238, (144, false)), (393, (41, false)), (36, (40, true)), (170, (34, false)), (185, (61, false)), (188, (82, false)), (403, (6, false)), (35, (7, true)), (77, (43, false)), (404, (75, true)), (196, (42, false)), (2, (44, true)), (204, (137, false)), (211, (45, false)), (241, (60, false)), (48, (62, true)), (249, (146, false)), (22, (145, true)), (268, (138, false)), (332, (139, false)), (20, (140, true)), (261, (68, false)), (267, (74, false)), (0, (73, true)), (221, (49, false)), (432, (33, true)), (172, (48, false)), (7, (50, true)), (150, (26, false)), (13, (25, true)), (155, (136, false)), (10, (135, true))], 178),
  ([(80, false), (141, true), (105, true), (8, true), (118, true)], [(90, (11, false)), (201, (44, false)), (216, (47, false)), (334, (15, true)), (106, (51, false)), (532, (57, true)), (82, (9, false)), (44, (10, true)), (89, (79, false)), (151, (24, false)), (157, (27, false)), (533, (138, false)), (534, (39, true)), (139, (21, false)), (169, (33, false)), (190, (96, false)), (193, (117, false)), (19, (119, true)), (225, (53, false)), (28, (52, true)), (143, (22, false)), (30, (23, true)), (147, (107, false)), (29, (106, true)), (80, (7, false)), (35, (6, true)), (76, (42, false)), (2, (43, true)), (197, (76, false)), (439, (66, false)), (442, (139, false)), (20, (140, true)), (261, (68, false)), (21, (67, true)), (209, (46, false)), (3, (45, true)), (211, (75, false)), (46, (77, true))], 270)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass49 : prefixOK db49 steps49 = true := by decide +kernel

private def db50 : List Clause := extend db49 steps49

private def steps50 : List Step := [
  ([(137, false), (47, true), (57, true), (96, true), (66, false), (33, true), (27, true)], [(165, (29, false)), (47, (28, true)), (158, (58, false)), (16, (59, true)), (180, (35, false)), (6, (34, true)), (176, (112, false)), (208, (45, false)), (3, (46, true)), (206, (64, false)), (234, (110, false)), (256, (111, false)), (39, (113, true)), (255, (65, false)), (18, (63, true)), (250, (108, false)), (27, (109, true)), (305, (97, false)), (37, (98, true))], 309),
  ([(47, true), (66, false), (141, true), (33, true), (96, true), (80, true)], [(208, (45, false)), (3, (46, true)), (206, (64, false)), (215, (79, false)), (32, (78, true)), (88, (9, false)), (160, (27, false)), (256, (111, false)), (439, (24, true)), (151, (57, false)), (154, (135, false)), (536, (137, false)), (10, (136, true)), (164, (28, false)), (47, (29, true)), (159, (59, false)), (16, (58, true)), (83, (10, false)), (44, (11, true)), (87, (65, false)), (18, (63, true)), (179, (34, false)), (6, (35, true)), (177, (113, false)), (39, (112, true)), (233, (109, false)), (250, (108, false)), (27, (110, true)), (306, (98, false)), (37, (97, true))], 308),
  ([(58, false), (45, true), (80, true), (135, true), (33, true), (111, true), (96, true), (141, true)], [(152, (25, false)), (158, (28, false)), (230, (73, false)), (236, (142, false)), (5, (143, true)), (239, (145, false)), (246, (62, false)), (312, (98, false)), (37, (97, true)), (308, (112, false)), (39, (113, true)), (177, (35, false)), (6, (34, true)), (173, (49, false)), (179, (136, false)), (10, (137, true)), (156, (26, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (165, (29, false)), (47, (27, true)), (160, (78, false)), (32, (79, true)), (200, (43, false)), (204, (44, false)), (2, (42, true)), (196, (75, false)), (215, (46, false)), (3, (47, true)), (213, (77, false)), (46, (76, true)), (222, (74, false)), (0, (72, true)), (242, (61, false)), (48, (60, true)), (247, (144, false)), (22, (146, true)), (265, (138, false)), (269, (139, false)), (20, (140, true))], 333),
  ([(66, false), (33, true), (80, true), (96, true), (141, true)], [(208, (45, false)), (256, (111, false)), (439, (24, true)), (151, (57, false)), (154, (135, false)), (537, (47, true)), (207, (65, false)), (538, (58, false)), (16, (59, true)), (84, (11, false)), (159, (29, false)), (237, (143, false)), (5, (142, true)), (311, (97, false)), (37, (98, true)), (309, (113, false)), (39, (112, true)), (176, (34, false)), (6, (35, true)), (180, (137, false)), (10, (136, true)), (164, (28, false)), (47, (27, true)), (160, (78, false)), (32, (79, true)), (89, (10, false)), (44, (9, true)), (85, (63, false)), (18, (64, true))], 254)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass50 : prefixOK db50 steps50 = true := by decide +kernel

private def db51 : List Clause := extend db50 steps50

private def steps51 : List Step := [
  ([(59, false), (46, true), (77, true), (66, true), (141, true), (135, true), (34, true), (57, true), (113, true), (10, true)], [(153, (26, false)), (231, (74, false)), (345, (48, false)), (343, (67, false)), (21, (68, true)), (210, (47, false)), (3, (45, true)), (211, (75, false)), (46, (76, true)), (219, (50, false)), (7, (49, true)), (221, (73, false)), (0, (72, true)), (261, (140, false)), (265, (138, false)), (20, (139, true))], 269),
  ([(27, false), (66, true), (141, true), (33, true), (42, true), (80, true)], [(157, (57, false)), (160, (78, false)), (32, (79, true)), (89, (10, false)), (163, (135, false)), (200, (43, false)), (2, (44, true)), (198, (77, false)), (204, (137, false)), (10, (136, true)), (179, (34, false)), (6, (35, true)), (174, (50, false)), (177, (113, false)), (215, (46, false)), (415, (60, false)), (540, (59, false)), (16, (58, true)), (230, (73, false)), (236, (142, false)), (5, (143, true)), (246, (62, false)), (48, (61, true)), (242, (76, false)), (46, (75, true)), (211, (45, false)), (3, (47, true)), (210, (68, false)), (21, (67, true)), (218, (49, false)), (7, (48, true)), (220, (72, false)), (0, (74, true)), (260, (139, false)), (267, (140, false)), (20, (138, true))], 268),
  ([(58, false), (77, true), (139, true), (141, true), (72, true)], [(230, (73, false)), (0, (74, true)), (233, (109, false)), (236, (142, false)), (5, (143, true)), (246, (62, false)), (267, (140, false)), (20, (138, true)), (259, (66, false)), (268, (75, false)), (46, (76, true)), (197, (43, false)), (212, (46, false)), (242, (61, false)), (48, (60, true)), (184, (39, false)), (247, (144, false)), (312, (98, false)), (375, (135, true)), (178, (33, false)), (202, (42, false)), (2, (44, true)), (78, (8, false)), (393, (41, false)), (36, (40, true)), (170, (34, false)), (6, (35, true)), (177, (113, false)), (191, (97, false)), (37, (96, true)), (304, (108, false)), (27, (110, true)), (252, (65, false)), (307, (111, false)), (39, (112, true)), (254, (64, false)), (18, (63, true)), (205, (45, false)), (3, (47, true)), (210, (68, false)), (21, (67, true))], 257),
  ([(47, false), (57, true), (66, true), (141, true), (27, true), (96, true), (72, true)], [(207, (65, false)), (210, (68, false)), (21, (67, true)), (213, (77, false)), (216, (80, false)), (257, (112, false)), (260, (139, false)), (542, (58, false)), (16, (59, true)), (84, (11, false)), (159, (29, false)), (47, (28, true)), (161, (79, false)), (32, (78, true)), (88, (9, false)), (44, (10, true)), (86, (64, false)), (18, (63, true)), (234, (110, false)), (250, (108, false)), (27, (109, true)), (253, (111, false)), (39, (113, true)), (305, (97, false)), (37, (98, true))], 309)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass51 : prefixOK db51 steps51 = true := by decide +kernel

private def db52 : List Clause := extend db51 steps51

private def steps52 : List Step := [
  ([(59, false), (47, true), (66, true), (80, true), (72, true), (27, true)], [(159, (29, false)), (47, (28, true)), (161, (79, false)), (32, (78, true)), (214, (45, false)), (3, (46, true)), (209, (67, false)), (21, (68, true)), (212, (76, false)), (219, (50, false)), (231, (74, false)), (0, (73, true)), (221, (49, false)), (7, (48, true)), (148, (24, false)), (172, (33, false)), (240, (146, false)), (261, (140, false)), (266, (139, false)), (20, (138, true)), (268, (75, false)), (46, (77, true)), (198, (44, false)), (243, (62, false)), (331, (144, false)), (22, (145, true)), (248, (61, false)), (48, (60, true)), (184, (39, false)), (244, (141, false)), (334, (15, true)), (100, (30, false)), (103, (36, false)), (404, (8, true)), (63, (5, false)), (75, (14, false)), (81, (107, false)), (407, (126, false)), (411, (41, false)), (36, (40, true)), (140, (22, false)), (188, (82, false)), (412, (20, false)), (414, (93, false)), (413, (1, true)), (50, (19, false)), (41, (18, true)), (53, (37, false)), (17, (38, true)), (130, (123, false)), (183, (125, false)), (45, (124, true)), (167, (31, false)), (4, (32, true)), (138, (23, false)), (30, (21, true)), (145, (105, false)), (29, (106, true))], 323),
  ([(57, true), (24, true), (141, true), (27, true), (42, true), (66, true), (96, true), (80, true), (72, true)], [(415, (60, false)), (543, (47, false)), (544, (59, false)), (16, (58, true)), (236, (142, false)), (5, (143, true)), (246, (62, false)), (48, (61, true)), (242, (76, false)), (312, (98, false)), (37, (97, true)), (308, (112, false)), (408, (79, true)), (200, (43, false)), (2, (44, true)), (198, (77, false)), (46, (75, true)), (211, (45, false)), (3, (46, true))], 215),
  ([(75, false), (46, true), (108, true), (96, true), (141, true), (144, true), (66, true)], [(211, (45, false)), (3, (47, true)), (207, (65, false)), (210, (68, false)), (21, (67, true)), (241, (60, false)), (257, (112, false)), (260, (139, false)), (268, (138, false)), (20, (140, true)), (333, (146, false)), (22, (145, true)), (248, (61, false)), (48, (62, true)), (246, (143, false)), (5, (142, true)), (311, (97, false)), (37, (98, true)), (306, (110, false)), (27, (109, true)), (251, (64, false)), (18, (63, true)), (253, (111, false)), (39, (113, true))], 309),
  ([(79, false), (108, true), (66, true), (96, true), (141, true), (144, true), (42, true), (9, true)], [(89, (10, false)), (44, (11, true)), (87, (65, false)), (200, (43, false)), (2, (44, true)), (198, (77, false)), (215, (46, false)), (415, (60, false)), (546, (75, false)), (46, (76, true)), (242, (61, false)), (48, (62, true)), (246, (143, false)), (5, (142, true)), (311, (97, false)), (37, (98, true)), (306, (110, false)), (27, (109, true)), (251, (64, false)), (18, (63, true)), (205, (45, false)), (3, (47, true)), (210, (68, false)), (21, (67, true)), (253, (111, false)), (257, (112, false)), (39, (113, true))], 309)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass52 : prefixOK db52 steps52 = true := by decide +kernel

private def db53 : List Clause := extend db52 steps52

private def steps53 : List Step := [
  ([(48, false), (96, true), (80, true), (141, true), (42, true), (27, true)], [(148, (24, false)), (217, (66, false)), (220, (72, false)), (415, (60, false)), (545, (57, true)), (82, (9, false)), (232, (108, false)), (238, (144, false)), (547, (79, false)), (32, (78, true)), (214, (45, false)), (442, (139, false)), (445, (145, true)), (248, (61, false)), (48, (62, true)), (243, (77, false)), (246, (143, false)), (5, (142, true)), (311, (97, false)), (37, (98, true)), (306, (110, false)), (27, (109, true)), (251, (64, false)), (309, (113, false)), (446, (47, false)), (3, (46, true)), (209, (67, false)), (21, (68, true)), (212, (76, false)), (46, (75, true)), (261, (140, false)), (20, (138, true))], 268),
  ([(98, false), (79, true), (66, true), (58, true), (47, false)], [(207, (65, false)), (210, (68, false)), (21, (67, true)), (216, (80, false)), (32, (78, true)), (88, (9, false)), (257, (112, false)), (306, (110, false)), (309, (113, false)), (39, (111, true)), (253, (63, false)), (18, (64, true)), (86, (10, false)), (44, (11, true)), (84, (59, false)), (16, (57, true)), (232, (108, false)), (27, (109, true))], 251),
  ([(79, true), (136, true), (80, true), (141, true), (96, true), (66, true), (47, false), (42, true), (27, true)], [(210, (68, false)), (21, (67, true)), (213, (77, false)), (260, (139, false)), (415, (60, false)), (448, (135, false)), (10, (137, true)), (165, (29, false)), (47, (28, true)), (158, (58, false)), (204, (44, false)), (2, (43, true)), (197, (76, false)), (46, (75, true)), (268, (138, false)), (20, (140, true)), (333, (146, false)), (549, (98, false)), (37, (97, true)), (311, (142, false)), (5, (143, true)), (237, (59, false)), (16, (57, true)), (238, (144, false)), (22, (145, true)), (246, (62, false)), (48, (61, true))], 248),
  ([(47, false), (96, true), (141, true), (42, true), (33, true)], [(207, (65, false)), (210, (68, false)), (213, (77, false)), (216, (80, false)), (415, (60, false)), (539, (66, false)), (21, (67, true)), (209, (46, false)), (218, (49, false)), (257, (112, false)), (541, (27, false)), (548, (48, false)), (7, (50, true)), (150, (26, false)), (174, (35, false)), (6, (34, true)), (179, (136, false)), (550, (79, true)), (161, (28, false)), (47, (29, true)), (159, (59, false)), (165, (137, false)), (10, (135, true)), (154, (24, false)), (13, (25, true)), (152, (58, false)), (16, (57, true)), (232, (108, false)), (238, (144, false)), (546, (75, false)), (46, (76, true)), (242, (61, false)), (48, (62, true)), (246, (143, false)), (5, (142, true)), (311, (97, false)), (37, (98, true)), (306, (110, false)), (27, (109, true)), (251, (64, false)), (18, (63, true)), (253, (111, false)), (39, (113, true))], 309)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass53 : prefixOK db53 steps53 = true := by decide +kernel

private def db54 : List Clause := extend db53 steps53

private def steps54 : List Step := [
  ([(79, false), (66, true), (96, true), (141, true), (42, true), (47, true), (27, true)], [(89, (10, false)), (161, (28, false)), (47, (29, true)), (159, (59, false)), (200, (43, false)), (2, (44, true)), (198, (77, false)), (215, (46, false)), (3, (45, true)), (205, (63, false)), (211, (75, false)), (46, (76, true)), (242, (61, false)), (415, (60, false)), (48, (62, true)), (246, (143, false)), (5, (142, true)), (236, (58, false)), (16, (57, true)), (82, (9, false)), (44, (11, true)), (87, (65, false)), (18, (64, true)), (232, (108, false)), (251, (109, false)), (27, (110, true)), (306, (98, false)), (37, (97, true))], 311),
  ([(39, false), (141, true), (8, true), (105, true), (118, true)], [(139, (21, false)), (169, (33, false)), (190, (96, false)), (193, (117, false)), (19, (119, true)), (225, (53, false)), (334, (15, true)), (106, (51, false)), (28, (52, true)), (143, (22, false)), (30, (23, true)), (147, (107, false)), (29, (106, true)), (80, (7, false)), (35, (6, true)), (76, (42, false)), (535, (80, false)), (539, (66, false)), (541, (27, false)), (548, (48, false)), (551, (47, false)), (552, (79, false)), (32, (78, true)), (88, (9, false)), (214, (45, false)), (3, (46, true)), (206, (64, false)), (209, (67, false)), (21, (68, true)), (212, (76, false)), (219, (50, false)), (7, (49, true)), (173, (34, false)), (6, (35, true)), (177, (113, false)), (180, (137, false)), (261, (140, false)), (448, (135, false)), (10, (136, true)), (164, (28, false)), (47, (29, true)), (159, (59, false)), (203, (43, false)), (2, (44, true)), (198, (77, false)), (46, (75, true)), (268, (138, false)), (20, (139, true)), (332, (145, false)), (440, (142, false)), (5, (143, true)), (312, (98, false)), (37, (97, true)), (305, (109, false)), (308, (112, false)), (39, (111, true)), (253, (63, false)), (18, (65, true)), (87, (11, false)), (44, (10, true)), (83, (58, false)), (16, (57, true)), (232, (108, false)), (27, (110, true))], 252),
  ([(79, true), (141, true), (57, true), (82, true), (23, true), (106, true), (80, true)], [(32, (78, true)), (88, (9, false)), (160, (27, false)), (199, (42, false)), (214, (45, false)), (415, (60, false)), (423, (39, false)), (429, (135, true)), (154, (24, false)), (178, (33, false)), (426, (138, true)), (259, (66, false)), (268, (75, false)), (331, (144, false)), (404, (8, true)), (78, (44, false)), (2, (43, true)), (81, (107, false)), (29, (105, true)), (145, (21, false)), (30, (22, true)), (140, (40, false)), (36, (41, true)), (171, (35, false)), (6, (34, true)), (176, (112, false)), (186, (62, false)), (48, (61, true)), (197, (76, false)), (46, (77, true)), (213, (47, false)), (3, (46, true)), (206, (64, false)), (209, (67, false)), (21, (68, true)), (245, (142, false)), (5, (143, true)), (237, (59, false)), (16, (58, true)), (83, (10, false)), (44, (11, true)), (87, (65, false)), (18, (63, true)), (253, (111, false)), (39, (113, true))], 258),
  ([(141, true), (105, true), (8, true), (118, true)], [(393, (41, false)), (415, (60, false)), (535, (80, false)), (553, (39, false)), (36, (40, true)), (170, (34, false)), (185, (61, false)), (48, (62, true)), (188, (82, false)), (191, (97, false)), (243, (77, false)), (246, (143, false)), (5, (142, true)), (236, (58, false)), (249, (146, false)), (403, (6, false)), (35, (7, true)), (77, (43, false)), (80, (106, false)), (29, (107, true)), (147, (23, false)), (454, (57, false)), (16, (59, true)), (84, (11, false)), (153, (26, false)), (159, (29, false)), (234, (110, false)), (467, (138, false)), (524, (45, false)), (554, (79, true)), (89, (10, false)), (44, (9, true)), (85, (63, false)), (161, (28, false)), (47, (27, true)), (163, (135, false)), (215, (46, false)), (3, (47, true)), (207, (65, false)), (18, (64, true)), (210, (68, false)), (251, (109, false)), (27, (108, true)), (254, (112, false)), (304, (96, false)), (37, (98, true)), (309, (113, false)), (39, (111, true)), (175, (33, false)), (6, (35, true)), (174, (50, false)), (180, (137, false)), (10, (136, true)), (155, (25, false)), (13, (24, true)), (148, (48, false)), (7, (49, true)), (218, (67, false)), (21, (66, true))], 256)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass54 : prefixOK db54 steps54 = true := by decide +kernel

private def db55 : List Clause := extend db54 steps54

private def steps55 : List Step := [
  ([(113, false), (135, true), (8, true), (43, true), (105, true), (118, true)], [(177, (35, false)), (309, (98, false)), (334, (15, true)), (106, (51, false)), (393, (41, false)), (555, (141, true)), (310, (96, false)), (37, (97, true)), (191, (40, false)), (36, (39, true)), (139, (21, false)), (169, (33, false)), (6, (34, true)), (179, (136, false)), (10, (137, true)), (193, (117, false)), (19, (119, true)), (204, (44, false)), (2, (42, true)), (76, (6, false)), (35, (7, true)), (80, (106, false)), (29, (107, true)), (147, (23, false)), (30, (22, true)), (143, (52, false)), (28, (53, true))], 225),
  ([(112, false), (10, true), (57, true), (96, true), (65, true)], [(254, (64, false)), (18, (63, true)), (85, (9, false)), (44, (11, true)), (84, (59, false)), (16, (58, true)), (233, (109, false)), (250, (108, false)), (27, (110, true)), (306, (98, false)), (37, (97, true))], 308),
  ([(79, false), (48, true), (8, true), (105, true), (118, true), (111, true), (45, true)], [(89, (10, false)), (161, (28, false)), (200, (43, false)), (215, (46, false)), (3, (47, true)), (207, (65, false)), (334, (15, true)), (106, (51, false)), (393, (41, false)), (555, (141, true)), (235, (57, false)), (310, (96, false)), (557, (112, false)), (39, (113, true)), (177, (35, false)), (309, (98, false)), (37, (97, true)), (191, (40, false)), (36, (39, true)), (139, (21, false)), (169, (33, false)), (6, (34, true)), (173, (49, false)), (7, (50, true)), (150, (26, false)), (179, (136, false)), (193, (117, false)), (19, (119, true)), (225, (53, false)), (28, (52, true)), (143, (22, false)), (30, (23, true)), (147, (107, false)), (29, (106, true)), (80, (7, false)), (35, (6, true)), (76, (42, false)), (2, (44, true)), (204, (137, false)), (10, (135, true)), (154, (24, false)), (13, (25, true)), (152, (58, false)), (16, (59, true)), (159, (29, false)), (47, (27, true))], 163),
  ([(58, false), (33, true), (96, true), (111, true), (57, true), (79, true), (48, true), (27, true), (24, true)], [(83, (10, false)), (152, (25, false)), (13, (26, true)), (150, (50, false)), (7, (49, true)), (158, (28, false)), (47, (29, true)), (162, (80, false)), (32, (78, true)), (88, (9, false)), (44, (11, true)), (87, (65, false)), (173, (34, false)), (6, (35, true)), (177, (113, false)), (39, (112, true)), (233, (109, false)), (254, (64, false)), (18, (63, true)), (250, (108, false)), (27, (110, true)), (306, (98, false)), (37, (97, true))], 308)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass55 : prefixOK db55 steps55 = true := by decide +kernel

private def db56 : List Clause := extend db55 steps55

private def steps56 : List Step := [
  ([(135, false), (79, true), (96, true), (57, true), (66, false)], [(154, (24, false)), (163, (27, false)), (178, (33, false)), (208, (45, false)), (217, (48, false)), (256, (111, false)), (559, (58, false)), (16, (59, true)), (84, (11, false)), (153, (26, false)), (13, (25, true)), (149, (49, false)), (7, (50, true)), (174, (35, false)), (6, (34, true)), (176, (112, false)), (39, (113, true)), (234, (110, false)), (255, (65, false)), (309, (98, false)), (37, (97, true)), (305, (109, false)), (27, (108, true)), (250, (63, false)), (18, (64, true)), (86, (10, false)), (44, (9, true)), (88, (78, false)), (32, (80, true)), (206, (46, false)), (3, (47, true))], 216),
  ([(112, true), (11, true), (110, true), (79, true), (96, true), (57, true), (66, false)], [(208, (45, false)), (256, (111, false)), (39, (113, true)), (255, (65, false)), (309, (98, false)), (37, (97, true)), (305, (109, false)), (27, (108, true)), (250, (63, false)), (18, (64, true)), (86, (10, false)), (44, (9, true)), (88, (78, false)), (32, (80, true)), (206, (46, false)), (3, (47, true))], 216),
  ([(47, false), (34, true), (8, true), (57, true), (113, true), (138, true), (59, false), (48, true), (79, true)], [(216, (80, false)), (32, (78, true)), (160, (27, false)), (199, (42, false)), (334, (15, true)), (109, (54, false)), (118, (120, false)), (121, (129, false)), (335, (133, true)), (293, (88, false)), (317, (100, false)), (393, (41, false)), (479, (137, true)), (180, (35, false)), (6, (33, true)), (169, (39, false)), (36, (40, true)), (188, (82, false)), (204, (44, false)), (2, (43, true)), (77, (7, false)), (35, (6, true)), (73, (12, false)), (79, (105, false)), (400, (4, true)), (68, (121, false)), (15, (122, true)), (71, (130, false)), (31, (131, true)), (99, (14, false)), (43, (13, true)), (92, (55, false)), (25, (56, true)), (95, (127, false)), (228, (89, false)), (12, (87, true)), (286, (93, false)), (289, (126, false)), (1, (128, true)), (135, (20, false)), (321, (104, false)), (327, (107, false)), (29, (106, true)), (323, (124, false)), (390, (1, false)), (391, (83, true)), (273, (92, false)), (401, (103, false)), (42, (102, true)), (283, (84, false)), (402, (86, false)), (9, (85, true)), (278, (91, false)), (23, (90, true)), (281, (94, false)), (11, (95, true)), (295, (99, false)), (8, (101, true))], 303),
  ([(78, false), (47, true), (57, true), (96, true), (66, false), (8, true), (34, true), (59, false)], [(160, (27, false)), (199, (42, false)), (217, (48, false)), (334, (15, true)), (109, (54, false)), (118, (120, false)), (121, (129, false)), (335, (133, true)), (293, (88, false)), (317, (100, false)), (393, (41, false)), (479, (137, true)), (180, (35, false)), (6, (33, true)), (169, (39, false)), (36, (40, true)), (188, (82, false)), (204, (44, false)), (2, (43, true)), (77, (7, false)), (35, (6, true)), (73, (12, false)), (79, (105, false)), (400, (4, true)), (68, (121, false)), (15, (122, true)), (71, (130, false)), (31, (131, true)), (99, (14, false)), (43, (13, true)), (92, (55, false)), (25, (56, true)), (95, (127, false)), (228, (89, false)), (12, (87, true)), (286, (93, false)), (289, (126, false)), (1, (128, true)), (135, (20, false)), (321, (104, false)), (327, (107, false)), (29, (106, true)), (323, (124, false)), (390, (1, false)), (391, (83, true)), (273, (92, false)), (401, (103, false)), (42, (102, true)), (283, (84, false)), (402, (86, false)), (9, (85, true)), (278, (91, false)), (23, (90, true)), (281, (94, false)), (11, (95, true)), (295, (99, false)), (8, (101, true))], 303)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass56 : prefixOK db56 steps56 = true := by decide +kernel

private def db57 : List Clause := extend db56 steps56

private def steps57 : List Step := [
  ([(59, false), (66, false), (8, true), (118, true), (105, true)], [(84, (11, false)), (208, (45, false)), (217, (48, false)), (234, (110, false)), (256, (111, false)), (259, (138, false)), (334, (15, true)), (106, (51, false)), (555, (141, true)), (235, (57, false)), (310, (96, false)), (558, (79, false)), (560, (135, false)), (561, (112, true)), (176, (34, false)), (308, (97, false)), (37, (98, true)), (309, (113, false)), (562, (47, false)), (563, (78, false)), (32, (80, true)), (201, (44, false)), (529, (39, true)), (139, (21, false)), (169, (33, false)), (6, (35, true)), (180, (137, false)), (10, (136, true)), (193, (117, false)), (19, (119, true)), (203, (43, false)), (2, (42, true)), (76, (6, false)), (35, (7, true)), (80, (106, false)), (29, (107, true)), (147, (23, false)), (30, (22, true)), (143, (52, false)), (28, (53, true))], 225),
  ([(43, true), (79, true), (8, true), (118, true), (105, true), (10, true), (111, true), (135, true)], [(334, (15, true)), (106, (51, false)), (555, (141, true)), (235, (57, false)), (310, (96, false)), (556, (113, false)), (39, (112, true)), (557, (65, true)), (87, (11, false)), (44, (9, true)), (88, (78, false)), (32, (80, true)), (201, (44, false)), (2, (42, true)), (76, (6, false)), (35, (7, true)), (80, (106, false)), (29, (107, true)), (147, (23, false)), (529, (39, true)), (139, (21, false)), (30, (22, true)), (143, (52, false)), (28, (53, true)), (193, (117, false)), (19, (119, true))], 225),
  ([(66, false), (8, true), (118, true), (105, true)], [(208, (45, false)), (217, (48, false)), (256, (111, false)), (334, (15, true)), (109, (54, false)), (118, (120, false)), (121, (129, false)), (335, (133, true)), (293, (88, false)), (317, (100, false)), (393, (41, false)), (555, (141, true)), (235, (57, false)), (310, (96, false)), (558, (79, false)), (560, (135, false)), (564, (59, false)), (16, (58, true)), (83, (10, false)), (158, (28, false)), (565, (43, true)), (77, (7, false)), (35, (6, true)), (73, (12, false)), (203, (136, false)), (10, (137, true)), (165, (29, false)), (47, (27, true)), (160, (78, false)), (32, (80, true)), (90, (11, false)), (44, (9, true)), (85, (63, false)), (180, (35, false)), (216, (47, false)), (3, (46, true)), (206, (64, false)), (18, (65, true)), (255, (113, false)), (39, (112, true)), (176, (34, false)), (6, (33, true)), (169, (39, false)), (36, (40, true)), (188, (82, false)), (400, (4, true)), (68, (121, false)), (15, (122, true)), (71, (130, false)), (31, (131, true)), (99, (14, false)), (43, (13, true)), (92, (55, false)), (25, (56, true)), (95, (127, false)), (228, (89, false)), (12, (87, true)), (286, (93, false)), (289, (126, false)), (1, (128, true)), (135, (20, false)), (321, (104, false)), (327, (107, false)), (29, (106, true)), (323, (124, false)), (390, (1, false)), (391, (83, true)), (273, (92, false)), (401, (103, false)), (42, (102, true)), (283, (84, false)), (402, (86, false)), (9, (85, true)), (278, (91, false)), (23, (90, true)), (281, (94, false)), (11, (95, true)), (295, (99, false)), (8, (101, true))], 303),
  ([(58, false), (49, true), (47, true), (76, true), (66, true), (57, true), (136, true), (29, true)], [(152, (25, false)), (158, (28, false)), (47, (27, true)), (163, (135, false)), (10, (137, true)), (156, (26, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (219, (68, false)), (21, (67, true)), (209, (46, false)), (3, (45, true)), (211, (75, false)), (46, (77, true)), (222, (74, false)), (230, (73, false)), (0, (72, true)), (260, (139, false)), (265, (138, false)), (20, (140, true))], 270)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass57 : prefixOK db57 steps57 = true := by decide +kernel

private def db58 : List Clause := extend db57 steps57

private def steps58 : List Step := [
  ([(49, true), (47, true), (66, true), (76, true), (57, true), (136, true), (29, true)], [(567, (58, false)), (16, (59, true)), (231, (74, false)), (240, (146, false)), (497, (139, false)), (461, (77, false)), (46, (75, true)), (211, (45, false)), (3, (46, true)), (209, (67, false)), (21, (68, true)), (261, (140, false)), (20, (138, true))], 268),
  ([(43, false), (78, true), (33, true), (66, true), (57, true)], [(197, (76, false)), (200, (79, false)), (32, (80, true)), (162, (29, false)), (203, (136, false)), (216, (47, false)), (568, (49, true)), (149, (25, false)), (173, (34, false)), (6, (35, true)), (180, (137, false)), (10, (135, true)), (154, (24, false)), (13, (26, true)), (153, (59, false)), (16, (58, true)), (158, (28, false)), (47, (27, true))], 163),
  ([(49, false), (146, true), (57, true), (139, true), (66, true)], [(218, (67, false)), (21, (68, true)), (221, (73, false)), (261, (140, false)), (20, (138, true)), (265, (72, false)), (0, (74, true)), (231, (59, false)), (16, (58, true)), (239, (145, false)), (22, (144, true))], 331),
  ([(59, false), (49, true), (33, true), (137, true), (28, true)], [(153, (26, false)), (159, (29, false)), (47, (27, true)), (163, (135, false)), (10, (136, true)), (155, (25, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (174, (35, false)), (6, (34, true))], 179)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass58 : prefixOK db58 steps58 = true := by decide +kernel

private def db59 : List Clause := extend db58 steps58

private def steps59 : List Step := [
  ([(76, false), (137, true), (33, true), (57, true), (28, true), (66, true)], [(242, (61, false)), (269, (139, false)), (415, (60, false)), (48, (62, true)), (249, (146, false)), (570, (49, false)), (571, (59, false)), (16, (58, true)), (152, (25, false)), (230, (73, false)), (239, (145, false)), (22, (144, true)), (331, (138, false)), (20, (140, true)), (267, (74, false)), (0, (72, true)), (220, (48, false)), (7, (50, true)), (150, (26, false)), (13, (24, true)), (154, (135, false)), (10, (136, true)), (174, (35, false)), (6, (34, true))], 179),
  ([(78, true), (33, true), (57, true), (66, true), (42, true)], [(569, (43, false)), (2, (44, true)), (198, (77, false)), (201, (80, false)), (32, (79, true)), (161, (28, false)), (204, (137, false)), (215, (46, false)), (572, (76, false)), (46, (75, true)), (211, (45, false)), (3, (47, true)), (210, (68, false)), (21, (67, true)), (218, (49, false)), (260, (139, false)), (268, (138, false)), (20, (140, true)), (267, (74, false)), (571, (59, false)), (16, (58, true)), (152, (25, false)), (230, (73, false)), (0, (72, true)), (220, (48, false)), (7, (50, true)), (150, (26, false)), (13, (24, true)), (154, (135, false)), (10, (136, true)), (174, (35, false)), (6, (34, true))], 179),
  ([(135, true), (73, true), (65, true), (76, true), (49, true), (112, true), (8, true), (105, true), (118, true), (42, true), (33, true), (137, true)], [(10, (136, true)), (179, (34, false)), (6, (35, true)), (174, (50, false)), (7, (48, true)), (177, (113, false)), (39, (111, true)), (203, (43, false)), (2, (44, true)), (198, (77, false)), (46, (75, true)), (211, (45, false)), (217, (66, false)), (220, (72, false)), (0, (74, true)), (253, (63, false)), (18, (64, true)), (206, (46, false)), (3, (47, true)), (210, (68, false)), (21, (67, true)), (260, (139, false)), (267, (140, false)), (20, (138, true))], 268),
  ([(47, false), (140, true), (76, true), (66, true)], [(210, (68, false)), (21, (67, true)), (213, (77, false)), (46, (75, true)), (260, (139, false)), (20, (138, true))], 268)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass59 : prefixOK db59 steps59 = true := by decide +kernel

private def db60 : List Clause := extend db59 steps59

private def steps60 : List Step := [
  ([(58, false), (49, true), (33, true), (8, true), (105, true), (118, true), (42, true)], [(83, (10, false)), (152, (25, false)), (158, (28, false)), (230, (73, false)), (555, (141, true)), (235, (57, false)), (310, (96, false)), (566, (66, false)), (573, (78, true)), (88, (9, false)), (44, (11, true)), (87, (65, false)), (160, (27, false)), (47, (29, true)), (165, (137, false)), (214, (45, false)), (557, (112, false)), (572, (76, false)), (574, (135, true)), (154, (24, false)), (13, (26, true)), (150, (50, false)), (7, (48, true)), (220, (72, false)), (0, (74, true)), (267, (140, false)), (575, (47, false)), (3, (46, true)), (206, (64, false)), (18, (63, true)), (209, (67, false)), (21, (68, true)), (253, (111, false)), (39, (113, true))], 258),
  ([(49, true), (33, true), (8, true), (105, true), (118, true), (42, true)], [(555, (141, true)), (235, (57, false)), (310, (96, false)), (566, (66, false)), (573, (78, true)), (88, (9, false)), (214, (45, false)), (576, (58, false)), (16, (59, true)), (84, (11, false)), (44, (10, true)), (86, (64, false)), (231, (74, false)), (234, (110, false)), (240, (146, false)), (497, (139, false)), (461, (77, false)), (447, (46, false)), (3, (47, true)), (207, (65, false)), (18, (63, true)), (210, (68, false)), (21, (67, true)), (250, (108, false)), (27, (109, true)), (253, (111, false)), (257, (112, false)), (39, (113, true)), (305, (97, false)), (37, (98, true))], 309),
  ([(10, true), (113, true), (57, true), (96, true), (64, true), (9, true)], [(44, (11, true)), (84, (59, false)), (16, (58, true)), (87, (65, false)), (18, (63, true)), (233, (109, false)), (250, (108, false)), (27, (110, true)), (253, (111, false)), (39, (112, true)), (306, (98, false)), (37, (97, true))], 308),
  ([(39, false), (8, true), (105, true), (118, true)], [(139, (21, false)), (169, (33, false)), (190, (96, false)), (193, (117, false)), (19, (119, true)), (225, (53, false)), (334, (15, true)), (106, (51, false)), (28, (52, true)), (143, (22, false)), (30, (23, true)), (147, (107, false)), (29, (106, true)), (80, (7, false)), (35, (6, true)), (76, (42, false)), (553, (141, true)), (235, (57, false)), (566, (66, false)), (573, (78, true)), (88, (9, false)), (160, (27, false)), (214, (45, false)), (577, (49, true)), (149, (25, false)), (173, (34, false)), (6, (35, true)), (177, (113, false)), (180, (137, false)), (218, (67, false)), (21, (68, true)), (210, (47, false)), (3, (46, true)), (206, (64, false)), (578, (10, true)), (83, (58, false)), (16, (59, true)), (153, (26, false)), (13, (24, true)), (154, (135, false)), (10, (136, true)), (159, (29, false)), (47, (28, true))], 164)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass60 : prefixOK db60 steps60 = true := by decide +kernel

private def db61 : List Clause := extend db60 steps60

private def steps61 : List Step := [
  ([(20, true)], [(334, (15, true)), (109, (54, false)), (115, (114, false)), (121, (129, false)), (335, (133, true)), (293, (88, false)), (317, (100, false)), (415, (60, false)), (528, (93, true)), (127, (18, false)), (41, (19, true)), (134, (127, false)), (286, (87, false)), (12, (89, true)), (228, (56, false)), (25, (55, true)), (92, (13, false)), (291, (128, false)), (1, (126, true)), (94, (12, false)), (43, (14, true)), (75, (8, false)), (99, (131, false)), (31, (130, true)), (71, (4, false)), (301, (99, false)), (8, (101, true)), (315, (116, false)), (24, (115, true)), (325, (105, false)), (329, (118, false)), (393, (41, false)), (555, (141, true)), (235, (57, false)), (310, (96, false)), (566, (66, false)), (579, (39, false)), (36, (40, true)), (170, (34, false)), (185, (61, false)), (48, (62, true)), (188, (82, false)), (191, (97, false)), (37, (98, true)), (243, (77, false)), (249, (146, false)), (306, (110, false)), (309, (113, false)), (400, (6, false)), (35, (7, true)), (77, (43, false)), (467, (138, false)), (471, (72, true)), (220, (48, false)), (343, (67, false)), (21, (68, true)), (210, (47, false)), (219, (50, false)), (261, (140, false)), (20, (139, true)), (269, (76, false)), (46, (75, true)), (196, (42, false)), (2, (44, true)), (201, (80, false)), (204, (137, false)), (211, (45, false)), (3, (46, true)), (206, (64, false)), (215, (79, false)), (32, (78, true)), (88, (9, false)), (160, (27, false)), (468, (24, true)), (154, (135, false)), (10, (136, true)), (164, (28, false)), (47, (29, true)), (159, (59, false)), (16, (58, true)), (83, (10, false)), (44, (11, true)), (87, (65, false)), (18, (63, true)), (233, (109, false)), (27, (108, true))], 250),
  ([(118, false), (39, false)], [(139, (21, false)), (187, (81, false)), (224, (52, false)), (299, (91, false)), (329, (115, false)), (334, (15, true)), (100, (30, false)), (103, (36, false)), (106, (51, false)), (28, (53, true)), (112, (69, false)), (115, (114, false)), (24, (116, true)), (144, (23, false)), (30, (22, true)), (137, (31, false)), (4, (32, true)), (146, (106, false)), (168, (125, false)), (315, (101, false)), (335, (133, true)), (317, (100, false)), (8, (99, true)), (295, (90, false)), (23, (92, true)), (273, (83, false)), (33, (82, true)), (65, (4, false)), (275, (103, false)), (279, (86, false)), (301, (93, false)), (388, (8, true)), (81, (107, false)), (29, (105, true)), (322, (123, false)), (45, (124, true)), (182, (37, false)), (17, (38, true)), (54, (2, false)), (462, (20, true)), (129, (95, false)), (11, (94, true)), (281, (85, false)), (9, (84, true)), (58, (0, false)), (14, (1, true)), (56, (70, false)), (40, (71, true)), (264, (104, false)), (42, (102, true))], 283),
  ([(39, false)], [(139, (21, false)), (169, (33, false)), (190, (96, false)), (193, (117, false)), (334, (15, true)), (100, (30, false)), (106, (51, false)), (109, (54, false)), (335, (133, true)), (293, (88, false)), (580, (20, true)), (132, (125, false)), (135, (128, false)), (581, (118, false)), (19, (119, true)), (225, (53, false)), (28, (52, true)), (143, (22, false)), (30, (23, true)), (138, (32, false)), (4, (31, true)), (147, (107, false)), (167, (124, false)), (45, (123, true)), (322, (105, false)), (29, (106, true)), (80, (7, false)), (326, (127, false)), (1, (126, true)), (94, (12, false)), (289, (87, false)), (12, (89, true)), (228, (56, false)), (25, (55, true)), (92, (13, false)), (43, (14, true)), (75, (8, false)), (35, (6, true)), (76, (42, false)), (553, (141, true)), (235, (57, false)), (566, (66, false)), (573, (78, true)), (88, (9, false)), (160, (27, false)), (214, (45, false)), (577, (49, true)), (149, (25, false)), (173, (34, false)), (6, (35, true)), (177, (113, false)), (180, (137, false)), (218, (67, false)), (21, (68, true)), (210, (47, false)), (3, (46, true)), (206, (64, false)), (578, (10, true)), (83, (58, false)), (16, (59, true)), (153, (26, false)), (13, (24, true)), (154, (135, false)), (10, (136, true)), (159, (29, false)), (47, (28, true))], 164),
  ([(82, false), (118, true)], [(188, (40, false)), (272, (91, false)), (275, (103, false)), (334, (15, true)), (112, (69, false)), (335, (133, true)), (317, (100, false)), (580, (20, true)), (51, (2, false)), (129, (95, false)), (582, (39, false)), (36, (41, true)), (195, (119, false)), (19, (117, true)), (298, (90, false)), (23, (92, true)), (279, (86, false)), (297, (101, false)), (8, (99, true)), (301, (93, false)), (11, (94, true)), (281, (85, false)), (9, (84, true)), (58, (0, false)), (14, (1, true)), (56, (70, false)), (40, (71, true)), (264, (104, false)), (42, (102, true))], 283)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass61 : prefixOK db61 steps61 = true := by decide +kernel

private def db62 : List Clause := extend db61 steps61

private def steps62 : List Step := [
  ([(34, true), (59, true), (57, true), (23, true), (106, true), (44, true), (76, true), (82, true), (98, true), (113, true), (35, true)], [(6, (33, true)), (16, (58, true)), (83, (10, false)), (158, (28, false)), (175, (111, false)), (39, (112, true)), (178, (135, false)), (233, (109, false)), (254, (64, false)), (308, (97, false)), (37, (96, true)), (304, (108, false)), (27, (110, true)), (252, (65, false)), (18, (63, true)), (85, (9, false)), (44, (11, true)), (90, (80, false)), (205, (45, false)), (492, (79, false)), (32, (78, true)), (160, (27, false)), (47, (29, true)), (165, (137, false)), (10, (136, true)), (199, (42, false)), (2, (43, true))], 203),
  ([(59, true), (113, true), (47, true), (44, true), (76, true), (57, true), (98, true), (23, true), (106, true), (82, true), (35, true)], [(16, (58, true)), (83, (10, false)), (584, (34, true)), (173, (49, false)), (176, (112, false)), (39, (111, true)), (179, (136, false)), (253, (63, false)), (256, (66, false)), (567, (29, true)), (162, (80, false)), (165, (137, false)), (10, (135, true)), (202, (42, false)), (2, (43, true)), (200, (79, false)), (32, (78, true)), (88, (9, false)), (44, (11, true)), (87, (65, false)), (18, (64, true)), (206, (46, false)), (3, (45, true))], 214),
  ([(59, false), (47, true), (40, true)], [(231, (74, false)), (234, (110, false)), (237, (143, false)), (240, (146, false)), (415, (60, false)), (582, (39, false)), (36, (41, true)), (171, (35, false)), (186, (62, false)), (48, (61, true)), (192, (98, false)), (242, (76, false)), (245, (142, false)), (5, (141, true)), (310, (96, false)), (37, (97, true)), (308, (112, false)), (460, (66, false)), (498, (139, true)), (260, (67, false)), (21, (68, true)), (219, (50, false)), (258, (113, false)), (39, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (220, (72, false)), (0, (73, true))], 266),
  ([(11, true), (29, true), (47, true), (44, true), (59, true), (98, true), (23, true), (106, true), (82, true), (35, true), (79, true), (61, false)], [(242, (76, false)), (423, (39, false)), (496, (141, false)), (436, (27, true)), (157, (57, false)), (16, (58, true)), (83, (10, false)), (44, (9, true)), (85, (63, false)), (152, (25, false)), (163, (135, false)), (230, (73, false)), (585, (113, true)), (255, (65, false)), (18, (64, true)), (206, (46, false)), (3, (45, true)), (208, (66, false)), (211, (75, false)), (46, (77, true)), (258, (68, false)), (21, (67, true)), (218, (49, false)), (260, (139, false)), (270, (140, false)), (20, (138, true)), (265, (72, false)), (0, (74, true)), (222, (50, false)), (7, (48, true)), (148, (24, false)), (13, (26, true)), (156, (137, false)), (10, (136, true)), (172, (33, false)), (6, (34, true))], 179)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass62 : prefixOK db62 steps62 = true := by decide +kernel

private def db63 : List Clause := extend db62 steps62

private def steps63 : List Step := [
  ([(29, true), (79, true), (82, true), (23, true), (106, true), (59, true), (47, true), (44, true), (98, true), (35, true), (61, false)], [(185, (40, false)), (248, (145, false)), (423, (39, false)), (36, (41, true)), (189, (83, false)), (33, (81, true)), (271, (90, false)), (393, (8, true)), (81, (107, false)), (29, (105, true)), (145, (21, false)), (30, (22, true)), (587, (11, true)), (87, (65, false)), (90, (80, false)), (32, (78, true)), (88, (9, false)), (160, (27, false)), (47, (28, true)), (158, (58, false)), (16, (57, true)), (151, (24, false)), (164, (136, false)), (214, (45, false)), (3, (46, true)), (206, (64, false)), (18, (63, true)), (209, (67, false)), (229, (72, false)), (232, (108, false)), (235, (141, false)), (238, (144, false)), (22, (146, true)), (253, (111, false)), (333, (140, false)), (418, (75, true)), (268, (138, false)), (20, (139, true)), (266, (73, false)), (0, (74, true)), (222, (50, false)), (435, (135, true)), (178, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (176, (112, false)), (39, (113, true)), (217, (66, false)), (21, (68, true))], 258),
  ([(79, true), (47, true), (44, true), (59, true), (98, true), (23, true), (106, true), (82, true), (35, true), (61, false)], [(588, (29, true)), (162, (80, false)), (32, (78, true)), (88, (9, false)), (160, (27, false)), (165, (137, false)), (199, (42, false)), (2, (43, true)), (203, (136, false)), (10, (135, true)), (154, (24, false)), (178, (33, false)), (6, (34, true)), (173, (49, false)), (176, (112, false)), (214, (45, false)), (3, (46, true)), (206, (64, false)), (209, (67, false)), (436, (141, true)), (235, (57, false)), (16, (58, true)), (83, (10, false)), (44, (11, true)), (87, (65, false)), (18, (63, true)), (152, (25, false)), (13, (26, true)), (150, (50, false)), (7, (48, true)), (217, (66, false)), (21, (68, true)), (253, (111, false)), (39, (113, true))], 258),
  ([(141, false), (135, true), (66, true), (76, true), (47, true), (98, true), (140, true), (59, true), (35, true)], [(235, (57, false)), (16, (58, true)), (152, (25, false)), (230, (73, false)), (490, (111, true)), (175, (33, false)), (6, (34, true)), (173, (49, false)), (179, (136, false)), (10, (137, true)), (156, (26, false)), (13, (24, true)), (148, (48, false)), (7, (50, true)), (219, (68, false)), (21, (67, true)), (222, (74, false)), (0, (72, true)), (260, (139, false)), (20, (138, true))], 265),
  ([(47, true), (40, true), (82, true), (23, true)], [(415, (60, false)), (423, (39, false)), (36, (41, true)), (171, (35, false)), (186, (62, false)), (48, (61, true)), (192, (98, false)), (242, (76, false)), (393, (8, true)), (75, (14, false)), (78, (44, false)), (407, (126, false)), (580, (20, true)), (135, (128, false)), (1, (127, true)), (326, (106, false)), (586, (59, false)), (589, (79, true)), (161, (28, false)), (200, (43, false)), (2, (42, true)), (196, (75, false)), (46, (77, true)), (202, (135, false)), (215, (46, false)), (3, (45, true)), (205, (63, false)), (208, (66, false)), (270, (140, false)), (590, (141, false)), (375, (144, true)), (238, (57, false)), (16, (58, true)), (233, (109, false)), (331, (138, false)), (20, (139, true)), (260, (67, false)), (21, (68, true)), (258, (113, false)), (512, (27, false)), (47, (29, true)), (165, (137, false)), (10, (136, true)), (179, (34, false)), (6, (33, true)), (175, (111, false)), (39, (112, true)), (254, (64, false)), (18, (65, true)), (252, (110, false)), (27, (108, true)), (304, (96, false)), (37, (97, true))], 308)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass63 : prefixOK db63 steps63 = true := by decide +kernel

private def db64 : List Clause := extend db63 steps63

private def steps64 : List Step := [
  ([(40, true), (23, true), (82, true)], [(415, (60, false)), (423, (39, false)), (36, (41, true)), (171, (35, false)), (186, (62, false)), (48, (61, true)), (192, (98, false)), (242, (76, false)), (245, (142, false)), (248, (145, false)), (393, (8, true)), (75, (14, false)), (78, (44, false)), (407, (126, false)), (580, (20, true)), (135, (128, false)), (1, (127, true)), (326, (106, false)), (591, (47, true)), (210, (68, false)), (213, (77, false)), (46, (75, true)), (196, (42, false)), (2, (43, true)), (200, (79, false)), (203, (136, false)), (216, (80, false)), (32, (78, true)), (160, (27, false)), (268, (138, false)), (436, (141, true)), (235, (57, false)), (484, (59, false)), (16, (58, true)), (152, (25, false)), (158, (28, false)), (47, (29, true)), (165, (137, false)), (10, (135, true)), (154, (24, false)), (13, (26, true)), (150, (50, false)), (178, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (217, (66, false)), (21, (67, true)), (220, (72, false)), (230, (73, false)), (0, (74, true)), (260, (139, false)), (20, (140, true))], 267),
  ([(8, false), (22, true)], [(63, (5, false)), (75, (14, false)), (78, (44, false)), (81, (107, false)), (407, (126, false)), (412, (20, false)), (414, (93, false)), (415, (60, false)), (464, (39, false)), (505, (124, false)), (390, (1, false)), (401, (103, false)), (402, (86, false)), (406, (83, false)), (382, (4, false)), (26, (3, true)), (64, (81, false)), (33, (82, true)), (188, (40, false)), (36, (41, true)), (171, (35, false)), (186, (62, false)), (48, (61, true)), (192, (98, false)), (242, (76, false)), (245, (142, false)), (248, (145, false)), (493, (80, true)), (90, (11, false)), (162, (29, false)), (216, (47, false)), (499, (141, false)), (5, (143, true)), (237, (59, false)), (503, (27, true)), (157, (57, false)), (16, (58, true)), (83, (10, false)), (44, (9, true)), (85, (63, false)), (88, (78, false)), (163, (135, false)), (233, (109, false)), (507, (66, false)), (511, (45, true)), (211, (75, false)), (46, (77, true)), (270, (140, false)), (355, (144, true)), (331, (138, false)), (20, (139, true)), (260, (67, false)), (21, (68, true)), (258, (113, false)), (502, (49, true)), (173, (34, false)), (6, (33, true)), (175, (111, false)), (39, (112, true)), (254, (64, false)), (18, (65, true)), (252, (110, false)), (27, (108, true)), (304, (96, false)), (37, (97, true))], 308),
  ([(23, true), (118, true)], [(415, (60, false)), (582, (39, false)), (583, (82, false)), (592, (40, true)), (140, (22, false)), (30, (21, true)), (145, (105, false)), (170, (34, false)), (185, (61, false)), (48, (62, true)), (191, (97, false)), (243, (77, false)), (246, (143, false)), (249, (146, false)), (593, (8, false)), (403, (6, false)), (35, (7, true)), (77, (43, false)), (454, (57, false)), (467, (138, false)), (524, (45, false)), (478, (80, false)), (555, (141, true)), (310, (96, false)), (37, (98, true)), (306, (110, false)), (309, (113, false)), (566, (66, false)), (471, (72, true)), (220, (48, false)), (343, (67, false)), (21, (68, true)), (210, (47, false)), (3, (46, true)), (206, (64, false)), (212, (76, false)), (46, (75, true)), (196, (42, false)), (2, (44, true)), (204, (137, false)), (215, (79, false)), (32, (78, true)), (88, (9, false)), (160, (27, false)), (219, (50, false)), (468, (24, true)), (154, (135, false)), (10, (136, true)), (164, (28, false)), (47, (29, true)), (159, (59, false)), (16, (58, true)), (83, (10, false)), (44, (11, true)), (87, (65, false)), (18, (63, true)), (233, (109, false)), (27, (108, true))], 250),
  ([(118, true)], [(334, (15, true)), (100, (30, false)), (109, (54, false)), (112, (69, false)), (118, (120, false)), (121, (129, false)), (335, (133, true)), (293, (88, false)), (317, (100, false)), (580, (20, true)), (51, (2, false)), (129, (95, false)), (132, (125, false)), (135, (128, false)), (583, (82, false)), (594, (23, true)), (138, (32, false)), (4, (31, true)), (147, (107, false)), (167, (124, false)), (45, (123, true)), (322, (105, false)), (29, (106, true)), (80, (7, false)), (326, (127, false)), (1, (126, true)), (94, (12, false)), (289, (87, false)), (12, (89, true)), (228, (56, false)), (25, (55, true)), (92, (13, false)), (43, (14, true)), (75, (8, false)), (35, (6, true)), (61, (3, false)), (99, (131, false)), (31, (130, true)), (71, (4, false)), (26, (5, true)), (66, (83, false)), (33, (81, true)), (69, (122, false)), (15, (121, true)), (271, (90, false)), (274, (102, false)), (320, (103, false)), (42, (104, true)), (264, (71, false)), (40, (70, true)), (56, (1, false)), (14, (0, true)), (58, (84, false)), (285, (86, false)), (9, (85, true)), (278, (91, false)), (23, (92, true)), (281, (94, false)), (11, (93, true)), (297, (101, false)), (8, (99, true))], 301)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass64 : prefixOK db64 steps64 = true := by decide +kernel

private def db65 : List Clause := extend db64 steps64

private def steps65 : List Step := [
  ([], [(334, (15, true)), (112, (69, false)), (115, (114, false)), (118, (120, false)), (121, (129, false)), (335, (133, true)), (317, (100, false)), (415, (60, false)), (580, (20, true)), (51, (2, false)), (129, (95, false)), (135, (128, false)), (582, (39, false)), (595, (118, true)), (194, (40, false)), (36, (41, true)), (141, (23, false)), (171, (35, false)), (186, (62, false)), (48, (61, true)), (189, (83, false)), (192, (98, false)), (242, (76, false)), (245, (142, false)), (248, (145, false)), (299, (91, false)), (329, (115, false)), (24, (116, true)), (315, (101, false)), (8, (99, true)), (295, (90, false)), (23, (92, true)), (279, (86, false)), (301, (93, false)), (11, (94, true)), (281, (85, false)), (9, (84, true)), (58, (0, false)), (14, (1, true)), (56, (70, false)), (40, (71, true)), (264, (104, false)), (283, (102, false)), (42, (103, true)), (275, (82, false)), (33, (81, true)), (64, (3, false)), (320, (121, false)), (15, (122, true)), (69, (5, false)), (26, (4, true)), (71, (130, false)), (31, (131, true)), (99, (14, false)), (389, (8, true)), (78, (44, false)), (407, (126, false)), (1, (127, true)), (326, (106, false)), (591, (47, true)), (210, (68, false)), (213, (77, false)), (46, (75, true)), (196, (42, false)), (2, (43, true)), (200, (79, false)), (203, (136, false)), (216, (80, false)), (32, (78, true)), (160, (27, false)), (268, (138, false)), (436, (141, true)), (235, (57, false)), (484, (59, false)), (16, (58, true)), (152, (25, false)), (158, (28, false)), (47, (29, true)), (165, (137, false)), (10, (135, true)), (154, (24, false)), (13, (26, true)), (150, (50, false)), (178, (33, false)), (6, (34, true)), (173, (49, false)), (7, (48, true)), (217, (66, false)), (21, (67, true)), (220, (72, false)), (230, (73, false)), (0, (74, true)), (260, (139, false)), (20, (140, true))], 267)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass65 : check db65 steps65 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27789

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27789 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 12), (0, 23), (0, 28), (1, 2), (1, 27), (1, 40), (1, 43), (2, 4), (2, 14), (2, 35), (3, 19), (3, 21), (3, 26), (4, 18), (4, 42), (4, 43), (5, 10), (5, 12), (5, 17), (5, 18), (5, 23), (5, 38), (5, 40), (5, 43), (5, 44), (6, 31), (6, 41), (6, 42), (7, 10), (7, 13), (7, 17), (7, 35), (8, 16), (8, 19), (8, 45), (9, 19), (9, 26), (9, 45), (10, 41), (11, 13), (11, 16), (11, 37), (11, 45), (12, 41), (13, 20), (13, 27), (13, 32), (13, 39), (14, 25), (14, 26), (14, 45), (15, 21), (15, 22), (15, 25), (15, 26), (16, 22), (16, 24), (17, 39), (18, 29), (19, 24), (19, 36), (19, 47), (19, 48), (20, 25), (20, 47), (20, 48), (21, 36), (21, 37), (22, 37), (22, 46), (23, 34), (24, 46), (25, 46), (27, 30), (27, 34), (28, 30), (28, 31), (28, 34), (29, 31), (29, 42), (29, 44), (30, 33), (30, 39), (31, 33), (32, 36), (32, 37), (32, 47), (33, 38), (33, 44), (34, 40), (35, 41), (35, 42), (38, 39), (46, 48)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27789.not_colorable [24, 42, 14, 15, 10, 47, 11, 16, 33, 28, 45, 31, 29, 8, 0, 40, 19, 12, 21, 39, 46, 22, 48, 30, 38, 18, 1, 36, 17, 35, 7, 43, 26, 27, 5, 2, 13, 32, 44, 37, 23, 6, 34, 4, 3, 41, 25, 9, 20] _ (5, 44) (by decide) PEqualNP.Outside.L_lib_27789.db0 (PEqualNP.Outside.L_lib_27789.steps0 ++ (PEqualNP.Outside.L_lib_27789.steps1 ++ (PEqualNP.Outside.L_lib_27789.steps2 ++ (PEqualNP.Outside.L_lib_27789.steps3 ++ (PEqualNP.Outside.L_lib_27789.steps4 ++ (PEqualNP.Outside.L_lib_27789.steps5 ++ (PEqualNP.Outside.L_lib_27789.steps6 ++ (PEqualNP.Outside.L_lib_27789.steps7 ++ (PEqualNP.Outside.L_lib_27789.steps8 ++ (PEqualNP.Outside.L_lib_27789.steps9 ++ (PEqualNP.Outside.L_lib_27789.steps10 ++ (PEqualNP.Outside.L_lib_27789.steps11 ++ (PEqualNP.Outside.L_lib_27789.steps12 ++ (PEqualNP.Outside.L_lib_27789.steps13 ++ (PEqualNP.Outside.L_lib_27789.steps14 ++ (PEqualNP.Outside.L_lib_27789.steps15 ++ (PEqualNP.Outside.L_lib_27789.steps16 ++ (PEqualNP.Outside.L_lib_27789.steps17 ++ (PEqualNP.Outside.L_lib_27789.steps18 ++ (PEqualNP.Outside.L_lib_27789.steps19 ++ (PEqualNP.Outside.L_lib_27789.steps20 ++ (PEqualNP.Outside.L_lib_27789.steps21 ++ (PEqualNP.Outside.L_lib_27789.steps22 ++ (PEqualNP.Outside.L_lib_27789.steps23 ++ (PEqualNP.Outside.L_lib_27789.steps24 ++ (PEqualNP.Outside.L_lib_27789.steps25 ++ (PEqualNP.Outside.L_lib_27789.steps26 ++ (PEqualNP.Outside.L_lib_27789.steps27 ++ (PEqualNP.Outside.L_lib_27789.steps28 ++ (PEqualNP.Outside.L_lib_27789.steps29 ++ (PEqualNP.Outside.L_lib_27789.steps30 ++ (PEqualNP.Outside.L_lib_27789.steps31 ++ (PEqualNP.Outside.L_lib_27789.steps32 ++ (PEqualNP.Outside.L_lib_27789.steps33 ++ (PEqualNP.Outside.L_lib_27789.steps34 ++ (PEqualNP.Outside.L_lib_27789.steps35 ++ (PEqualNP.Outside.L_lib_27789.steps36 ++ (PEqualNP.Outside.L_lib_27789.steps37 ++ (PEqualNP.Outside.L_lib_27789.steps38 ++ (PEqualNP.Outside.L_lib_27789.steps39 ++ (PEqualNP.Outside.L_lib_27789.steps40 ++ (PEqualNP.Outside.L_lib_27789.steps41 ++ (PEqualNP.Outside.L_lib_27789.steps42 ++ (PEqualNP.Outside.L_lib_27789.steps43 ++ (PEqualNP.Outside.L_lib_27789.steps44 ++ (PEqualNP.Outside.L_lib_27789.steps45 ++ (PEqualNP.Outside.L_lib_27789.steps46 ++ (PEqualNP.Outside.L_lib_27789.steps47 ++ (PEqualNP.Outside.L_lib_27789.steps48 ++ (PEqualNP.Outside.L_lib_27789.steps49 ++ (PEqualNP.Outside.L_lib_27789.steps50 ++ (PEqualNP.Outside.L_lib_27789.steps51 ++ (PEqualNP.Outside.L_lib_27789.steps52 ++ (PEqualNP.Outside.L_lib_27789.steps53 ++ (PEqualNP.Outside.L_lib_27789.steps54 ++ (PEqualNP.Outside.L_lib_27789.steps55 ++ (PEqualNP.Outside.L_lib_27789.steps56 ++ (PEqualNP.Outside.L_lib_27789.steps57 ++ (PEqualNP.Outside.L_lib_27789.steps58 ++ (PEqualNP.Outside.L_lib_27789.steps59 ++ (PEqualNP.Outside.L_lib_27789.steps60 ++ (PEqualNP.Outside.L_lib_27789.steps61 ++ (PEqualNP.Outside.L_lib_27789.steps62 ++ (PEqualNP.Outside.L_lib_27789.steps63 ++ (PEqualNP.Outside.L_lib_27789.steps64 ++ PEqualNP.Outside.L_lib_27789.steps65))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass0 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass1 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass2 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass3 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass4 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass5 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass6 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass7 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass8 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass9 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass10 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass11 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass12 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass13 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass14 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass15 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass16 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass17 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass18 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass19 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass20 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass21 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass22 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass23 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass24 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass25 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass26 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass27 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass28 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass29 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass30 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass31 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass32 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass33 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass34 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass35 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass36 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass37 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass38 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass39 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass40 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass41 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass42 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass43 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass44 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass45 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass46 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass47 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass48 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass49 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass50 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass51 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass52 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass53 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass54 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass55 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass56 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass57 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass58 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass59 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass60 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass61 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass62 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass63 ?_
  refine PEqualNP.Outside.L_lib_27789.append_checked _ _ _ PEqualNP.Outside.L_lib_27789.pass64 ?_
  exact PEqualNP.Outside.L_lib_27789.pass65
