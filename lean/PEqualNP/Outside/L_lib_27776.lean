import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27776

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
  [(42, true), (43, true), (44, true)],
  [(15, true), (16, true), (17, true)],
  [(105, true), (106, true), (107, true)],
  [(57, true), (58, true), (59, true)],
  [(123, true), (124, true), (125, true)],
  [(48, true), (49, true), (50, true)],
  [(30, true), (31, true), (32, true)],
  [(45, true), (46, true), (47, true)],
  [(33, true), (34, true), (35, true)],
  [(108, true), (109, true), (110, true)],
  [(114, true), (115, true), (116, true)],
  [(120, true), (121, true), (122, true)],
  [(24, true), (25, true), (26, true)],
  [(0, true), (1, true), (2, true)],
  [(126, true), (127, true), (128, true)],
  [(72, true), (73, true), (74, true)],
  [(36, true), (37, true), (38, true)],
  [(66, true), (67, true), (68, true)],
  [(63, true), (64, true), (65, true)],
  [(78, true), (79, true), (80, true)],
  [(111, true), (112, true), (113, true)],
  [(54, true), (55, true), (56, true)],
  [(3, true), (4, true), (5, true)],
  [(84, true), (85, true), (86, true)],
  [(51, true), (52, true), (53, true)],
  [(81, true), (82, true), (83, true)],
  [(21, true), (22, true), (23, true)],
  [(90, true), (91, true), (92, true)],
  [(87, true), (88, true), (89, true)],
  [(99, true), (100, true), (101, true)],
  [(93, true), (94, true), (95, true)],
  [(6, true), (7, true), (8, true)],
  [(39, true), (40, true), (41, true)],
  [(96, true), (97, true), (98, true)],
  [(117, true), (118, true), (119, true)],
  [(69, true), (70, true), (71, true)],
  [(18, true), (19, true), (20, true)],
  [(102, true), (103, true), (104, true)],
  [(12, true), (13, true), (14, true)],
  [(9, true), (10, true), (11, true)],
  [(75, true), (76, true), (77, true)],
  [(27, true), (28, true), (29, true)],
  [(60, true), (61, true), (62, true)],
  [(0, false), (3, false)],
  [(1, false), (4, false)],
  [(2, false), (5, false)],
  [(0, false), (42, false)],
  [(1, false), (43, false)],
  [(2, false), (44, false)],
  [(0, false), (54, false)],
  [(1, false), (55, false)],
  [(2, false), (56, false)],
  [(3, false), (57, false)],
  [(4, false), (58, false)],
  [(5, false), (59, false)],
  [(3, false), (60, false)],
  [(4, false), (61, false)],
  [(5, false), (62, false)],
  [(3, false), (84, false)],
  [(4, false), (85, false)],
  [(5, false), (86, false)],
  [(6, false), (39, false)],
  [(7, false), (40, false)],
  [(8, false), (41, false)],
  [(6, false), (42, false)],
  [(7, false), (43, false)],
  [(8, false), (44, false)],
  [(6, false), (54, false)],
  [(7, false), (55, false)],
  [(8, false), (56, false)],
  [(9, false), (15, false)],
  [(10, false), (16, false)],
  [(11, false), (17, false)],
  [(9, false), (72, false)],
  [(10, false), (73, false)],
  [(11, false), (74, false)],
  [(9, false), (96, false)],
  [(10, false), (97, false)],
  [(11, false), (98, false)],
  [(9, false), (105, false)],
  [(10, false), (106, false)],
  [(11, false), (107, false)],
  [(9, false), (108, false)],
  [(10, false), (109, false)],
  [(11, false), (110, false)],
  [(9, false), (117, false)],
  [(10, false), (118, false)],
  [(11, false), (119, false)],
  [(12, false), (39, false)],
  [(13, false), (40, false)],
  [(14, false), (41, false)],
  [(12, false), (42, false)],
  [(13, false), (43, false)],
  [(14, false), (44, false)],
  [(12, false), (114, false)],
  [(13, false), (115, false)],
  [(14, false), (116, false)],
  [(12, false), (120, false)],
  [(13, false), (121, false)],
  [(14, false), (122, false)],
  [(15, false), (21, false)],
  [(16, false), (22, false)],
  [(17, false), (23, false)],
  [(15, false), (54, false)],
  [(16, false), (55, false)],
  [(17, false), (56, false)],
  [(18, false), (33, false)],
  [(19, false), (34, false)],
  [(20, false), (35, false)],
  [(18, false), (51, false)],
  [(19, false), (52, false)],
  [(20, false), (53, false)],
  [(18, false), (81, false)],
  [(19, false), (82, false)],
  [(20, false), (83, false)],
  [(21, false), (90, false)],
  [(22, false), (91, false)],
  [(23, false), (92, false)],
  [(21, false), (117, false)],
  [(22, false), (118, false)],
  [(23, false), (119, false)],
  [(21, false), (126, false)],
  [(22, false), (127, false)],
  [(23, false), (128, false)],
  [(24, false), (30, false)],
  [(25, false), (31, false)],
  [(26, false), (32, false)],
  [(24, false), (36, false)],
  [(25, false), (37, false)],
  [(26, false), (38, false)],
  [(24, false), (51, false)],
  [(25, false), (52, false)],
  [(26, false), (53, false)],
  [(27, false), (33, false)],
  [(28, false), (34, false)],
  [(29, false), (35, false)],
  [(27, false), (51, false)],
  [(28, false), (52, false)],
  [(29, false), (53, false)],
  [(27, false), (108, false)],
  [(28, false), (109, false)],
  [(29, false), (110, false)],
  [(30, false), (69, false)],
  [(31, false), (70, false)],
  [(32, false), (71, false)],
  [(30, false), (75, false)],
  [(31, false), (76, false)],
  [(32, false), (77, false)],
  [(30, false), (96, false)],
  [(31, false), (97, false)],
  [(32, false), (98, false)],
  [(33, false), (87, false)],
  [(34, false), (88, false)],
  [(35, false), (89, false)],
  [(33, false), (99, false)],
  [(34, false), (100, false)],
  [(35, false), (101, false)],
  [(36, false), (63, false)],
  [(37, false), (64, false)],
  [(38, false), (65, false)],
  [(36, false), (75, false)],
  [(37, false), (76, false)],
  [(38, false), (77, false)],
  [(36, false), (123, false)],
  [(37, false), (124, false)],
  [(38, false), (125, false)],
  [(39, false), (90, false)],
  [(40, false), (91, false)],
  [(41, false), (92, false)],
  [(39, false), (126, false)],
  [(40, false), (127, false)],
  [(41, false), (128, false)],
  [(42, false), (84, false)],
  [(43, false), (85, false)],
  [(44, false), (86, false)],
  [(45, false), (51, false)],
  [(46, false), (52, false)],
  [(47, false), (53, false)],
  [(45, false), (66, false)],
  [(46, false), (67, false)],
  [(47, false), (68, false)],
  [(45, false), (72, false)],
  [(46, false), (73, false)],
  [(47, false), (74, false)],
  [(48, false), (51, false)],
  [(49, false), (52, false)],
  [(50, false), (53, false)],
  [(48, false), (72, false)],
  [(49, false), (73, false)],
  [(50, false), (74, false)],
  [(48, false), (108, false)],
  [(49, false), (109, false)],
  [(50, false), (110, false)],
  [(51, false), (63, false)],
  [(52, false), (64, false)],
  [(53, false), (65, false)],
  [(51, false), (69, false)],
  [(52, false), (70, false)],
  [(53, false), (71, false)],
  [(54, false), (57, false)],
  [(55, false), (58, false)],
  [(56, false), (59, false)],
  [(54, false), (102, false)],
  [(55, false), (103, false)],
  [(56, false), (104, false)],
  [(54, false), (105, false)],
  [(55, false), (106, false)],
  [(56, false), (107, false)],
  [(54, false), (126, false)],
  [(55, false), (127, false)],
  [(56, false), (128, false)],
  [(57, false), (93, false)],
  [(58, false), (94, false)],
  [(59, false), (95, false)],
  [(60, false), (90, false)],
  [(61, false), (91, false)],
  [(62, false), (92, false)],
  [(60, false), (93, false)],
  [(61, false), (94, false)],
  [(62, false), (95, false)],
  [(60, false), (117, false)],
  [(61, false), (118, false)],
  [(62, false), (119, false)],
  [(63, false), (66, false)],
  [(64, false), (67, false)],
  [(65, false), (68, false)],
  [(66, false), (78, false)],
  [(67, false), (79, false)],
  [(68, false), (80, false)],
  [(66, false), (123, false)],
  [(67, false), (124, false)],
  [(68, false), (125, false)],
  [(69, false), (81, false)],
  [(70, false), (82, false)],
  [(71, false), (83, false)],
  [(72, false), (78, false)],
  [(73, false), (79, false)],
  [(74, false), (80, false)],
  [(75, false), (87, false)],
  [(76, false), (88, false)],
  [(77, false), (89, false)],
  [(75, false), (114, false)],
  [(76, false), (115, false)],
  [(77, false), (116, false)],
  [(78, false), (96, false)],
  [(79, false), (97, false)],
  [(80, false), (98, false)],
  [(78, false), (99, false)],
  [(79, false), (100, false)],
  [(80, false), (101, false)],
  [(81, false), (96, false)],
  [(82, false), (97, false)],
  [(83, false), (98, false)],
  [(81, false), (99, false)],
  [(82, false), (100, false)],
  [(83, false), (101, false)],
  [(84, false), (114, false)],
  [(85, false), (115, false)],
  [(86, false), (116, false)],
  [(84, false), (117, false)],
  [(85, false), (118, false)],
  [(86, false), (119, false)],
  [(87, false), (108, false)],
  [(88, false), (109, false)],
  [(89, false), (110, false)],
  [(87, false), (123, false)],
  [(88, false), (124, false)],
  [(89, false), (125, false)],
  [(90, false), (120, false)],
  [(91, false), (121, false)],
  [(92, false), (122, false)],
  [(93, false), (102, false)],
  [(94, false), (103, false)],
  [(95, false), (104, false)],
  [(93, false), (120, false)],
  [(94, false), (121, false)],
  [(95, false), (122, false)],
  [(99, false), (123, false)],
  [(100, false), (124, false)],
  [(101, false), (125, false)],
  [(102, false), (111, false)],
  [(103, false), (112, false)],
  [(104, false), (113, false)],
  [(105, false), (111, false)],
  [(106, false), (112, false)],
  [(107, false), (113, false)],
  [(111, false), (114, false)],
  [(112, false), (115, false)],
  [(113, false), (116, false)],
  [(111, false), (120, false)],
  [(112, false), (121, false)],
  [(113, false), (122, false)],
  [(54, true)],
  [(127, true)]
]

private def steps0 : List Step := [
  ([(12, false), (3, true), (93, true), (90, true)], [(88, (39, false)), (91, (42, false)), (97, (120, false)), (292, (54, true)), (49, (0, false)), (67, (6, false)), (199, (57, false)), (293, (127, true)), (170, (40, false)), (32, (41, true)), (63, (8, false)), (31, (7, true)), (65, (43, false)), (0, (44, true)), (48, (2, false)), (13, (1, true)), (44, (4, false)), (22, (5, true)), (54, (59, false)), (3, (58, true)), (168, (92, false)), (27, (91, true)), (212, (94, false)), (30, (95, true)), (269, (121, false)), (11, (122, true))], 276),
  ([(87, false), (69, true), (32, true), (51, true), (36, true), (18, true), (124, true), (34, true)], [(151, (33, false)), (8, (35, true)), (108, (20, false)), (36, (19, true)), (110, (52, false)), (24, (53, true)), (132, (26, false)), (198, (71, false)), (35, (70, true)), (143, (31, false)), (6, (30, true)), (124, (24, false)), (12, (25, true)), (128, (37, false)), (16, (38, true)), (165, (125, false)), (4, (123, true))], 265),
  ([(53, false), (24, true), (34, true), (87, true), (75, true), (36, true), (108, true)], [(132, (26, false)), (12, (25, true)), (128, (37, false)), (16, (38, true)), (138, (29, false)), (162, (77, false)), (40, (76, true)), (239, (88, false)), (28, (89, true)), (153, (35, false)), (8, (33, true)), (133, (27, false)), (41, (28, true)), (140, (109, false)), (9, (110, true))], 264),
  ([(24, true), (87, true), (108, true), (75, true), (36, true), (34, true), (18, true), (51, true)], [(296, (53, false)), (24, (52, true)), (110, (19, false)), (36, (20, true)), (108, (35, false)), (8, (33, true)), (131, (25, false)), (12, (26, true)), (129, (38, false)), (16, (37, true)), (133, (27, false)), (137, (28, false)), (41, (29, true)), (141, (110, false)), (9, (109, true)), (161, (76, false)), (40, (77, true)), (240, (89, false)), (28, (88, true))], 263)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(100, false), (51, true), (108, true), (75, true), (32, true), (36, true), (83, true)], [(155, (34, false)), (254, (82, false)), (25, (81, true)), (112, (18, false)), (232, (69, false)), (278, (124, false)), (295, (87, false)), (297, (24, true)), (124, (30, false)), (6, (31, true)), (143, (70, false)), (35, (71, true)), (146, (76, false)), (40, (77, true)), (198, (53, false)), (24, (52, true)), (110, (19, false)), (36, (20, true)), (108, (35, false)), (8, (33, true)), (133, (27, false)), (137, (28, false)), (41, (29, true)), (141, (110, false)), (9, (109, true)), (240, (89, false)), (28, (88, true))], 263),
  ([(52, false), (87, true), (32, true), (75, true), (36, true), (108, true), (27, true)], [(131, (25, false)), (137, (28, false)), (41, (29, true)), (141, (110, false)), (9, (109, true)), (263, (88, false)), (28, (89, true)), (240, (77, false)), (40, (76, true)), (146, (31, false)), (6, (30, true)), (124, (24, false)), (12, (26, true)), (129, (38, false)), (16, (37, true))], 161),
  ([(33, false), (51, true), (83, true), (108, true), (75, true), (36, true), (32, true)], [(106, (18, false)), (133, (27, false)), (151, (87, false)), (299, (52, false)), (24, (53, true)), (111, (20, false)), (36, (19, true)), (113, (82, false)), (25, (81, true)), (132, (26, false)), (138, (29, false)), (41, (28, true)), (140, (109, false)), (9, (110, true)), (198, (71, false)), (232, (69, false)), (35, (70, true)), (143, (31, false)), (6, (30, true)), (124, (24, false)), (12, (25, true)), (128, (37, false)), (16, (38, true)), (162, (77, false)), (40, (76, true)), (239, (88, false)), (28, (89, true))], 264),
  ([(77, false), (125, true), (88, true), (36, true)], [(162, (38, false)), (16, (37, true)), (164, (124, false)), (4, (123, true)), (240, (89, false)), (28, (87, true))], 265)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(73, false), (47, true), (36, true), (32, true), (75, true), (108, true), (80, true), (83, true)], [(182, (46, false)), (7, (45, true)), (175, (51, false)), (236, (79, false)), (19, (78, true)), (247, (99, false)), (298, (100, false)), (29, (101, true)), (156, (35, false)), (279, (125, false)), (300, (33, false)), (8, (34, true)), (107, (19, false)), (152, (88, false)), (301, (77, false)), (40, (76, true)), (146, (31, false)), (6, (30, true)), (124, (24, false)), (142, (69, false)), (161, (37, false)), (16, (38, true)), (129, (26, false)), (12, (25, true)), (131, (52, false)), (24, (53, true)), (111, (20, false)), (36, (18, true)), (112, (81, false)), (25, (82, true)), (198, (71, false)), (35, (70, true))], 233),
  ([(53, false), (33, true), (100, true), (83, true), (69, true)], [(111, (20, false)), (198, (71, false)), (35, (70, true)), (233, (82, false)), (25, (81, true)), (112, (18, false)), (36, (19, true)), (107, (34, false)), (8, (35, true)), (156, (101, false)), (29, (99, true))], 253),
  ([(87, false), (125, true), (83, true), (50, true), (52, true), (69, true)], [(151, (33, false)), (262, (108, false)), (265, (123, false)), (4, (124, true)), (278, (100, false)), (303, (53, false)), (24, (51, true)), (109, (18, false)), (136, (27, false)), (184, (48, false)), (5, (49, true)), (191, (109, false)), (9, (110, true)), (141, (29, false)), (41, (28, true)), (134, (34, false)), (8, (35, true)), (108, (20, false)), (36, (19, true)), (113, (82, false)), (25, (81, true)), (156, (101, false)), (29, (99, true))], 253),
  ([(76, false), (50, true), (108, true), (75, true), (36, true), (32, true), (83, true)], [(146, (31, false)), (6, (30, true)), (124, (24, false)), (142, (69, false)), (161, (37, false)), (16, (38, true)), (129, (26, false)), (12, (25, true)), (131, (52, false)), (165, (125, false)), (239, (88, false)), (304, (87, false)), (28, (89, true)), (153, (35, false)), (264, (110, false)), (9, (109, true)), (140, (28, false)), (191, (49, false)), (5, (48, true)), (184, (51, false)), (24, (53, true)), (111, (20, false)), (138, (29, false)), (41, (27, true)), (133, (33, false)), (8, (34, true)), (107, (19, false)), (36, (18, true)), (112, (81, false)), (25, (82, true)), (198, (71, false)), (35, (70, true))], 233)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(100, false), (64, true), (47, true), (80, true), (108, true), (75, true), (32, true), (36, true), (83, true)], [(248, (79, false)), (19, (78, true)), (226, (66, false)), (298, (51, true)), (175, (45, false)), (7, (46, true)), (179, (67, false)), (17, (68, true)), (193, (63, false)), (18, (65, true))], 225),
  ([(51, false), (47, true), (124, true), (83, true), (80, true), (100, true), (108, true), (64, true), (50, true), (25, true)], [(109, (18, false)), (136, (27, false)), (175, (45, false)), (7, (46, true)), (179, (67, false)), (184, (48, false)), (5, (49, true)), (191, (109, false)), (9, (110, true)), (141, (29, false)), (41, (28, true)), (134, (34, false)), (193, (63, false)), (18, (65, true)), (225, (68, false)), (17, (66, true)), (229, (123, false)), (4, (125, true)), (279, (101, false)), (29, (99, true)), (154, (33, false)), (8, (35, true)), (108, (20, false)), (36, (19, true)), (113, (82, false)), (25, (81, true))], 253),
  ([(20, false), (100, true), (80, true), (47, true), (77, false), (36, true), (51, true), (33, true)], [(108, (35, false)), (8, (34, true)), (111, (53, false)), (24, (52, true)), (152, (88, false)), (162, (38, false)), (16, (37, true)), (164, (124, false)), (176, (46, false)), (7, (45, true)), (178, (66, false)), (240, (89, false)), (28, (87, true)), (265, (123, false)), (4, (125, true)), (231, (68, false)), (17, (67, true)), (227, (79, false)), (19, (78, true)), (247, (99, false)), (29, (101, true))], 279),
  ([(125, false), (64, true), (80, true), (20, true), (47, true), (124, true), (83, true), (100, true)], [(231, (68, false)), (279, (101, false)), (29, (99, true)), (247, (78, false)), (19, (79, true)), (227, (67, false)), (17, (66, true)), (178, (45, false)), (7, (46, true)), (176, (52, false)), (223, (63, false)), (18, (65, true)), (195, (53, false)), (24, (51, true)), (109, (18, false)), (36, (19, true)), (113, (82, false)), (25, (81, true))], 253)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(47, true), (36, true), (80, true), (83, true), (108, true), (75, true), (32, true), (72, true)], [(302, (73, false)), (15, (74, true)), (189, (50, false)), (305, (76, false)), (40, (77, true)), (162, (38, false)), (16, (37, true)), (128, (25, false)), (158, (64, false)), (164, (124, false)), (240, (89, false)), (306, (100, false)), (307, (51, false)), (300, (33, false)), (308, (20, false)), (309, (125, false)), (4, (123, true)), (265, (87, false)), (28, (88, true)), (152, (34, false)), (8, (35, true)), (156, (101, false)), (29, (99, true))], 277),
  ([(51, true), (35, true), (32, true), (75, true), (125, true), (36, true), (53, true), (83, true), (108, true)], [(24, (52, true)), (131, (25, false)), (300, (33, false)), (8, (34, true)), (152, (88, false)), (301, (77, false)), (40, (76, true)), (146, (31, false)), (6, (30, true)), (124, (24, false)), (12, (26, true)), (129, (38, false)), (16, (37, true))], 161),
  ([(51, false), (125, true), (75, true), (36, true), (108, true), (64, true), (49, true)], [(184, (48, false)), (5, (50, true)), (192, (110, false)), (9, (109, true)), (193, (63, false)), (18, (65, true)), (159, (38, false)), (16, (37, true)), (161, (76, false)), (40, (77, true)), (164, (124, false)), (4, (123, true)), (240, (89, false)), (263, (88, false)), (28, (87, true))], 265),
  ([(125, true), (99, true), (32, true), (75, true), (36, true), (53, true), (83, true), (108, true), (64, true), (49, true)], [(312, (51, false)), (24, (52, true)), (131, (25, false)), (298, (100, false)), (29, (101, true)), (156, (35, false)), (300, (33, false)), (8, (34, true)), (152, (88, false)), (301, (77, false)), (40, (76, true)), (146, (31, false)), (6, (30, true)), (124, (24, false)), (12, (26, true)), (129, (38, false)), (16, (37, true))], 161)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(36, true), (32, true), (75, true), (108, true), (83, true), (80, true), (72, true)], [(310, (47, true)), (177, (53, false)), (180, (68, false)), (183, (74, false)), (15, (73, true)), (188, (49, false)), (236, (79, false)), (19, (78, true)), (226, (66, false)), (17, (67, true)), (224, (64, false)), (247, (99, false)), (313, (125, true)), (165, (38, false)), (16, (37, true)), (161, (76, false)), (40, (77, true)), (240, (89, false)), (279, (101, false)), (29, (100, true)), (155, (34, false)), (298, (51, true)), (136, (27, false)), (184, (48, false)), (5, (50, true)), (192, (110, false)), (9, (109, true)), (140, (28, false)), (41, (29, true)), (135, (35, false)), (8, (33, true)), (151, (87, false)), (28, (88, true))], 263),
  ([(100, false), (27, true), (89, true), (108, true), (48, true), (72, true), (45, true), (68, true), (80, true)], [(155, (34, false)), (248, (79, false)), (19, (78, true)), (226, (66, false)), (17, (67, true)), (179, (46, false)), (7, (47, true)), (183, (74, false)), (15, (73, true)), (188, (49, false)), (5, (50, true)), (192, (110, false)), (9, (109, true)), (140, (28, false)), (41, (29, true)), (135, (35, false)), (8, (33, true)), (151, (87, false)), (28, (88, true))], 263),
  ([(51, false), (101, true), (72, true), (83, true), (80, true), (108, true), (89, true), (68, true)], [(109, (18, false)), (136, (27, false)), (175, (45, false)), (184, (48, false)), (315, (100, false)), (29, (99, true)), (154, (33, false)), (247, (78, false)), (19, (79, true)), (236, (73, false)), (15, (74, true)), (189, (50, false)), (5, (49, true)), (191, (109, false)), (9, (110, true)), (141, (29, false)), (41, (28, true)), (134, (34, false)), (8, (35, true)), (108, (20, false)), (36, (19, true)), (113, (82, false)), (25, (81, true))], 253),
  ([(100, true), (51, true), (24, true), (83, true), (32, true), (72, true), (68, true), (80, true), (101, true)], [(29, (99, true)), (247, (78, false)), (19, (79, true)), (227, (67, false)), (17, (66, true)), (178, (45, false)), (236, (73, false)), (15, (74, true)), (183, (47, false)), (7, (46, true)), (176, (52, false)), (24, (53, true)), (132, (26, false)), (12, (25, true)), (125, (31, false)), (6, (30, true)), (142, (69, false)), (198, (71, false)), (35, (70, true)), (233, (82, false)), (25, (81, true))], 253)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(125, false), (63, true), (108, true), (83, true), (80, true), (24, true), (32, true), (72, true)], [(231, (68, false)), (267, (89, false)), (279, (101, false)), (316, (51, false)), (317, (100, true)), (155, (34, false)), (248, (79, false)), (19, (78, true)), (226, (66, false)), (17, (67, true)), (224, (64, false)), (18, (65, true)), (195, (53, false)), (24, (52, true)), (110, (19, false)), (137, (28, false)), (254, (82, false)), (25, (81, true)), (112, (18, false)), (36, (20, true)), (108, (35, false)), (8, (33, true)), (133, (27, false)), (41, (29, true)), (141, (110, false)), (9, (109, true)), (151, (87, false)), (28, (88, true))], 263),
  ([(52, false), (80, true), (72, true), (67, true), (63, true)], [(176, (46, false)), (194, (64, false)), (18, (65, true)), (225, (68, false)), (17, (66, true)), (178, (45, false)), (7, (47, true)), (183, (74, false)), (15, (73, true)), (226, (78, false)), (19, (79, true))], 236),
  ([(33, false), (50, true), (52, true), (108, true), (88, true)], [(133, (27, false)), (151, (87, false)), (28, (89, true)), (264, (110, false)), (9, (109, true)), (140, (28, false)), (41, (29, true)), (138, (53, false)), (24, (51, true)), (184, (48, false)), (5, (49, true))], 191),
  ([(53, false), (33, true), (24, true), (32, true), (83, true), (100, true)], [(111, (20, false)), (132, (26, false)), (12, (25, true)), (125, (31, false)), (6, (30, true)), (142, (69, false)), (198, (71, false)), (35, (70, true)), (233, (82, false)), (25, (81, true)), (112, (18, false)), (36, (19, true)), (107, (34, false)), (8, (35, true)), (156, (101, false)), (29, (99, true))], 253)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(50, true), (88, true), (108, true), (83, true), (125, true), (52, true), (24, true), (32, true), (100, true)], [(320, (33, false)), (321, (53, false)), (24, (51, true)), (109, (18, false)), (136, (27, false)), (184, (48, false)), (5, (49, true)), (191, (109, false)), (9, (110, true)), (141, (29, false)), (41, (28, true)), (134, (34, false)), (8, (35, true)), (108, (20, false)), (36, (19, true)), (113, (82, false)), (25, (81, true)), (156, (101, false)), (29, (99, true))], 253),
  ([(98, false), (72, true), (108, true), (75, true)], [(150, (32, false)), (246, (80, false)), (252, (83, false)), (314, (36, true)), (127, (24, false)), (157, (63, false)), (163, (123, false)), (318, (125, false)), (4, (124, true)), (230, (67, false)), (266, (88, false)), (278, (100, false)), (319, (52, false)), (322, (50, true)), (186, (53, false)), (24, (51, true)), (175, (45, false)), (189, (74, false)), (15, (73, true)), (182, (46, false)), (7, (47, true)), (180, (68, false)), (17, (66, true)), (226, (78, false)), (19, (79, true))], 236),
  ([(73, false), (51, false), (75, true), (108, true), (125, true), (66, true)], [(175, (45, false)), (182, (46, false)), (7, (47, true)), (180, (68, false)), (17, (67, true)), (184, (48, false)), (188, (49, false)), (5, (50, true)), (192, (110, false)), (9, (109, true)), (193, (63, false)), (224, (64, false)), (18, (65, true)), (159, (38, false)), (230, (124, false)), (4, (123, true)), (163, (36, false)), (16, (37, true)), (161, (76, false)), (40, (77, true)), (240, (89, false)), (263, (88, false)), (28, (87, true))], 265),
  ([(51, false), (83, true), (108, true), (75, true), (125, true), (80, true), (72, true), (100, true), (66, true)], [(175, (45, false)), (184, (48, false)), (193, (63, false)), (196, (69, false)), (324, (73, false)), (15, (74, true)), (183, (47, false)), (7, (46, true)), (176, (52, false)), (179, (67, false)), (17, (68, true)), (189, (50, false)), (5, (49, true)), (191, (109, false)), (9, (110, true)), (225, (65, false)), (18, (64, true)), (158, (37, false)), (264, (89, false)), (304, (87, false)), (28, (88, true)), (239, (76, false)), (40, (77, true)), (162, (38, false)), (16, (36, true)), (163, (123, false)), (4, (124, true))], 266)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(83, true), (100, true), (75, true), (108, true), (53, true), (72, true), (79, true), (82, true)], [(25, (81, true)), (232, (69, false)), (253, (99, false)), (29, (101, true)), (156, (35, false)), (249, (80, false)), (19, (78, true)), (226, (66, false)), (279, (125, false)), (325, (51, false)), (24, (52, true)), (194, (64, false)), (197, (70, false)), (35, (71, true)), (144, (32, false)), (311, (36, true)), (157, (63, false)), (18, (65, true)), (163, (123, false)), (4, (124, true)), (225, (68, false)), (17, (67, true))], 230),
  ([(51, false), (33, true), (108, true), (49, true), (20, true)], [(109, (18, false)), (36, (19, true)), (107, (34, false)), (8, (35, true)), (135, (29, false)), (136, (27, false)), (41, (28, true)), (140, (109, false)), (9, (110, true)), (184, (48, false)), (5, (50, true))], 192),
  ([(100, true), (53, true), (31, true), (75, true), (108, true), (72, true), (79, true), (82, true)], [(326, (83, true)), (114, (20, false)), (234, (71, false)), (255, (101, false)), (29, (99, true)), (154, (33, false)), (247, (78, false)), (19, (80, true)), (228, (68, false)), (237, (74, false)), (15, (73, true)), (188, (49, false)), (277, (123, false)), (327, (51, false)), (24, (52, true)), (131, (25, false)), (194, (64, false)), (197, (70, false)), (35, (69, true)), (142, (30, false)), (6, (32, true)), (126, (26, false)), (12, (24, true)), (127, (36, false)), (147, (77, false)), (40, (76, true)), (161, (37, false)), (16, (38, true)), (159, (65, false)), (18, (63, true)), (165, (125, false)), (4, (124, true)), (223, (66, false)), (17, (67, true))], 230),
  ([(24, false), (34, true), (124, true), (82, true), (75, true), (53, true), (31, true)], [(124, (30, false)), (6, (32, true)), (127, (36, false)), (130, (51, false)), (24, (52, true)), (110, (19, false)), (144, (71, false)), (147, (77, false)), (40, (76, true)), (161, (37, false)), (16, (38, true)), (165, (125, false)), (4, (123, true)), (197, (70, false)), (35, (69, true)), (232, (81, false)), (25, (83, true)), (114, (20, false)), (36, (18, true)), (106, (33, false)), (8, (35, true)), (153, (89, false)), (239, (88, false)), (28, (87, true))], 265)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(51, true), (100, false), (82, true), (75, true), (108, true), (31, true), (53, true)], [(24, (52, true)), (110, (19, false)), (131, (25, false)), (137, (28, false)), (155, (34, false)), (197, (70, false)), (278, (124, false)), (329, (24, false)), (12, (26, true)), (126, (32, false)), (6, (30, true)), (129, (38, false)), (142, (69, false)), (35, (71, true)), (234, (83, false)), (25, (81, true)), (112, (18, false)), (36, (20, true)), (108, (35, false)), (8, (33, true)), (133, (27, false)), (41, (29, true)), (141, (110, false)), (9, (109, true)), (151, (87, false)), (263, (88, false)), (28, (89, true)), (240, (77, false)), (40, (76, true)), (161, (37, false)), (16, (36, true)), (163, (123, false)), (4, (125, true))], 267),
  ([(125, true), (51, false), (108, true), (72, true), (75, true), (124, true)], [(4, (123, true)), (163, (36, false)), (175, (45, false)), (184, (48, false)), (193, (63, false)), (229, (66, false)), (265, (87, false)), (324, (73, false)), (15, (74, true)), (183, (47, false)), (7, (46, true)), (179, (67, false)), (17, (68, true)), (189, (50, false)), (5, (49, true)), (191, (109, false)), (9, (110, true)), (225, (65, false)), (18, (64, true)), (158, (37, false)), (16, (38, true)), (162, (77, false)), (40, (76, true)), (239, (88, false)), (28, (89, true))], 264),
  ([(53, true), (108, true), (72, true), (75, true), (82, true), (31, true), (79, true)], [(328, (100, true)), (155, (34, false)), (278, (124, false)), (330, (51, true)), (136, (27, false)), (175, (45, false)), (184, (48, false)), (331, (125, true)), (231, (68, false)), (267, (89, false)), (315, (80, true)), (237, (74, false)), (15, (73, true)), (188, (49, false)), (5, (50, true)), (192, (110, false)), (9, (109, true)), (140, (28, false)), (41, (29, true)), (135, (35, false)), (8, (33, true)), (151, (87, false)), (28, (88, true))], 263),
  ([(46, false), (68, true), (72, true), (79, true)], [(179, (67, false)), (17, (66, true)), (182, (73, false)), (15, (74, true)), (226, (78, false)), (19, (80, true))], 237)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(37, false), (31, true), (75, true), (26, true)], [(128, (25, false)), (12, (24, true)), (124, (30, false)), (6, (32, true)), (147, (77, false)), (40, (76, true))], 161),
  ([(125, false), (66, true), (65, true), (37, true)], [(165, (38, false)), (16, (36, true)), (157, (63, false)), (18, (64, true)), (224, (67, false)), (17, (68, true))], 231),
  ([(34, false), (99, true), (82, true), (20, true)], [(107, (19, false)), (36, (18, true)), (112, (81, false)), (25, (83, true)), (155, (100, false)), (29, (101, true))], 255),
  ([(89, false), (34, true), (108, true), (29, true)], [(153, (35, false)), (8, (33, true)), (133, (27, false)), (41, (28, true)), (140, (109, false)), (9, (110, true))], 264)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(123, false), (89, true), (75, true), (37, true)], [(163, (36, false)), (16, (38, true)), (162, (77, false)), (40, (76, true)), (239, (88, false)), (28, (87, true))], 265),
  ([(78, false), (75, true), (37, true), (108, true), (29, true), (82, true), (20, true), (65, true)], [(226, (66, false)), (247, (99, false)), (335, (125, false)), (336, (34, false)), (337, (89, false)), (338, (123, false)), (4, (124, true)), (266, (88, false)), (28, (87, true)), (151, (33, false)), (8, (35, true)), (156, (101, false)), (29, (100, true))], 278),
  ([(13, false), (113, true), (117, true), (85, true), (44, true)], [(92, (43, false)), (0, (42, true)), (95, (115, false)), (172, (84, false)), (23, (86, true)), (258, (116, false)), (10, (114, true)), (241, (75, false)), (261, (119, false)), (34, (118, true)), (86, (10, false)), (286, (111, false)), (20, (112, true)), (284, (106, false)), (292, (54, true)), (205, (105, false)), (2, (107, true)), (81, (11, false)), (39, (9, true)), (73, (72, false)), (76, (96, false)), (82, (108, false)), (323, (98, false)), (33, (97, true)), (149, (31, false)), (245, (79, false)), (251, (82, false)), (332, (53, true)), (111, (20, false)), (132, (26, false)), (138, (29, false)), (177, (47, false)), (195, (65, false)), (334, (37, false)), (339, (78, false)), (19, (80, true)), (228, (68, false)), (237, (74, false)), (15, (73, true)), (182, (46, false)), (7, (45, true)), (178, (66, false)), (17, (67, true)), (224, (64, false)), (18, (63, true)), (157, (36, false)), (16, (38, true)), (162, (77, false)), (40, (76, true)), (165, (125, false)), (230, (124, false)), (4, (123, true)), (239, (88, false)), (249, (101, false)), (265, (87, false)), (28, (89, true)), (153, (35, false)), (264, (110, false)), (9, (109, true)), (140, (28, false)), (41, (27, true)), (133, (33, false)), (8, (34, true)), (155, (100, false)), (29, (99, true))], 277),
  ([(59, false), (117, true), (12, true), (93, true), (3, true)], [(54, (5, false)), (22, (4, true)), (44, (1, false)), (59, (85, false)), (213, (95, false)), (30, (94, true)), (272, (103, false)), (275, (121, false)), (292, (54, true)), (49, (0, false)), (13, (2, true)), (48, (44, false)), (202, (102, false)), (37, (104, true)), (205, (105, false)), (282, (113, false)), (340, (13, false)), (38, (14, true)), (96, (116, false)), (99, (122, false)), (11, (120, true)), (289, (111, false)), (20, (112, true)), (284, (106, false)), (2, (107, true)), (81, (11, false)), (287, (115, false)), (10, (114, true)), (241, (75, false)), (256, (84, false)), (23, (86, true)), (261, (119, false)), (34, (118, true)), (86, (10, false)), (39, (9, true)), (73, (72, false)), (76, (96, false)), (82, (108, false)), (323, (98, false)), (33, (97, true)), (149, (31, false)), (245, (79, false)), (251, (82, false)), (332, (53, true)), (111, (20, false)), (132, (26, false)), (138, (29, false)), (177, (47, false)), (195, (65, false)), (334, (37, false)), (339, (78, false)), (19, (80, true)), (228, (68, false)), (237, (74, false)), (15, (73, true)), (182, (46, false)), (7, (45, true)), (178, (66, false)), (17, (67, true)), (224, (64, false)), (18, (63, true)), (157, (36, false)), (16, (38, true)), (162, (77, false)), (40, (76, true)), (165, (125, false)), (230, (124, false)), (4, (123, true)), (239, (88, false)), (249, (101, false)), (265, (87, false)), (28, (89, true)), (153, (35, false)), (264, (110, false)), (9, (109, true)), (140, (28, false)), (41, (27, true)), (133, (33, false)), (8, (34, true)), (155, (100, false)), (29, (99, true))], 277)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([(111, false), (115, true), (122, true), (12, true)], [(286, (114, false)), (10, (116, true)), (96, (14, false)), (38, (13, true)), (98, (121, false)), (11, (120, true))], 289),
  ([(115, false), (43, true), (86, true), (12, true)], [(95, (13, false)), (38, (14, true)), (93, (44, false)), (0, (42, true)), (172, (84, false)), (23, (85, true))], 257),
  ([(60, false)], [(55, (3, false)), (214, (90, false)), (217, (93, false)), (220, (117, false)), (292, (54, true)), (49, (0, false)), (199, (57, false)), (202, (102, false)), (205, (105, false)), (294, (12, false)), (341, (59, false)), (3, (58, true)), (53, (4, false)), (22, (5, true)), (45, (2, false)), (13, (1, true)), (47, (43, false)), (60, (86, false)), (212, (94, false)), (30, (95, true)), (273, (104, false)), (37, (103, true)), (276, (122, false)), (281, (112, false)), (343, (115, false)), (342, (111, false)), (20, (113, true)), (285, (107, false)), (2, (106, true)), (80, (10, false)), (288, (116, false)), (10, (114, true)), (241, (75, false)), (256, (84, false)), (23, (85, true)), (260, (118, false)), (34, (119, true)), (87, (11, false)), (39, (9, true)), (73, (72, false)), (76, (96, false)), (82, (108, false)), (323, (98, false)), (33, (97, true)), (149, (31, false)), (245, (79, false)), (251, (82, false)), (332, (53, true)), (111, (20, false)), (132, (26, false)), (138, (29, false)), (177, (47, false)), (195, (65, false)), (334, (37, false)), (339, (78, false)), (19, (80, true)), (228, (68, false)), (237, (74, false)), (15, (73, true)), (182, (46, false)), (7, (45, true)), (178, (66, false)), (17, (67, true)), (224, (64, false)), (18, (63, true)), (157, (36, false)), (16, (38, true)), (162, (77, false)), (40, (76, true)), (165, (125, false)), (230, (124, false)), (4, (123, true)), (239, (88, false)), (249, (101, false)), (265, (87, false)), (28, (89, true)), (153, (35, false)), (264, (110, false)), (9, (109, true)), (140, (28, false)), (41, (27, true)), (133, (33, false)), (8, (34, true)), (155, (100, false)), (29, (99, true))], 277),
  ([(74, false), (82, true), (99, true), (98, true), (9, true)], [(75, (11, false)), (39, (10, true)), (77, (97, false)), (33, (96, true)), (237, (80, false)), (244, (78, false)), (19, (79, true)), (248, (100, false)), (29, (101, true)), (250, (81, false)), (25, (83, true))], 255)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : prefixOK db12 steps12 = true := by decide +kernel

private def db13 : List Clause := extend db12 steps12

private def steps13 : List Step := [
  ([(79, false), (82, true), (99, true), (98, true)], [(245, (97, false)), (33, (96, true)), (248, (100, false)), (29, (101, true)), (250, (81, false)), (25, (83, true))], 255),
  ([(80, false), (37, true), (48, true), (52, true), (99, true), (125, true)], [(228, (68, false)), (237, (74, false)), (249, (101, false)), (29, (100, true)), (278, (124, false)), (4, (123, true)), (163, (36, false)), (16, (38, true)), (159, (65, false)), (229, (66, false)), (17, (67, true)), (179, (46, false)), (224, (64, false)), (18, (63, true)), (193, (51, false)), (24, (53, true)), (177, (47, false)), (7, (45, true)), (181, (72, false)), (15, (73, true)), (186, (50, false)), (5, (49, true))], 188),
  ([(82, true), (37, true), (125, true), (52, true), (48, true), (99, true), (98, true), (9, true)], [(345, (74, false)), (346, (79, false)), (347, (80, false)), (19, (78, true)), (226, (66, false)), (235, (72, false)), (15, (73, true)), (182, (46, false)), (188, (49, false)), (5, (50, true)), (186, (53, false)), (24, (51, true)), (175, (45, false)), (7, (47, true)), (180, (68, false)), (17, (67, true)), (193, (63, false)), (224, (64, false)), (18, (65, true)), (159, (38, false)), (16, (36, true)), (163, (123, false)), (4, (124, true))], 230),
  ([(76, false), (98, true), (52, true), (18, true), (125, true), (48, true), (99, true), (9, true)], [(146, (31, false)), (161, (37, false)), (347, (80, false)), (348, (82, true)), (113, (19, false)), (36, (20, true)), (111, (53, false)), (24, (51, true)), (175, (45, false)), (193, (63, false)), (196, (69, false)), (233, (70, false)), (35, (71, true)), (144, (32, false)), (6, (30, true)), (148, (96, false)), (33, (97, true)), (77, (10, false)), (39, (11, true)), (75, (74, false)), (245, (79, false)), (19, (78, true)), (226, (66, false)), (235, (72, false)), (15, (73, true)), (182, (46, false)), (7, (47, true)), (180, (68, false)), (17, (67, true)), (224, (64, false)), (18, (65, true)), (159, (38, false)), (16, (36, true)), (163, (123, false)), (4, (124, true))], 230)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass13 : prefixOK db13 steps13 = true := by decide +kernel

private def db14 : List Clause := extend db13 steps13

private def steps14 : List Step := [
  ([(10, false), (111, true)], [(71, (16, false)), (80, (106, false)), (86, (118, false)), (292, (54, true)), (103, (15, false)), (1, (17, true)), (102, (23, false)), (202, (102, false)), (205, (105, false)), (2, (107, true)), (285, (113, false)), (20, (112, true)), (281, (103, false)), (37, (104, true)), (273, (95, false)), (290, (121, false)), (293, (127, true)), (122, (22, false)), (26, (21, true)), (115, (90, false)), (118, (117, false)), (34, (119, true)), (222, (62, false)), (344, (60, false)), (42, (61, true)), (215, (91, false)), (27, (92, true)), (218, (94, false)), (30, (93, true)), (270, (122, false)), (11, (120, true))], 274),
  ([(82, false), (36, true), (125, true), (30, true), (52, true), (99, true), (98, true), (18, true)], [(113, (19, false)), (36, (20, true)), (111, (53, false)), (24, (51, true)), (130, (24, false)), (193, (63, false)), (196, (69, false)), (233, (70, false)), (35, (71, true)), (144, (32, false)), (6, (31, true)), (125, (25, false)), (12, (26, true)), (129, (38, false)), (16, (37, true)), (149, (97, false)), (33, (96, true)), (158, (64, false)), (18, (65, true)), (164, (124, false)), (4, (123, true)), (225, (68, false)), (229, (66, false)), (17, (67, true)), (227, (79, false)), (244, (78, false)), (19, (80, true)), (249, (101, false)), (29, (100, true))], 254),
  ([(51, false), (82, true), (98, true), (30, true), (25, true)], [(130, (24, false)), (12, (26, true)), (126, (32, false)), (6, (31, true)), (143, (70, false)), (149, (97, false)), (33, (96, true)), (196, (69, false)), (35, (71, true)), (234, (83, false)), (25, (81, true))], 250),
  ([(11, false), (48, true), (52, true), (125, true), (99, true), (9, true), (18, true), (77, true)], [(75, (74, false)), (78, (98, false)), (349, (76, false)), (40, (75, true)), (145, (30, false)), (160, (36, false)), (351, (82, false)), (346, (79, false)), (348, (37, true)), (128, (25, false)), (164, (124, false)), (4, (123, true)), (229, (66, false)), (352, (51, false)), (24, (53, true)), (177, (47, false)), (186, (50, false)), (5, (49, true)), (188, (73, false)), (15, (72, true)), (181, (45, false)), (7, (46, true)), (179, (67, false)), (17, (68, true)), (228, (80, false)), (19, (78, true))], 235)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass14 : prefixOK db14 steps14 = true := by decide +kernel

private def db15 : List Clause := extend db14 steps14

private def steps15 : List Step := [
  ([(10, false)], [(71, (16, false)), (86, (118, false)), (292, (54, true)), (49, (0, false)), (103, (15, false)), (1, (17, true)), (102, (23, false)), (293, (127, true)), (122, (22, false)), (26, (21, true)), (115, (90, false)), (118, (117, false)), (34, (119, true)), (170, (40, false)), (222, (62, false)), (261, (86, false)), (344, (60, false)), (42, (61, true)), (56, (4, false)), (215, (91, false)), (27, (92, true)), (168, (41, false)), (32, (39, true)), (88, (12, false)), (270, (122, false)), (350, (111, true)), (286, (114, false)), (289, (120, false)), (11, (121, true)), (98, (13, false)), (38, (14, true)), (93, (44, false)), (96, (116, false)), (10, (115, true)), (257, (85, false)), (23, (84, true)), (58, (3, false)), (22, (5, true)), (45, (2, false)), (13, (1, true)), (47, (43, false)), (0, (42, true))], 172),
  ([(108, true), (110, true), (34, true), (99, true), (29, true), (125, true)], [(9, (109, true)), (140, (28, false)), (41, (27, true)), (133, (33, false)), (8, (35, true)), (153, (89, false)), (156, (101, false)), (29, (100, true)), (263, (88, false)), (28, (87, true)), (265, (123, false)), (4, (124, true))], 278),
  ([(9, true), (47, true), (79, true), (65, true), (50, true), (82, true), (125, true), (52, true), (99, true), (98, true), (34, true), (29, true)], [(345, (74, false)), (354, (10, false)), (39, (11, true)), (84, (110, false)), (355, (108, true)), (190, (48, false)), (5, (49, true)), (188, (73, false)), (15, (72, true)), (181, (45, false)), (7, (46, true)), (179, (67, false)), (235, (78, false)), (19, (80, true)), (228, (68, false)), (17, (66, true)), (229, (123, false)), (4, (124, true)), (249, (101, false)), (29, (100, true))], 278),
  ([(118, false), (13, true), (91, true)], [(221, (61, false)), (260, (85, false)), (292, (54, true)), (49, (0, false)), (67, (6, false)), (293, (127, true)), (170, (40, false)), (344, (60, false)), (42, (62, true)), (57, (5, false)), (216, (92, false)), (27, (90, true)), (166, (39, false)), (32, (41, true)), (63, (8, false)), (31, (7, true)), (65, (43, false)), (90, (14, false)), (38, (12, true)), (91, (42, false)), (0, (44, true)), (48, (2, false)), (13, (1, true)), (44, (4, false)), (22, (3, true)), (58, (84, false)), (23, (86, true))], 174)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass15 : prefixOK db15 steps15 = true := by decide +kernel

private def db16 : List Clause := extend db15 steps15

private def steps16 : List Step := [
  ([(122, true), (117, true), (111, false)], [(286, (114, false)), (289, (120, false)), (11, (121, true)), (98, (13, false)), (269, (91, false)), (292, (54, true)), (49, (0, false)), (293, (127, true)), (122, (22, false)), (170, (40, false)), (344, (60, false)), (357, (118, false)), (34, (119, true)), (120, (23, false)), (26, (21, true)), (115, (90, false)), (27, (92, true)), (168, (41, false)), (32, (39, true)), (88, (12, false)), (38, (14, true)), (93, (44, false)), (96, (116, false)), (10, (115, true)), (216, (62, false)), (42, (61, true)), (56, (4, false)), (257, (85, false)), (261, (86, false)), (23, (84, true)), (58, (3, false)), (22, (5, true)), (45, (2, false)), (13, (1, true)), (47, (43, false)), (0, (42, true))], 172),
  ([(119, false), (92, true)], [(87, (11, false)), (120, (23, false)), (222, (62, false)), (261, (86, false)), (292, (54, true)), (49, (0, false)), (199, (57, false)), (202, (102, false)), (205, (105, false)), (293, (127, true)), (122, (22, false)), (26, (21, true)), (115, (90, false)), (27, (91, true)), (118, (117, false)), (215, (61, false)), (42, (60, true)), (55, (3, false)), (217, (93, false)), (269, (121, false)), (294, (12, false)), (341, (59, false)), (3, (58, true)), (53, (4, false)), (22, (5, true)), (45, (2, false)), (13, (1, true)), (47, (43, false)), (212, (94, false)), (30, (95, true)), (273, (104, false)), (37, (103, true)), (276, (122, false)), (11, (120, true)), (281, (112, false)), (289, (111, false)), (20, (113, true)), (285, (107, false)), (2, (106, true)), (80, (10, false)), (39, (9, true)), (73, (72, false)), (76, (96, false)), (82, (108, false)), (288, (116, false)), (343, (115, false)), (10, (114, true)), (241, (75, false)), (323, (98, false)), (33, (97, true)), (149, (31, false)), (245, (79, false)), (251, (82, false)), (332, (53, true)), (111, (20, false)), (132, (26, false)), (138, (29, false)), (177, (47, false)), (195, (65, false)), (334, (37, false)), (339, (78, false)), (19, (80, true)), (228, (68, false)), (237, (74, false)), (15, (73, true)), (182, (46, false)), (7, (45, true)), (178, (66, false)), (17, (67, true)), (224, (64, false)), (18, (63, true)), (157, (36, false)), (16, (38, true)), (162, (77, false)), (40, (76, true)), (165, (125, false)), (230, (124, false)), (4, (123, true)), (239, (88, false)), (249, (101, false)), (265, (87, false)), (28, (89, true)), (153, (35, false)), (264, (110, false)), (9, (109, true)), (140, (28, false)), (41, (27, true)), (133, (33, false)), (8, (34, true)), (155, (100, false)), (29, (99, true))], 277),
  ([(43, false), (14, true)], [(65, (7, false)), (92, (13, false)), (38, (12, true)), (88, (39, false)), (292, (54, true)), (67, (6, false)), (31, (8, true)), (63, (41, false)), (32, (40, true)), (170, (127, false))], 293),
  ([(44, false), (5, true), (85, true)], [(48, (2, false)), (174, (86, false)), (23, (84, true)), (58, (3, false)), (22, (4, true)), (44, (1, false)), (13, (0, true)), (49, (54, false))], 292)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass16 : prefixOK db16 steps16 = true := by decide +kernel

private def db17 : List Clause := extend db16 steps16

private def steps17 : List Step := [
  ([(117, true), (111, false)], [(286, (114, false)), (344, (60, false)), (358, (122, true)), (99, (14, false)), (270, (92, false)), (359, (119, false)), (34, (118, true)), (221, (61, false)), (42, (62, true)), (57, (5, false)), (260, (85, false)), (360, (43, false)), (361, (44, false)), (0, (42, true)), (91, (12, false)), (38, (13, true)), (95, (115, false)), (10, (116, true)), (172, (84, false)), (23, (86, true))], 258),
  ([(14, false), (92, true), (120, true)], [(90, (41, false)), (99, (122, false)), (11, (121, true)), (269, (91, false)), (27, (90, true)), (166, (39, false)), (32, (40, true)), (170, (127, false))], 293),
  ([(53, false), (108, true), (89, false), (82, true), (99, true)], [(111, (20, false)), (138, (29, false)), (153, (35, false)), (264, (110, false)), (9, (109, true)), (140, (28, false)), (41, (27, true)), (133, (33, false)), (8, (34, true)), (107, (19, false)), (36, (18, true)), (112, (81, false)), (25, (83, true)), (155, (100, false)), (29, (101, true))], 255),
  ([(81, false), (70, true), (98, true), (30, true)], [(232, (69, false)), (35, (71, true)), (144, (32, false)), (6, (31, true)), (149, (97, false)), (33, (96, true))], 250)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass17 : prefixOK db17 steps17 = true := by decide +kernel

private def db18 : List Clause := extend db17 steps17

private def steps18 : List Step := [
  ([(108, true), (30, true), (99, true), (98, true), (82, true), (51, true), (87, true), (110, true)], [(9, (109, true)), (263, (88, false)), (28, (89, true)), (153, (35, false)), (364, (53, false)), (24, (52, true)), (110, (19, false)), (197, (70, false)), (365, (81, false)), (25, (83, true)), (114, (20, false)), (36, (18, true)), (106, (33, false)), (8, (34, true)), (155, (100, false)), (29, (101, true))], 255),
  ([(52, true), (34, true), (9, true), (82, true), (125, true), (99, true), (98, true), (79, true), (51, true)], [(24, (53, true)), (138, (29, false)), (177, (47, false)), (186, (50, false)), (345, (74, false)), (354, (10, false)), (39, (11, true)), (84, (110, false)), (355, (108, true)), (190, (48, false)), (5, (49, true)), (188, (73, false)), (15, (72, true)), (181, (45, false)), (7, (46, true)), (179, (67, false)), (235, (78, false)), (19, (80, true)), (228, (68, false)), (17, (66, true)), (229, (123, false)), (4, (124, true)), (249, (101, false)), (29, (100, true))], 278),
  ([(34, true), (30, true), (98, true), (82, true), (27, true), (9, true), (125, true), (99, true), (79, true), (51, true)], [(367, (52, true)), (110, (19, false)), (137, (28, false)), (41, (29, true)), (135, (35, false)), (8, (33, true)), (106, (18, false)), (36, (20, true)), (114, (83, false)), (25, (81, true)), (197, (70, false)), (232, (69, false)), (35, (71, true)), (144, (32, false)), (6, (31, true)), (149, (97, false)), (33, (96, true))], 250),
  ([(75, false), (9, true), (82, true), (51, true), (99, true), (98, true), (125, true), (79, true)], [(145, (30, false)), (238, (87, false)), (354, (10, false)), (39, (11, true)), (84, (110, false)), (366, (108, true)), (139, (27, false)), (368, (34, true)), (134, (28, false)), (41, (29, true)), (138, (53, false)), (24, (52, true)), (155, (100, false)), (29, (101, true)), (197, (70, false)), (249, (80, false)), (19, (78, true)), (244, (96, false)), (33, (97, true)), (149, (31, false)), (6, (32, true)), (144, (71, false)), (35, (69, true)), (232, (81, false)), (25, (83, true))], 255)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass18 : prefixOK db18 steps18 = true := by decide +kernel

private def db19 : List Clause := extend db18 steps18

private def steps19 : List Step := [
  ([(115, false), (84, true), (14, true)], [(95, (13, false)), (38, (12, true)), (88, (39, false)), (91, (42, false)), (257, (85, false)), (23, (86, true)), (174, (44, false)), (0, (43, true)), (65, (7, false)), (292, (54, true)), (67, (6, false)), (31, (8, true)), (63, (41, false)), (32, (40, true)), (170, (127, false))], 293),
  ([(36, false), (64, true), (99, true), (125, true), (79, true)], [(157, (63, false)), (18, (65, true)), (163, (123, false)), (4, (124, true)), (225, (68, false)), (230, (67, false)), (17, (66, true)), (226, (78, false)), (19, (80, true)), (249, (101, false)), (29, (100, true))], 278),
  ([(34, true), (9, true), (125, true), (98, true), (82, true), (99, true), (79, true), (51, true), (37, true)], [(367, (52, true)), (110, (19, false)), (131, (25, false)), (194, (64, false)), (197, (70, false)), (369, (75, false)), (371, (36, false)), (16, (38, true)), (129, (26, false)), (12, (24, true)), (124, (30, false)), (162, (77, false)), (40, (76, true)), (146, (31, false)), (6, (32, true)), (144, (71, false)), (35, (69, true)), (232, (81, false)), (25, (83, true)), (114, (20, false)), (36, (18, true)), (106, (33, false)), (8, (35, true)), (153, (89, false)), (156, (101, false)), (29, (100, true)), (239, (88, false)), (28, (87, true)), (265, (123, false)), (4, (124, true))], 278),
  ([(111, false), (125, true), (98, true), (82, true), (79, true), (99, true), (51, true)], [(286, (114, false)), (289, (120, false)), (293, (127, true)), (122, (22, false)), (362, (117, true)), (85, (9, false)), (118, (21, false)), (26, (23, true)), (117, (92, false)), (259, (84, false)), (363, (14, false)), (369, (75, false)), (370, (115, false)), (10, (116, true)), (243, (77, false)), (40, (76, true)), (146, (31, false)), (161, (37, false)), (372, (34, true)), (107, (19, false)), (155, (100, false)), (29, (101, true)), (249, (80, false)), (19, (78, true)), (226, (66, false)), (255, (83, false)), (25, (81, true)), (112, (18, false)), (36, (20, true)), (111, (53, false)), (24, (52, true)), (131, (25, false)), (194, (64, false)), (197, (70, false)), (232, (69, false)), (35, (71, true)), (144, (32, false)), (6, (30, true)), (124, (24, false)), (12, (26, true)), (129, (38, false)), (16, (36, true)), (157, (63, false)), (18, (65, true)), (163, (123, false)), (4, (124, true)), (225, (68, false)), (17, (67, true))], 230)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass19 : prefixOK db19 steps19 = true := by decide +kernel

private def db20 : List Clause := extend db19 steps19

private def steps20 : List Step := [
  ([(34, false), (24, true), (125, true), (75, true), (82, true), (31, true), (79, true), (99, true), (51, true)], [(107, (19, false)), (152, (88, false)), (155, (100, false)), (29, (101, true)), (249, (80, false)), (19, (78, true)), (226, (66, false)), (235, (72, false)), (255, (83, false)), (25, (81, true)), (112, (18, false)), (36, (20, true)), (111, (53, false)), (24, (52, true)), (131, (25, false)), (12, (26, true)), (129, (38, false)), (194, (64, false)), (326, (108, true)), (262, (87, false)), (28, (89, true)), (240, (77, false)), (40, (76, true)), (161, (37, false)), (16, (36, true)), (157, (63, false)), (18, (65, true)), (163, (123, false)), (4, (124, true)), (225, (68, false)), (17, (67, true))], 230),
  ([(120, false), (119, true), (94, true)], [(268, (90, false)), (274, (93, false)), (30, (95, true)), (219, (62, false)), (293, (127, true)), (122, (22, false)), (344, (60, false)), (42, (61, true)), (215, (91, false)), (27, (92, true)), (117, (23, false)), (26, (21, true)), (118, (117, false)), (34, (118, true))], 221),
  ([(20, false), (75, true), (111, true), (51, true), (125, true), (99, true), (79, true), (24, true), (31, true)], [(108, (35, false)), (111, (53, false)), (24, (52, true)), (131, (25, false)), (12, (26, true)), (129, (38, false)), (137, (28, false)), (194, (64, false)), (292, (54, true)), (67, (6, false)), (202, (102, false)), (205, (105, false)), (293, (127, true)), (122, (22, false)), (170, (40, false)), (350, (10, false)), (371, (36, false)), (16, (37, true)), (161, (76, false)), (40, (77, true)), (164, (124, false)), (4, (123, true)), (240, (89, false)), (243, (116, false)), (265, (87, false)), (28, (88, true)), (152, (34, false)), (8, (33, true)), (133, (27, false)), (41, (29, true)), (141, (110, false)), (263, (109, false)), (9, (108, true)), (82, (9, false)), (39, (11, true)), (81, (107, false)), (2, (106, true)), (87, (119, false)), (284, (112, false)), (20, (113, true)), (282, (104, false)), (37, (103, true)), (272, (94, false)), (291, (122, false)), (375, (120, false)), (11, (121, true)), (98, (13, false)), (269, (91, false)), (357, (118, false)), (34, (117, true)), (118, (21, false)), (26, (23, true)), (117, (92, false)), (27, (90, true)), (166, (39, false)), (32, (41, true)), (63, (8, false)), (31, (7, true)), (65, (43, false)), (90, (14, false)), (38, (12, true)), (91, (42, false)), (0, (44, true)), (94, (114, false)), (10, (115, true)), (174, (86, false)), (257, (85, false)), (23, (84, true))], 259),
  ([(52, false), (75, true), (99, true), (125, true), (79, true), (20, true), (34, true), (24, true), (31, true)], [(110, (19, false)), (36, (18, true)), (106, (33, false)), (8, (35, true)), (112, (81, false)), (131, (25, false)), (12, (26, true)), (126, (32, false)), (6, (30, true)), (142, (69, false)), (156, (101, false)), (29, (100, true)), (197, (70, false)), (35, (71, true)), (234, (83, false)), (25, (82, true))], 254)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass20 : prefixOK db20 steps20 = true := by decide +kernel

private def db21 : List Clause := extend db20 steps20

private def steps21 : List Step := [
  ([(30, false), (125, true), (99, true), (79, true), (82, true), (98, true), (51, true)], [(124, (24, false)), (145, (75, false)), (148, (96, false)), (33, (97, true)), (149, (31, false)), (373, (111, false)), (374, (34, false)), (376, (20, false)), (377, (52, false)), (24, (53, true)), (132, (26, false)), (12, (25, true)), (128, (37, false)), (138, (29, false)), (177, (47, false)), (186, (50, false)), (195, (65, false)), (356, (9, true)), (82, (108, false)), (337, (89, false)), (338, (123, false)), (4, (124, true)), (266, (88, false)), (28, (87, true)), (151, (33, false)), (8, (35, true)), (156, (101, false)), (29, (100, true))], 278),
  ([(116, false), (120, true), (117, true), (43, true), (111, true)], [(258, (86, false)), (288, (113, false)), (20, (112, true)), (290, (121, false)), (11, (122, true)), (270, (92, false)), (292, (54, true)), (49, (0, false)), (344, (60, false)), (359, (119, false)), (34, (118, true)), (221, (61, false)), (42, (62, true)), (57, (5, false)), (260, (85, false)), (23, (84, true)), (58, (3, false)), (22, (4, true)), (44, (1, false)), (13, (2, true)), (48, (44, false)), (0, (42, true))], 172),
  ([(120, true), (14, true), (111, true), (117, true), (114, true)], [(292, (54, true)), (49, (0, false)), (293, (127, true)), (122, (22, false)), (170, (40, false)), (344, (60, false)), (360, (43, false)), (379, (116, false)), (10, (115, true)), (95, (13, false)), (38, (12, true)), (88, (39, false)), (32, (41, true)), (91, (42, false)), (0, (44, true)), (48, (2, false)), (13, (1, true)), (44, (4, false)), (168, (92, false)), (174, (86, false)), (257, (85, false)), (23, (84, true)), (58, (3, false)), (22, (5, true)), (57, (62, false)), (42, (61, true)), (215, (91, false)), (27, (90, true)), (115, (21, false)), (26, (23, true)), (120, (119, false)), (34, (118, true))], 221),
  ([(14, true), (114, true), (111, true), (117, true)], [(292, (54, true)), (49, (0, false)), (199, (57, false)), (202, (102, false)), (344, (60, false)), (360, (43, false)), (380, (120, true)), (97, (12, false)), (38, (13, true)), (95, (115, false)), (10, (116, true)), (258, (86, false)), (274, (93, false)), (288, (113, false)), (20, (112, true)), (281, (103, false)), (37, (104, true)), (273, (95, false)), (30, (94, true)), (212, (58, false)), (3, (59, true)), (54, (5, false)), (218, (61, false)), (42, (62, true)), (222, (119, false)), (34, (118, true)), (260, (85, false)), (23, (84, true)), (58, (3, false)), (22, (4, true)), (44, (1, false)), (13, (2, true)), (48, (44, false)), (0, (42, true))], 172)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass21 : prefixOK db21 steps21 = true := by decide +kernel

private def db22 : List Clause := extend db21 steps21

private def steps22 : List Step := [
  ([(119, true), (13, true), (122, true), (117, true), (94, true)], [(34, (118, true)), (221, (61, false)), (260, (85, false)), (292, (54, true)), (49, (0, false)), (67, (6, false)), (293, (127, true)), (170, (40, false)), (344, (60, false)), (42, (62, true)), (57, (5, false)), (216, (92, false)), (219, (95, false)), (30, (93, true)), (274, (120, false)), (11, (121, true)), (269, (91, false)), (27, (90, true)), (166, (39, false)), (32, (41, true)), (63, (8, false)), (31, (7, true)), (65, (43, false)), (90, (14, false)), (38, (12, true)), (91, (42, false)), (0, (44, true)), (48, (2, false)), (13, (1, true)), (44, (4, false)), (22, (3, true)), (58, (84, false)), (23, (86, true))], 174),
  ([(114, true), (117, true), (111, true)], [(292, (54, true)), (49, (0, false)), (202, (102, false)), (344, (60, false)), (381, (14, true)), (93, (44, false)), (96, (116, false)), (10, (115, true)), (95, (13, false)), (99, (122, false)), (257, (85, false)), (287, (112, false)), (20, (113, true)), (282, (104, false)), (37, (103, true)), (272, (94, false)), (382, (119, true)), (222, (62, false)), (42, (61, true)), (56, (4, false)), (261, (86, false)), (23, (84, true)), (58, (3, false)), (22, (5, true)), (45, (2, false)), (13, (1, true)), (47, (43, false)), (0, (42, true))], 172),
  ([(52, true), (20, true), (79, true), (99, true), (82, true), (125, true), (98, true), (51, true)], [(24, (53, true)), (138, (29, false)), (177, (47, false)), (186, (50, false)), (195, (65, false)), (336, (34, false)), (356, (9, true)), (76, (96, false)), (33, (97, true)), (82, (108, false)), (85, (117, false)), (149, (31, false)), (337, (89, false)), (362, (111, false)), (378, (30, false)), (6, (32, true)), (147, (77, false)), (383, (114, true)), (241, (75, false)), (40, (76, true)), (239, (88, false)), (28, (87, true)), (151, (33, false)), (8, (35, true)), (156, (101, false)), (29, (100, true)), (265, (123, false)), (4, (124, true))], 278),
  ([(20, true), (125, true), (98, true), (99, true), (82, true), (79, true), (51, true)], [(292, (54, true)), (49, (0, false)), (202, (102, false)), (336, (34, false)), (344, (60, false)), (354, (10, false)), (373, (111, false)), (378, (30, false)), (384, (52, true)), (110, (19, false)), (36, (18, true)), (106, (33, false)), (8, (35, true)), (135, (29, false)), (137, (28, false)), (41, (27, true)), (139, (108, false)), (153, (89, false)), (156, (101, false)), (29, (100, true)), (278, (124, false)), (4, (123, true)), (265, (87, false)), (28, (88, true)), (239, (76, false)), (263, (109, false)), (9, (110, true)), (84, (11, false)), (39, (9, true)), (76, (96, false)), (33, (97, true)), (85, (117, false)), (149, (31, false)), (6, (32, true)), (147, (77, false)), (40, (75, true)), (241, (114, false)), (381, (14, true)), (93, (44, false)), (96, (116, false)), (10, (115, true)), (95, (13, false)), (99, (122, false)), (257, (85, false)), (287, (112, false)), (20, (113, true)), (282, (104, false)), (37, (103, true)), (272, (94, false)), (382, (119, true)), (222, (62, false)), (42, (61, true)), (56, (4, false)), (261, (86, false)), (23, (84, true)), (58, (3, false)), (22, (5, true)), (45, (2, false)), (13, (1, true)), (47, (43, false)), (0, (42, true))], 172)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass22 : prefixOK db22 steps22 = true := by decide +kernel

private def db23 : List Clause := extend db22 steps22

private def steps23 : List Step := [
  ([(125, true), (99, true), (82, true), (51, true), (98, true), (79, true)], [(378, (30, false)), (385, (20, true)), (111, (53, false)), (24, (52, true)), (114, (83, false)), (25, (81, true)), (197, (70, false)), (232, (69, false)), (35, (71, true)), (144, (32, false)), (6, (31, true)), (149, (97, false)), (33, (96, true))], 250),
  ([(11, false), (117, true), (111, true)], [(81, (107, false)), (87, (119, false)), (34, (118, true)), (221, (61, false)), (260, (85, false)), (292, (54, true)), (49, (0, false)), (67, (6, false)), (202, (102, false)), (205, (105, false)), (2, (106, true)), (284, (112, false)), (20, (113, true)), (282, (104, false)), (37, (103, true)), (272, (94, false)), (291, (122, false)), (293, (127, true)), (170, (40, false)), (344, (60, false)), (42, (62, true)), (57, (5, false)), (216, (92, false)), (219, (95, false)), (30, (93, true)), (274, (120, false)), (11, (121, true)), (98, (13, false)), (269, (91, false)), (27, (90, true)), (166, (39, false)), (32, (41, true)), (63, (8, false)), (31, (7, true)), (65, (43, false)), (90, (14, false)), (38, (12, true)), (91, (42, false)), (0, (44, true)), (48, (2, false)), (13, (1, true)), (44, (4, false)), (22, (3, true)), (58, (84, false)), (23, (86, true))], 174),
  ([(9, false), (75, true), (125, false), (82, true), (100, false), (51, true), (98, true), (79, true)], [(73, (72, false)), (76, (96, false)), (33, (97, true)), (82, (108, false)), (149, (31, false)), (165, (38, false)), (231, (68, false)), (330, (53, true)), (132, (26, false)), (177, (47, false)), (195, (65, false)), (333, (46, false)), (7, (45, true)), (178, (66, false)), (17, (67, true)), (224, (64, false)), (18, (63, true)), (157, (36, false)), (16, (37, true)), (128, (25, false)), (12, (24, true)), (124, (30, false)), (6, (32, true)), (147, (77, false)), (40, (76, true))], 161),
  ([(114, false), (125, false), (82, true), (100, false), (51, true), (98, true), (79, true)], [(94, (12, false)), (241, (75, false)), (286, (111, false)), (292, (54, true)), (202, (102, false)), (205, (105, false)), (293, (127, true)), (122, (22, false)), (170, (40, false)), (344, (60, false)), (350, (10, false)), (388, (9, false)), (39, (11, true)), (81, (107, false)), (2, (106, true)), (87, (119, false)), (284, (112, false)), (20, (113, true)), (282, (104, false)), (37, (103, true)), (272, (94, false)), (291, (122, false)), (375, (120, false)), (11, (121, true)), (98, (13, false)), (38, (14, true)), (90, (41, false)), (32, (39, true)), (166, (90, false)), (269, (91, false)), (27, (92, true)), (117, (23, false)), (26, (21, true)), (118, (117, false)), (34, (118, true)), (216, (62, false)), (42, (61, true))], 221)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass23 : prefixOK db23 steps23 = true := by decide +kernel

private def db24 : List Clause := extend db23 steps23

private def steps24 : List Step := [
  ([(75, true), (77, true), (125, false), (82, true), (100, false), (51, true), (110, true), (79, true)], [(40, (76, true)), (146, (31, false)), (161, (37, false)), (165, (38, false)), (16, (36, true)), (157, (63, false)), (231, (68, false)), (239, (88, false)), (267, (89, false)), (28, (87, true)), (262, (108, false)), (9, (109, true)), (191, (49, false)), (330, (53, true)), (177, (47, false)), (186, (50, false)), (5, (48, true)), (187, (72, false)), (195, (65, false)), (18, (64, true)), (224, (67, false)), (17, (66, true)), (178, (45, false)), (7, (46, true)), (182, (73, false)), (15, (74, true)), (226, (78, false)), (19, (80, true))], 237),
  ([(53, false), (64, true), (74, true), (68, true), (48, true)], [(177, (47, false)), (186, (50, false)), (5, (49, true)), (188, (73, false)), (15, (72, true)), (181, (45, false)), (7, (46, true)), (179, (67, false)), (17, (66, true)), (195, (65, false)), (18, (63, true))], 223),
  ([(75, false), (74, true), (98, true), (34, true), (51, true), (82, true), (68, true), (99, true), (110, true), (38, true)], [(145, (30, false)), (160, (36, false)), (16, (37, true)), (158, (64, false)), (238, (87, false)), (366, (108, true)), (139, (27, false)), (190, (48, false)), (391, (53, false)), (24, (52, true)), (110, (19, false)), (137, (28, false)), (41, (29, true)), (135, (35, false)), (8, (33, true)), (106, (18, false)), (36, (20, true)), (114, (83, false)), (25, (81, true)), (197, (70, false)), (232, (69, false)), (35, (71, true)), (144, (32, false)), (6, (31, true)), (149, (97, false)), (33, (96, true))], 250),
  ([(117, false), (99, true), (51, true), (79, true), (98, true), (82, true)], [(85, (9, false)), (118, (21, false)), (220, (60, false)), (259, (84, false)), (292, (54, true)), (103, (15, false)), (202, (102, false)), (205, (105, false)), (293, (127, true)), (122, (22, false)), (26, (23, true)), (102, (17, false)), (1, (16, true)), (71, (10, false)), (39, (11, true)), (75, (74, false)), (81, (107, false)), (2, (106, true)), (84, (110, false)), (117, (92, false)), (170, (40, false)), (284, (112, false)), (386, (125, true)), (165, (38, false)), (231, (68, false)), (279, (101, false)), (29, (100, true)), (155, (34, false)), (389, (114, false)), (392, (75, false)), (390, (77, true)), (243, (116, false)), (10, (115, true)), (370, (14, true)), (90, (41, false)), (32, (39, true)), (99, (122, false)), (166, (90, false)), (27, (91, true)), (215, (61, false)), (42, (62, true)), (219, (95, false)), (269, (121, false)), (11, (120, true)), (274, (93, false)), (30, (94, true)), (272, (103, false)), (37, (104, true)), (282, (113, false)), (20, (111, true))], 289)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass24 : prefixOK db24 steps24 = true := by decide +kernel

private def db25 : List Clause := extend db24 steps24

private def steps25 : List Step := [
  ([(99, true), (82, true), (79, true), (98, true), (51, true)], [(292, (54, true)), (49, (0, false)), (202, (102, false)), (344, (60, false)), (386, (125, true)), (279, (101, false)), (29, (100, true)), (389, (114, false)), (393, (117, false)), (362, (111, false)), (381, (14, true)), (93, (44, false)), (96, (116, false)), (10, (115, true)), (95, (13, false)), (99, (122, false)), (257, (85, false)), (287, (112, false)), (20, (113, true)), (282, (104, false)), (37, (103, true)), (272, (94, false)), (382, (119, true)), (222, (62, false)), (42, (61, true)), (56, (4, false)), (261, (86, false)), (23, (84, true)), (58, (3, false)), (22, (5, true)), (45, (2, false)), (13, (1, true)), (47, (43, false)), (0, (42, true))], 172),
  ([(117, false), (111, true)], [(85, (9, false)), (118, (21, false)), (259, (84, false)), (292, (54, true)), (67, (6, false)), (103, (15, false)), (202, (102, false)), (205, (105, false)), (293, (127, true)), (122, (22, false)), (26, (23, true)), (102, (17, false)), (1, (16, true)), (71, (10, false)), (39, (11, true)), (81, (107, false)), (2, (106, true)), (87, (119, false)), (117, (92, false)), (170, (40, false)), (284, (112, false)), (20, (113, true)), (282, (104, false)), (37, (103, true)), (272, (94, false)), (288, (116, false)), (291, (122, false)), (375, (120, false)), (11, (121, true)), (98, (13, false)), (269, (91, false)), (27, (90, true)), (166, (39, false)), (32, (41, true)), (63, (8, false)), (31, (7, true)), (65, (43, false)), (90, (14, false)), (38, (12, true)), (91, (42, false)), (0, (44, true)), (94, (114, false)), (10, (115, true)), (174, (86, false)), (23, (85, true))], 257),
  ([(111, true), (123, true), (68, true), (98, true), (79, true), (82, true)], [(350, (10, false)), (395, (117, false)), (383, (114, true)), (241, (75, false)), (387, (11, false)), (39, (9, true)), (73, (72, false)), (76, (96, false)), (33, (97, true)), (82, (108, false)), (149, (31, false)), (332, (53, true)), (132, (26, false)), (177, (47, false)), (195, (65, false)), (333, (46, false)), (7, (45, true)), (178, (66, false)), (17, (67, true)), (224, (64, false)), (18, (63, true)), (157, (36, false)), (230, (124, false)), (4, (125, true)), (165, (38, false)), (16, (37, true)), (128, (25, false)), (12, (24, true)), (124, (30, false)), (6, (32, true)), (147, (77, false)), (40, (76, true))], 161),
  ([(53, false), (88, true), (33, true), (110, true), (68, true), (79, true), (45, true)], [(138, (29, false)), (177, (47, false)), (7, (46, true)), (179, (67, false)), (17, (66, true)), (182, (73, false)), (186, (50, false)), (226, (78, false)), (19, (80, true)), (237, (74, false)), (15, (72, true)), (187, (48, false)), (5, (49, true)), (191, (109, false)), (9, (108, true)), (139, (27, false)), (41, (28, true)), (134, (34, false)), (8, (35, true)), (153, (89, false)), (28, (87, true))], 262)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass25 : prefixOK db25 steps25 = true := by decide +kernel

private def db26 : List Clause := extend db25 steps25

private def steps26 : List Step := [
  ([(124, false), (77, true), (71, true), (51, true), (33, true), (110, true), (68, true), (79, true)], [(164, (37, false)), (230, (67, false)), (17, (66, true)), (178, (45, false)), (223, (63, false)), (266, (88, false)), (397, (53, false)), (24, (52, true)), (131, (25, false)), (194, (64, false)), (18, (65, true)), (159, (38, false)), (16, (36, true)), (127, (24, false)), (12, (26, true)), (126, (32, false)), (160, (75, false)), (40, (76, true)), (146, (31, false)), (6, (30, true)), (142, (69, false)), (35, (70, true))], 197),
  ([(88, false), (52, false), (20, true), (110, true)], [(110, (19, false)), (36, (18, true)), (106, (33, false)), (137, (28, false)), (152, (34, false)), (8, (35, true)), (135, (29, false)), (41, (27, true)), (139, (108, false)), (9, (109, true))], 263),
  ([(52, false), (38, true), (71, true), (77, true), (89, true), (20, true), (110, true)], [(131, (25, false)), (197, (70, false)), (35, (69, true)), (142, (30, false)), (399, (88, false)), (28, (87, true)), (238, (75, false)), (40, (76, true)), (146, (31, false)), (6, (32, true)), (126, (26, false)), (12, (24, true)), (127, (36, false)), (16, (37, true))], 161),
  ([(88, false), (74, true), (68, true), (53, false), (38, true), (110, true), (77, true)], [(177, (47, false)), (186, (50, false)), (195, (65, false)), (239, (76, false)), (40, (75, true)), (160, (36, false)), (16, (37, true)), (158, (64, false)), (18, (63, true)), (223, (66, false)), (17, (67, true)), (179, (46, false)), (7, (45, true)), (181, (72, false)), (15, (73, true)), (188, (49, false)), (5, (48, true)), (190, (108, false)), (9, (109, true))], 263)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass26 : prefixOK db26 steps26 = true := by decide +kernel

private def db27 : List Clause := extend db26 steps26

private def steps27 : List Step := [
  ([(82, true), (79, true), (51, true), (98, true)], [(293, (127, true)), (122, (22, false)), (354, (10, false)), (394, (99, true)), (154, (33, false)), (247, (78, false)), (19, (80, true)), (228, (68, false)), (237, (74, false)), (253, (81, false)), (25, (83, true)), (114, (20, false)), (234, (71, false)), (277, (123, false)), (396, (111, true)), (286, (114, false)), (289, (120, false)), (362, (117, true)), (85, (9, false)), (39, (11, true)), (84, (110, false)), (118, (21, false)), (26, (23, true)), (117, (92, false)), (259, (84, false)), (363, (14, false)), (370, (115, false)), (10, (116, true)), (243, (77, false)), (398, (124, false)), (4, (125, true)), (165, (38, false)), (267, (89, false)), (400, (52, false)), (24, (53, true)), (177, (47, false)), (186, (50, false)), (195, (65, false)), (401, (88, false)), (28, (87, true)), (238, (75, false)), (40, (76, true)), (161, (37, false)), (16, (36, true)), (157, (63, false)), (18, (64, true)), (224, (67, false)), (17, (66, true)), (178, (45, false)), (7, (46, true)), (182, (73, false)), (15, (72, true)), (187, (48, false)), (5, (49, true)), (191, (109, false)), (9, (108, true))], 262),
  ([(117, false), (116, true)], [(118, (21, false)), (259, (84, false)), (292, (54, true)), (67, (6, false)), (293, (127, true)), (122, (22, false)), (26, (23, true)), (117, (92, false)), (170, (40, false)), (395, (111, true)), (286, (114, false)), (10, (115, true)), (95, (13, false)), (257, (85, false)), (23, (86, true)), (174, (44, false)), (289, (120, false)), (363, (14, false)), (38, (12, true)), (88, (39, false)), (32, (41, true)), (63, (8, false)), (31, (7, true)), (65, (43, false)), (0, (42, true))], 91),
  ([(117, true), (11, false)], [(81, (107, false)), (87, (119, false)), (34, (118, true)), (221, (61, false)), (260, (85, false)), (292, (54, true)), (67, (6, false)), (202, (102, false)), (205, (105, false)), (2, (106, true)), (284, (112, false)), (293, (127, true)), (170, (40, false)), (344, (60, false)), (42, (62, true)), (57, (5, false)), (216, (92, false)), (219, (95, false)), (361, (44, false)), (362, (111, false)), (20, (113, true)), (282, (104, false)), (37, (103, true)), (272, (94, false)), (30, (93, true)), (274, (120, false)), (291, (122, false)), (11, (121, true)), (98, (13, false)), (269, (91, false)), (27, (90, true)), (166, (39, false)), (32, (41, true)), (63, (8, false)), (31, (7, true)), (65, (43, false)), (0, (42, true)), (90, (14, false)), (38, (12, true))], 91),
  ([(75, false), (88, true), (68, true), (77, true), (33, true), (110, true), (79, true), (123, true), (51, true)], [(160, (36, false)), (238, (87, false)), (28, (89, true)), (153, (35, false)), (8, (34, true)), (134, (28, false)), (267, (125, false)), (4, (124, true)), (164, (37, false)), (16, (38, true)), (159, (65, false)), (230, (67, false)), (17, (66, true)), (178, (45, false)), (223, (63, false)), (18, (64, true)), (194, (52, false)), (24, (53, true)), (138, (29, false)), (41, (27, true)), (139, (108, false)), (9, (109, true)), (177, (47, false)), (7, (46, true)), (182, (73, false)), (186, (50, false)), (191, (49, false)), (5, (48, true)), (187, (72, false)), (15, (74, true)), (226, (78, false)), (19, (80, true))], 237)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass27 : prefixOK db27 steps27 = true := by decide +kernel

private def db28 : List Clause := extend db27 steps27

private def steps28 : List Step := [
  ([(88, true), (33, true), (51, true), (110, true), (68, true), (79, true), (123, true), (77, true), (30, true)], [(405, (75, false)), (40, (76, true)), (146, (31, false)), (6, (32, true)), (126, (26, false)), (144, (71, false)), (161, (37, false)), (398, (124, false)), (4, (125, true)), (165, (38, false)), (16, (36, true)), (127, (24, false)), (12, (25, true)), (131, (52, false)), (24, (53, true)), (138, (29, false)), (157, (63, false)), (177, (47, false)), (186, (50, false)), (195, (65, false)), (18, (64, true)), (224, (67, false)), (17, (66, true)), (178, (45, false)), (7, (46, true)), (182, (73, false)), (226, (78, false)), (19, (80, true)), (237, (74, false)), (15, (72, true)), (187, (48, false)), (5, (49, true)), (191, (109, false)), (9, (108, true)), (139, (27, false)), (41, (28, true)), (134, (34, false)), (8, (35, true)), (153, (89, false)), (28, (87, true))], 262),
  ([(79, true), (98, true), (51, true)], [(293, (127, true)), (122, (22, false)), (354, (10, false)), (402, (82, true)), (251, (97, false)), (33, (96, true)), (76, (9, false)), (39, (11, true)), (75, (74, false)), (84, (110, false)), (148, (30, false)), (244, (78, false)), (19, (80, true)), (228, (68, false)), (249, (101, false)), (254, (100, false)), (29, (99, true)), (154, (33, false)), (277, (123, false)), (404, (117, true)), (118, (21, false)), (26, (23, true)), (117, (92, false)), (259, (84, false)), (395, (111, true)), (286, (114, false)), (289, (120, false)), (363, (14, false)), (370, (115, false)), (10, (116, true)), (243, (77, false)), (406, (88, true)), (152, (34, false)), (8, (35, true)), (135, (29, false)), (239, (76, false)), (40, (75, true)), (160, (36, false)), (263, (109, false)), (9, (108, true)), (139, (27, false)), (41, (28, true)), (137, (52, false)), (24, (53, true)), (177, (47, false)), (186, (50, false)), (190, (48, false)), (5, (49, true)), (188, (73, false)), (15, (72, true)), (181, (45, false)), (7, (46, true)), (179, (67, false)), (17, (66, true)), (195, (65, false)), (223, (63, false)), (18, (64, true)), (158, (37, false)), (16, (38, true)), (165, (125, false)), (4, (124, true))], 266),
  ([(88, false), (123, true), (100, true), (52, false), (110, true)], [(137, (28, false)), (152, (34, false)), (263, (109, false)), (9, (108, true)), (139, (27, false)), (41, (29, true)), (135, (35, false)), (8, (33, true)), (154, (99, false)), (29, (101, true)), (266, (124, false)), (4, (125, true))], 279),
  ([(76, false), (25, true), (38, true), (30, true)], [(146, (31, false)), (6, (32, true)), (126, (26, false)), (12, (24, true)), (127, (36, false)), (16, (37, true))], 161)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass28 : prefixOK db28 steps28 = true := by decide +kernel

private def db29 : List Clause := extend db28 steps28

private def steps29 : List Step := [
  ([(52, false), (77, true), (30, true), (100, true), (110, true), (67, true), (45, true)], [(131, (25, false)), (176, (46, false)), (7, (47, true)), (180, (68, false)), (17, (66, true)), (194, (64, false)), (223, (63, false)), (18, (65, true)), (159, (38, false)), (229, (123, false)), (408, (88, false)), (409, (76, false)), (40, (75, true)), (160, (36, false)), (16, (37, true)), (164, (124, false)), (4, (125, true)), (238, (87, false)), (28, (89, true))], 267),
  ([(89, false), (9, true), (52, true), (48, true), (34, true)], [(153, (35, false)), (8, (33, true)), (106, (18, false)), (154, (99, false)), (240, (77, false)), (267, (125, false)), (292, (54, true)), (49, (0, false)), (103, (15, false)), (293, (127, true)), (122, (22, false)), (170, (40, false)), (344, (60, false)), (353, (11, false)), (39, (10, true)), (71, (16, false)), (1, (17, true)), (86, (118, false)), (102, (23, false)), (26, (21, true)), (115, (90, false)), (118, (117, false)), (34, (119, true)), (222, (62, false)), (42, (61, true)), (56, (4, false)), (215, (91, false)), (27, (92, true)), (168, (41, false)), (32, (39, true)), (88, (12, false)), (261, (86, false)), (270, (122, false)), (350, (111, true)), (286, (114, false)), (289, (120, false)), (11, (121, true)), (98, (13, false)), (38, (14, true)), (93, (44, false)), (96, (116, false)), (10, (115, true)), (257, (85, false)), (23, (84, true)), (58, (3, false)), (22, (5, true)), (45, (2, false)), (13, (1, true)), (47, (43, false)), (0, (42, true))], 172),
  ([(125, true), (34, true), (9, true), (52, true), (48, true), (100, true), (124, true)], [(4, (123, true)), (277, (99, false)), (29, (101, true)), (156, (35, false)), (8, (33, true)), (106, (18, false)), (292, (54, true)), (67, (6, false)), (202, (102, false)), (205, (105, false)), (293, (127, true)), (170, (40, false)), (344, (60, false)), (354, (10, false)), (39, (11, true)), (81, (107, false)), (2, (106, true)), (87, (119, false)), (284, (112, false)), (353, (77, true)), (243, (116, false)), (403, (117, false)), (34, (118, true)), (221, (61, false)), (42, (62, true)), (57, (5, false)), (216, (92, false)), (219, (95, false)), (260, (85, false)), (361, (44, false)), (362, (111, false)), (20, (113, true)), (282, (104, false)), (37, (103, true)), (272, (94, false)), (30, (93, true)), (274, (120, false)), (291, (122, false)), (11, (121, true)), (98, (13, false)), (269, (91, false)), (27, (90, true)), (166, (39, false)), (32, (41, true)), (63, (8, false)), (31, (7, true)), (65, (43, false)), (0, (42, true)), (90, (14, false)), (38, (12, true))], 91),
  ([(98, true), (51, true)], [(293, (127, true)), (122, (22, false)), (354, (10, false)), (407, (79, true)), (227, (67, false)), (236, (73, false)), (245, (97, false)), (33, (96, true)), (76, (9, false)), (39, (11, true)), (75, (74, false)), (15, (72, true)), (84, (110, false)), (148, (30, false)), (181, (45, false)), (187, (48, false)), (248, (100, false)), (404, (117, true)), (118, (21, false)), (26, (23, true)), (117, (92, false)), (259, (84, false)), (395, (111, true)), (286, (114, false)), (289, (120, false)), (363, (14, false)), (370, (115, false)), (10, (116, true)), (243, (77, false)), (410, (52, false)), (24, (53, true)), (138, (29, false)), (186, (50, false)), (5, (49, true)), (191, (109, false)), (9, (108, true)), (139, (27, false)), (41, (28, true)), (134, (34, false)), (195, (65, false)), (262, (87, false)), (411, (89, false)), (28, (88, true)), (239, (76, false)), (40, (75, true)), (160, (36, false)), (266, (124, false)), (412, (125, true)), (165, (38, false)), (16, (37, true)), (158, (64, false)), (18, (63, true)), (223, (66, false)), (17, (68, true))], 231)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass29 : prefixOK db29 steps29 = true := by decide +kernel

private def db30 : List Clause := extend db29 steps29

private def steps30 : List Step := [
  ([(98, false)], [(78, (11, false)), (292, (54, true)), (49, (0, false)), (202, (102, false)), (344, (60, false)), (354, (10, false)), (39, (9, true)), (73, (72, false)), (82, (108, false)), (85, (117, false)), (323, (75, true)), (241, (114, false)), (362, (111, false)), (381, (14, true)), (93, (44, false)), (96, (116, false)), (10, (115, true)), (95, (13, false)), (99, (122, false)), (257, (85, false)), (287, (112, false)), (20, (113, true)), (282, (104, false)), (37, (103, true)), (272, (94, false)), (382, (119, true)), (222, (62, false)), (42, (61, true)), (56, (4, false)), (261, (86, false)), (23, (84, true)), (58, (3, false)), (22, (5, true)), (45, (2, false)), (13, (1, true)), (47, (43, false)), (0, (42, true))], 172),
  ([(9, false)], [(73, (72, false)), (76, (96, false)), (82, (108, false)), (85, (117, false)), (362, (111, false)), (383, (114, true)), (241, (75, false)), (323, (98, false)), (33, (97, true)), (149, (31, false)), (245, (79, false)), (251, (82, false)), (332, (53, true)), (111, (20, false)), (132, (26, false)), (138, (29, false)), (177, (47, false)), (195, (65, false)), (334, (37, false)), (339, (78, false)), (19, (80, true)), (228, (68, false)), (237, (74, false)), (15, (73, true)), (182, (46, false)), (7, (45, true)), (178, (66, false)), (17, (67, true)), (224, (64, false)), (18, (63, true)), (157, (36, false)), (16, (38, true)), (162, (77, false)), (40, (76, true)), (165, (125, false)), (230, (124, false)), (4, (123, true)), (239, (88, false)), (249, (101, false)), (265, (87, false)), (28, (89, true)), (153, (35, false)), (264, (110, false)), (9, (109, true)), (140, (28, false)), (41, (27, true)), (133, (33, false)), (8, (34, true)), (155, (100, false)), (29, (99, true))], 277),
  ([(76, false), (101, true), (89, true)], [(146, (31, false)), (239, (88, false)), (28, (87, true)), (151, (33, false)), (262, (108, false)), (354, (10, false)), (414, (98, false)), (413, (51, true)), (109, (18, false)), (136, (27, false)), (196, (69, false)), (415, (9, false)), (39, (11, true)), (84, (110, false)), (9, (109, true)), (140, (28, false)), (41, (29, true)), (135, (35, false)), (8, (34, true)), (107, (19, false)), (36, (20, true)), (114, (83, false)), (155, (100, false)), (29, (99, true)), (253, (81, false)), (25, (82, true)), (233, (70, false)), (35, (71, true)), (144, (32, false)), (6, (30, true)), (148, (96, false)), (33, (97, true))], 251),
  ([(125, false)], [(165, (38, false)), (267, (89, false)), (279, (101, false)), (293, (127, true)), (122, (22, false)), (354, (10, false)), (414, (98, false)), (413, (51, true)), (109, (18, false)), (130, (24, false)), (196, (69, false)), (415, (9, false)), (39, (11, true)), (404, (117, true)), (118, (21, false)), (26, (23, true)), (117, (92, false)), (259, (84, false)), (395, (111, true)), (286, (114, false)), (289, (120, false)), (363, (14, false)), (370, (115, false)), (10, (116, true)), (243, (77, false)), (416, (76, false)), (40, (75, true)), (145, (30, false)), (160, (36, false)), (16, (37, true)), (128, (25, false)), (12, (26, true)), (126, (32, false)), (6, (31, true)), (143, (70, false)), (35, (71, true)), (149, (97, false)), (33, (96, true)), (234, (83, false)), (238, (87, false)), (28, (88, true)), (152, (34, false)), (250, (81, false)), (25, (82, true)), (113, (19, false)), (36, (20, true)), (108, (35, false)), (8, (33, true)), (154, (99, false)), (29, (100, true))], 254)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass30 : prefixOK db30 steps30 = true := by decide +kernel

private def db31 : List Clause := extend db30 steps30

private def steps31 : List Step := [
  ([(88, false), (100, true)], [(239, (76, false)), (266, (124, false)), (293, (127, true)), (122, (22, false)), (354, (10, false)), (414, (98, false)), (413, (51, true)), (109, (18, false)), (130, (24, false)), (175, (45, false)), (184, (48, false)), (415, (9, false)), (39, (11, true)), (404, (117, true)), (118, (21, false)), (26, (23, true)), (117, (92, false)), (259, (84, false)), (395, (111, true)), (286, (114, false)), (289, (120, false)), (363, (14, false)), (370, (115, false)), (10, (116, true)), (243, (77, false)), (40, (75, true)), (145, (30, false)), (417, (125, false)), (4, (123, true)), (229, (66, false)), (277, (99, false)), (29, (101, true)), (249, (80, false)), (353, (52, true)), (131, (25, false)), (12, (26, true)), (126, (32, false)), (6, (31, true)), (149, (97, false)), (33, (96, true)), (176, (46, false)), (7, (47, true)), (180, (68, false)), (17, (67, true)), (227, (79, false)), (19, (78, true))], 244),
  ([(99, true), (30, true), (100, true)], [(29, (101, true)), (249, (80, false)), (279, (125, false)), (293, (127, true)), (122, (22, false)), (354, (10, false)), (414, (98, false)), (413, (51, true)), (109, (18, false)), (130, (24, false)), (175, (45, false)), (184, (48, false)), (415, (9, false)), (39, (11, true)), (404, (117, true)), (118, (21, false)), (26, (23, true)), (117, (92, false)), (259, (84, false)), (395, (111, true)), (286, (114, false)), (289, (120, false)), (363, (14, false)), (370, (115, false)), (10, (116, true)), (243, (77, false)), (353, (52, true)), (131, (25, false)), (12, (26, true)), (126, (32, false)), (6, (31, true)), (129, (38, false)), (146, (76, false)), (40, (75, true)), (149, (97, false)), (33, (96, true)), (160, (36, false)), (16, (37, true)), (164, (124, false)), (4, (123, true)), (176, (46, false)), (7, (47, true)), (180, (68, false)), (229, (66, false)), (17, (67, true)), (227, (79, false)), (19, (78, true))], 244),
  ([(35, false), (88, true)], [(135, (29, false)), (153, (89, false)), (28, (87, true)), (156, (101, false)), (262, (108, false)), (265, (123, false)), (354, (10, false)), (414, (98, false)), (413, (51, true)), (136, (27, false)), (41, (28, true)), (140, (109, false)), (9, (110, true)), (84, (11, false)), (39, (9, true)), (73, (72, false)), (76, (96, false)), (33, (97, true)), (175, (45, false)), (184, (48, false)), (192, (50, false)), (5, (49, true)), (188, (73, false)), (15, (74, true)), (183, (47, false)), (7, (46, true)), (179, (67, false)), (237, (80, false)), (245, (79, false)), (19, (78, true)), (226, (66, false)), (17, (68, true)), (231, (125, false)), (4, (124, true)), (247, (99, false)), (29, (100, true))], 278),
  ([(100, true), (34, true)], [(293, (127, true)), (122, (22, false)), (354, (10, false)), (414, (98, false)), (413, (51, true)), (109, (18, false)), (130, (24, false)), (175, (45, false)), (184, (48, false)), (415, (9, false)), (39, (11, true)), (404, (117, true)), (118, (21, false)), (26, (23, true)), (117, (92, false)), (259, (84, false)), (395, (111, true)), (286, (114, false)), (289, (120, false)), (363, (14, false)), (370, (115, false)), (10, (116, true)), (243, (77, false)), (417, (125, false)), (418, (88, false)), (420, (35, false)), (8, (33, true)), (154, (99, false)), (29, (101, true)), (249, (80, false)), (353, (52, true)), (131, (25, false)), (12, (26, true)), (129, (38, false)), (176, (46, false)), (7, (47, true)), (180, (68, false)), (419, (30, true)), (145, (75, false)), (40, (76, true)), (148, (96, false)), (33, (97, true)), (161, (37, false)), (16, (36, true)), (163, (123, false)), (4, (124, true)), (230, (67, false)), (17, (66, true)), (226, (78, false)), (19, (79, true))], 245)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass31 : prefixOK db31 steps31 = true := by decide +kernel

private def db32 : List Clause := extend db31 steps31

private def steps32 : List Step := [
  ([(100, false)], [(248, (79, false)), (254, (82, false)), (278, (124, false)), (293, (127, true)), (122, (22, false)), (354, (10, false)), (414, (98, false)), (402, (51, true)), (109, (18, false)), (130, (24, false)), (184, (48, false)), (415, (9, false)), (39, (11, true)), (404, (117, true)), (118, (21, false)), (26, (23, true)), (117, (92, false)), (259, (84, false)), (395, (111, true)), (286, (114, false)), (289, (120, false)), (363, (14, false)), (370, (115, false)), (10, (116, true)), (243, (77, false)), (417, (125, false)), (4, (123, true)), (163, (36, false)), (277, (99, false)), (353, (52, true)), (110, (19, false)), (36, (20, true)), (114, (83, false)), (25, (81, true)), (131, (25, false)), (12, (26, true)), (126, (32, false)), (129, (38, false)), (16, (37, true)), (161, (76, false)), (40, (75, true)), (145, (30, false)), (6, (31, true)), (149, (97, false)), (33, (96, true))], 250),
  ([(30, false)], [(145, (75, false)), (148, (96, false)), (293, (127, true)), (122, (22, false)), (354, (10, false)), (414, (98, false)), (33, (97, true)), (245, (79, false)), (251, (82, false)), (402, (51, true)), (109, (18, false)), (175, (45, false)), (193, (63, false)), (415, (9, false)), (39, (11, true)), (75, (74, false)), (404, (117, true)), (118, (21, false)), (26, (23, true)), (117, (92, false)), (259, (84, false)), (395, (111, true)), (286, (114, false)), (289, (120, false)), (363, (14, false)), (370, (115, false)), (10, (116, true)), (243, (77, false)), (40, (76, true)), (161, (37, false)), (417, (125, false)), (422, (100, false)), (421, (34, true)), (107, (19, false)), (36, (20, true)), (114, (83, false)), (25, (81, true)), (253, (99, false)), (29, (101, true)), (249, (80, false)), (19, (78, true)), (226, (66, false)), (235, (72, false)), (15, (73, true)), (182, (46, false)), (7, (47, true)), (180, (68, false)), (17, (67, true)), (224, (64, false)), (18, (65, true)), (159, (38, false)), (16, (36, true)), (163, (123, false)), (4, (124, true))], 230),
  ([], [(293, (127, true)), (122, (22, false)), (354, (10, false)), (414, (98, false)), (413, (51, true)), (109, (18, false)), (130, (24, false)), (196, (69, false)), (415, (9, false)), (39, (11, true)), (404, (117, true)), (118, (21, false)), (26, (23, true)), (117, (92, false)), (259, (84, false)), (395, (111, true)), (286, (114, false)), (289, (120, false)), (363, (14, false)), (370, (115, false)), (10, (116, true)), (243, (77, false)), (417, (125, false)), (422, (100, false)), (421, (34, true)), (107, (19, false)), (36, (20, true)), (114, (83, false)), (423, (30, false)), (419, (99, true)), (253, (81, false)), (25, (82, true)), (233, (70, false)), (35, (71, true)), (144, (32, false)), (6, (31, true)), (125, (25, false)), (12, (26, true)), (129, (38, false)), (146, (76, false)), (40, (75, true)), (160, (36, false)), (16, (37, true)), (164, (124, false)), (4, (123, true))], 277)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass32 : check db32 steps32 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27776

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27776 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 14), (0, 18), (1, 19), (1, 20), (1, 28), (2, 13), (2, 14), (2, 18), (3, 5), (3, 24), (3, 32), (3, 35), (3, 36), (3, 39), (4, 13), (4, 14), (4, 38), (4, 40), (5, 7), (5, 18), (6, 11), (6, 17), (6, 27), (7, 30), (7, 39), (7, 42), (8, 10), (8, 12), (8, 17), (9, 11), (9, 17), (9, 36), (10, 23), (10, 25), (10, 32), (11, 29), (11, 33), (12, 21), (12, 25), (12, 41), (13, 30), (13, 42), (14, 28), (15, 17), (15, 22), (15, 24), (16, 17), (16, 24), (16, 36), (17, 21), (17, 23), (18, 19), (18, 34), (18, 35), (18, 42), (19, 31), (20, 30), (20, 31), (20, 39), (21, 22), (22, 26), (22, 41), (23, 27), (24, 26), (25, 29), (25, 38), (26, 32), (26, 33), (27, 32), (27, 33), (28, 38), (28, 39), (29, 36), (29, 41), (30, 40), (31, 34), (31, 40), (33, 41), (34, 37), (35, 37), (37, 38), (37, 40)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27776.not_colorable [14, 5, 35, 19, 41, 16, 10, 15, 11, 36, 38, 40, 8, 0, 42, 24, 12, 22, 21, 26, 37, 18, 1, 28, 17, 27, 7, 30, 29, 33, 31, 2, 13, 32, 39, 23, 6, 34, 4, 3, 25, 9, 20] _ (18, 42) (by decide) PEqualNP.Outside.L_lib_27776.db0 (PEqualNP.Outside.L_lib_27776.steps0 ++ (PEqualNP.Outside.L_lib_27776.steps1 ++ (PEqualNP.Outside.L_lib_27776.steps2 ++ (PEqualNP.Outside.L_lib_27776.steps3 ++ (PEqualNP.Outside.L_lib_27776.steps4 ++ (PEqualNP.Outside.L_lib_27776.steps5 ++ (PEqualNP.Outside.L_lib_27776.steps6 ++ (PEqualNP.Outside.L_lib_27776.steps7 ++ (PEqualNP.Outside.L_lib_27776.steps8 ++ (PEqualNP.Outside.L_lib_27776.steps9 ++ (PEqualNP.Outside.L_lib_27776.steps10 ++ (PEqualNP.Outside.L_lib_27776.steps11 ++ (PEqualNP.Outside.L_lib_27776.steps12 ++ (PEqualNP.Outside.L_lib_27776.steps13 ++ (PEqualNP.Outside.L_lib_27776.steps14 ++ (PEqualNP.Outside.L_lib_27776.steps15 ++ (PEqualNP.Outside.L_lib_27776.steps16 ++ (PEqualNP.Outside.L_lib_27776.steps17 ++ (PEqualNP.Outside.L_lib_27776.steps18 ++ (PEqualNP.Outside.L_lib_27776.steps19 ++ (PEqualNP.Outside.L_lib_27776.steps20 ++ (PEqualNP.Outside.L_lib_27776.steps21 ++ (PEqualNP.Outside.L_lib_27776.steps22 ++ (PEqualNP.Outside.L_lib_27776.steps23 ++ (PEqualNP.Outside.L_lib_27776.steps24 ++ (PEqualNP.Outside.L_lib_27776.steps25 ++ (PEqualNP.Outside.L_lib_27776.steps26 ++ (PEqualNP.Outside.L_lib_27776.steps27 ++ (PEqualNP.Outside.L_lib_27776.steps28 ++ (PEqualNP.Outside.L_lib_27776.steps29 ++ (PEqualNP.Outside.L_lib_27776.steps30 ++ (PEqualNP.Outside.L_lib_27776.steps31 ++ PEqualNP.Outside.L_lib_27776.steps32)))))))))))))))))))))))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass0 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass1 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass2 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass3 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass4 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass5 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass6 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass7 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass8 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass9 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass10 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass11 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass12 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass13 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass14 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass15 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass16 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass17 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass18 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass19 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass20 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass21 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass22 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass23 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass24 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass25 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass26 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass27 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass28 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass29 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass30 ?_
  refine PEqualNP.Outside.L_lib_27776.append_checked _ _ _ PEqualNP.Outside.L_lib_27776.pass31 ?_
  exact PEqualNP.Outside.L_lib_27776.pass32
