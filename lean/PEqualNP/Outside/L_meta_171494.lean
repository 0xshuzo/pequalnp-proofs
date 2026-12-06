import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171494

private abbrev E (n : ℕ) := n.choose 2
private abbrev N (n : ℕ) := n + 2 * E n
private def rank (i j : ℕ) := j.choose 2 + i

private theorem bound {i j m : ℕ} (h : i < j) (hm : j < m) : rank i j < E m := by
  have hs : (j+1).choose 2 = j.choose 2 + j := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  have := Nat.choose_le_choose 2 hm
  change (j+1).choose 2 ≤ m.choose 2 at this
  unfold rank E
  omega

private theorem uniquePair {i j a b : ℕ} (h : i < j) (g : a < b)
    (eq : rank i j = rank a b) : i = a ∧ j = b := by
  have jb : j = b := by
    rcases lt_trichotomy j b with l | l | l
    · have := bound h l
      unfold rank E at *
      omega
    · exact l
    · have := bound g l
      unfold rank E at *
      omega
  subst b
  exact ⟨Nat.add_left_cancel eq, rfl⟩

private def ballast {n : ℕ} (e : Fin (E n)) : Fin (E (N n)) :=
  ⟨rank (n + 2*e.val) (n + 2*e.val + 1), bound (by omega) (by
    unfold N
    have := e.isLt
    omega)⟩

private theorem ballast_inj {n : ℕ} : Function.Injective (@ballast n) := by
  intro a b h
  have hh := uniquePair (Nat.lt_succ_self _) (Nat.lt_succ_self _) (congrArg Fin.val h :
    rank (n + 2*a.val) _ = rank (n + 2*b.val) _)
  apply Fin.ext
  omega

private theorem ballast_ge {n : ℕ} (e : Fin (E n)) : E n ≤ (ballast e).val := by
  have := Nat.choose_le_choose 2 (show n ≤ n + 2*e.val + 1 by omega)
  change n.choose 2 ≤ (n + 2*e.val + 1).choose 2 + _
  omega

private def orig {n : ℕ} (e : Fin (E n)) : Fin (E (N n)) :=
  ⟨e.val, lt_of_lt_of_le e.isLt (Nat.choose_le_choose 2 (Nat.le_add_right ..))⟩

private noncomputable def project {n : ℕ} (p : Fin (E (N n))) :
    Bool ⊕ (Fin (E n) × Bool) := by
  classical
  exact if h : p.val < E n then Sum.inr (⟨p.val,h⟩, true)
    else if g : ∃ e, ballast e = p then Sum.inr (g.choose, false) else Sum.inl false

private theorem proj_orig {n : ℕ} (e : Fin (E n)) :
    project (orig e) = Sum.inr (e,true) := by simp [project, orig, e.isLt]

private theorem proj_ballast {n : ℕ} (e : Fin (E n)) :
    project (ballast e) = Sum.inr (e,false) := by
  classical
  have g : ∃ a, ballast a = ballast e := ⟨e,rfl⟩
  simp [project, not_lt.mpr (ballast_ge e), g, ballast_inj g.choose_spec]

private noncomputable abbrev eval {n : ℕ} (y : Fin (E n) → Bool) (p : Fin (E (N n))) :=
  Sum.elim (fun b : Bool => b) (fun es : Fin (E n) × Bool => y es.1 == es.2) (project p)

private theorem active {n : ℕ} (y : Fin (E n) → Bool) (p : Fin (E (N n)))
    (hp : eval y p = true) :
    (∃ e, orig e = p ∧ y e = true) ∨ (∃ e, ballast e = p ∧ y e = false) := by
  classical
  by_cases h : p.val < E n
  · let e : Fin (E n) := ⟨p.val,h⟩
    have he : orig e = p := Fin.ext rfl
    exact Or.inl ⟨e,he, by simpa [← he, eval, proj_orig] using hp⟩
  · by_cases g : ∃ e, ballast e = p
    · obtain ⟨e,rfl⟩ := g
      exact Or.inr ⟨e,rfl, by simpa [eval, proj_ballast] using hp⟩
    · simp [eval, project, h, g] at hp

private theorem count_eq {m : ℕ} (f : Fin m → Bool) :
    (List.ofFn f).count true = (Finset.univ.filter (fun p => f p = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.card_filter_univ_succ', List.ofFn_succ, List.count_cons, ih]
    simp only [beq_iff_eq]
    omega

private theorem weight {n : ℕ} (y : Fin (E n) → Bool) :
    (List.ofFn (eval y)).count true = E n := by
  classical
  let pick (e : Fin (E n)) := if y e then orig e else ballast e
  have spec (e : Fin (E n)) : project (pick e) = Sum.inr (e,y e) := by
    cases h : y e <;> simp [pick,h,proj_orig,proj_ballast]
  have inj : Function.Injective pick := by
    intro a b h
    have := (spec a).symm.trans ((congrArg project h).trans (spec b))
    exact congrArg Prod.fst (Sum.inr.inj this)
  rw [count_eq]
  have eq : Finset.univ.filter (fun p => eval y p = true) = Finset.univ.image pick := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨e,rfl,he⟩ | ⟨e,rfl,he⟩ := active y p h <;>
        exact ⟨e,by simp [pick,he]⟩
    · rintro ⟨e,rfl⟩
      simp [eval,spec]
  simp [eq, Finset.card_image_of_injective _ inj]

private theorem getBit {m : ℕ} (f : Fin m → Bool) {p : ℕ} (h : p < m) :
    (List.ofFn f).getD p false = f ⟨p,h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]

private theorem same {n i j : ℕ} (h : i < j) (hj : j < n) (y : Fin (E n) → Bool) :
    (List.ofFn (eval y)).getD (rank i j) false = (List.ofFn y).getD (rank i j) false := by
  let e : Fin (E n) := ⟨_,bound h hj⟩
  rw [getBit _ (show rank i j < E (N n) from (orig e).isLt),
    getBit _ (show rank i j < E n from e.isLt)]
  change eval y (orig e) = y e
  simp [eval, proj_orig]

private theorem partner {n : ℕ} (y : Fin (E n) → Bool) {i j : Fin (N n)}
    (h : i.val < j.val) (hj : n ≤ j.val)
    (on : (List.ofFn (eval y)).getD (rank i.val j.val) false = true) :
    ∃ e : Fin (E n), i.val = n + 2*e.val ∧ j.val = n + 2*e.val + 1 := by
  rw [getBit _ (bound h j.isLt)] at on
  rcases active _ _ on with ⟨e,he,_⟩ | ⟨e,he,_⟩
  · have := congrArg Fin.val he
    change e.val = j.val.choose 2 + i.val at this
    have := Nat.choose_le_choose 2 hj
    have := e.isLt
    unfold E at *
    omega
  · exact ⟨e,uniquePair h (Nat.lt_succ_self _) (congrArg Fin.val he).symm⟩

end PEqualNP.Outside.L_meta_171494

open PEqualNP.Outside.L_meta_171494

theorem PEqualNP.Outside.L_meta_171494 : (∀ n k : ℕ, 3 ≤ k →
  ∃ pr : Fin ((n + 2 * n.choose 2).choose 2) → Bool ⊕ (Fin (n.choose 2) × Bool),
    (∀ p : Fin ((n + 2 * n.choose 2).choose 2), pr p ≠ Sum.inl true) ∧
    ∀ y : Fin (n.choose 2) → Bool,
      (List.ofFn (fun p : Fin ((n + 2 * n.choose 2).choose 2) => Sum.elim (fun b : Bool => b) (fun es : Fin (n.choose 2) × Bool => y es.1 == es.2) (pr p))).count true = n.choose 2 ∧
      ((∃ S : Finset (Fin (n + 2 * n.choose 2)), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn (fun p : Fin ((n + 2 * n.choose 2).choose 2) => Sum.elim (fun b : Bool => b) (fun es : Fin (n.choose 2) × Bool => y es.1 == es.2) (pr p))).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
        ∃ S : Finset (Fin (n)), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
  classical
  intro n k hk
  refine ⟨project, ?_, fun y => ⟨weight y, ?_⟩⟩
  · intro p
    unfold project
    split
    · simp
    · split <;> simp
  simp only [← Nat.choose_two_right]
  let emb : Fin n ↪ Fin (N n) := Fin.castLEEmb (Nat.le_add_right ..)
  constructor
  · rintro ⟨S,hS,cl⟩
    have small (x : Fin (N n)) (hx : x ∈ S) : x.val < n := by
      by_contra! big
      have neighbor (a : Fin (N n)) (ha : a ∈ S.erase x) :
          ∃ e : Fin (E n), (x.val = n+2*e.val ∧ a.val = n+2*e.val+1) ∨
            (a.val = n+2*e.val ∧ x.val = n+2*e.val+1) := by
        obtain ⟨hne,ha⟩ := Finset.mem_erase.mp ha
        rcases lt_or_gt_of_ne hne with l | l
        · obtain ⟨e,h⟩ := partner y l big (cl a ha x hx l)
          exact ⟨e,Or.inr h⟩
        · obtain ⟨e,h⟩ := partner y l (by exact big.trans l.le) (cl x hx a ha l)
          exact ⟨e,Or.inl h⟩
      have hc := Finset.card_erase_of_mem hx
      obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < (S.erase x).card by omega)
      obtain ⟨u,hu⟩ := neighbor a ha
      obtain ⟨v,hv⟩ := neighbor b hb
      apply hab
      apply Fin.ext
      rcases hu with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hv with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
    let T := S.preimage emb emb.injective.injOn
    have back : T.map emb = S := by
      ext x
      constructor
      · rintro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_preimage.mp hi
      · intro hx
        let i : Fin n := ⟨x.val,small x hx⟩
        have he : emb i = x := Fin.ext rfl
        exact Finset.mem_map.mpr ⟨i,Finset.mem_preimage.mpr (he ▸ hx),he⟩
    refine ⟨T, by rw [← back, Finset.card_map] at hS; exact hS, ?_⟩
    intro i hi j hj hij
    exact (same hij j.isLt y).symm.trans (cl (emb i) (Finset.mem_preimage.mp hi)
      (emb j) (Finset.mem_preimage.mp hj) hij)
  · rintro ⟨T,hT,cl⟩
    refine ⟨T.map emb, by simpa using hT, ?_⟩
    intro a ha b hb h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    exact (same (i := i.val) h j.isLt y).trans (cl i hi j hj h)
