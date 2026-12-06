import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29987

def Goal (M : List (List ℕ)) (a b : ℕ) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def Hyp (N M : List (List ℕ)) (V : ℕ) : Prop :=
  ∀ v : ℕ, v < V → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < V ∧ w ≠ v) ∧
    3 ≤ (M.getD v []).toFinset.card

def EM (M : List (List ℕ)) (E : List (ℕ × ℕ)) : Prop := ∀ e ∈ E, e.2 ∈ M.getD e.1 []

def it (f : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => f (it f x n)

theorem w3 (M : List (List ℕ)) (c : ℕ → ℕ) (a b : ℕ)
    (h : ∀ v, c v ≠ 0 → ∃ u ∈ M.getD v [], c u = c v) (ha : c a = 1) (hb : c b = 2) : Goal M a b := by
  have hc : ∀ v, ∃ u, c v ≠ 0 → (u ∈ M.getD v [] ∧ c u = c v) := fun v => by
    by_cases hv : c v ≠ 0
    · obtain ⟨u, hu, e⟩ := h v hv
      exact ⟨u, fun _ => ⟨hu, e⟩⟩
    · exact ⟨0, fun h' => absurd h' hv⟩
  choose f hf using hc
  have H : ∀ x k, c x = k → k ≠ 0 → ∀ n, c (it f x n) = k := by
    intro x k hx hk n
    induction n with
    | zero => exact hx
    | succ n ih =>
      show c (f (it f x n)) = k
      rw [(hf _ (by rw [ih]; exact hk)).2, ih]
  have S : ∀ x i, c x ≠ 0 → it f x (i + 1) ∈ M.getD (it f x i) [] := by
    intro x i hx
    exact (hf _ (by rw [H x _ rfl hx i]; exact hx)).1
  refine ⟨it f a, it f b, rfl, rfl, fun i => ⟨S a i (by omega), S b i (by omega)⟩, fun i j e => ?_⟩
  have h1 := H a 1 ha (by omega) i
  have h2 := H b 2 hb (by omega) j
  rw [e] at h1
  omega

def inl (A : List ℕ) (x : ℕ) : Bool := A.any (fun y => y == x)

theorem inl_mem (A : List ℕ) (x : ℕ) (h : inl A x = true) : x ∈ A := by
  unfold inl at h
  rw [List.any_eq_true] at h
  obtain ⟨y, hy, e⟩ := h
  rw [beq_iff_eq] at e
  rw [← e]
  exact hy

theorem mem_inl (A : List ℕ) (x : ℕ) (h : x ∈ A) : inl A x = true := by
  unfold inl
  rw [List.any_eq_true]
  exact ⟨x, h, by rw [beq_iff_eq]⟩

def mem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: l => Nat.beq y x || mem x l

theorem mem_ok : ∀ (x : ℕ) (l : List ℕ), mem x l = true → x ∈ l
  | _, [], h => by simp [mem] at h
  | x, y :: l, h => by
    rw [mem, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.beq_eq] at h
      rw [h]
      exact List.Mem.head _
    · exact List.Mem.tail _ (mem_ok x l h)

def arc (N : List (List ℕ)) (E : List (ℕ × ℕ)) (v s : ℕ) : Bool :=
  mem s (N.getD v []) || E.any (fun e => Nat.beq e.1 v && Nat.beq e.2 s)

theorem arc_sound (N M : List (List ℕ)) (V : ℕ) (HM : Hyp N M V) (E : List (ℕ × ℕ)) (hE : EM M E)
    (v s : ℕ) (hv : v < V) (h : arc N E v s = true) : s ∈ M.getD v [] := by
  unfold arc at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact (HM v hv).1 s (mem_ok s _ h)
  · rw [List.any_eq_true] at h
    obtain ⟨e, he, h2⟩ := h
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h2
    have := hE e he
    rw [h2.1, h2.2] at this
    exact this

def sok (N : List (List ℕ)) (V : ℕ) (E : List (ℕ × ℕ)) (S : List ℕ) : List ℕ → List ℕ → Bool
  | v :: vs, s :: ss => Nat.blt v V && mem s S && arc N E v s && sok N V E S vs ss
  | [], [] => true
  | _, _ => false

theorem sok_sound (N M : List (List ℕ)) (V : ℕ) (HM : Hyp N M V) (E : List (ℕ × ℕ)) (hE : EM M E)
    (S : List ℕ) : ∀ (vs ss : List ℕ), sok N V E S vs ss = true → ∀ v ∈ vs, ∃ u ∈ M.getD v [], mem u S = true
  | [], [], _, _, hx => by cases hx
  | v :: vs, s :: ss, h, x, hx => by
    rw [sok, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rcases List.mem_cons.mp hx with e | e
    · rw [e]
      exact ⟨s, arc_sound N M V HM E hE v s h1 h3, h2⟩
    · exact sok_sound N M V HM E hE S vs ss h4 x e
  | [], _ :: _, h, _, _ => by simp [sok] at h
  | _ :: _, [], h, _, _ => by simp [sok] at h

def lfok (N : List (List ℕ)) (V : ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) (A SA B SB : List ℕ) : Bool :=
  mem a A && mem b B && B.all (fun v => !mem v A) && sok N V E A A SA && sok N V E B B SB

theorem lf_sound (N M : List (List ℕ)) (V : ℕ) (HM : Hyp N M V) (E : List (ℕ × ℕ)) (hE : EM M E)
    (a b : ℕ) (A SA B SB : List ℕ) (h : lfok N V E a b A SA B SB = true) : Goal M a b := by
  unfold lfok at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, hA⟩, hB⟩ := h
  have nA : ∀ x, mem x B = true → mem x A = false := fun x hx => by
    have := hd x (mem_ok x B hx)
    simpa using this
  refine w3 M (fun x => if mem x A = true then 1 else if mem x B = true then 2 else 0) a b
    (fun v hv => ?_) (by simp [ha]) (by simp [nA b hb, hb])
  by_cases h1 : mem v A = true
  · obtain ⟨u, hu, hu2⟩ := sok_sound N M V HM E hE A A SA hA v (mem_ok v A h1)
    exact ⟨u, hu, by simp [h1, hu2]⟩
  · have h3 : mem v B = true := by
      by_contra h4
      apply hv
      simp [h1, h4]
    obtain ⟨u, hu, hu2⟩ := sok_sound N M V HM E hE B B SB hB v (mem_ok v B h3)
    exact ⟨u, hu, by simp [h1, h3, hu2, nA u hu2]⟩

def rd : ℕ → List ℕ → List ℕ × List ℕ
  | 0, t => ([], t)
  | _ + 1, [] => ([], [])
  | k + 1, x :: t => (x :: (rd k t).1, (rd k t).2)

theorem rd_len : ∀ (k : ℕ) (t : List ℕ), (rd k t).1.length ≤ k
  | 0, _ => by simp [rd]
  | _ + 1, [] => by simp [rd]
  | k + 1, _ :: t => by
    have := rd_len k t
    simp [rd]
    omega

def lfk (N : List (List ℕ)) (V : ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) (A SA : List ℕ) : List ℕ → Option (List ℕ)
  | k :: u => if lfok N V E a b A SA (rd k u).1 (rd k (rd k u).2).1 = true then some (rd k (rd k u).2).2
    else none
  | [] => none

theorem lfk_sound (N M : List (List ℕ)) (V : ℕ) (HM : Hyp N M V) (E : List (ℕ × ℕ)) (hE : EM M E)
    (a b : ℕ) (A SA u r : List ℕ) (h : lfk N V E a b A SA u = some r) : Goal M a b := by
  cases u with
  | nil => simp [lfk] at h
  | cons k u =>
    rw [lfk] at h
    split at h
    · rename_i hl
      exact lf_sound N M V HM E hE a b _ _ _ _ hl
    · cases h

def kids (V v : ℕ) (L : List ℕ) : List ℕ :=
  (List.range V).filter (fun w => w != v && !inl L w)

def step (N : List (List ℕ)) (V a b : ℕ) (f : List ℕ → List (ℕ × ℕ) → Option (List ℕ)) (t : List ℕ)
    (E : List (ℕ × ℕ)) : Option (List ℕ) :=
  match t with
  | 0 :: k :: t => lfk N V E a b (rd k t).1 (rd k (rd k t).2).1 (rd k (rd k t).2).2
  | 1 :: v :: l :: t =>
    if l ≤ 2 ∧ v < V then
      (kids V v (rd l t).1).foldlM (fun t' w => f t' ((v, w) :: E)) (rd l t).2
    else none
  | _ => none

def chk (N : List (List ℕ)) (V a b : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → Option (List ℕ)
  | 0, _, _ => none
  | n + 1, t, E => step N V a b (chk N V a b n) t E

theorem extra (N M : List (List ℕ)) (V : ℕ) (HM : Hyp N M V) (v : ℕ) (hv : v < V) (L : List ℕ)
    (hL : L.length ≤ 2) : ∃ w ∈ kids V v L, w ∈ M.getD v [] := by
  have h3 := (HM v hv).2.2
  have : ∃ w ∈ M.getD v [], w ∉ L := by
    by_contra hc
    have hs : (M.getD v []).toFinset ⊆ L.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      by_contra hx'
      exact hc ⟨x, hx, hx'⟩
    have := Finset.card_le_card hs
    have := L.toFinset_card_le
    omega
  obtain ⟨w, hw, hn⟩ := this
  have hr := (HM v hv).2.1 w hw
  refine ⟨w, ?_, hw⟩
  unfold kids
  rw [List.mem_filter, List.mem_range]
  refine ⟨hr.1, ?_⟩
  rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
  refine ⟨hr.2, ?_⟩
  cases e : inl L w with
  | false => rfl
  | true => exact absurd (inl_mem L w e) hn

theorem fold_sound {g : List ℕ → ℕ → Option (List ℕ)} {P : ℕ → Prop}
    (hg : ∀ t r w, g t w = some r → P w) :
    ∀ (ws t r : List ℕ), ws.foldlM g t = some r → ∀ w ∈ ws, P w := by
  intro ws
  induction ws with
  | nil => intro t r _ w hw; cases hw
  | cons x xs ih =>
    intro t r h w hw
    rw [List.foldlM_cons] at h
    cases hx : g t x with
    | none => rw [hx] at h; cases h
    | some t1 =>
      rw [hx] at h
      rcases List.mem_cons.mp hw with e | e
      · subst e; exact hg _ _ _ hx
      · exact ih t1 r h w e

theorem node_sound (N M : List (List ℕ)) (V a b : ℕ) (HM : Hyp N M V)
    (f : List ℕ → List (ℕ × ℕ) → Option (List ℕ))
    (ih : ∀ (t : List ℕ) (E : List (ℕ × ℕ)) (r : List ℕ), f t E = some r → EM M E → Goal M a b)
    (v l : ℕ) (t : List ℕ) (E : List (ℕ × ℕ)) (r : List ℕ)
    (h : (if l ≤ 2 ∧ v < V then
        (kids V v (rd l t).1).foldlM (fun t' w => f t' ((v, w) :: E)) (rd l t).2
      else none) = some r) (hE : EM M E) : Goal M a b := by
  split at h
  · rename_i hc
    obtain ⟨w, hw, hm⟩ := extra N M V HM v hc.2 (rd l t).1 (Nat.le_trans (rd_len l t) hc.1)
    refine fold_sound (P := fun w => EM M ((v, w) :: E) → Goal M a b)
      (fun t' r' w h' => ih t' _ r' h') _ _ _ h w hw ?_
    intro e he
    rcases List.mem_cons.mp he with e1 | e1
    · subst e1; exact hm
    · exact hE e e1
  · cases h

theorem step_sound (N M : List (List ℕ)) (V a b : ℕ) (HM : Hyp N M V)
    (f : List ℕ → List (ℕ × ℕ) → Option (List ℕ))
    (ih : ∀ (t : List ℕ) (E : List (ℕ × ℕ)) (r : List ℕ), f t E = some r → EM M E → Goal M a b)
    (t : List ℕ) (E : List (ℕ × ℕ)) (r : List ℕ) (h : step N V a b f t E = some r) (hE : EM M E) :
    Goal M a b := by
  unfold step at h
  split at h
  · exact lfk_sound N M V HM E hE a b _ _ _ r h
  · exact node_sound N M V a b HM f ih _ _ _ E r h hE
  · cases h

theorem chk_sound (N M : List (List ℕ)) (V a b : ℕ) (HM : Hyp N M V) :
    ∀ (n : ℕ) (t : List ℕ) (E : List (ℕ × ℕ)) (r : List ℕ), chk N V a b n t E = some r → EM M E →
      Goal M a b := by
  intro n
  induction n with
  | zero => intro t E r h; simp [chk] at h
  | succ n ih =>
    intro t E r h hE
    exact step_sound N M V a b HM (chk N V a b n) ih t E r h hE

theorem main (N : List (List ℕ)) (V a b n : ℕ) (t : List ℕ) (h : (chk N V a b n t []).isSome = true) :
    ∀ M : List (List ℕ), M.length = V →
    (∀ v : ℕ, v < V → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < V ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ HM
  cases e : chk N V a b n t [] with
  | none => rw [e] at h; cases h
  | some r => exact chk_sound N M V a b HM n t [] r e (fun _ h => by cases h)

def Cov (N : List (List ℕ)) (V a b : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ M : List (List ℕ), Hyp N M V → EM M E → Goal M a b

theorem leafcov (N : List (List ℕ)) (V a b n : ℕ) (t : List ℕ) (E : List (ℕ × ℕ))
    (h : (chk N V a b n t E).isSome = true) : Cov N V a b E := by
  intro M HM hE
  cases e : chk N V a b n t E with
  | none => rw [e] at h; cases h
  | some r => exact chk_sound N M V a b HM n t E r e hE

theorem nodecov (N : List (List ℕ)) (V a b v : ℕ) (E : List (ℕ × ℕ)) (L ws : List ℕ) (hv : v < V)
    (hL : L.length ≤ 2) (hk : kids V v L = ws) (hc : ∀ w ∈ ws, Cov N V a b ((v, w) :: E)) :
    Cov N V a b E := by
  intro M HM hE
  obtain ⟨w, hw, hm⟩ := extra N M V HM v hv L hL
  rw [hk] at hw
  refine hc w hw M HM ?_
  intro x hx
  rcases List.mem_cons.mp hx with e1 | e1
  · subst e1; exact hm
  · exact hE x e1

theorem final (N : List (List ℕ)) (V a b : ℕ) (h : Cov N V a b []) :
    ∀ M : List (List ℕ), M.length = V →
    (∀ v : ℕ, v < V → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < V ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ HM
  exact h M HM (fun _ h => by cases h)

theorem root (N : List (List ℕ)) (V a b n v : ℕ) (L : List ℕ) (cs : List (ℕ × List ℕ))
    (hv : v < V) (hL : L.length ≤ 2) (hk : kids V v L = cs.map Prod.fst)
    (hc : ∀ c ∈ cs, (chk N V a b n c.2 [(v, c.1)]).isSome = true) :
    ∀ M : List (List ℕ), M.length = V →
    (∀ v : ℕ, v < V → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < V ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro M _ HM
  obtain ⟨w, hw, hm⟩ := extra N M V HM v hv L hL
  rw [hk, List.mem_map] at hw
  obtain ⟨c, hc1, e⟩ := hw
  have h := hc c hc1
  cases e2 : chk N V a b n c.2 [(v, c.1)] with
  | none => rw [e2] at h; cases h
  | some r =>
    refine chk_sound N M V a b HM n c.2 [(v, c.1)] r e2 ?_
    intro x hx
    rcases List.mem_cons.mp hx with e1 | e1
    · subst e1
      show c.1 ∈ M.getD v []
      rw [e]
      exact hm
    · cases e1


def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => x % 32 :: dec k (x / 32)

def unpack (ws : List ℕ) : List ℕ := ws.flatMap (dec 24)

def NN : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 10], [0, 12], [1, 8], [2, 9], [1, 2], [6, 11], [0, 6], [0, 1]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp1 : List ℕ := unpack [1792661101685875319323175270023296]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1 : Cov NN 13 0 12 [(2, 0)] := leafcov NN 13 0 12 2 dp1 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp2 : List ℕ := unpack [506413897179324025208914676779321729, 4388809871831376149239683522572484, 44177663148257440849051571538953219, 41782016794848338409044024643426467, 9178273311828038558880445614106787, 335397704738083117984961090884305926, 98902586577272831573678700954157248, 44177663148477260249753096767409161, 12025474243]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2 : Cov NN 13 0 12 [(2, 1)] := leafcov NN 13 0 12 3 dp2 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp3 : List ℕ := unpack [170542268065993085895867190882664672, 1414]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3 : Cov NN 13 0 12 [(2, 5)] := leafcov NN 13 0 12 2 dp3 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp4 : List ℕ := unpack [140441862625017488017436239542257793, 46867740205389583098761189187956933, 57365126547925398842206174446621697, 6491762648491378910031844334436512, 83279628540241604911506039111949442, 168757255515597262495861942994051300, 83360758178656211593201623197000967, 1792660204622668645143545472426212, 57365126547925396327188744704755718, 1748102054158563887894870687904]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4 : Cov NN 13 0 12 [(2, 6)] := leafcov NN 13 0 12 3 dp4 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp5 : List ℕ := unpack [1792661101685875319323415788191872]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5 : Cov NN 13 0 12 [(2, 7)] := leafcov NN 13 0 12 2 dp5 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp6 : List ℕ := unpack [1792661101685875319323450147930240]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6 : Cov NN 13 0 12 [(2, 8)] := leafcov NN 13 0 12 2 dp6 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp7 : List ℕ := unpack [506456972341420454076652658778767520, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7 : Cov NN 13 0 12 [(2, 9)] := leafcov NN 13 0 12 2 dp7 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp8 : List ℕ := unpack [213021321497354478379691105328365760, 1414]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p8 : Cov NN 13 0 12 [(2, 10)] := leafcov NN 13 0 12 2 dp8 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp9 : List ℕ := unpack [506456972341420454004597265911578784, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9 : Cov NN 13 0 12 [(2, 11)] := leafcov NN 13 0 12 2 dp9 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp11 : List ℕ := unpack [506456960195381773076566551275208832, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11 : Cov NN 13 0 12 [(9, 0), (2, 12)] := leafcov NN 13 0 12 2 dp11 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp12 : List ℕ := unpack [501546003435440007482778562861302016, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12 : Cov NN 13 0 12 [(9, 3), (2, 12)] := leafcov NN 13 0 12 2 dp12 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp13 : List ℕ := unpack [1787865233651407721410698855710944]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13 : Cov NN 13 0 12 [(9, 4), (2, 12)] := leafcov NN 13 0 12 2 dp13 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp14 : List ℕ := unpack [1745962142274596343354189054144]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14 : Cov NN 13 0 12 [(9, 5), (2, 12)] := leafcov NN 13 0 12 2 dp14 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp15 : List ℕ := unpack [1705041154601064325048369312]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15 : Cov NN 13 0 12 [(9, 6), (2, 12)] := leafcov NN 13 0 12 2 dp15 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp16 : List ℕ := unpack [506456960195381773076812841879830656, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p16 : Cov NN 13 0 12 [(9, 7), (2, 12)] := leafcov NN 13 0 12 2 dp16 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp17 : List ℕ := unpack [506456960195381773076848026251919488, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17 : Cov NN 13 0 12 [(9, 8), (2, 12)] := leafcov NN 13 0 12 2 dp17 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp18 : List ℕ := unpack [1745962142312687577931724292288]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18 : Cov NN 13 0 12 [(9, 10), (2, 12)] := leafcov NN 13 0 12 2 dp18 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp19 : List ℕ := unpack [213008883953745197921683014754205856, 1414]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19 : Cov NN 13 0 12 [(9, 11), (2, 12)] := leafcov NN 13 0 12 2 dp19 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp21 : List ℕ := unpack [1792661089824509419902707498713184]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21 : Cov NN 13 0 12 [(8, 0), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp21 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp23 : List ℕ := unpack [1792660204622668713748574207279264]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23 : Cov NN 13 0 12 [(4, 0), (8, 1), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp23 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp24 : List ℕ := unpack [41700728695273075980486091215997313, 470109573219808127669594597166744706, 127257029812710025650610734587087937, 506331503245040585800434782535060516, 9585038314367430097636095787434188, 127252036248063504417746641184949253, 126079341672648048193217866391193636, 265308103214311089418304785712820550, 11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24 : Cov NN 13 0 12 [(4, 1), (8, 1), (9, 12), (2, 12)] := leafcov NN 13 0 12 3 dp24 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp25 : List ℕ := unpack [1792660204622668713818942951456928]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25 : Cov NN 13 0 12 [(4, 2), (8, 1), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp25 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp26 : List ℕ := unpack [85714825185799790213094558032464257, 470236459667161926438827365942429699, 49530916856147282727622824528516199, 130299392459621587374648921353715909, 51973714339612581403599479893920771, 166279170352626712053391759130366051, 125063042263180730765512009967802400, 514080578368053009835865802477285507, 181989233523897666580497626026744833, 84381168865833974958217624402559136, 129931695906547165419948797500392579, 384355627189879896329621208824062180, 6502270503532805488127287373345068, 46854941293530533201052671008705601, 12609623679930466]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26 : Cov NN 13 0 12 [(4, 3), (8, 1), (9, 12), (2, 12)] := leafcov NN 13 0 12 4 dp26 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp27 : List ℕ := unpack [1792660204622668713994864811901088]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27 : Cov NN 13 0 12 [(4, 7), (8, 1), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp27 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp28 : List ℕ := unpack [1792660204622668714030049183989920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28 : Cov NN 13 0 12 [(4, 8), (8, 1), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp28 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp29 : List ℕ := unpack [506456053748696883350957196576882880, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29 : Cov NN 13 0 12 [(4, 9), (8, 1), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp29 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp30 : List ℕ := unpack [212080682548352964055154058380509408, 1414]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30 : Cov NN 13 0 12 [(4, 10), (8, 1), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp30 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp31 : List ℕ := unpack [506456053748696809566232770271838400, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31 : Cov NN 13 0 12 [(4, 11), (8, 1), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp31 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp32 : List ℕ := unpack [255886776833226263604373200885024993, 421997322031957704538624514431747116, 170096095979263609561935699584912779, 255886880621773361181201467346845893, 140651106566581408400984160652694668, 124752204339748858146934964775628101, 3898118834260756460247344144750624, 51973714339623272454954648511677665, 255886882169537240012533634028441701, 4386551517435616644632955570033804, 170129129184795738139869536884982787, 49533527677275809517777040205651141, 89574888929566168074832424024085602, 213008454583227612348427886871850309, 7996461350496432225644466573214058, 255886763215885831220624026711138532, 7996461350496432225644535198556256, 513147656968225834675510985190945058, 99154445248681791674966775861414252, 470109982124570251935302510582961163, 501138020519627546094252168051033123, 140441915898604035586650301930701900, 5194045298974911311571956389707968, 132411222876760054444936711663294625, 255886882092090429693195647715748004, 506457321400581565034299173388883084, 41700768080955973776894250080799747, 170250983632640349272716912280012102, 83326639354441941618680577278488773, 182222317948044162708208274210435106, 166371788154393590073065634576599137, 127255721276055874792996535259990048, 422042724831945040867116813669045346, 265056987308208142223274825701725579, 6497192594458549292102591633850540, 470027135302622578538193774368296001, 460899183031280820690368378797624385, 45513971188258798523387370889483360, 83535842394532174511172700960329091, 384518999494449092918481663564132742, 384351906021833141851678391743685900, 514405015295033933854636867393433900, 421037959737962939656831823988660233, 6504489019056908363532967256031424, 499805924038001442137857696159996034, 207788693709469594812819034905510914, 510480574774375146565679667013093408, 249408200692042863047108558445350123, 510480850795070324043380425010284576, 506330521678234104108394459189744875, 348259396357277249053846458807320780, 389797608048336518567376754370944393, 12185016579452418740223535556559116, 384731097119114711437884559123874823, 384520267145049321147883160267464044, 338920611909481719614305375550218635, 50706266924870210250206600185885034, 7959863002208349047078337669047459, 254715616070667170669383596419155138, 300105032926031594403886443338438720, 166403512843818206936511976605489316, 98819783206374286876205730467547171, 43328419303103689774253327779934339, 470109539874010493121612302254276683, 213007377340745092940030343780832364, 506456963438773869875840193459718150, 212087221421598774153750608189200548, 3898506385617151817091717649238378, 41660191081849269667626700138284225, 209316052914506332405437185934793767, 506456963487141491089319323668518019, 124752204339755726104876691762845860, 213008410866358011243471051095583776, 255844889887910031665333139670278374, 207940454176285632587023448210050113, 170130567738704230630657078497487010, 255886763215885831220622930342849861, 213008448198851361637126493074365568, 255886763215885831220625126353800198, 469989073564236234770666802746106944, 514486256387985587791322707004566924, 140651106527973559342512475402862946, 7996460304736562822619992876494149, 213378758078286110377050974686949442, 181894038603989963976497144131489158, 250532130559447637326417826515386412, 50674372474380082844742557906436289, 255886882130813834853002543276134501, 506457321400581566188346577902572684, 55857875021429894236907443219075075, 301444980573723116972723727027508235, 211668738267009530658617646062441603, 211589980521710121113310580999063558, 166371788154394770664686351988169094, 84622096290388989381474076591228960, 127260832764510738186797417670803651, 255843903096418600320813244887501863, 6985237800976291186765148979376332, 41741412136855449656704414646338566, 341643406557583818641483704991525986, 470110881752951088503944258882049159, 84624713368169506320426054060215361, 49534836211592493234034798529549443, 84624713368169508623110432320819298, 7995153040016117937861034353300611, 124864973137336366770290892896315524, 211634356847198965352841687066882404, 126163088196772014366714283034784106, 211910858254012001702076193909512356, 84624672476472179102896577974707463, 291017204959812843721996000169040035, 470110881752951230601738755856703717, 84624713368169506320426054060215361, 49534836211592493234034798529549443, 84624713368169508623110432320819298, 213008448198851361637196965626451075, 255886762986047270339277763232634886, 254503913825577354410999150699220033, 1636589115897914772489877747539239, 422011474509403658284126092191205382, 470109539874010493121612302254122337, 126159440185787526771898674201302124, 127258426179048412736037905394707781, 98903529729396877620003409489922436, 168998186803158410169182681800316035, 41781803489521069961356930211420166, 41619625903437852698493979521651843, 249478755924994108971423873307350017, 128517152698880991209396906895938658, 213021525797426593720328920810000772, 4388809871831376154874680614947178, 53261726592229784628410288860038147, 132416298625449446257666685881390121, 506457321400581531602953239510790275, 41781818718396395318528017151563779, 126161778423347921804290154904622178, 470110881752951224834989416173961412, 84624713368169506320426054060215361, 49534836211592493234034798529549443, 84624713368169508623110432320819298, 7996460304736562822915002401494147, 124865013989358880672948760678344772, 140651106527895783326272716299186530, 127454702803787428331905869828697413, 213378758078286110377026927266764964, 1338718431486165631822680930913670, 1338718509084896269915450742544547, 290810459032185890496865204526255176, 170137726586333330391683931903791202, 423674587292827478124745720683963589, 255844856244826518026519971479191616, 127335506512943979128330684027049058, 45440406522766052294406474620372096, 166209520445383560317438319081328003, 6491811190538594108714745004756032, 336282509738295486590845527804615778, 169118624715150634796765063575314530, 255766269712360865675722430059255969, 57365475603531968461329031465670828, 127220148294556135297455496594784416, 170129089493351553685087339596327076, 91073211048175544001908610424735941, 213008644991383100102632044358734979, 167654641776679866807715218358045702, 462160063455985848919023284130230634, 57603390391446611353405877981950316, 1515244928777052537453740543770752, 51072777494099528919053018480117764, 346639258894548854125754219128488064, 458632318346274127725541487030571009, 430074685624179030590043109709709353, 57574357223301629548448065976799233, 212889243507370000068768883691061408, 127258183734822648544565087225189510, 57281421914402193169566592850299268, 421997322334261177949716009053063521, 170096095979263609561935699584912779, 255886880621773361181201467346845893, 140651106566581408400984160652694668, 124752204339748858146934964775628101, 3898118834260756460247344144750624, 51973714339623272454954648511677665, 255886882169537240012533634028441701, 4386551517435616644632955570033804, 170129168798876995272038333656957955, 211668501703625775867818107766840517, 7954554716560878265715041319880742, 127266184498871888565798270798206021, 213008448198851361637091409289128100, 170130363438664207869012476977975302, 213008448198851361637161681639538885, 418142400421484910719460024791631878, 512824254996548334476641900782006667, 513151421540406280248978032050580556, 255886729751570010323839772047812771, 181980279580576167546595888580659264, 503697252188015355632680371086274757, 41660203192829157022528086810297732, 292351923395246778127954792725616678, 213012253476547477873239023154236577, 255898335399619643181405769518190982, 458224004900840742677231122730057836, 341643407864728632800509842917851489, 127259645619725616556729372596408423, 124739397770144511106903290568310981, 6985237800969169654735022500032709, 49451089722615914399556330358637572, 84662661109596003266096184624683106, 211636924375899972843181474717992163, 223527609631241317976484767340042630, 6497192594458516110734208402489536, 298765043563355213297022077486074945, 422040262460360230184338621141782760, 49534836211592456446019609366202411, 255886762986043910585306492665237602, 49534836211592530131919713705528385, 255844897280515774011553099305619554, 7995153040016117937887391841063040, 126159440185787526771898684738514051, 50706266964764762297486073910406469, 170088524659485840470119571822812323, 254505186072055172628451916186223813, 255844889887980843212341184355798240, 254546823027196440871122670299810881, 470110881752951231754662527097902272, 84624713368169506320426054060215361, 49534836211592493234034798529549443, 84624713368169508623110432320819298, 213008448198851361637196965626451075, 84624713368169510787090199640019974, 175573653797256498271200721343026307, 168757255405441899873172268835217414, 249283938866697150208269000290574566, 513151435360736272720704040097484864, 211634356847198965352841686894586913, 126163088196772014366714145595830634, 213012205187252320375604593417001124, 513151422775857450120071960045195654, 4386551517215841990497691979065507, 124739802696344206727915012632019971, 333930863083028845654741692093340704, 213012254715696442978233927228066977, 140369648557939732628254578241081734, 127221418424400357089998435901276256, 127252075591445463251144147137173668, 254545750929948104502881322236183749, 84833916609152815394123484701558944, 170130363438664207867889795850376323, 127259646897591160193171022173831365, 170130363438664207870138511063521444, 88276855638358413984650190528774341, 459640210470556228406856101660078442, 470109539874010493121612302254442892, 249272084156571067298518797112382572, 506456963438773869851215635190812770, 41619678056917734082618212975253668, 41619757518017907489614500085271553, 42838993137196338337187932088115201, 92164576581350970685621372757051616, 514450761972763033098516328986383491, 127220160375127953565262912870744390, 6655285784740182767182450078784709, 83360758178989096962327851612342277, 127217612567813790408438805709428900, 341640789776037866535644484402781447, 127217612693469037244806451878172775, 301441053902914629527712898768542983, 378035284744974034945324397696721155, 419576275536575827738339858285987912, 461114569782731733460615332370590792, 213178551063729568213059560969207880, 134160859401164305306489244410257414, 385777931162236814932119274966493348, 136670684953655763156170871509554307, 134035280247764710405765226207123620, 134035280207802570650262296061810852, 298763775912594609226932464893821125, 213008410863645242244941995825073384, 341642057426638311149601802788511974, 168755987600433210713741161752696967, 207741750100664686712429867830486310, 346639258894548854125818061775900736, 140651267531687389207823812682323969, 211634356847198965352841686736536901, 252151159109587742754957534939951466, 127258414189971568974272926141715553, 170144307595266968976785611595811204, 252151159109587742754962679266324677, 213007140737002037649165412306588769, 207733709290785449920443556203465766, 211674840111133301358674214612309123, 181896571357796071017208259741331818, 97767715190656881112423563970838636, 41660203261748670436046286791642115, 209356657347794892878453877209341992, 503778530760238515473591233774032003, 332444149254723698729806573859769732, 7790203203846514248665291465821248, 49492922192385879025863776106875969, 422040262460364592777783654482974851, 49534836211592456446019609366202411, 255886762986043910585306492665237602, 49534836211592530131919713705528385, 255886729751570010333280076847812706, 7996460304736562822939160865998976, 126159440185787526771898684671405123, 49534834941956841023433677248802117, 170250587067494887500311687942313091, 93469151422197184428810947563499717, 140369648550906943695926141510881315, 3898198062433857821459901765943392, 51973714339623272454954648511677665, 255886882169537240012533634028441701, 4386551517435616644632955570033804, 170129168798876995272038333656957955, 211668501703625775867818107766840517, 45514999759152951802465250788345894, 506455614161580183454050849599357026, 41741412136855451665240602508793222, 84381168562317123510754068339398754, 127262100415110975461705969262724323, 255843942710537636384844998821186600, 506743529239140697222125912101925068, 83360916643548677358726925790483461, 84384966862244035665616170599553188, 127252115398960752293223260314997891, 84383706646397408751471814108027044, 127252115476226018681030973387379843, 49533527677285254538909348505098404, 84624672476472433898657946385192034, 332555745944169237748995151656655011, 125920805963883401132710334397777090, 168797979596270286687618956277094564, 84382433853174283183723519639920646, 84623404825871993558357125040740515, 84384971630254818464326422688176259, 127252115398960752293223260314997891, 84383706646397408751471814108027044, 127252115476226018681030973387379843, 255886762986046275251763312263731364, 41822733849521499967691264483265601, 56116723679030305511488684973789282, 3098219778447669491173815574626380, 472876987369204873642178985479701509, 7794006271626339470222142451417192, 218538262260991957463643212107353153, 8290675099542269048354645836071168, 306721226059756658699790619788772359, 10883267226513848585717397122482400, 41822700459925162273637857137591303, 13319691844947859786416975264256098, 467805393298333084054224498769069063, 212087226451758336053964347315126464, 421997322334261177949716009048124458, 49418098590453237989336393600634251, 1560556079524003]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p32 : Cov NN 13 0 12 [(4, 12), (8, 1), (9, 12), (2, 12)] := leafcov NN 13 0 12 7 dp32 _ (by decide +kernel)

theorem p22 : Cov NN 13 0 12 [(8, 1), (9, 12), (2, 12)] :=
  nodecov NN 13 0 12 4 [(8, 1), (9, 12), (2, 12)] [5, 6] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12] (by decide) (by decide) (by decide)
  (fun w hw => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [p23, p24, p25, p26, p27, p28, p29, p30, p31, p32])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp33 : List ℕ := unpack [1787865233612159930395040665403616]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p33 : Cov NN 13 0 12 [(8, 3), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp33 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp34 : List ℕ := unpack [1745962142236268423505612243136]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p34 : Cov NN 13 0 12 [(8, 4), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp34 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp35 : List ℕ := unpack [1705041154563634749107241120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35 : Cov NN 13 0 12 [(8, 5), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp35 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp36 : List ℕ := unpack [1665079252538735037972608]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p36 : Cov NN 13 0 12 [(8, 6), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp36 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp37 : List ℕ := unpack [1792661089824509419902948016881760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37 : Cov NN 13 0 12 [(8, 7), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp37 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp38 : List ℕ := unpack [1705041154602190226028953760]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38 : Cov NN 13 0 12 [(8, 10), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp38 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp39 : List ℕ := unpack [506456960195381773076568750365573248, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39 : Cov NN 13 0 12 [(8, 11), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp39 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp41 : List ℕ := unpack [1792660204622668713748574207279264]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41 : Cov NN 13 0 12 [(4, 0), (8, 12), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp41 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp42 : List ℕ := unpack [41700728695273075980486091215997313, 470109573219808127669594597166744706, 127257029812710025650610734587087937, 506331503245040585800434782535060516, 9585038314367430097636095787434188, 127252036248063504417746641184949253, 126079341672648048193217866391193636, 265308103214311089418304785712820550, 11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42 : Cov NN 13 0 12 [(4, 1), (8, 12), (9, 12), (2, 12)] := leafcov NN 13 0 12 3 dp42 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp43 : List ℕ := unpack [1792660204622668713818942951456928]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43 : Cov NN 13 0 12 [(4, 2), (8, 12), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp43 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp44 : List ℕ := unpack [85714825185799790213094558032464257, 470236459667161926438827365942429699, 49530916856147282727622824528516199, 130299392459621587374648921353715909, 333980337507471033205830195365284867, 128686980620521410985857633610730537, 458667682145144505118820420116578432, 44225918059596402018985865723907168, 265055718582988371896580612138468748, 6497192594458618467388469998157964, 127257029812710099646862612367543361, 128675490101915462005227992857677924, 12185016693013455323306968903627048, 127252036318294573340880942822130693, 12912254648248797220]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p44 : Cov NN 13 0 12 [(4, 3), (8, 12), (9, 12), (2, 12)] := leafcov NN 13 0 12 4 dp44 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp45 : List ℕ := unpack [1792660204622668713994864811901088]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45 : Cov NN 13 0 12 [(4, 7), (8, 12), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp45 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp46 : List ℕ := unpack [1792660204622668714030049183989920]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46 : Cov NN 13 0 12 [(4, 8), (8, 12), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp46 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp47 : List ℕ := unpack [506456053748696883350957196576882880, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47 : Cov NN 13 0 12 [(4, 9), (8, 12), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp47 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp48 : List ℕ := unpack [212080682548352964055154058380509408, 1414]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p48 : Cov NN 13 0 12 [(4, 10), (8, 12), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp48 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp49 : List ℕ := unpack [506456053748696809566232770271838400, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p49 : Cov NN 13 0 12 [(4, 11), (8, 12), (9, 12), (2, 12)] := leafcov NN 13 0 12 2 dp49 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp50 : List ℕ := unpack [255886776833226263604373200885024993, 421997322031957704538624514431747116, 170096095979263609561935699584912779, 255886880621773361181201467346845893, 140651106566581408400984160652694668, 124752204339748858146934964775628101, 3898118834260756460247344144750624, 333980337507481724257185363983041761, 170252171977706810784450369896420393, 504144766499323825392725322873581765, 83360837406856504827680873497234435, 211668501703625775859020879933674627, 7954554716560878265715041319880742, 127266184498871888565798270798206021, 213008448198851361637091409289128100, 170130363438664207869012476977975302, 213008448198851361637161681639538885, 418142400421484910719460024791631878, 512824254996548334476641900782006667, 212087221420391990571615015467494476, 83326639121080259644694816044911978, 255898335399618167118746666761531778, 1790403010645691434455101939581036, 7836655740876715426872594618549252, 170252092672173043782352385698074726, 506456963487396803178635801408975045, 140441915898604037028117742460737700, 458667682145484515505587034571964544, 170340793438301163655506960753757344, 83326598269057745742037302229663941, 265056985914281067617022358473290116, 84379901215233746655596416373751980, 7912722206858794684009516932106275, 126201036246326836893979814512628869, 506743529312619509983609253288685765, 41781976956062754070498902503592965, 460898749680186493023154068704831586, 255892038038419721147125505412402241, 213008454583227612348423823890091072, 7996461350496432225644466573214058, 255886763215885831220624026711138532, 7996461350496432225644535198556256, 513150192269387331609669219745411362, 182231274213400330510647161958764908, 470109982124570251935302510582961163, 501138020519627546094252168051033125, 223728021141498636826957147233484876, 503734168909000406672284354216338698, 513156697607917494376974809959694476, 470110881766330833597193929570526474, 295968729980772768998333646689933376, 124865014022038876591783302552367400, 376449331288062597240556339859861800, 427400046645150258700479851867940236, 7996461350496432225644598616433035, 334910920679209476142273303483293925, 300103682519669304894825418114471009, 168755987754841671643770772132004036, 83279626263899447651390309198339302, 7790202317746800208345991412423876, 255883077683358295806949376658707587, 214190137520475194394643590411392231, 503777071072868795507333310493887553, 93469116797312530735963374840320098, 170088524659485840254257892409117734, 1338718380555032935158497109181637, 127454904631686278958539566192169061, 503778300309810780935436070601239877, 470110894531188449789939926506147204, 5196582805675287956806741134508130, 53261726592229784628410288900711681, 132416298625449446257666685881390121, 506457321400581531602953239510790275, 57603392938731302733315178204504067, 125919542503118976859601928091369664, 127252154962234451206134941414950084, 170130128079332007622139109419886756, 127252115437535782108215406092158149, 170130128081746547196758100453398692, 126163088196772323706621900713166021, 170096095979263620020432381826570404, 93469116797312530736141840731439301, 170088524659485840326315486447045670, 1338718380555032935158497109181637, 255851514111168192905662874844827749, 503778300309810780935376458566699264, 130266514480729294832583279519993220, 333610147948758842406479708235530336, 53273056204857207591488769297260585, 170177034908642020309234757404889189, 4388809871831376123353881269874828, 249286502523088455957289326906279944, 166361477157523539529960793994004512, 127255721276055874792996500900251680, 506743529306535988157295872222368865, 213343274080722257311855752038585349, 84381168865833974889537733306384544, 127263368065711203691107467073225987, 125074135492607548378920552551844905, 506743529238875038445881387452149957, 57252291907668752426043363391708165, 8290675099542269048354645836071168, 306721226059756658699790619788772359, 10883267226513848585717397122482400, 41782135640717858932789962635019271, 84382442402701331908280072260490338, 341642057427006668743737236879612067, 41634757373027395234419064386361479, 84381165158884719398032577649475776, 134163435749374120081770496460391620, 84382435285440584060759454160814272, 217240185494354845267453924201240707, 8290675099542269048354645836071168, 306721226059756658699790619788772359, 10883267226513848585717397122482400, 41822700459925162273637857137591303, 305545959330722212811978535845662818, 348341837160407032774235202325060618, 425975017815613423420126784548871561, 293689533977866363783201436926643595, 175573653797256130444127588053193825, 298721871373022570642536237491101702, 249392563393686706994278847291265256, 466463733334469940663607578861772103, 97405046562159353808573789333685472, 56229311809671441335847374005862592, 514121061560581813154373027856724001, 4388809871831376112082821935334434, 166278177563752688999388510695851012, 291013519569852744554797563018155040, 131154982369873907114204783878246498, 255886882177707226870660921723066532, 506457321400581566188346577902572684, 55857875021429894236907443219075075, 170136660799679841464847787379233803, 168757455669022538667414548229718213, 470405303665421604051589640200655244, 514283327221788268092314974454808738, 384728479950672503287128437541575686, 510641673670853968544158171179221228, 249611030977779614255095809288707080, 7801215118469547280022322008951840, 254503834591373851676263885318557793, 499882882898923329449308728252700802, 83173335215192229002188146195039234, 213046471331200285789245776889644064, 42838991045754669130232535223309702, 213021403281296040578029705117440064, 506456972420039661228014356399202694, 11779253410341928968187247618752770, 512989206595831193370990932175913986, 57292896338469692284603681494675653, 207747895313662179039839280505686113, 127335506507996453982859953073983552, 212932349469081860818702501301879938, 209155068831072152835979885539406186, 506467223528179133839499317653738886, 83279628540574490280670513128804353, 97479800809780096733849670860746051, 7996426840381997838982901448966499, 125074217263187218608844808385858595, 507591393318807384098919411441938625, 384728472523032267580439968301974567, 1350534441998179892960040763719713, 207737960774966516464085175261825029, 127218880345324446137370446204668992, 7953482579602030544400539211339940, 291017170408562910399212899860122662, 7953482579602024744051096372352097, 91029994555673501881163829632732200, 254503834212929271276162863659712708, 91029994555749386930555834523981954, 132611583626799800257072748741984452, 84496762445190279673473113173006500, 1790044434825068536520471857901644, 7796054094086600863670541681367042, 43295540862330853572307106981451906, 99143032910325423717562098388044161, 166290649781609214616478470720522273, 5196193048867271531230890959245344, 92170922223115140323825365111838881, 170252092672173043710294782031238275, 506456963487396803178635801408975045, 140441915898604037028117742460737700, 458667682145484515505587034571964544, 134035280247764710490129528370891936, 255844897280515774002545625242015908, 513151386650659369942659084195336256, 83535842394532174511172700964203852, 384518999494449092918481663564132742, 384351906021833141851678391743685900, 514405015295033933854636867393433900, 418441811306277674240492015507740681, 7802484005452543143763167784501440, 45891689291598267386572355146061954, 99143032910325423717562098388044161, 290905774386445077701210382621804577, 5194045298974920319963083953048640, 132411222876760054444936711663294625, 255886882092090429693195647715748004, 213378758078333593710354486022837388, 166290649781609214617886153767914886, 208139791999738304863393278007253024, 213015065028294890494838366615573635, 83326598269057745742037302229671942, 265056985914281067617022358473290116, 84379901215233746655596416373751980, 7912722206858794684009516932106275, 126201036246326836893979814512628869, 506743529312619509983609253288685765, 41781976956062754070498902503592965, 460898749680186493023154068704831586, 213178551063729568357182238326361153, 127266184498871888561637777476755462, 213008448198851361637091409289128100, 170130363438664207869012476977975302, 213008448198851361637161681639538885, 420738548810857771297492208565127174, 512905384633716236369705406527025547, 513151421540406280248978032050580620, 424676943590323845159663776929523875, 126163088196772014366714351457570187, 211870293434804698361228299406940324, 211668738267009530726148799749007656, 339041001689408766650964252697954310, 170130567738704230630663677612010825, 255886763215885831220622930342849861, 213008448198851361637126493074365568, 255886763215885831220625126353800198, 338805179063685096933710241506665536, 255886763215885831220627190085725513, 93469116797312530736148434623176832, 301444938372532682596854576580824103, 254503913442311150234510177752842436, 97397887946679880141344955984649479, 140651106527973559342512475402862784, 7996460304736562822619992876428613, 213378758078286110377050974686949442, 470109982124571430434894439872728454, 250532130559447637326417826515386466, 50665578151067937805582130909249729, 209365224199934640557275556136195111, 506456963487141491089319323668518019, 124752204339755726104876691762845860, 213008410866358011243471051095583776, 255844889887910031665333139670278374, 207940454176285632587023448210050113, 170130567738704230630657078497487010, 255886763215885831220622930342849861, 213008448198851361637126493074365568, 255886763215885831220625126353800198, 469989073564236234770666802746106944, 514486256387985587791322707004566924, 140651106527973559342512475402862946, 127454702803787428331905869828697413, 213378758078286110377026927266764964, 1338718431486165631822680930913670, 1338718509084896269915450742544547, 290810459032185890496865204526255176, 170137726586333330391683931903791202, 423674587292827478124745720683963589, 255844858720706596597280521277440064, 6496870375692694870396697022930183, 212965578190337101809752622790614114, 341517754398438172230575874667421926, 134035277691037473413698995794217063, 341517754398560882432564514946883590, 336495597619332154015247794444704871, 93830518536385661019550227283087432, 93871085910205584645324656443819138, 93911650650680346272006566086479883, 7996627466575414849253810471339136, 213015187664186882286651217900768328, 170424458377916226723955902511417610, 213017638665702987225957547614732485, 213015065028294890494768074229647366, 255851514111168192903027590987587590, 301444979294934645627841963330013440, 298765085391986617197383365097953443, 175573653797256133938636284121713896, 381798619871450878754329118050951174, 83279622539389922414605548560324745, 1637024870791743226346632774984900, 422011474509403658284126092191205382, 470109539874010493121612302254122337, 126159440185787526771898674201302124, 503777071072985674077784582338784581, 255886776833226263604518336412913762, 126159440185787526771898679225058348, 49534834941956841023431478225546565, 170250587067494887500311687942313091, 470109579408447928996617998082126021, 140369648550906943695926143330096236, 3989698928266996581859223383605344, 384270690937906303079398226586207235, 209356657347794892878453877209343233, 503778530760238515473591233774032003, 332444149254723698729806573859769732, 7790203203846514248665291465821248, 49492922192385879025863776106875969, 422040262460364592777783654482974851, 49534836211592456446019609366202411, 255886762986043910585306492665237602, 49534836211592530131919713705528385, 255886729751570010333280076847812706, 7996460304736562822939160865998976, 126159440185787526771898684671405123, 49534834941956841023433677248802117, 170250587067494887500311687942313091, 93469151422197184428810947563499717, 140369648550906943695926141510881315, 3898198062433857821459901765943392, 333980337507481724257185363983041761, 170252171977706810784450369896420393, 504144766499323825392725322873581765, 83401402226063808168528767999806467, 84382431571507205325191527548523651, 84379900900567094091169697454135459, 211630545340917424463316480407210019, 207910163022674572284551040033233286, 6496881793202736264707061321926688, 52047238151883328213820617555938369, 126282165962112696031287917667229794, 506455584762883522972180483036885189, 290986912759229749492720151513011590, 10386340918360782843499775720067136, 41822581614054803687526655084072001, 9095879891414822759678728397295714, 41822660733687584802624841203190849, 211668501713297477498504578567671906, 255844889888240573478278180214245414, 254716925890835991596427864646519873, 7789715879763088226097576130316544, 49491654541710090626893391300038753, 7792539630934241385425193056344194, 254546815673389665010237123495889985, 10391223361402368722797914470091841, 41822581614054803687526655084072001, 9095879891414822759678728397295714, 41822660733687584802624841203190849, 170130128082958895755640882833035362, 291183596792708033994028901892949189, 306721228575650308900709821105408032, 514121061560581813154373027856724011, 387044600356412872605511189168919554, 5694447435876380084631508569137516, 472877263389897794931063070831739910, 514283327221788268092314974454808744, 384728479950672503287128437541575686, 510641673670853968544158171179221228, 291149405846058235283339779922467848, 347084491377449692252912067794798624, 510644254923363826155345038602673162, 513156573659248835938940824993333608, 126159440185787526771898674167457955, 93469116797312530735798756396379461, 1598009425432579110]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50 : Cov NN 13 0 12 [(4, 12), (8, 12), (9, 12), (2, 12)] := leafcov NN 13 0 12 7 dp50 _ (by decide +kernel)

theorem p40 : Cov NN 13 0 12 [(8, 12), (9, 12), (2, 12)] :=
  nodecov NN 13 0 12 4 [(8, 12), (9, 12), (2, 12)] [5, 6] [0, 1, 2, 3, 7, 8, 9, 10, 11, 12] (by decide) (by decide) (by decide)
  (fun w hw => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [p41, p42, p43, p44, p45, p46, p47, p48, p49, p50])

theorem p20 : Cov NN 13 0 12 [(9, 12), (2, 12)] :=
  nodecov NN 13 0 12 8 [(9, 12), (2, 12)] [2, 9] [0, 1, 3, 4, 5, 6, 7, 10, 11, 12] (by decide) (by decide) (by decide)
  (fun w hw => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [p21, p22, p33, p34, p35, p36, p37, p38, p39, p40])

theorem p10 : Cov NN 13 0 12 [(2, 12)] :=
  nodecov NN 13 0 12 9 [(2, 12)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 10, 11, 12] (by decide) (by decide) (by decide)
  (fun w hw => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [p11, p12, p13, p14, p15, p16, p17, p18, p19, p20])

theorem p0 : Cov NN 13 0 12 [] :=
  nodecov NN 13 0 12 2 [] [3, 4] [0, 1, 5, 6, 7, 8, 9, 10, 11, 12] (by decide) (by decide) (by decide)
  (fun w hw => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10])

end PEqualNP.Outside.L_lib_29987

theorem PEqualNP.Outside.L_lib_29987 :
    let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 10], [0, 12], [1, 8], [2, 9], [1, 2], [6, 11], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) :=
  PEqualNP.Outside.L_lib_29987.final PEqualNP.Outside.L_lib_29987.NN 13 0 12 PEqualNP.Outside.L_lib_29987.p0
