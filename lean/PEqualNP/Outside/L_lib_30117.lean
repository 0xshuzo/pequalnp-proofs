import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30117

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

def NN : List (List ℕ) := [[8, 9], [2, 7], [0, 7], [10, 11], [5, 6], [6, 12], [1, 13], [0, 3], [3, 4, 9], [3, 4], [4, 5, 11], [4, 5], [1, 6], [1, 7]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def dp0 : List ℕ := unpack [254503914826569076711653998156876193, 7835482453319088992715168702013864, 44138328997501996199381591827683458, 332433899180252559560659571633849575, 9089340847729285330883677802073120, 296496163159777399495170167364916321, 548193300170127093772354990441137280, 251990087207163970462497307191413891, 90912232181302990065837437782236583, 511451869834501990070403794348547268, 467513384201121850829452441597183139, 9095564402809840655785713618747660, 474049879689351851731546280078611553, 220683285371921030381074856654504164, 129930627832951170083102363818790310, 298721872654558066766210766097069282, 9134856265274875433479915679261096, 83362213994847075141505908755141730, 127220193792174834254961565587808419, 213134058217374170221069837544073477, 424929438759624360430489590554433574, 213134058217336753276411570708219235, 255890688528961386584376698527029286, 57323641857098485488302415007514817, 174149884029062133038184634674939912, 255884305950806004467479566495220933, 174149884035286455269436191498344612, 255884306028180798697679119781692613, 208186343544539188984069136173799588, 461356659220364465500896518868209696, 415725236077321080028831033114758348, 415721266963279030621477244414340205, 211720478249158911734484574122546274, 461356375772031419177704770059240544, 9492497304699432702904336406023372, 12225670878435165130821531948155043, 426015613848415295344405371905478058, 10559732915120929099888453635814795, 292315400488792667782539172910471266, 9134856265274843186889795718777920, 292316591543100618895791716617688162, 9134856265274778902508716815551552, 83402778814054384246961326291948642, 9134856265274916961562277412347043, 83402778814054387705725840112489570, 9134856265274990751916271971115171, 83402778814054390011568849326183522, 10432930479908771518082784930635939, 334098670845343169346470478199657570, 44142171756663365531436556090477632, 250609458145244895660978960689530054, 257061797252590707729629966122360870, 49571556071107706872463040665682177, 333856110074660009885330864265594888, 11731077654504611147912170752314432, 333856110078286352523596726929625186, 11731077654617947943501042237443136, 333856110080704314843290427570950242, 11731077654693505807226956560862272, 375394484951401968102384375072723042, 338920569944035204493930861457181760, 9249301201344089277453300280926602, 249571573036388730032965719405268006, 349638560707281238695081584271527949, 340261586001721039449817793284184416, 340303460261525211612650073759949226, 511731652865922741440987569273708970, 424676942279623649215946059236356423, 58942029344361831478833477903067372, 424676942279733662204289153444710408, 58942029346779683118062736252479724, 375687312231555712795767896595859464, 297382195102206336775307449888541760, 211634272976611367405201015081082250, 249397943053294490073796474269053255, 179377960143637871749575178120828001, 10841190646998812784338063844218884, 220683245757839773248907353572643174, 254503914826569076711653998155926918, 50910195100069180984206527528182184, 125923346372839280293568709425989641, 211626939189170954535659555577403556, 97405179261558312629441403866591560, 258853228873620945056461746463768740, 307935349247583930203548154333238445, 470190707957700435945495297941214630, 298762630976762728801797300589792583, 253214520082312506145027127906834669, 49529971306598440224459899715104071, 137606456403418767136613716771047588, 10843849781877977376535685316547851, 470231227049251310712559818914499690, 425891313179907380145416817112885256, 41781968554075684607079524304167307, 9627937817320621762180005218228388, 549621849310428721197355850847585288, 341642064666970528008984850921128166, 250735438230654973586081111804909805, 457262299767433085567684647568251010, 338920340801825805192256369809462380, 124904601030882854595956467447112074, 170582881130293236993984300564328673, 307930201815342795659757109969428485, 10922362454944123953824966280118509, 127218926177922698957106783968166310, 83362410986068918917345955520195912, 7836819271088187504636536533817508, 83321650338778747912865561143746658, 127222736557590292948708027533732099, 255890688528967114046384485306802406, 213134058217458016758488122512179425, 255890688528968470134101002994849830, 213134058217533578080978551763435745, 306804685229177763617242602352416806, 167614036497099748153604369315933290, 9627925538151432777332274655039685, 125150469624533292061291674112234531, 10884371314354967882537033991062756, 415723885286359803028768988451680426, 220683245756591848985868884060016005, 505356849849236947619736050232037484, 140407526162624517697848663471034499, 15792401557791053880775584735363236, 140407526162624517697848663471037571, 140407526162665876488991171209658628, 140407526162624517697848663471039619, 140407526163912581240468757546074436, 505356851167080646496627469123071108, 298721872654220671283283945756734595, 292273813451863082433714753965663657, 48528688221100991954283372632805440, 463458138869806721215590759735068681, 296083138191977883119266895915823468, 170582881130293236993984300564481088, 168756032090114989120684082836084773, 83281043744016160246662399940108550, 345620068690476503609073100994650308, 83281043744016160246662400037819712, 345620068690476503609073103142133956, 345621377233058974760391409384232256, 6537408238685382085582680549954880, 250735438506210847766889926240770178, 140647591009196549639499909934813248, 306760238229999927446045461621774373, 58942029346975366363989263311342986, 211634275294573043399848933319608329, 249479231148185241011619279008936263, 183272186501359110327113840704328801, 349557431028019487796120117482395656, 168758567391353225664271537880052928, 212085843871144642867134743634684166, 89616640927492275816566824695300321, 415721267003242272688190715911701894, 299938970696569230460777846425127941, 548088036651242706023950636656105474, 210491286722582840476607452344059108, 89621761017278834073251138268017894, 127419173932220592650179748000341189, 89702890655693440754946761585569095, 127500303570635199331875537005485253, 166356650583623170233058570190301414, 461222325313671667783702855620463685, 415722618988469897147514040541677736, 347001724791520432868960694233771107, 470231227088012494803953866829565248, 167457920815709199598306170764591372, 41822622424074267138232033020485893, 7797572906498926419155737238574211, 296302165810870620016987161093248097, 548088117197022284360694112103465152, 553271336242488871689220630018792585, 254511483406548014644006515581990087, 124830635507116374066699667882882407, 415721267003204492602679728620636324, 297382362461245088419269182726736901, 249565151643254649351325832091734080, 49337285857130320639580068409054337, 292359567674827509032577846960294052, 345618760108320981489407411654626368, 511451869834501990064878366055601472, 125920811070348504528683572001932451, 336242024292286192464201966650928456, 338960903142729055074527858244198762, 470231227049144693141354580222809096, 470235110243314044461318094753736712, 342899527169439251197030766008641544, 347001724791520642844722682758566048, 347003193020095274609107045783539008, 347001724791518025604602960372927808, 348343099704536513086489061073718592, 554693599134120056565437442449313088, 338963472133101851360719764443998216, 380458715670183312560443912147501322, 291057981661750025537563807432320394, 548088117197022139203265705887829024, 298722103063731092496848675572554889, 48166048671463917331753216142155178, 10800586253385034174495914651226182, 338963472133180035588927414471856298, 10716877874647900575852676007657738, 249606984113061919313148505109991462, 10716877874645165669461223399299201, 342940091988645302575681752896049190, 10716877874645173808693797073323200, 342940091988647666064802480816066598, 511647913425954584945006320417899712, 252030771651847861662452628401074499, 207898513778689527994454170444794892, 254957505042752896576013540589278305, 124821843270294800202303822721223692, 212979290918788255965498493148207233, 48029185797332960381916006891783264, 167573431747195283190420293801060579, 213092109229104068280346864020231301, 11851430263623832638000842989961412, 213092109234968989376320526507808866, 172812627886712869728012853364981988, 83365977293880885909337201640048646, 127219043744669412576018638094804227, 341640789935757707272991721266621768, 10553356048990267865695184107254122, 292315400488797647235845686686915682, 7836782050641133861324170596617280, 211667505397398568715000151441413218, 338921607251957634212915072358164776, 347001806565938118728413814978838794, 349598036740095232631678849931914560, 426060064285766397044863397985793344, 83362216274854240991757701294129421, 211639628265431718970364049576170627, 83362216274854243591219049949956103, 213008409670497683511458712539894915, 345618760147007865442625355453047112, 415721269519056793020248126735390016, 339203347819205356543500662845047013, 128881165337340338669153783615914115, 83243214682870508564541719642671108, 44139756502056709265500728998271169, 249519392898103403751331754194273478, 547799253833549488695483567498859617, 341642057466673364239584284905577600, 254546787013685136704551093070397709, 375361934974183878615532229869612295, 57603390428882397058932642553138240, 90914795583862512273139014347884554, 10716879112622994331853776523297185, 342940131603935818619320848745500678, 256126598083896038784954088200210624, 342940131603935818619320848745500771, 256126598083896038784954088200212672, 256126598085143962237780732447559781, 340260245046619212587810677613267975, 254503914826569076711653998153963528, 7835482492005895812004157008650536, 212085843871144642860385694573140098, 127222738101004876037469238630351041, 7235021729297613461668]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0 : Cov NN 14 1 2 [] := leafcov NN 14 1 2 7 dp0 _ (by decide +kernel)

end PEqualNP.Outside.L_lib_30117

theorem PEqualNP.Outside.L_lib_30117 :
    let N : List (List ℕ) := [[8, 9], [2, 7], [0, 7], [10, 11], [5, 6], [6, 12], [1, 13], [0, 3], [3, 4, 9], [3, 4], [4, 5, 11], [4, 5], [1, 6], [1, 7]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) :=
  PEqualNP.Outside.L_lib_30117.final PEqualNP.Outside.L_lib_30117.NN 14 1 2 PEqualNP.Outside.L_lib_30117.p0
