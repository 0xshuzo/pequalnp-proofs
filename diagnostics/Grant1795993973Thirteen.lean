import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_211

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : Finset α) : ℕ → Finset α → Prop
  | 0, available => goal ⊆ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : Finset α) : ℕ → Finset α → Prop
  | 0, s => s = goal
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨goal, h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + goal.card := by
  induction k generalizing s with
  | zero => change s = goal at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : Finset α} (D : α → Prop)
    (hd : ∃ w ∈ goal, D w) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = goal at h; simpa only [h] using hd
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = goal ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live


abbrev W := BitVec 16
def ops (x y : W) : List W := [x &&& y, x ||| y]

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 16 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 16) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 16) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 16, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 16 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 16 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 16 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 16 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))


def goals : Finset W := {1981, 63554}
def inputs : List W := [15,240,3840,61440,4369,8738,17476,34952]
def samp (k : Fin 16) : Fin 4 × Fin 4 := (⟨k.val / 4, by omega⟩,⟨k.val % 4, by omega⟩)
def A (u v : Fin 4) := (1981 : ℕ).testBit (4 * u.val + v.val)
theorem input_rows : ∀ k : Fin 16,
  inputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by decide +kernel
theorem goal_rows : ∀ k : Fin 16, bit k 1981 = A (samp k).1 (samp k).2 ∧
    bit k 63554 = !(A (samp k).1 (samp k).2) := by decide +kernel

private theorem finish (w : List W) (av : Finset W) (hw : represents av w) (out : ℕ)
    (z : W) (hz : z ≠ 0) (hz' : z ≠ BitVec.allOnes 16)
    (he : ∀ k, (w.map (bit k)).getD out false = bit k z) : z ∈ av := by
  have hval : w.getD out 0 = z := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [read_bit, bit] using he ⟨i, hi⟩
  have hr := read_wire w out
  rw [hval] at hr
  rcases hr with h | hm
  · exact False.elim (hz h)
  · exact ((hw z hm).resolve_left hz).resolve_left hz'

private theorem compile (gs : List Gate) (out : W → ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ z ∈ goals, ∀ k, (gs.foldl step (w.map (bit k))).getD (out z) false = bit k z) :
    build basicOps goals gs.length av := by
  induction gs generalizing w av with
  | nil =>
    intro z hz
    exact finish w av hw (out z) z (fun eq => (by decide : (0 : W) ∉ goals) (eq ▸ hz))
      (fun eq => (by decide : BitVec.allOnes 16 ∉ goals) (eq ▸ hz)) (he z hz)
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ t ∈ goals, ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD (out t) false = bit k t := by
      intro t ht k; simpa only [List.foldl_cons, hstep] using he t ht k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 16 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all


theorem joint_live (C : Circuit) (j : ℕ) (hg : Monotone2 C)
    (hr : PEqualNP.Represents.Represents A C)
    (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output := j}) :
    ∃ s ⊆ inputs.toFinset, live basicOps goals C.gates.length s := by
  apply compress
  apply compile C.gates (fun t => if t = 1981 then C.output else j) hg inputs _
  · exact fun _ hu => .inr (.inr (List.mem_toFinset.mpr hu))
  · intro z hz k
    simp only [goals, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [if_pos rfl, input_rows k, (goal_rows k).1]
      exact hr (samp k).1 (samp k).2
    · rw [if_neg (by decide), input_rows k, (goal_rows k).2]
      exact hc (samp k).1 (samp k).2


abbrev Small := BitVec 4
def localOps (a b : Small) : Finset Small := ([a &&& b, a ||| b] : List Small).toFinset
abbrev allBits : Small := BitVec.allOnes 4
def constant (w : Small) : Prop := w = 0 ∨ w = allBits
instance (w : Small) : Decidable (constant w) := inferInstanceAs (Decidable (_ ∨ _))
def weight (φ : W → Small) (x : W) : ℕ := if constant (φ x) then 1 else 0
def mass (φ : W → Small) (s : Finset W) := ∑ x ∈ s, weight φ x
def stock (φ : W → Small) (s : Finset W) := insert 0 (insert allBits (s.image φ))

theorem build_lift {T S U : Finset Small} {d : ℕ} (h : build localOps T d U) (hu : U ⊆ S) :
    build localOps T d S := by
  induction d generalizing S U with
  | zero => exact Finset.Subset.trans h hu
  | succ d ih =>
    rcases h with skip | ⟨a,ha,b,hb,hn,z,hz,tail⟩
    · exact Or.inl (ih skip hu)
    · exact Or.inr ⟨a,hu ha,b,hu hb,hn,z,hz,ih tail (Finset.insert_subset_insert _ hu)⟩

theorem weight_le (φ : W → Small) (x : W) : weight φ x ≤ 1 := by
  unfold weight; split <;> omega

theorem mass_insert_le (φ : W → Small) (r : Finset W) (a : W) :
    mass φ (insert a r) ≤ weight φ a + mass φ r := by
  by_cases h : a ∈ r
  · simp [Finset.insert_eq_of_mem h]
  · simp [mass,Finset.sum_insert h]

theorem stock_closed (φ : W → Small) {a b z : W} (hz : φ z ∈ localOps (φ a) (φ b))
    (ha : constant (φ a) ∨ constant (φ b)) :
    constant (φ z) ∨ φ z = φ a ∨ φ z = φ b := by
  simp only [localOps, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  have la (x : Small) : allBits &&& x = x := BitVec.allOnes_and
  have ra (x : Small) : x &&& allBits = x := BitVec.and_allOnes
  have lo (x : Small) : allBits ||| x = allBits := BitVec.allOnes_or
  have ro (x : Small) : x ||| allBits = allBits := BitVec.or_allOnes
  rcases hz with h|h <;> rw [h] <;>
    rcases ha with (ca|ca)|(cb|cb) <;> first | rw [ca] | rw [cb]
  all_goals (try simp only [la,ra,lo,ro]) <;> simp [constant]

theorem contract_aux (φ : W → Small) (hom : ∀ a b z, z ∈ basicOps a b → φ z ∈ localOps (φ a) (φ b))
    {T : Finset W} (nc : ∀ t ∈ T, ¬constant (φ t)) {n : ℕ} {s : Finset W}
    (h : live basicOps T n s) :
    ∃ q, build localOps (T.image φ) q (stock φ s) ∧ q + mass φ s ≤ n := by
  induction n generalizing s with
  | zero =>
    change s = T at h
    subst s
    have zero : mass φ T = 0 := Finset.sum_eq_zero fun i hi => by simp [weight,nc i hi]
    exact ⟨0,fun _ hu => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),by simp [zero]⟩
  | succ n ih =>
    rcases h with skip|⟨a,ha,b,hb,hn,z,hz,hout,r,eq,tail⟩
    · obtain ⟨q,hb,le⟩ := ih skip
      exact ⟨q,hb,by omega⟩
    · subst s
      have nz : z ∉ r := fun hr => hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
      have hz' := hom a b z hz
      obtain ⟨q,hb,le⟩ := ih tail
      have m1 := mass_insert_le φ (insert b r) a
      have m2 := mass_insert_le φ r b
      have mz : mass φ (insert z r) = weight φ z + mass φ r := by simp [mass,nz]
      rw [mz] at le
      let S := stock φ (insert a (insert b r))
      have ha' : φ a ∈ S := by simp [S,stock]
      have hb' : φ b ∈ S := by simp [S,stock]
      have lift (V : Finset Small) (hV : S ⊆ V) (hZ : φ z ∈ V) : stock φ (insert z r) ⊆ V := by
        intro x hx
        simp only [stock,Finset.image_insert,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|rfl|hm
        · exact hV (by simp [S,stock])
        · exact hV (by simp [S,stock])
        · exact hZ
        · exact hV (by simp [S,stock,hm])
      by_cases c : constant (φ a) ∨ constant (φ b)
      · have got : φ z ∈ S := by
          rcases stock_closed φ hz' c with (eq|eq)|eq|eq
          · simp [S,stock,eq]
          · simp [S,stock,eq]
          · exact eq ▸ ha'
          · exact eq ▸ hb'
        refine ⟨q,build_lift hb (lift S (fun _ h => h) got),?_⟩
        by_cases ca : constant (φ a) <;> by_cases cb : constant (φ b)
        · have cz : constant (φ z) := by
            rcases stock_closed φ hz' c with h|h|h
            · exact h
            · exact h ▸ ca
            · exact h ▸ cb
          simp only [weight,if_pos ca,if_pos cb,if_pos cz] at m1 m2 le
          omega
        · simp only [weight,if_pos ca,if_neg cb] at m1 m2; omega
        · simp only [weight,if_neg ca,if_pos cb] at m1 m2; omega
        · exact False.elim (c.elim ca cb)
      · have ca : ¬constant (φ a) := fun t => c (.inl t)
        have cb : ¬constant (φ b) := fun t => c (.inr t)
        simp only [weight,if_neg ca,if_neg cb] at m1 m2
        by_cases same : φ a = φ b
        · have eq : φ z = φ a := by
            rw [← same] at hz'
            simpa [localOps] using hz'
          exact ⟨q,build_lift hb (lift S (fun _ h => h) (eq ▸ ha')),by omega⟩
        · exact ⟨q+1,Or.inr ⟨_,ha',_,hb',same,_,hz',build_lift hb (lift (insert (φ z) S)
             (fun _ h => Finset.mem_insert_of_mem h) (Finset.mem_insert_self _ _))⟩,by omega⟩


def atRow (code : Nat) (i : Fin 4) := (code >>> (4*i.val)) % 16
def proj (code : Nat) (w : W) : Small :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 4 => w.getLsbD (atRow code i))).cast List.length_ofFn
theorem proj_bit (code : Nat) (w : W) (i : Fin 4) :
    (proj code w).getLsbD i.val = w.getLsbD (atRow code i) := by
  simp only [proj,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem proj_hom (code : Nat) (a b z : W) (hz : z∈basicOps a b) :
    proj code z∈localOps (proj code a) (proj code b) := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
  simp only [localOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
  rcases hz with rfl|rfl
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [proj_bit code _ ⟨i,hi⟩, BitVec.getLsbD_and, BitVec.getLsbD_and,
      proj_bit code a ⟨i,hi⟩,proj_bit code b ⟨i,hi⟩]
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [proj_bit code _ ⟨i,hi⟩,BitVec.getLsbD_or,BitVec.getLsbD_or,
      proj_bit code a ⟨i,hi⟩,proj_bit code b ⟨i,hi⟩]
def member (bank : BitVec 16) (v : Small) := bank.getLsbD v.toNat
def put (bank : BitVec 16) (v : Small) := bank ||| ((1 : BitVec 16) <<< v.toNat)
def board (ws : List Small) : BitVec 16 := ws.foldr (fun v b => put b v) 0
theorem member_put (s : BitVec 16) (v w : Small) :
    member (put s v) w = (member s w || (v==w)) := by
  simp only [member,put,BitVec.getLsbD_or]
  congr 1
  revert v w
  decide +kernel
theorem member_board (ws : List Small) (v : Small) : member (board ws) v = true ↔ v ∈ ws := by
  induction ws with
  | nil => simp [board,member]
  | cons a ws ih =>
    simp only [board,List.foldr_cons,member_put,Bool.or_eq_true,beq_iff_eq,List.mem_cons]
    change (member (board ws) v=true ∨ a=v) ↔ _
    rw [ih]; tauto
def allSmall : List Small := List.ofFn (fun i : Fin 16 => BitVec.ofNat 4 i.val)
theorem in_allSmall (w : Small) : w ∈ allSmall := by
  revert w; decide +kernel
def ready (T : List Small) (bank : BitVec 16) := T.all fun u => member bank u
def nextSmall (bank : BitVec 16) (rec : BitVec 16 → Bool) := allSmall.any fun a =>
  member bank a && allSmall.any fun b => member bank b &&
    ([a &&& b,a ||| b] : List Small).any fun z => !(member bank z) && rec (put bank z)
def smallSearch (T : List Small) : Nat → BitVec 16 → Bool
  | 0, bank => ready T bank
  | k+1, bank => ready T bank || nextSmall bank (smallSearch T k)
def extendSmall {S : Finset Small} {k n : Nat} {T : Finset Small} (h : build localOps T k S) (le : k ≤ n) :
    build localOps T n S := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem first_build {T S : Finset Small} {k : Nat} (h : build localOps T (k+1) S) :
    T⊆S ∨ ∃ a∈S, ∃ b∈S, ∃ z∈localOps a b, z∉S ∧ build localOps T k (insert z S) := by
  induction k with
  | zero =>
    rcases h with hh|⟨a,ha,b,hb,hne,z,hz,tail⟩
    · exact Or.inl hh
    · by_cases hm : z∈S
      · rw [Finset.insert_eq_of_mem hm] at tail; exact Or.inl tail
      · exact Or.inr ⟨a,ha,b,hb,z,hz,hm,tail⟩
  | succ k ih =>
    have lift (hh : build localOps T (k+1) S) : T ⊆ S ∨
        ∃ a∈S, ∃ b∈S, ∃ z∈localOps a b, z∉S ∧ build localOps T (k+1) (insert z S) := by
      rcases ih hh with h|⟨a,ha,b,hb,z,hz,hm,ht⟩
      · exact Or.inl h
      · exact Or.inr ⟨a,ha,b,hb,z,hz,hm,Or.inl ht⟩
    rcases h with hh|⟨a,ha,b,hb,hne,z,hz,tail⟩
    · exact lift hh
    · by_cases hm : z∈S
      · rw [Finset.insert_eq_of_mem hm] at tail; exact lift tail
      · exact Or.inr ⟨a,ha,b,hb,z,hz,hm,tail⟩
def members (s : BitVec 16) := (allSmall.filter fun w => member s w).toFinset
theorem mem_members {s : BitVec 16} {w : Small} : w ∈ members s ↔ member s w=true := by
  simp [members,in_allSmall]
theorem small_complete (T : List Small) (k : Nat) (bank : BitVec 16)
    (h : build localOps T.toFinset k (members bank)) : smallSearch T k bank=true := by
  induction k generalizing bank with
  | zero =>
    apply List.all_eq_true.mpr
    exact fun v hv => mem_members.mp (h (List.mem_toFinset.mpr hv))
  | succ k ih =>
    rcases first_build h with done|⟨a,ha,b,hb,z,hz,hn,tail⟩
    · simp only [smallSearch,Bool.or_eq_true]; left
      apply List.all_eq_true.mpr
      exact fun v hv => mem_members.mp (done (List.mem_toFinset.mpr hv))
    · have eq : members (put bank z) = insert z (members bank) := by
        apply Finset.ext; intro t
        simp only [Finset.mem_insert,mem_members,member_put,Bool.or_eq_true,beq_iff_eq]
        constructor <;> rintro (h|h)
        · right; exact h
        · left; exact h.symm
        · right; exact h.symm
        · left; exact h
      simp only [smallSearch,Bool.or_eq_true]; right
      apply List.any_eq_true.mpr
      refine ⟨a,in_allSmall a,Bool.and_eq_true_iff.mpr ⟨mem_members.mp ha,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨b,in_allSmall b,Bool.and_eq_true_iff.mpr ⟨mem_members.mp hb,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨z,List.mem_toFinset.mp hz,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · have hh : member bank z ≠ true := fun hx => hn (mem_members.mpr hx)
        cases e : member bank z <;> simp_all
      · apply ih; rw [eq]; exact tail


def subStock (u v : BitVec 16) : Bool := (u &&& v) == u
theorem subStock_iff (u v : BitVec 16) (h : subStock u v=true) : members u ⊆ members v := by
  have eq : u &&& v = u := beq_iff_eq.mp h
  intro t ht; apply mem_members.mpr
  have yes := mem_members.mp ht
  have hb := congrArg (fun x : BitVec 16 => x.getLsbD t.toNat) eq
  change (u &&& v).getLsbD t.toNat = u.getLsbD t.toNat at hb
  simp only [BitVec.getLsbD_and] at hb
  change u.getLsbD t.toNat=true at yes
  change v.getLsbD t.toNat=true
  rwa [yes,Bool.true_and] at hb

def below (xs : List (BitVec 16)) (s : BitVec 16) := xs.any (subStock s)
def goodFloor (T : List Small) (k : Nat) (xs : List (BitVec 16)) :=
  ∀ s, below xs s=true → ¬build localOps T.toFinset k (members s)
def nextFloor (T : List Small) (prev : List (BitVec 16)) (s : BitVec 16) : Bool :=
  !ready T s && !nextSmall s (fun n => !(below prev n))
theorem floor_step (T : List Small) (k : Nat) (curr prev : List (BitVec 16)) (old : goodFloor T k prev)
    (checks : curr.all (nextFloor T prev)=true) : goodFloor T (k+1) curr := by
  intro s h hs
  obtain ⟨u,hu,sub⟩ := List.any_eq_true.mp h
  have hx := build_lift hs (subStock_iff _ _ sub)
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks u hu)
  rcases first_build hx with done|⟨a,ha,b,hb,z,hz,hn,ht⟩
  · have rr : ready T u=true := List.all_eq_true.mpr fun v hv => mem_members.mp (done (List.mem_toFinset.mpr hv))
    simpa [rr] using ok.1
  · have eq : members (put u z) = insert z (members u) := by
      apply Finset.ext; intro t
      simp only [Finset.mem_insert,mem_members,member_put,Bool.or_eq_true,beq_iff_eq]
      grind
    have nope : below prev (put u z)=false := by
      apply Bool.eq_false_iff.mpr; intro hh
      exact old _ hh (eq.symm ▸ ht)
    have yes : nextSmall u (fun n => !(below prev n))=true := by
      apply List.any_eq_true.mpr
      refine ⟨a,in_allSmall a,Bool.and_eq_true_iff.mpr ⟨mem_members.mp ha,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨b,in_allSmall b,Bool.and_eq_true_iff.mpr ⟨mem_members.mp hb,?_⟩⟩
      apply List.any_eq_true.mpr
      refine ⟨z,List.mem_toFinset.mp hz,Bool.and_eq_true_iff.mpr ⟨?_,by simp [nope]⟩⟩
      have hh : member u z ≠ true := fun hh => hn (mem_members.mpr hh)
      cases h : member u z <;> simp_all
    simpa [yes] using ok.2
theorem floor_zero (T : List Small) (xs : List (BitVec 16)) (hh : xs.all (fun s => !(ready T s))=true) :
    goodFloor T 0 xs := by
  intro s h hs
  obtain ⟨u,hu,sub⟩ := List.any_eq_true.mp h
  have sup := build_lift hs (subStock_iff _ _ sub)
  have rr : ready T u=true := List.all_eq_true.mpr fun v hv => mem_members.mp (sup (List.mem_toFinset.mpr hv))
  simpa [rr] using List.all_eq_true.mp hh u hu
def stock1_0 : List (BitVec 16) := [49151, 65533]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_0 : goodFloor ([1, 14] : List Small) 0 stock1_0 :=
  floor_zero _ _ (by decide +kernel)
def stock1_1 : List (BitVec 16) := [43775, 43967, 44975, 48059, 49149, 56797, 62965, 64981, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_1 : goodFloor ([1, 14] : List Small) 1 stock1_1 :=
  floor_step _ 0 _ _ floor1_0 (by decide +kernel)
def stock1_2 : List (BitVec 16) := [43775, 43965, 44975, 48059, 48597, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_2 : goodFloor ([1, 14] : List Small) 2 stock1_2 :=
  floor_step _ 1 _ _ floor1_1 (by decide +kernel)
def stock1_3 : List (BitVec 16) := [43413, 43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_3 : goodFloor ([1, 14] : List Small) 3 stock1_3 :=
  floor_step _ 2 _ _ floor1_2 (by decide +kernel)
def stock1_4 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_4 : goodFloor ([1, 14] : List Small) 4 stock1_4 :=
  floor_step _ 3 _ _ floor1_3 (by decide +kernel)
def stock1_5 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_5 : goodFloor ([1, 14] : List Small) 5 stock1_5 :=
  floor_step _ 4 _ _ floor1_4 (by decide +kernel)
def stock1_6 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_6 : goodFloor ([1, 14] : List Small) 6 stock1_6 :=
  floor_step _ 5 _ _ floor1_5 (by decide +kernel)
def stock1_7 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_7 : goodFloor ([1, 14] : List Small) 7 stock1_7 :=
  floor_step _ 6 _ _ floor1_6 (by decide +kernel)
def stock1_8 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_8 : goodFloor ([1, 14] : List Small) 8 stock1_8 :=
  floor_step _ 7 _ _ floor1_7 (by decide +kernel)
def stock1_9 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_9 : goodFloor ([1, 14] : List Small) 9 stock1_9 :=
  floor_step _ 8 _ _ floor1_8 (by decide +kernel)
def stock1_10 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_10 : goodFloor ([1, 14] : List Small) 10 stock1_10 :=
  floor_step _ 9 _ _ floor1_9 (by decide +kernel)
def stock1_11 : List (BitVec 16) := [43775, 44975, 48059, 56797, 62965, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor1_11 : goodFloor ([1, 14] : List Small) 11 stock1_11 :=
  floor_step _ 10 _ _ floor1_10 (by decide +kernel)
def stock3_0 : List (BitVec 16) := [61439, 65527]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_0 : goodFloor ([3, 12] : List Small) 0 stock3_0 :=
  floor_zero _ _ (by decide +kernel)
def stock3_1 : List (BitVec 16) := [44799, 45039, 52991, 53231, 61431, 63475, 63477, 65395, 65397]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_1 : goodFloor ([3, 12] : List Small) 1 stock3_1 :=
  floor_step _ 0 _ _ floor3_0 (by decide +kernel)
def stock3_2 : List (BitVec 16) := [36591, 43775, 44791, 44975, 45031, 52479, 52983, 53199, 53223, 59379, 59381, 61299, 61301, 62451, 62965, 63345, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_2 : goodFloor ([3, 12] : List Small) 2 stock3_2 :=
  floor_step _ 1 _ _ floor3_1 (by decide +kernel)
def stock3_3 : List (BitVec 16) := [36583, 42739, 42741, 42979, 42981, 43775, 44659, 44661, 44899, 44901, 44975, 50931, 50933, 51171, 51173, 52479, 52851, 52853, 53091, 53093, 53199, 59249, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_3 : goodFloor ([3, 12] : List Small) 3 stock3_3 :=
  floor_step _ 2 _ _ floor3_2 (by decide +kernel)
def stock3_4 : List (BitVec 16) := [34531, 34533, 36451, 36453, 42609, 42849, 43775, 44975, 50801, 51041, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_4 : goodFloor ([3, 12] : List Small) 4 stock3_4 :=
  floor_step _ 3 _ _ floor3_3 (by decide +kernel)
def stock3_5 : List (BitVec 16) := [34401, 43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_5 : goodFloor ([3, 12] : List Small) 5 stock3_5 :=
  floor_step _ 4 _ _ floor3_4 (by decide +kernel)
def stock3_6 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_6 : goodFloor ([3, 12] : List Small) 6 stock3_6 :=
  floor_step _ 5 _ _ floor3_5 (by decide +kernel)
def stock3_7 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_7 : goodFloor ([3, 12] : List Small) 7 stock3_7 :=
  floor_step _ 6 _ _ floor3_6 (by decide +kernel)
def stock3_8 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_8 : goodFloor ([3, 12] : List Small) 8 stock3_8 :=
  floor_step _ 7 _ _ floor3_7 (by decide +kernel)
def stock3_9 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_9 : goodFloor ([3, 12] : List Small) 9 stock3_9 :=
  floor_step _ 8 _ _ floor3_8 (by decide +kernel)
def stock3_10 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_10 : goodFloor ([3, 12] : List Small) 10 stock3_10 :=
  floor_step _ 9 _ _ floor3_9 (by decide +kernel)
def stock3_11 : List (BitVec 16) := [43775, 44975, 52479, 53199, 62451, 62965, 65331, 65365]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem floor3_11 : goodFloor ([3, 12] : List Small) 11 stock3_11 :=
  floor_step _ 10 _ _ floor3_10 (by decide +kernel)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind


def unitSep (i j : Nat) (w : W) := w.getLsbD i && !(w.getLsbD j)
theorem unitSep_gate (i j : Nat) (a b z : W) (h : z ∈ basicOps a b)
    (hd : unitSep i j z = true) : unitSep i j a = true ∨ unitSep i j b = true := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold unitSep at hd ⊢
  rcases h with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD i <;> cases a.getLsbD j <;>
    cases b.getLsbD i <;> cases b.getLsbD j <;> simp

def cover (pairs : List (Nat × Nat)) (ws : List W) : Bool :=
  pairs.all fun ij => ws.any (unitSep ij.1 ij.2)

def validPairs (T : Finset W) (pairs : List (Nat × Nat)) : Prop :=
  ∀ ij ∈ pairs, ∃ w ∈ T, unitSep ij.1 ij.2 w = true

theorem cover_live {T : Finset W} {pairs : List (Nat × Nat)} (hp : validPairs T pairs)
    {k : Nat} {ws : List W} (h : live basicOps T k ws.toFinset) : cover pairs ws = true := by
  apply List.all_eq_true.mpr
  intro ij hij
  obtain ⟨w,hw,hd⟩ := live_separates (fun v => unitSep ij.1 ij.2 v = true)
    (hp ij hij) (unitSep_gate ij.1 ij.2) h
  exact List.any_eq_true.mpr ⟨w,List.mem_toFinset.mp hw,hd⟩

def finalBank (T ws : List W) : Bool := T.all fun w => ws.contains w

theorem finalBank_true {T ws : List W} (hd : ws.toFinset=T.toFinset) : finalBank T ws=true := by
  apply List.all_eq_true.mpr
  intro w hw
  apply List.contains_iff_mem.mpr
  exact List.mem_toFinset.mp (hd.symm ▸ List.mem_toFinset.mpr hw)

def stepTest (ws : List W) (next : List W → Bool) :=
  (pairs ws).any fun (a,b,r) =>
    (ops a b).any fun z => !(ws.contains z) && (keepChoices a b r).any fun kept => next (z::kept)

theorem stepTest_pos {T : Finset W} {ws : List W} (hn : ws.Nodup) {k : Nat}
    (h : live basicOps T (k+1) ws.toFinset) (nd : ws.toFinset ≠ T)
    (next : List W → Bool) (ht : ∀ xs, xs.Nodup → live basicOps T k xs.toFinset → next xs=true) :
    stepTest ws next=true := by
  rcases first_live h with done|⟨a,ha,b,hb,hab,z,hz,hout,needed,hs,tail⟩
  · exact False.elim (nd done)
  obtain ⟨r,hm,hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have go {a b : W} (perm : ws.Perm (a::b::r)) (hs : ws.toFinset=insert a (insert b needed))
      (hz : z∈basicOps a b) : (ops a b).any (fun z => !(ws.contains z) &&
      (keepChoices a b r).any (fun kept => next (z::kept))) = true := by
    obtain ⟨kept,hk,hnd,heq⟩ := recover_kept perm hn hs
    have hneg : z ∉ ws := fun hh => hout (List.mem_toFinset.mpr hh)
    have hneg' : z ∉ kept := by
      intro hh; apply hout; rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq ▸ List.mem_toFinset.mpr hh))
    have hst : live basicOps T k (z::kept).toFinset := by simpa only [List.toFinset_cons, heq] using tail
    apply List.any_eq_true.mpr
    refine ⟨z,List.mem_toFinset.mp hz,?_⟩
    apply Bool.and_eq_true_iff.mpr
    exact ⟨by simpa using hneg,List.any_eq_true.mpr ⟨kept,hk,ht _ (List.nodup_cons.mpr ⟨hneg',hnd⟩) hst⟩⟩
  apply List.any_eq_true.mpr
  rcases hm with hh|hh
  · exact ⟨(a,b,r),hh,go hp hs hz⟩
  · exact ⟨(b,a,r),hh,go (hp.trans (.swap _ _ _)) (by rw [hs,Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (T : List W) (ps : List (Nat × Nat)) : Nat → List W → Bool
  | 0, ws => finalBank T ws
  | k+1, ws => decide (ws.length ≤ k+1+T.length) && cover ps ws && (finalBank T ws || stepTest ws (search T ps k))

theorem search_live (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (k : Nat) (ws : List W) (hn : ws.Nodup) (hl : live basicOps T.toFinset k ws.toFinset) :
    search T ps k ws=true := by
  induction k generalizing ws with
  | zero => exact finalBank_true hl
  | succ k ih =>
    have hc := live_card hl
    rw [List.toFinset_card_of_nodup hn] at hc
    have hs : T.toFinset.card ≤ T.length := List.toFinset_card_le T
    have hw : ws.length ≤ k+1+T.length := by omega
    simp only [search, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨⟨hw,cover_live hp hl⟩,?_⟩
    by_cases done : ws.toFinset=T.toFinset
    · exact Or.inl (finalBank_true done)
    · exact Or.inr (stepTest_pos hn hl done _ ih)

theorem all_start (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (ins : List W) (hn : ins.Nodup) (k : Nat)
    (h : ∃ s ⊆ ins.toFinset, live basicOps T.toFinset k s) :
    ins.sublists.any (search T ps k)=true := by
  obtain ⟨s,hsub,hl⟩ := h
  let ws := ins.filter (fun w => decide (w∈s))
  have he : ws.toFinset=s := by
    ext v
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun hv => ⟨List.mem_toFinset.mp (hsub hv),hv⟩⟩
  apply List.any_eq_true.mpr
  exact ⟨ws,List.mem_sublists.mpr List.filter_sublist,search_live T ps hp k ws (hn.filter _) (he ▸ hl)⟩

def targets : List W := [1981,63554]
def flags : List (Nat × Nat) :=
  ((List.range 16).flatMap fun i => (List.range 16).map fun j => (i,j)).filter
    fun ij => targets.any (unitSep ij.1 ij.2)
theorem valid_flags : validPairs targets.toFinset flags := by
  intro ij hij
  obtain ⟨_, hh⟩ := List.mem_filter.mp hij
  obtain ⟨z,hz,good⟩ := List.any_eq_true.mp hh
  exact ⟨z,List.mem_toFinset.mpr hz,good⟩
theorem lift_live_budget {d n : Nat} {T s : Finset W} (h : live basicOps T d s) (le : d≤n) :
    live basicOps T n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem force_search {C : Circuit} {j k : Nat} (hm : Monotone2 C) (hs : C.size ≤ k)
    (hf : PEqualNP.Represents.Represents A C)
    (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output := j}) :
    inputs.sublists.any (search targets flags k)=true := by
  obtain ⟨s,hu,hl⟩ := joint_live C j hm hf hc
  apply all_start targets flags valid_flags inputs (by decide) k
  exact ⟨s,hu,by simpa [goals,targets] using lift_live_budget hl hs⟩


def shape (b : Bool) : List Small := if b then [3,12] else [1,14]
def floors (b : Bool) : Nat → List (BitVec 16)
  | 0 => if b then stock3_0 else stock1_0
  | 1 => if b then stock3_1 else stock1_1
  | 2 => if b then stock3_2 else stock1_2
  | 3 => if b then stock3_3 else stock1_3
  | 4 => if b then stock3_4 else stock1_4
  | 5 => if b then stock3_5 else stock1_5
  | 6 => if b then stock3_6 else stock1_6
  | 7 => if b then stock3_7 else stock1_7
  | 8 => if b then stock3_8 else stock1_8
  | 9 => if b then stock3_9 else stock1_9
  | 10 => if b then stock3_10 else stock1_10
  | 11 => if b then stock3_11 else stock1_11
  | _ => []
theorem floors_safe (b : Bool) (k : Nat) : goodFloor (shape b) k (floors b k) := by
  by_cases lim : k ≤ 11
  · interval_cases k <;> cases b <;> first
    | exact floor1_0
    | exact floor3_0
    | exact floor1_1
    | exact floor3_1
    | exact floor1_2
    | exact floor3_2
    | exact floor1_3
    | exact floor3_3
    | exact floor1_4
    | exact floor3_4
    | exact floor1_5
    | exact floor3_5
    | exact floor1_6
    | exact floor3_6
    | exact floor1_7
    | exact floor3_7
    | exact floor1_8
    | exact floor3_8
    | exact floor1_9
    | exact floor3_9
    | exact floor1_10
    | exact floor3_10
    | exact floor1_11
    | exact floor3_11
  · have e : ∃ n, k=n+12 := ⟨k-12,by omega⟩
    obtain ⟨n,rfl⟩ := e
    intro s h; simp [floors,below] at h

def imageTargets (T : List W) (code : Nat) := (T.map (proj code)).toFinset
def gateCredit (ws : List W) (code : Nat) := mass (proj code) ws.toFinset
def projectedStock (ws : List W) (code : Nat) := board (0::allBits::ws.map (proj code))
def checkCut (T : List W) (k : Nat) (ws : List W) (b : Bool) (code : Nat) : Bool :=
  decide (imageTargets T code = (shape b).toFinset) &&
   (decide (k < gateCredit ws code) || below (floors b (k-gateCredit ws code)) (projectedStock ws code))
theorem checkCut_sound (T : List W) (k : Nat) (ws : List W) (b : Bool) (code : Nat)
    (chk : checkCut T k ws b code=true) : ¬live basicOps T.toFinset k ws.toFinset := by
  intro h
  have H := Bool.and_eq_true_iff.mp chk
  have im : T.toFinset.image (proj code) = (shape b).toFinset := by
    have eq := of_decide_eq_true H.1
    change imageTargets T code = (shape b).toFinset at eq
    rw [←eq]; ext t; simp [imageTargets]
  have nc : ∀ t∈T.toFinset, ¬constant (proj code t) := by
    intro t ht hc
    have hm : proj code t ∈ (shape b).toFinset := im ▸ Finset.mem_image_of_mem _ ht
    have nn : ∀ u ∈ (shape b).toFinset, ¬constant u := by cases b <;> decide +kernel
    exact nn _ hm hc
  obtain ⟨q,hb,le⟩ := contract_aux (proj code) (proj_hom code) nc h
  change q + gateCredit ws code ≤ k at le
  have casesCut := H.2
  rw [Bool.or_eq_true] at casesCut
  rcases casesCut with cc|bad
  · have := of_decide_eq_true cc; omega
  · apply floors_safe b _ _ bad
    apply extendSmall _ (show q ≤ k-gateCredit ws code by omega)
    rw [im] at hb
    apply build_lift hb
    intro v hv
    apply mem_members.mpr
    apply (member_board _ _).mpr
    simpa [stock] using hv

theorem blockedConst {T : Finset W} (nc : ∀ w ∈ T, w ≠ 0 ∧ w ≠ BitVec.allOnes 16)
    {k : Nat} {s : Finset W} (h : live basicOps T k s) :
    ∀ w∈s, w≠0 ∧ w≠BitVec.allOnes 16 := by
  induction k generalizing s with
  | zero => change s=T at h; exact h ▸ nc
  | succ k ih =>
    rcases h with h|⟨a,ha,b,hb,hn,z,hz,notOld,r,eq,tail⟩
    · exact ih h
    · intro w hw
      by_cases hr : w∈r
      · exact ih tail w (Finset.mem_insert_of_mem hr)
      · have hp : w=a ∨ w=b := by rw [eq] at hw; simpa [hr] using hw
        have child := ih tail z (Finset.mem_insert_self _ _)
        have za : z ≠ a := fun h => notOld (h ▸ ha)
        have zb : z ≠ b := fun h => notOld (h ▸ hb)
        simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
        have la (x : W) : BitVec.allOnes 16 &&& x=x := BitVec.allOnes_and
        have ra (x : W) : x &&& BitVec.allOnes 16=x := BitVec.and_allOnes
        have lo (x : W) : BitVec.allOnes 16 ||| x=BitVec.allOnes 16 := BitVec.allOnes_or
        have ro (x : W) : x ||| BitVec.allOnes 16=BitVec.allOnes 16 := BitVec.or_allOnes
        rcases hp with rfl|rfl <;> constructor <;> intro bad <;>
          rcases hz with hz|hz <;> rw [bad] at hz <;>
          (try simp only [la,ra,lo,ro] at hz) <;> simp_all



theorem nonconstantList (T : List W)
    (small : T.all (fun w => decide (w≠0 ∧ w≠BitVec.allOnes 16))=true) :
    ∀ w ∈ T.toFinset, w≠0 ∧ w≠BitVec.allOnes 16 := by
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp small w (List.mem_toFinset.mp hw))

def sortBank (ws : List W) := ws.insertionSort (fun a b => a.toNat ≤ b.toNat)
def bankLT : List W → List W → Bool
  | [],[] => false
  | [],_::_ => true
  | _::_,[] => false
  | a::aa,b::bb => decide (a.toNat < b.toNat) || ((a==b) && bankLT aa bb)
inductive Cache where
  | leaf
  | node (src : List W) (tag : Nat) (left right : Cache)
def Cache.contains : Cache → List W → Bool
  | .leaf,_ => false
  | .node src _ l r,ws => if src=ws then true else if bankLT ws src then l.contains ws else r.contains ws
def Cache.inspect (p : List W → Nat → Bool) : Cache → Bool
  | .leaf => true
  | .node src tag l r => p src tag && l.inspect p && r.inspect p
theorem Cache.sound {p : List W → Nat → Bool} {tree : Cache} (hp : tree.inspect p=true)
    (ws : List W) (hit : tree.contains ws=true) : ∃ tag,p ws tag=true := by
  induction tree with
  | leaf => simp [Cache.contains] at hit
  | node src tag l r ihL ihR =>
    simp only [Cache.inspect,Bool.and_eq_true] at hp
    change (if src=ws then true else if bankLT ws src then l.contains ws else r.contains ws)=true at hit
    split at hit
    · rename_i eq; exact ⟨tag,eq ▸ hp.1.1⟩
    · split at hit
      · exact ihL hp.1.2 hit
      · exact ihR hp.2 hit

def knownSafe (T : List W) (k : Nat) (tree : Cache) := ∀ w, tree.contains w=true →
  w.Nodup → ¬live basicOps T.toFinset k w.toFinset

def candidate (T : List W) (flags : List (Nat × Nat)) (k : Nat) (prev : Cache) (ws : List W) :=
  decide (ws.length ≤ k+T.length) && !(ws.contains 0 || ws.contains (BitVec.allOnes 16)) &&
    cover flags ws && (if k=0 then finalBank T ws else !(prev.contains (sortBank ws)))

theorem candidate_live (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev : Cache)
    (old : knownSafe T k prev) {ws : List W} (hn : ws.Nodup) (h : live basicOps T.toFinset k ws.toFinset) :
    candidate T ps k prev ws=true := by
  have cap := live_card h
  rw [List.toFinset_card_of_nodup hn] at cap
  have len := List.toFinset_card_le T
  have clip := blockedConst nc h
  have hz : (0 : W) ∉ ws := fun e => (clip _ (List.mem_toFinset.mpr e)).1 rfl
  have ho : BitVec.allOnes 16 ∉ ws := fun e => (clip _ (List.mem_toFinset.mpr e)).2 rfl
  simp only [candidate,Bool.and_eq_true]
  refine ⟨⟨⟨by exact decide_eq_true (by omega),by simp [hz,ho] <;> exact ⟨hz,ho⟩⟩,cover_live hp h⟩,?_⟩
  split
  · rename_i eq; subst k; exact finalBank_true h
  · have sort : (sortBank ws).Perm ws := List.perm_insertionSort _ _
    have eq : (sortBank ws).toFinset=ws.toFinset := by ext u; exact List.mem_toFinset.trans (sort.mem_iff.trans List.mem_toFinset.symm)
    have no : prev.contains (sortBank ws) ≠ true := fun hit => old _ hit (sort.nodup_iff.mpr hn) (eq.symm ▸ h)
    cases e : prev.contains (sortBank ws) <;> simp_all

def audit (T : List W) (ps : List (Nat×Nat)) (k : Nat) (prev : Cache) (ws : List W) (tag : Nat) :=
  if tag=0 then !(finalBank T ws || stepTest ws (candidate T ps k prev))
  else checkCut T (k+1) ws (decide (65536 ≤ tag-1)) ((tag-1) % 65536)
theorem safe_layer (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev next : Cache) (old : knownSafe T k prev)
    (ok : next.inspect (audit T ps k prev)=true) : knownSafe T (k+1) next := by
  intro ws hit hn h
  obtain ⟨tag,good⟩ := Cache.sound ok ws hit
  by_cases eq : tag=0
  · simp only [audit,if_pos eq,Bool.not_eq_true'] at good
    have yes : (finalBank T ws || stepTest ws (candidate T ps k prev))=true := by
      rw [Bool.or_eq_true]
      by_cases done : ws.toFinset=T.toFinset
      · exact Or.inl (finalBank_true done)
      · exact Or.inr (stepTest_pos hn h done _ (fun xs hnd run => candidate_live T ps hp nc k prev old hnd run))
    simp_all
  · simp only [audit,if_neg eq] at good
    exact checkCut_sound _ _ _ _ _ good h

def pairList (T : List W) (m : Nat) :=
  ((List.range m).flatMap fun i => (List.range m).map fun j => (i,j)).filter
    fun ij => T.any (unitSep ij.1 ij.2)
theorem pairList_ok (T : List W) (m : Nat) : validPairs T.toFinset (pairList T m) := by
  intro ij hij
  obtain ⟨_,hh⟩ := List.mem_filter.mp hij
  obtain ⟨z,hz,ok⟩ := List.any_eq_true.mp hh
  exact ⟨z,List.mem_toFinset.mpr hz,ok⟩

def moves (ws : List W) := (pairs ws).flatMap fun (a,b,r) =>
  (ops a b).flatMap fun z => if ws.contains z then [] else (keepChoices a b r).map (z::·)
theorem moves_spec (ws : List W) (next : List W → Bool) :
    stepTest ws next=true ↔ ∃ xs∈moves ws, next xs=true := by
  simp only [stepTest, moves, List.any_eq_true, List.mem_flatMap, List.mem_map, Prod.exists,
    Bool.and_eq_true]
  constructor
  · rintro ⟨a,b,r,hm,z,hz,hn,kept,hk,ht⟩
    refine ⟨z::kept,⟨a,b,r,hm,z,hz,?_⟩,ht⟩
    have no : ws.contains z=false := by simpa using hn
    simp only [no,Bool.false_eq_true,if_false,List.mem_map]
    exact ⟨kept,hk,rfl⟩
  · rintro ⟨xs,⟨a,b,r,hm,z,hz,hk⟩,ht⟩
    by_cases old : ws.contains z=true
    · simp only [if_pos old,List.not_mem_nil] at hk
    · have no : ws.contains z=false := Bool.eq_false_iff.mpr old
      simp only [no,Bool.false_eq_true,if_false,List.mem_map] at hk
      obtain ⟨kept,hke,rfl⟩ := hk
      exact ⟨a,b,r,hm,z,hz,by rw [no] <;> rfl,kept,hke,ht⟩

def zipReject (cut : Nat → List W → Bool) : List Nat → List (List W) → Bool
  | [], [] => true
  | h::hs,w::ws => cut h w && zipReject cut hs ws
  | _,_ => false
theorem zipReject_mem (cut : Nat → List W → Bool) {hs : List Nat} {ws : List (List W)}
    (h : zipReject cut hs ws=true) {w : List W} (hm : w∈ws) : ∃ tag,cut tag w=true := by
  induction hs generalizing ws with
  | nil => cases ws <;> simp_all [zipReject]
  | cons t ts ih =>
    cases ws with
    | nil => simp at hm
    | cons a as =>
      have ok := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hm with rfl|hrest
      · exact ⟨t,ok.1⟩
      · exact ih ok.2 hrest

def limbs64 : List Nat → Nat
  | [] => 0
  | a::t => a + (limbs64 t <<< 64)
def digits (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => (x % (2^width)) :: digits width n (x >>> width)
namespace Minor0
def minorT := ([84, 65451] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9

def localTest (k : Nat) (prev : Cache) (cut : Nat → List W → Bool) (ws : List W) (data : Nat) :=
  let xs := (moves ws).filter (candidate minorT minorPairs k prev)
  !(finalBank minorT ws) && zipReject cut (digits 6 xs.length data) xs

theorem localSafe (k : Nat) (prev next : Cache) (old : knownSafe minorT k prev)
    (cut : Nat → List W → Bool)
    (sound : ∀ tag ws, cut tag ws=true → ¬live basicOps minorT.toFinset k ws.toFinset)
    (ok : next.inspect (localTest k prev cut)=true) : knownSafe minorT (k+1) next := by
  intro ws hit hn h
  obtain ⟨i,good⟩ := Cache.sound ok ws hit
  have checked := Bool.and_eq_true_iff.mp good
  by_cases done : ws.toFinset=minorT.toFinset
  · have e := finalBank_true done
    simpa [e] using checked.1
  · classical
    have yes := stepTest_pos hn h done
      (fun xs => decide (xs.Nodup ∧ live basicOps minorT.toFinset k xs.toFinset))
      (fun xs hh hr => decide_eq_true ⟨hh,hr⟩)
    obtain ⟨xs,hm,test⟩ := (moves_spec _ _).mp yes
    obtain ⟨hnd,hl⟩ := of_decide_eq_true test
    have could := candidate_live minorT minorPairs (pairList_ok _ _)
      (nonconstantList _ (by decide +kernel)) k prev old hnd hl
    obtain ⟨tag,rr⟩ := zipReject_mem cut checked.2 (List.mem_filter.mpr ⟨hm,could⟩)
    exact sound tag xs rr hl
def localCut : Nat → Nat → List W → Bool
  | 0, k, ws => checkCut minorT k ws true 20802
  | 1, k, ws => checkCut minorT k ws true 29540
  | 2, k, ws => checkCut minorT k ws true 32866
  | 3, k, ws => checkCut minorT k ws true 4162
  | 4, k, ws => checkCut minorT k ws true 20546
  | 5, k, ws => checkCut minorT k ws true 28772
  | 6, k, ws => checkCut minorT k ws true 33122
  | 7, k, ws => checkCut minorT k ws true 21314
  | 8, k, ws => checkCut minorT k ws true 12610
  | 9, k, ws => checkCut minorT k ws true 12354
  | 10, k, ws => checkCut minorT k ws true 33634
  | 11, k, ws => checkCut minorT k ws true 29028
  | 12, k, ws => checkCut minorT k ws true 12388
  | 13, k, ws => checkCut minorT k ws true 12644
  | 14, k, ws => checkCut minorT k ws true 12386
  | 15, k, ws => checkCut minorT k ws true 20578
  | 16, k, ws => checkCut minorT k ws true 4194
  | 17, k, ws => checkCut minorT k ws true 20580
  | 18, k, ws => checkCut minorT k ws true 28738
  | 19, k, ws => checkCut minorT k ws true 21348
  | 20, k, ws => checkCut minorT k ws true 28770
  | 21, k, ws => checkCut minorT k ws true 30018
  | 22, k, ws => checkCut minorT k ws true 34114
  | 23, k, ws => checkCut minorT k ws true 28994
  | 24, k, ws => checkCut minorT k ws true 30052
  | 25, k, ws => checkCut minorT k ws true 30050
  | 26, k, ws => checkCut minorT k ws true 12642
  | 27, k, ws => checkCut minorT k ws true 34146
  | 28, k, ws => checkCut minorT k ws true 4196
  | 29, k, ws => checkCut minorT k ws true 29538
  | 30, k, ws => checkCut minorT k ws true 33090
  | 31, k, ws => checkCut minorT k ws true 33602
  | 32, k, ws => checkCut minorT k ws true 33636
  | _, _, _ => false
theorem localCut_ok (i k : Nat) (ws : List W) (h : localCut i k ws=true) :
    ¬live basicOps minorT.toFinset k ws.toFinset := by
  by_cases lt : i < 33
  · interval_cases i <;> exact checkCut_sound _ _ _ _ _ h
  · obtain ⟨n,rfl⟩ : ∃ n, i=n+33 := ⟨i-33,by omega⟩
    simp [localCut] at h
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (localTest 0 bank0 (fun i ws => localCut i 0 ws))=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  localSafe _ _ _ safe0 _ (fun i ws h => localCut_ok i 0 ws h) audit1
def bank2 : Cache := (.node [84, 186, 65319, 65481] 0 .leaf .leaf)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (localTest 1 bank1 (fun i ws => localCut i 1 ws))=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  localSafe _ _ _ safe1 _ (fun i ws h => localCut_ok i 1 ws h) audit2
def bank3 : Cache := (.node [56, 84, 146, 65319, 65481] 0 (.node [16, 68, 186, 65319, 65481] 0 (.node [4, 80, 186, 65319, 65481] 0 .leaf .leaf) (.node [20, 64, 186, 65319, 65481] 0 .leaf .leaf)) (.node [84, 186, 448, 65097, 65319] 0 (.node [84, 186, 292, 65031, 65481] 0 .leaf .leaf) .leaf))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (localTest 2 bank2 (fun i ws => localCut i 2 ws))=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  localSafe _ _ _ safe2 _ (fun i ws h => localCut_ok i 2 ws h) audit3
def bank4 : Cache := (.node [20, 64, 186, 292, 65031, 65481] 0 (.node [16, 56, 68, 146, 65319, 65481] 0 (.node [4, 80, 186, 292, 65031, 65481] 0 (.node [4, 56, 80, 146, 65319, 65481] 0 (.node [4, 16, 64, 186, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 186, 466, 65145, 65319, 65481] 3 (.node [4, 80, 186, 448, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [16, 186, 484, 65103, 65319, 65481] 4 (.node [16, 68, 186, 448, 65097, 65319] 0 (.node [16, 68, 186, 292, 65031, 65481] 0 .leaf .leaf) .leaf) (.node [20, 56, 64, 146, 65319, 65481] 0 .leaf .leaf))) (.node [56, 84, 146, 448, 65097, 65319] 0 (.node [56, 68, 146, 186, 65319, 65481] 0 (.node [20, 186, 448, 65097, 65319, 65481] 0 (.node [20, 64, 186, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [56, 84, 146, 292, 65031, 65481] 0 .leaf .leaf)) (.node [84, 186, 292, 448, 65031, 65097] 0 (.node [80, 186, 292, 65031, 65319, 65481] 0 (.node [64, 186, 316, 65175, 65319, 65481] 14 .leaf .leaf) .leaf) (.node [316, 466, 484, 65103, 65145, 65175] 66307 .leaf .leaf))))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (localTest 3 bank3 (fun i ws => localCut i 3 ws))=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  localSafe _ _ _ safe3 _ (fun i ws h => localCut_ok i 3 ws h) audit4
def bank5 : Cache := (.node [56, 68, 146, 484, 65319, 65481] 549755846664 (.node [16, 186, 292, 448, 65103, 65319, 65481] 4 (.node [4, 80, 186, 292, 448, 65031, 65097] 0 (.node [4, 56, 80, 146, 292, 65031, 65481] 0 (.node [4, 16, 64, 186, 448, 65097, 65319] 0 (.node [4, 16, 64, 186, 292, 65031, 65481] 0 (.node [4, 16, 56, 64, 146, 65319, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 64, 146, 186, 65319, 65481] 0 (.node [4, 16, 186, 448, 65097, 65319, 65481] 0 .leaf .leaf) .leaf)) (.node [4, 56, 186, 466, 65097, 65319, 65481] 0 (.node [4, 56, 146, 466, 65145, 65319, 65481] 0 (.node [4, 56, 80, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [4, 56, 466, 65097, 65447] (limbs64 [146402172534259712, 131072]) .leaf .leaf))) (.node [16, 56, 68, 146, 292, 65031, 65481] 0 (.node [4, 186, 292, 466, 65031, 65145, 65481] 55590920 (.node [4, 146, 448, 65145, 65327] (limbs64 [3513665693542002883, 3195660]) (.node [4, 146, 186, 448, 65145, 65319, 65481] 3 .leaf .leaf) .leaf) (.node [4, 186, 448, 466, 65097, 65145, 65319] 0 .leaf .leaf)) (.node [16, 64, 186, 292, 65031, 65319, 65481] 0 (.node [16, 56, 146, 484, 65103, 65319, 65481] 1327616 (.node [16, 56, 68, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [16, 68, 186, 292, 448, 65031, 65097] 0 .leaf .leaf)))) (.node [20, 186, 316, 448, 65097, 65175, 65319] 84 (.node [20, 56, 64, 146, 292, 65031, 65481] 0 (.node [16, 186, 484, 65031, 65097, 65319, 65481] 0 (.node [16, 186, 448, 484, 65097, 65103, 65319] 0 (.node [16, 186, 292, 484, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [16, 442, 484, 65031, 65097] (limbs64 [17564056418103853056, 16]) (.node [16, 292, 448, 65103, 65211] (limbs64 [4684887453592469764, 4260880]) .leaf .leaf) .leaf)) (.node [20, 64, 186, 292, 448, 65031, 65097] 0 (.node [20, 56, 146, 448, 65097, 65319, 65481] 0 (.node [20, 56, 64, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf) (.node [20, 186, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf))) (.node [56, 64, 186, 292, 65175, 65319, 65481] 12 (.node [20, 186, 448, 65097, 65319] (limbs64 [4707391978432893012, 68490245]) (.node [20, 186, 448, 65097, 65175, 65319] 4488262848577 (.node [20, 186, 316, 448, 65097, 65319] 4743053525076 .leaf .leaf) .leaf) (.node [56, 64, 146, 316, 65175, 65319, 65481] 0 .leaf .leaf)) (.node [56, 68, 146, 186, 448, 65097, 65319] 0 (.node [56, 68, 146, 186, 292, 65031, 65481] 0 (.node [56, 64, 292, 65175, 65483] (limbs64 [4684887383799284484, 4260880]) .leaf .leaf) .leaf) (.node [56, 68, 146, 484, 65103, 65319, 65481] 512 .leaf .leaf))))) (.node [80, 186, 292, 65031, 65145, 65481] 4296015872 (.node [56, 292, 466, 65145, 65175, 65319, 65481] 1050 (.node [56, 146, 316, 484, 65103, 65175, 65481] 2147409 (.node [56, 80, 146, 292, 65031, 65319, 65481] 0 (.node [56, 68, 146, 65319, 65481] (limbs64 [2251799813718528, 8390656]) (.node [56, 68, 146, 65103, 65319, 65481] 2097664 .leaf .leaf) .leaf) (.node [56, 146, 186, 484, 65103, 65319, 65481] 840 (.node [56, 84, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 186, 466, 484, 65097, 65103, 65319] 530 (.node [56, 186, 292, 484, 65103, 65175, 65481] 785 (.node [56, 146, 466, 484, 65103, 65145, 65319] 3424466 .leaf .leaf) .leaf) (.node [56, 292, 466, 484, 65103, 65145, 65175] 4243715 .leaf .leaf))) (.node [64, 186, 292, 316, 65031, 65175, 65481] 0 (.node [64, 146, 186, 316, 65031, 65319, 65481] 14 (.node [56, 316, 466, 65097, 65175, 65319, 65481] 1050 (.node [56, 316, 466, 484, 65097, 65103, 65175] 4243981 .leaf .leaf) .leaf) (.node [64, 146, 316, 65031, 65513] (limbs64 [9369775186357813768, 8521760]) .leaf .leaf)) (.node [80, 186, 292, 466, 65031, 65145, 65481] 4 (.node [80, 186, 292, 448, 65031, 65097, 65319] 0 (.node [64, 186, 316, 448, 65097, 65175, 65319] 238895181 .leaf .leaf) .leaf) (.node [80, 186, 292, 466, 65031, 65481] 274945032192 .leaf .leaf)))) (.node [186, 292, 466, 484, 65031, 65103, 65145] 4268232 (.node [146, 316, 448, 65145, 65175, 65319, 65481] 922 (.node [146, 186, 448, 484, 65103, 65145, 65319] 210 (.node [146, 186, 316, 484, 65031, 65103, 65481] 849 (.node [80, 186, 292, 65031, 65481] (limbs64 [4684869512439267328, 1024]) .leaf .leaf) .leaf) (.node [146, 316, 448, 484, 65103, 65145, 65175] 3739852 .leaf .leaf)) (.node [186, 292, 316, 448, 65103, 65175, 65481] 1100 (.node [146, 316, 466, 65031, 65145, 65319, 65481] 1050 (.node [146, 316, 466, 484, 65031, 65103, 65145] 4247752 .leaf .leaf) .leaf) (.node [186, 292, 448, 466, 65103, 65145, 65319] 1155 .leaf .leaf))) (.node [186, 466, 484, 65031, 65097, 65145, 65319] 1155 (.node [186, 316, 448, 65097, 65175, 65319, 65481] 58126 (.node [186, 316, 448, 484, 65097, 65103, 65175] 3740429 (.node [186, 292, 466, 65031, 65145, 65319, 65481] 65731 .leaf .leaf) .leaf) (.node [186, 316, 484, 65031, 65097, 65175, 65481] 1100 .leaf .leaf)) (.node [316, 448, 466, 65097, 65145, 65175, 65319] 3720218 (.node [292, 316, 466, 65031, 65145, 65175, 65481] 4207514 (.node [292, 316, 448, 466, 65103, 65145, 65175] 3211470 .leaf .leaf) .leaf) (.node [316, 466, 484, 65031, 65097, 65145, 65175] 3736323 .leaf .leaf))))))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (localTest 4 bank4 (fun i ws => localCut i 4 ws))=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  localSafe _ _ _ safe4 _ (fun i ws h => localCut_ok i 4 ws h) audit5
def bank6 : Cache := (.node [56, 146, 292, 466, 65103, 65319, 65481] 288230376151712784 (.node [56, 64, 146, 292, 316, 65031, 65175, 65481] 33550 (.node [12, 146, 292, 448, 65031, 65145] (limbs64 [35742854185480, 4975441861721244416, 2342091848178737201, 819715]) (.node [4, 56, 146, 448, 65097, 65327] (limbs64 [562951362707456, 576603688815167488]) (.node [4, 56, 64, 146, 65319, 65481] (limbs64 [2286984185774144, 2199560126464]) (.node [4, 16, 64, 186, 292, 448, 65031, 65097] 0 (.node [4, 16, 56, 64, 146, 292, 65031, 65481] 0 (.node [4, 8, 146, 448, 65145, 65319] (limbs64 [1207822528635744776, 14054662151549797132, 3120]) (.node [2, 56, 64, 292, 65175, 65481] (limbs64 [13908241828467983172, 292805461487453232, 4161]) .leaf .leaf) .leaf) (.node [4, 16, 56, 146, 448, 65097, 65319, 65481] 20545 (.node [4, 16, 56, 64, 146, 448, 65097, 65319] 0 .leaf .leaf) .leaf)) (.node [4, 56, 64, 146, 186, 292, 65031, 65481] 32768 (.node [4, 16, 186, 448, 65097, 65319] (limbs64 [1171221845949812865, 17954306852176]) (.node [4, 16, 186, 292, 448, 65031, 65097, 65481] 82050 .leaf .leaf) .leaf) (.node [4, 56, 64, 146, 186, 448, 65097, 65319] 53313 .leaf .leaf))) (.node [4, 56, 146, 300, 448, 65097, 65327] 35734213099520 (.node [4, 56, 146, 186, 448, 65097, 65319, 65481] 832 (.node [4, 56, 128, 466, 65097, 65319] (limbs64 [292733975779136832, 140741783455744, 128]) (.node [4, 56, 80, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 466, 65031, 65145, 65481] 335544320 .leaf .leaf)) (.node [4, 56, 146, 448, 65039, 65097, 65327] 35184781066240 (.node [4, 56, 146, 448, 466, 65097, 65145, 65319] 53251 (.node [4, 56, 146, 420, 448, 65097, 65447] 2252707127624192 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65159, 65447] 144150372448600576 .leaf .leaf)))) (.node [4, 146, 292, 448, 65039, 65145] (limbs64 [3548849700574593024, 13835112309644641556, 196608]) (.node [4, 56, 186, 448, 466, 65097, 65319] (limbs64 [148618877914583553, 16908292]) (.node [4, 56, 146, 466, 65097, 65319, 65481] (limbs64 [5509120, 16777216]) (.node [4, 56, 146, 448, 65145, 65319, 65481] (limbs64 [144128385489043520, 20971520]) (.node [4, 56, 146, 448, 65097, 65447] (limbs64 [9367487226339917824, 576601489791779360, 128]) .leaf .leaf) .leaf) (.node [4, 56, 186, 292, 466, 65031, 65097, 65481] 336068608 .leaf .leaf)) (.node [4, 146, 186, 292, 448, 65031, 65145, 65481] 3255837184 (.node [4, 56, 420, 466, 65031, 65097] (limbs64 [238691879762264064, 14640277369126912]) (.node [4, 56, 292, 466, 65097, 65159] (limbs64 [238691879762264064, 4611923568773562368, 3]) .leaf .leaf) .leaf) (.node [4, 146, 186, 448, 65097, 65145, 65319] (limbs64 [54900884408373761, 1097732]) .leaf .leaf))) (.node [12, 56, 146, 448, 65097, 65103, 65319] (limbs64 [9227348429382877696, 34905131040]) (.node [12, 56, 146, 316, 448, 65097, 65103, 65319] 519 (.node [4, 186, 292, 448, 466, 65031, 65097, 65145] 67633288 (.node [4, 146, 300, 448, 65031, 65145] (limbs64 [3551102058820043272, 14420580162426946836, 204928]) .leaf .leaf) .leaf) (.node [12, 56, 146, 316, 448, 65097, 65319] (limbs64 [9477825974148792328, 34359869472]) .leaf .leaf)) (.node [12, 146, 292, 316, 448, 65031, 65145] (limbs64 [9368912192002359816, 585522961710188576]) (.node [12, 146, 292, 316, 448, 65031, 65103, 65145] 3275255808 (.node [12, 56, 146, 448, 65097, 65319] (limbs64 [9477825424527491080, 585610922974906400, 571885666959362]) .leaf .leaf) .leaf) (.node [12, 146, 292, 448, 65031, 65103, 65145] (limbs64 [3549694125437649416, 216313532831106336]) .leaf .leaf))))) (.node [16, 186, 448, 484, 65031, 65097, 65319] (limbs64 [1175175624567824449, 1048580]) (.node [16, 64, 186, 292, 65031, 65481] (limbs64 [2, 268502032]) (.node [16, 56, 146, 448, 484, 65097, 65103, 65319] 69210113 (.node [16, 56, 146, 292, 448, 65103, 65319, 65481] 84967488 (.node [16, 56, 68, 146, 292, 448, 65031, 65097] 0 (.node [16, 56, 64, 146, 292, 65031, 65319, 65481] 16384 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 484, 65031, 65103, 65481] 83886080 .leaf .leaf)) (.node [16, 56, 402, 484, 65031, 65097] (limbs64 [274505447380090880, 1097752473596067840]) (.node [16, 56, 292, 448, 65103, 65171] (limbs64 [4684887452602614020, 292804641148668424, 269377]) (.node [16, 56, 146, 484, 65031, 65097, 65319, 65481] 16781312 .leaf .leaf) .leaf) (.node [16, 64, 186, 292, 448, 65031, 65097, 65319] 61570 .leaf .leaf))) (.node [16, 186, 292, 448, 65025, 65103] (limbs64 [72057594106101760, 798263051403919368, 64]) (.node [16, 186, 256, 484, 65031, 65097] (limbs64 [8796093023198, 305382757549278208]) (.node [16, 146, 312, 484, 65031, 65097] (limbs64 [4311116373032960, 1097752409187287100]) (.node [16, 146, 292, 448, 65081, 65103] (limbs64 [6953575416896421888, 5718581455094792, 262145]) .leaf .leaf) .leaf) (.node [16, 186, 292, 448, 484, 65031, 65097, 65103] 960 .leaf .leaf)) (.node [16, 186, 292, 448, 65097, 65103, 65319] (limbs64 [303538308649026, 1048604]) (.node [16, 186, 292, 448, 65031, 65103, 65481] 17597622910978 (.node [16, 186, 292, 448, 65031, 65097, 65319, 65481] 960 .leaf .leaf) .leaf) (.node [16, 186, 292, 484, 65031, 65097, 65481] 20402413568 .leaf .leaf)))) (.node [20, 56, 146, 316, 448, 65097, 65175, 65319] 2 (.node [16, 292, 448, 65031, 65097, 65171, 65211] 1241530624 (.node [16, 292, 442, 448, 65031, 65097] (limbs64 [5764612195958652928, 288231493111709700]) (.node [16, 292, 402, 442, 448, 65031, 65097] 1126175040340224 (.node [16, 292, 312, 442, 448, 65031, 65097] 73183769163464704 .leaf .leaf) .leaf) (.node [16, 292, 448, 65031, 65081, 65097, 65211] 4814658355200 .leaf .leaf)) (.node [20, 56, 146, 292, 448, 65031, 65097, 65471] 606273 (.node [20, 56, 64, 146, 292, 448, 65031, 65097] 0 (.node [16, 292, 448, 65031, 65097, 65211] (limbs64 [4611690760138391552, 274882102272, 1]) .leaf .leaf) .leaf) (.node [20, 56, 146, 292, 448, 65031, 65097, 65481] 81985 .leaf .leaf))) (.node [20, 186, 292, 316, 448, 65031, 65097, 65175] 1 (.node [20, 56, 146, 448, 65097, 65319] (limbs64 [2666416853517418580, 73219039182209544, 273960981]) (.node [20, 56, 146, 448, 65097, 65175, 65319] (limbs64 [2666417011374425537, 68485456]) (.node [20, 56, 146, 316, 448, 65097, 65319] (limbs64 [4653348782854373825, 68178949]) .leaf .leaf) .leaf) (.node [20, 186, 292, 316, 448, 65031, 65097] (limbs64 [5800922331606159424, 72369412]) .leaf .leaf)) (.node [32, 64, 146, 316, 65031, 65481] (limbs64 [9369739583226413583, 585610923383851040, 8322]) (.node [20, 186, 292, 448, 65031, 65097, 65175] (limbs64 [2325269250464559168, 336626948]) (.node [20, 186, 292, 448, 65031, 65097] (limbs64 [1243279714866696256, 4689392100386619652, 272696336]) .leaf .leaf) .leaf) (.node [56, 64, 146, 186, 292, 65031, 65319, 65481] 513 .leaf .leaf)))))) (.node [56, 96, 146, 292, 65031, 65145, 65481] (limbs64 [270215980917781440, 8523552]) (.node [56, 66, 292, 448, 65097, 65103, 65175] (limbs64 [4612816595823116544, 292893422149436432]) (.node [56, 64, 186, 292, 448, 65097, 65175, 65319] 12923708225 (.node [56, 64, 146, 292, 65031, 65483] (limbs64 [279193060288, 288459091818349568]) (.node [56, 64, 146, 292, 65031, 65099, 65483] 297784315908 (.node [56, 64, 146, 292, 480, 65031, 65513] 2252350645371400 (.node [56, 64, 146, 292, 450, 65031, 65483] 72075465463971841 .leaf .leaf) .leaf) (.node [56, 64, 146, 292, 65031, 65129, 65513] 144150373521692574 .leaf .leaf)) (.node [56, 64, 146, 316, 448, 65097, 65175, 65319] 256905281 (.node [56, 64, 146, 292, 65175, 65319, 65481] 279239983104 (.node [56, 64, 146, 292, 65031, 65513] (limbs64 [35254200959936, 576689485164576768, 128]) .leaf .leaf) .leaf) (.node [56, 64, 146, 316, 65031, 65319, 65481] 2130432 .leaf .leaf))) (.node [56, 66, 146, 292, 466, 65031, 65481] (limbs64 [4813560751333638144, 285278224]) (.node [56, 64, 292, 450, 65097, 65175] (limbs64 [4847016970386981133, 288301861860082752, 266305]) (.node [56, 64, 292, 448, 65099, 65175] (limbs64 [4630844188270051585, 311945759903777872, 266305]) (.node [56, 64, 186, 292, 65031, 65175, 65481] 73201086130814976 .leaf .leaf) .leaf) (.node [56, 66, 146, 292, 466, 65031, 65103, 65481] 1040 .leaf .leaf)) (.node [56, 66, 292, 448, 466, 65097, 65103, 65175] 4366336720 (.node [56, 66, 146, 292, 65031, 65481] (limbs64 [1126179302016000, 5563301237643804688, 1074593859]) (.node [56, 66, 146, 292, 65031, 65103, 65481] (limbs64 [76632661921120516, 3329]) .leaf .leaf) .leaf) (.node [56, 66, 292, 448, 466, 65097, 65175] (limbs64 [15060055506392711428, 292805461219164176]) .leaf .leaf)))) (.node [56, 68, 146, 448, 65097, 65103, 65319] (limbs64 [2251868535259200, 131104]) (.node [56, 68, 146, 292, 484, 65031, 65481] (limbs64 [1170935903116382208, 16384]) (.node [56, 68, 146, 292, 448, 65031, 65097, 65519] 2101248 (.node [56, 68, 146, 186, 292, 448, 65031, 65097] 32768 (.node [56, 66, 292, 448, 65097, 65175] (limbs64 [15061180925260911364, 292804361774498832, 1153217343044980801, 1065220]) .leaf .leaf) .leaf) (.node [56, 68, 146, 292, 484, 65031, 65103, 65481] 1 .leaf .leaf)) (.node [56, 68, 146, 448, 484, 65097, 65103, 65319] 0 (.node [56, 68, 146, 292, 65031, 65481] (limbs64 [832, 4683743612532424704, 16]) (.node [56, 68, 146, 292, 65031, 65103, 65481] (limbs64 [1170940301162840064, 256]) .leaf .leaf) .leaf) (.node [56, 68, 146, 448, 484, 65097, 65319] (limbs64 [35253091566081, 2048]) .leaf .leaf))) (.node [56, 80, 146, 292, 466, 65031, 65481] (limbs64 [33562752, 3840]) (.node [56, 80, 146, 292, 448, 65031, 65097, 65531] 524544 (.node [56, 80, 146, 292, 448, 65031, 65097, 65319] 16384 (.node [56, 68, 146, 448, 65097, 65319] (limbs64 [144150381172097024, 9007199263129600, 33562624]) .leaf .leaf) .leaf) (.node [56, 80, 146, 292, 466, 65031, 65145, 65481] 2 .leaf .leaf)) (.node [56, 96, 146, 292, 484, 65031, 65145, 65481] 979 (.node [56, 80, 146, 292, 65031, 65481] (limbs64 [139620515840, 16888498602639360]) (.node [56, 80, 146, 292, 65031, 65145, 65481] 2341871806232658050 .leaf .leaf) .leaf) (.node [56, 96, 146, 292, 484, 65031, 65481] (limbs64 [144115208615199680, 537085952]) .leaf .leaf))))) (.node [56, 146, 292, 316, 484, 65031, 65145, 65481] 979 (.node [56, 146, 186, 292, 448, 65103, 65319, 65481] 3441671 (.node [56, 132, 146, 448, 65097, 65319] (limbs64 [9225659570796451072, 375242702716928, 8798241030144]) (.node [56, 132, 146, 448, 484, 65097, 65319] (limbs64 [144208990161601043, 131072]) (.node [56, 132, 146, 448, 484, 65097, 65175, 65319] 23 (.node [56, 96, 146, 292, 65031, 65481] (limbs64 [148404330456739848, 14915924164874469376, 8798241357955]) .leaf .leaf) .leaf) (.node [56, 132, 146, 448, 65097, 65175, 65319] (limbs64 [4611788754047288791, 8519712]) .leaf .leaf)) (.node [56, 132, 292, 466, 65031, 65097] (limbs64 [222299136, 0, 58561453161971712]) (.node [56, 132, 292, 466, 484, 65031, 65097, 65175] 268529664 (.node [56, 132, 292, 466, 484, 65031, 65097] (limbs64 [65536, 281474997900544]) .leaf .leaf) .leaf) (.node [56, 132, 292, 466, 65031, 65097, 65175] (limbs64 [8070450532247928848, 1879054133]) .leaf .leaf))) (.node [56, 146, 272, 316, 484, 65031, 65097] (limbs64 [1030792213790, 4123168604160]) (.node [56, 146, 186, 484, 65031, 65097, 65319, 65481] 4982227 (.node [56, 146, 186, 448, 484, 65097, 65103, 65319] 32833 (.node [56, 146, 186, 292, 484, 65031, 65103, 65481] 53248 .leaf .leaf) .leaf) (.node [56, 146, 272, 316, 466, 484, 65031, 65097] 61462 .leaf .leaf)) (.node [56, 146, 292, 316, 448, 65103, 65175, 65481] 8727363918 (.node [56, 146, 272, 484, 65031, 65097] (limbs64 [17293822569358378880, 0, 4391009636686233840]) (.node [56, 146, 272, 466, 484, 65031, 65097] (limbs64 [65970697729310, 4123168604160]) .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 466, 65031, 65103, 65481] 893625828363 .leaf .leaf)))) (.node [56, 146, 292, 448, 65145, 65175, 65319, 65481] 4222124657754307 (.node [56, 146, 292, 448, 65041, 65103, 65145, 65175] 4496306371 (.node [56, 146, 292, 448, 65041, 65103] (limbs64 [1143772407677188, 292805461487452160, 1171293314205618241, 1049092]) (.node [56, 146, 292, 448, 484, 65103, 65145, 65175] 18628414062787 (.node [56, 146, 292, 448, 466, 65103, 65145, 65319] 8809087175 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65041, 65103, 65145] (limbs64 [4612825112473784580, 288371131093681424]) .leaf .leaf)) (.node [56, 146, 292, 448, 65103, 65171, 65211] (limbs64 [72066529835884682, 4611826773640938768, 8193]) (.node [56, 146, 292, 448, 65081, 65103, 65211] (limbs64 [2306986508822782086, 140772389159432, 8193]) (.node [56, 146, 292, 448, 65041, 65103, 65175] (limbs64 [4684887382658134275, 292875830231648528]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65103, 65211] (limbs64 [73183982497308802, 1213878356672528, 4398046773313]) .leaf .leaf))) (.node [56, 146, 292, 466, 65031, 65101, 65481] 68719476738 (.node [56, 146, 292, 466, 484, 65031, 65103, 65145] 71262097375232 (.node [56, 146, 292, 464, 65031, 65103, 65481] 68719476738 (.node [56, 146, 292, 452, 65031, 65145, 65481] 68719476738 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 484, 65097, 65103, 65175] 4560774237573120 .leaf .leaf)) (.node [56, 146, 292, 466, 65097, 65175, 65319, 65481] 1099511627776 (.node [56, 146, 292, 466, 65031, 65145, 65319, 65481] 65536 (.node [56, 146, 292, 466, 65031, 65103, 65175, 65481] 848 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 65103, 65175, 65481] (limbs64 [14987979560157447168, 4148]) .leaf .leaf))))))) (.node [80, 186, 292, 448, 65031, 65097] (limbs64 [17592253153280, 1099784323088, 1]) (.node [56, 186, 292, 484, 65031, 65097, 65175, 65481] 24897388556 (.node [56, 146, 402, 442, 484, 65031, 65097] (limbs64 [1047149999055, 98784247900]) (.node [56, 146, 316, 448, 65097, 65103, 65145, 65319] 512 (.node [56, 146, 316, 448, 466, 65097, 65103, 65319] 498350453191 (.node [56, 146, 292, 484, 65103, 65175, 65481] 906439426368 (.node [56, 146, 292, 484, 65031, 65145, 65175, 65481] 1031248282828 (.node [56, 146, 292, 484, 65031, 65113, 65481] 1073741826 .leaf .leaf) .leaf) (.node [56, 146, 312, 442, 484, 65031, 65097] (limbs64 [17654110559693501716, 19928912]) (.node [56, 146, 308, 448, 65097, 65103, 65319] 335810562 .leaf .leaf) .leaf)) (.node [56, 146, 316, 448, 65031, 65145, 65319, 65481] 962072674312 (.node [56, 146, 316, 448, 484, 65097, 65103, 65175] 2313922225116033 (.node [56, 146, 316, 448, 484, 65031, 65103, 65145] 148139950390411795 .leaf .leaf) .leaf) (.node [56, 146, 316, 448, 65095, 65097, 65319] 337641474 .leaf .leaf))) (.node [56, 146, 316, 466, 65031, 65097, 65319, 65481] 4573968371548182 (.node [56, 146, 316, 448, 65103, 65319, 65481] (limbs64 [144147074032369671, 131072]) (.node [56, 146, 316, 448, 65103, 65145, 65319] (limbs64 [9369488894573179335, 536985632]) (.node [56, 146, 316, 448, 65097, 65175, 65319, 65481] 57409 .leaf .leaf) .leaf) (.node [56, 146, 316, 466, 484, 65031, 65097, 65103] 1100585370838 .leaf .leaf)) (.node [56, 146, 316, 484, 65031, 65145, 65481] (limbs64 [79040, 251964]) (.node [56, 146, 316, 484, 65031, 65103, 65481] 4398370258945 (.node [56, 146, 316, 484, 65031, 65097, 65175, 65481] 333011 .leaf .leaf) .leaf) (.node [56, 146, 356, 448, 65097, 65175, 65319] (limbs64 [67108930, 32]) .leaf .leaf)))) (.node [56, 146, 484, 65097, 65175, 65319, 65481] 1605244122839 (.node [56, 146, 448, 484, 65103, 65145, 65319] (limbs64 [3459063653059015123, 536871169]) (.node [56, 146, 448, 484, 65047, 65097, 65319] (limbs64 [266306, 32]) (.node [56, 146, 448, 466, 484, 65097, 65175, 65319] 0 (.node [56, 146, 442, 484, 65031, 65097] (limbs64 [20401157076, 24494080, 1002496]) .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65097, 65145, 65175, 65319] 25155170499 .leaf .leaf)) (.node [56, 146, 466, 484, 65097, 65175, 65319] (limbs64 [17708154996467529175, 24499540]) (.node [56, 146, 466, 484, 65097, 65103, 65319] (limbs64 [12700150949573558273, 16384]) (.node [56, 146, 466, 484, 65031, 65097, 65145, 65319] 318861312 .leaf .leaf) .leaf) (.node [56, 146, 484, 65031, 65145, 65319, 65481] 5349879983374355 .leaf .leaf))) (.node [56, 186, 292, 448, 65097, 65175, 65319, 65481] 341623555 (.node [56, 186, 292, 448, 484, 65097, 65103, 65175] 21475935043 (.node [56, 186, 292, 448, 466, 65097, 65103, 65319] 1100719587399 (.node [56, 146, 484, 65103, 65319, 65481] (limbs64 [281474976710720, 17592186060800]) .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 65031, 65103, 65175, 65481] 3145984 .leaf .leaf)) (.node [56, 186, 292, 466, 65031, 65097, 65319, 65481] 272629782 (.node [56, 186, 292, 466, 484, 65031, 65097, 65103] 268435478 (.node [56, 186, 292, 448, 65103, 65175, 65481] 837519672064 .leaf .leaf) .leaf) (.node [56, 186, 292, 466, 65031, 65103, 65481] (limbs64 [1035, 1]) .leaf .leaf))))) (.node [56, 292, 466, 65031, 65103, 65175, 65481] (limbs64 [201818658081603584, 1]) (.node [56, 292, 448, 466, 65103, 65145, 65175] (limbs64 [288301021973721292, 70369563313152]) (.node [56, 292, 316, 466, 65031, 65097, 65175, 65481] 272631066 (.node [56, 186, 466, 484, 65031, 65097, 65319] 18014398509481985 (.node [56, 186, 448, 484, 65097, 65175, 65319] (limbs64 [8430841263143269847, 22345]) (.node [56, 186, 448, 466, 484, 65031, 65097, 65319] 1075838977 .leaf .leaf) .leaf) (.node [56, 292, 316, 448, 466, 65097, 65103, 65175] 58016688776014 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65103, 65145, 65175] 144168239784538307 (.node [56, 292, 448, 450, 65097, 65175, 65483] (limbs64 [4683761277733978113, 292805452893324304, 4160]) (.node [56, 292, 420, 466, 65031, 65097, 65447] (limbs64 [15225825915215021440, 3630119780352]) .leaf .leaf) .leaf) (.node [56, 292, 448, 466, 65097, 65145, 65175, 65319] 2217805251 .leaf .leaf))) (.node [56, 292, 450, 65097, 65175, 65483] (limbs64 [13908259291939263308, 5769182643343279153, 4671160801950957635, 12]) (.node [56, 292, 448, 65099, 65175, 65483] (limbs64 [13908259291939213388, 6057413018676905008, 3463352037662807104, 12]) (.node [56, 292, 448, 65097, 65175, 65483] (limbs64 [4612829510722650188, 288300762344194052, 64]) (.node [56, 292, 448, 65097, 65099, 65175, 65483] (limbs64 [72063435260576516, 13510816061981780]) .leaf .leaf) .leaf) (.node [56, 292, 448, 65103, 65171, 65211] (limbs64 [4684350684685955524, 292805482967531796, 2612374826220004417, 4]) .leaf .leaf)) (.node [56, 292, 466, 65031, 65097, 65159, 65447] (limbs64 [15005999284157939734, 1074003972]) (.node [56, 292, 466, 484, 65097, 65103, 65175] (limbs64 [237564880344055821, 1094975540]) (.node [56, 292, 466, 484, 65031, 65097, 65145, 65175] 1391770824707 .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65447] (limbs64 [222303616, 281474990361856]) .leaf .leaf)))) (.node [56, 448, 466, 484, 65097, 65175, 65319] (limbs64 [5630736484890071, 16]) (.node [56, 316, 448, 466, 484, 65031, 65097, 65175] (limbs64 [4616472476011044929, 1]) (.node [56, 292, 466, 65097, 65175, 65319, 65481] 292733975779083520 (.node [56, 292, 466, 65097, 65159, 65447] (limbs64 [222389632, 3711724158976, 4]) (.node [56, 292, 466, 65031, 65145, 65175, 65481] (limbs64 [111325603430403, 4160]) .leaf .leaf) .leaf) (.node [56, 292, 466, 65103, 65175, 65481] (limbs64 [4195344, 5548434740937228288, 16643]) .leaf .leaf)) (.node [56, 402, 442, 484, 65031, 65097] (limbs64 [318829524, 382720, 16819091931136]) (.node [56, 316, 466, 484, 65031, 65097, 65175] (limbs64 [7607507, 5567636570448]) (.node [56, 316, 448, 466, 65097, 65175, 65319] (limbs64 [4904420088058482753, 155205953]) .leaf .leaf) .leaf) (.node [56, 420, 466, 65031, 65097, 65447] (limbs64 [222385472, 18014454424797184]) .leaf .leaf))) (.node [64, 146, 316, 448, 65031, 65129] (limbs64 [16287303795122115073, 9808982959829682180, 532615]) (.node [64, 146, 186, 292, 316, 65031, 65481] 146402172261629952 (.node [60, 186, 292, 448, 466, 65031, 65097] (limbs64 [1171217382388006912, 1280]) (.node [56, 466, 484, 65097, 65175, 65319] (limbs64 [324361909179086295, 13835379762785157120, 81086800803091797, 1495]) .leaf .leaf) .leaf) (.node [64, 146, 186, 316, 448, 65031, 65097, 65319] 15284572225 .leaf .leaf)) (.node [80, 186, 292, 448, 466, 65031, 65097] (limbs64 [36046526643961856, 4195328]) (.node [64, 186, 292, 316, 448, 65031, 65097, 65175] 84414605 (.node [64, 146, 316, 480, 65031, 65097] (limbs64 [16287303795357053455, 585610922974906428, 532608]) .leaf .leaf) .leaf) (.node [80, 186, 292, 448, 466, 65031, 65097, 65145] 0 .leaf .leaf)))))) (.node [146, 316, 448, 65031, 65145, 65319, 65481] 256142793594896384 (.node [146, 292, 316, 448, 466, 65031, 65103, 65145] 57320687562760 (.node [146, 186, 292, 448, 65031, 65145, 65319, 65481] 256651459 (.node [96, 146, 316, 448, 65031, 65097, 65145] (limbs64 [10522661080182850504, 585610922438150176]) (.node [96, 146, 316, 448, 484, 65031, 65097, 65145] 8729210963 (.node [96, 146, 316, 448, 484, 65031, 65097] (limbs64 [148337863692448256, 585610888622508064]) (.node [80, 186, 292, 448, 65031, 65097, 65145] (limbs64 [1126037346856960, 268468240]) .leaf .leaf) .leaf) (.node [96, 146, 316, 448, 65031, 65097] (limbs64 [9369774775114695176, 1096769480681326596, 2373968889291219074, 2130432]) .leaf .leaf)) (.node [146, 186, 292, 316, 484, 65031, 65097, 65481] 3407872 (.node [146, 186, 292, 316, 448, 65031, 65103, 65481] 7734330048 (.node [120, 186, 292, 448, 65031, 65097, 65175] 281749854629952 .leaf .leaf) .leaf) (.node [146, 186, 292, 448, 484, 65031, 65103, 65145] 16107188739 .leaf .leaf))) (.node [146, 186, 316, 448, 65031, 65097, 65319, 65481] 236721046 (.node [146, 186, 292, 484, 65031, 65145, 65481] (limbs64 [3458764513825570816, 1]) (.node [146, 186, 292, 448, 65103, 65145, 65319] 294878495932609 (.node [146, 186, 292, 448, 65097, 65103, 65145, 65319] 17563841 .leaf .leaf) .leaf) (.node [146, 186, 316, 448, 484, 65031, 65097, 65103] 235177174 .leaf .leaf)) (.node [146, 186, 448, 484, 65031, 65097, 65145, 65319] 4418497949763 (.node [146, 186, 316, 484, 65031, 65097, 65481] 1326071152704 (.node [146, 186, 316, 448, 65097, 65103, 65319] (limbs64 [8324653711097885127, 18204]) .leaf .leaf) .leaf) (.node [146, 292, 300, 448, 65031, 65145, 65327] (limbs64 [9314873397790913024, 217352854778724876, 3072]) .leaf .leaf)))) (.node [146, 292, 448, 65081, 65103, 65211] (limbs64 [73482705022484736, 4556389411259392, 864695526501911553, 4]) (.node [146, 292, 316, 466, 65031, 65145, 65481] (limbs64 [4284659374489600, 134217728]) (.node [146, 292, 316, 448, 65103, 65145, 65175] (limbs64 [3534825376212894467, 21612331776]) (.node [146, 292, 316, 448, 65097, 65103, 65145, 65175] 144959834435404556 (.node [146, 292, 316, 448, 65031, 65145, 65175, 65481] 2198660300 .leaf .leaf) .leaf) (.node [146, 292, 316, 466, 484, 65031, 65097, 65145] 17528009751051370496 .leaf .leaf)) (.node [146, 292, 448, 65031, 65145, 65327] (limbs64 [3512829771572576448, 216191199270223872, 3298547990576]) (.node [146, 292, 448, 65031, 65039, 65145, 65327] (limbs64 [19527329798422720, 13838576505375966468, 3072]) (.node [146, 292, 316, 484, 65031, 65145, 65481] (limbs64 [20719861760, 15978240]) .leaf .leaf) .leaf) (.node [146, 292, 448, 65039, 65145, 65327] (limbs64 [3459912544670449856, 13837364109458277132, 864694426990218240, 3]) .leaf .leaf))) (.node [146, 316, 448, 484, 65031, 65097, 65145, 65175] 66949200228428 (.node [146, 316, 448, 466, 65031, 65097, 65145, 65319] 8826655680 (.node [146, 312, 442, 484, 65031, 65097] (limbs64 [3458867249438323983, 1, 16819091931136]) (.node [146, 300, 448, 65031, 65145, 65327] (limbs64 [3605435107631988936, 14413824762985972492, 901286313582595200, 3]) .leaf .leaf) .leaf) (.node [146, 316, 448, 480, 65031, 65097, 65513] (limbs64 [9225628793194971272, 585608689591910688, 8322]) .leaf .leaf)) (.node [146, 316, 448, 65031, 65097, 65513] (limbs64 [9225623920420880896, 576460752303554560, 137498198144]) (.node [146, 316, 448, 65031, 65097, 65129, 65513] (limbs64 [962074771550, 592364122847316088, 128]) (.node [146, 316, 448, 484, 65031, 65103, 65145] (limbs64 [342308970850943048, 2234338479684]) .leaf .leaf) .leaf) (.node [146, 316, 448, 65031, 65129, 65513] (limbs64 [1299292974328873486, 10233325698602256388, 4071832648960319507, 14]) .leaf .leaf))))) (.node [186, 292, 448, 466, 65031, 65103, 65145] (limbs64 [40541470889607176, 33600]) (.node [186, 272, 292, 316, 448, 65031, 65097] (limbs64 [18020859214037504, 17452580880]) (.node [146, 316, 480, 65031, 65097, 65513] (limbs64 [17440256573770072590, 10249334583607707708, 4071832648958353651, 14]) (.node [146, 316, 448, 65103, 65145, 65319] (limbs64 [128102390474506759, 512409832549123872, 4071261899072216194, 33294]) (.node [146, 316, 448, 65097, 65145, 65175, 65319] (limbs64 [9493873983287726156, 1281592]) (.node [146, 316, 448, 65097, 65103, 65145, 65319] (limbs64 [144150381155348999, 537102336]) .leaf .leaf) .leaf) (.node [146, 316, 466, 484, 65031, 65097, 65145] (limbs64 [16777216, 263948170707276]) .leaf .leaf)) (.node [186, 210, 292, 316, 448, 65031, 65097] (limbs64 [18036388742038016, 16]) (.node [150, 186, 292, 448, 65031, 65097, 65145] (limbs64 [1171217584251482112, 256]) (.node [146, 316, 484, 65031, 65145, 65481] (limbs64 [4786396380266496, 13835058055282163712, 80690419]) .leaf .leaf) .leaf) (.node [186, 272, 292, 316, 448, 466, 65031, 65097] 22 .leaf .leaf))) (.node [186, 292, 316, 448, 65031, 65097, 65175, 65481] 8332 (.node [186, 292, 316, 448, 466, 484, 65031, 65097] 0 (.node [186, 272, 292, 448, 65031, 65097] (limbs64 [73201090425782272, 1654764999868432, 1073742928]) (.node [186, 272, 292, 448, 466, 65031, 65097] (limbs64 [72064053668741120, 268501056]) .leaf .leaf) .leaf) (.node [186, 292, 316, 448, 466, 65031, 65097, 65103] 23806960086 .leaf .leaf)) (.node [186, 292, 316, 466, 65031, 65097, 65481] (limbs64 [1535456575488, 363264]) (.node [186, 292, 316, 466, 484, 65031, 65097] (limbs64 [1177132819373359105, 1477449220]) (.node [186, 292, 316, 448, 65097, 65103, 65175] (limbs64 [16159540342296727566, 78676492]) .leaf .leaf) .leaf) (.node [186, 292, 448, 466, 65031, 65097, 65145, 65319] 8323 .leaf .leaf)))) (.node [186, 292, 448, 65097, 65145, 65175, 65319] (limbs64 [3513665537849475139, 49932]) (.node [186, 292, 448, 65031, 65041, 65097, 65175] (limbs64 [3513666156324716548, 13156533004]) (.node [186, 292, 448, 65031, 65041, 65097, 65145] (limbs64 [4666872984350245056, 13157598220]) (.node [186, 292, 448, 65031, 65041, 65097] (limbs64 [4666855117152071683, 291679561580741644, 285942833483825]) (.node [186, 292, 448, 484, 65031, 65097, 65145, 65175] 278150299843 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65041, 65097, 65145, 65175] 195 .leaf .leaf)) (.node [186, 292, 448, 65031, 65145, 65175, 65481] (limbs64 [3513665537851797508, 50188]) (.node [186, 292, 448, 65031, 65103, 65145, 65175] (limbs64 [3513665537848651971, 205587212]) (.node [186, 292, 448, 65031, 65097, 65103, 65145, 65175] 259 .leaf .leaf) .leaf) (.node [186, 292, 448, 65097, 65103, 65145, 65175] (limbs64 [3513665537848656643, 205587212]) .leaf .leaf))) (.node [186, 316, 448, 466, 65031, 65097, 65319] (limbs64 [1555527547062849601, 362244]) (.node [186, 292, 466, 65031, 65145, 65481] (limbs64 [0, 144150372447944704, 9007199254743040]) (.node [186, 292, 466, 484, 65031, 65097, 65145] (limbs64 [396879717162024960, 2130440]) (.node [186, 292, 448, 65103, 65145, 65175] (limbs64 [3513705738743328963, 14054662151397753612, 1171150360241441840, 12483]) .leaf .leaf) .leaf) (.node [186, 316, 448, 466, 484, 65031, 65097] (limbs64 [6917529028716920896, 23560193]) .leaf .leaf)) (.node [186, 316, 466, 484, 65031, 65097] (limbs64 [16158915532228403222, 2233785694416117369, 6342640594415649792, 90134]) (.node [186, 316, 448, 65097, 65175, 65319] (limbs64 [15006279901231976513, 4684904975985302789, 297309061119019024, 65]) (.node [186, 316, 448, 484, 65031, 65097, 65175] (limbs64 [2342228049359279315, 135299704]) .leaf .leaf) .leaf) (.node [292, 316, 448, 466, 65031, 65097, 65145, 65175] 3430478476490370 .leaf .leaf))))))))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (localTest 5 bank5 (fun i ws => localCut i 5 ws))=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  localSafe _ _ _ safe5 _ (fun i ws h => localCut_ok i 5 ws h) audit6
def bank7 : Cache := (.node [56, 146, 292, 448, 65031, 65097, 65099, 65483] (limbs64 [18304807018168448, 68157440, 268435456]) (.node [56, 96, 146, 292, 448, 65031, 65097] (limbs64 [18305219368583680, 2199023255584, 293296925766059026, 1155173374215847936, 140737496743936]) (.node [16, 64, 186, 292, 448, 65031, 65097] (limbs64 [36033195065475074, 4575068151611400, 1]) (.node [4, 56, 146, 420, 448, 65031, 65097] (limbs64 [15006556908351913984, 2251799813685248, 1116691496976]) (.node [4, 56, 64, 146, 448, 65097, 65319] (limbs64 [4398046511168, 140741784504320, 8798240505856]) (.node [4, 16, 56, 64, 146, 292, 448, 65031, 65097] 0 (.node [2, 56, 292, 448, 65097, 65175, 65481] (limbs64 [1152926319265501184, 288233691867709440, 1170935903401553985, 279173924100, 3072]) (.node [2, 56, 64, 292, 448, 65097, 65175] (limbs64 [4612829789761323268, 76632679370654724, 1153207447440331073, 1065220]) (.node [2, 56, 64, 146, 292, 65031, 65481] (limbs64 [4398113624064, 17449369660, 281492173423648]) .leaf .leaf) .leaf) (.node [4, 8, 146, 292, 448, 65031, 65145] (limbs64 [17592186044421, 14195398802097094676, 216622312920144, 786435]) (.node [4, 8, 56, 146, 448, 65097, 65319] (limbs64 [4398046511105, 549843894528]) .leaf .leaf) .leaf)) (.node [4, 16, 186, 292, 448, 65031, 65097] (limbs64 [1171226245069803649, 4977622459090026756, 71485708370961]) (.node [4, 16, 56, 146, 448, 65097, 65319] (limbs64 [1171221845949812865, 9317970723205054720, 71817227404304]) (.node [4, 16, 56, 146, 292, 448, 65031, 65097, 65481] 5385830530 .leaf .leaf) .leaf) (.node [4, 56, 64, 146, 292, 65031, 65481] (limbs64 [14987979559889014784, 1125899906842624, 4260864]) (.node [4, 56, 64, 146, 186, 292, 448, 65031, 65097] 13975715840 .leaf .leaf) .leaf))) (.node [4, 56, 146, 292, 448, 65031, 65145, 65481] (limbs64 [1188950301642588160, 73206308811046912, 4194304]) (.node [4, 56, 146, 186, 292, 448, 65031, 65097, 65481] 57176786206720 (.node [4, 56, 128, 292, 466, 65031, 65097] (limbs64 [53248, 4611914716846182401, 58561109476507648]) (.node [4, 56, 128, 146, 448, 65097, 65319] (limbs64 [1188954699672322112, 9224497937306877952, 2306406096606068736]) .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 466, 65031, 65097, 65145] 3659174730801152 (.node [4, 56, 146, 186, 448, 65097, 65319] (limbs64 [2342439224026075201, 73201640249786628, 4575085331547152, 17043521]) .leaf .leaf) .leaf)) (.node [4, 56, 146, 292, 466, 65031, 65097, 65481] (limbs64 [1188954699672322048, 73201086130814976, 1288490188800]) (.node [4, 56, 146, 292, 448, 65097, 65159] (limbs64 [15006556908351913984, 35184372088832, 1116691496976]) (.node [4, 56, 146, 292, 448, 65039, 65097] (limbs64 [5783184871497138176, 8589934592, 1116691497040]) .leaf .leaf) .leaf) (.node [4, 56, 146, 300, 448, 65031, 65097] (limbs64 [5783184871497138176, 4611686018561605632, 17448304641]) .leaf .leaf)))) (.node [16, 56, 64, 146, 292, 65031, 65481] (limbs64 [2305843009213693954, 33288, 240]) (.node [8, 146, 292, 448, 65031, 65145, 65319] (limbs64 [282165392966144, 361467471291482116, 887284992907086849, 54043198800015361, 49920]) (.node [4, 56, 146, 448, 65097, 65319, 65481] (limbs64 [68736258048, 67108864, 65536, 262144]) (.node [4, 56, 146, 448, 65097, 65145, 65319] (limbs64 [1189236244459294785, 4684887104559251464, 4573968371549200, 1090785281]) (.node [4, 56, 146, 448, 466, 65097, 65319] (limbs64 [1189236244459294785, 4611721207095509252, 71468255805456, 4398046777409]) .leaf .leaf) .leaf) (.node [4, 146, 186, 292, 448, 65031, 65097, 65145] (limbs64 [1189517789212180609, 5629499602390024, 1116964192272]) (.node [4, 56, 186, 292, 448, 466, 65031, 65097] (limbs64 [2324429224636579969, 4611914716914139400, 5515010703360]) .leaf .leaf) .leaf)) (.node [12, 56, 146, 292, 448, 65031, 65097] (limbs64 [0, 0, 576460753649926144, 5368709120, 16644]) (.node [12, 56, 146, 292, 316, 448, 65031, 65097, 65103] 6348800 (.node [12, 56, 146, 292, 316, 448, 65031, 65097] (limbs64 [4096, 9225625215421120512, 4259840]) .leaf .leaf) .leaf) (.node [16, 56, 64, 146, 292, 448, 65031, 65097, 65319] 16140222464 (.node [12, 56, 146, 292, 448, 65031, 65097, 65103] (limbs64 [0, 4971973988751245312, 268502017]) .leaf .leaf) .leaf))) (.node [16, 56, 146, 292, 448, 65097, 65103, 65319] (limbs64 [285942833483842, 4684095731145933312, 1099515822096]) (.node [16, 56, 146, 292, 448, 65025, 65103] (limbs64 [2341906990638301184, 134220552, 3170534139547879424, 1]) (.node [16, 56, 146, 292, 448, 484, 65031, 65097, 65103] 65970714443840 (.node [16, 56, 146, 256, 484, 65031, 65097] (limbs64 [17654110539292344335, 1080863911575557180, 4391009636749148160]) .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65031, 65103, 65481] (limbs64 [1170935903116329088, 1130302248354304]) (.node [16, 56, 146, 292, 448, 65031, 65097, 65319, 65481] 65971771670592 .leaf .leaf) .leaf)) (.node [16, 56, 292, 402, 448, 65031, 65097] (limbs64 [2311472508747907072, 1125899906842632, 257698038800]) (.node [16, 56, 146, 448, 484, 65031, 65097, 65319] (limbs64 [286011552960577, 35459318186496, 1099515888880]) (.node [16, 56, 146, 292, 484, 65031, 65097, 65481] (limbs64 [1170944699209351168, 1125904336060928]) .leaf .leaf) .leaf) (.node [16, 56, 292, 448, 65031, 65097, 65171] (limbs64 [281474976710656, 1143492229201920, 288231475663339520]) .leaf .leaf))))) (.node [56, 64, 146, 292, 448, 65031, 65099] (limbs64 [1154064997790261249, 4760305905643290880, 17196650512]) (.node [20, 56, 146, 292, 448, 65031, 65097, 65175] (limbs64 [2323857477516394560, 4684887383799267592, 1117232695312]) (.node [16, 186, 292, 448, 65031, 65097, 65103] (limbs64 [290410690257026, 2287263358648580, 9150153223111680, 1107820544]) (.node [16, 186, 256, 292, 448, 65031, 65097] (limbs64 [8796093022210, 17609638544384, 281475266117648]) (.node [16, 146, 292, 448, 65031, 65081, 65097] (limbs64 [0, 73201086132944900, 4503599627370496]) (.node [16, 146, 292, 312, 448, 65031, 65097] (limbs64 [2341871806232657920, 1125985806434304, 1040]) .leaf .leaf) .leaf) (.node [16, 186, 292, 448, 65025, 65031, 65097] (limbs64 [8192, 72057594037927944, 4503599627371536]) (.node [16, 186, 292, 448, 484, 65031, 65097] (limbs64 [290410690257026, 4611703610749763840, 288232609807335440, 139586445441]) .leaf .leaf) .leaf)) (.node [20, 56, 146, 292, 316, 448, 65031, 65097] (limbs64 [2324138951419625472, 4686030875892138248, 1134144062496]) (.node [16, 186, 292, 448, 65031, 65097, 65481] (limbs64 [68753031296, 17592186044416, 8388608, 524288]) (.node [16, 186, 292, 448, 65031, 65097, 65319] (limbs64 [1171221777230598210, 4684869791613206788, 292875813051761680, 17305601]) .leaf .leaf) .leaf) (.node [20, 56, 146, 292, 448, 65031, 65097] (limbs64 [18018797629997120, 9296573397930623236, 581036937150793760, 1171221845949812801, 16644]) (.node [20, 56, 146, 292, 316, 448, 65031, 65097, 65175] 65 .leaf .leaf) .leaf))) (.node [56, 60, 146, 292, 448, 65031, 65097, 65149] (limbs64 [4611686018427387970, 1048592]) (.node [32, 146, 316, 448, 65031, 65097, 65481] (limbs64 [1152927552055022528, 1372199646658560, 8796126577794, 9227348420790846336, 3616]) (.node [32, 64, 146, 316, 448, 65031, 65097] (limbs64 [9225659579522646536, 9808982959359805444, 2342443691899625491, 2130432]) (.node [32, 56, 64, 146, 292, 65031, 65481] (limbs64 [4398046543873, 34427928584, 2306406182539035648]) .leaf .leaf) .leaf) (.node [56, 60, 146, 292, 448, 65031, 65097, 65145] (limbs64 [4224, 0, 17452564480, 1]) (.node [56, 60, 146, 292, 448, 466, 65031, 65097] (limbs64 [4467839733890, 0, 292733975779082240, 69793484800]) .leaf .leaf) .leaf)) (.node [56, 64, 146, 292, 316, 448, 65031, 65097, 65175] 2256268744462401 (.node [56, 64, 146, 186, 292, 65031, 65481] (limbs64 [137473040384, 35184372088832]) (.node [56, 64, 146, 186, 292, 448, 65031, 65097, 65319] 35255273132097 .leaf .leaf) .leaf) (.node [56, 64, 146, 292, 316, 65031, 65481] (limbs64 [69827297280, 0, 268435472]) .leaf .leaf)))) (.node [56, 66, 146, 292, 448, 65031, 65097, 65103] (limbs64 [1170935903184490752, 289391464792719360, 4398046576657]) (.node [56, 64, 146, 292, 65031, 65319, 65481] (limbs64 [4096, 1125899906842624, 1116959932416]) (.node [56, 64, 146, 292, 450, 65031, 65097] (limbs64 [1154064997790261249, 4760305905643290880, 281475245408272]) (.node [56, 64, 146, 292, 448, 65097, 65175, 65319] (limbs64 [36310341789155393, 17452498948, 524288]) (.node [56, 64, 146, 292, 448, 65031, 65129] (limbs64 [144119657123553281, 4620693221978145024, 8796361981968, 512]) .leaf .leaf) .leaf) (.node [56, 64, 146, 292, 65031, 65175, 65481] (limbs64 [270336, 4685995412279001088, 268435456]) (.node [56, 64, 146, 292, 480, 65031, 65097] (limbs64 [9225628305716158465, 576461027248455680, 17213424656, 512]) .leaf .leaf) .leaf)) (.node [56, 66, 146, 292, 448, 466, 65031, 65097] (limbs64 [18295873486200832, 9511602413074644992, 1157706584848335888]) (.node [56, 64, 186, 292, 448, 65031, 65097, 65175] (limbs64 [2342153349928857602, 4575068017426944]) (.node [56, 64, 146, 316, 448, 65031, 65097, 65319] (limbs64 [18331616204030017, 4297080836]) .leaf .leaf) .leaf) (.node [56, 66, 146, 292, 448, 65031, 65097] (limbs64 [1143493183414272, 1144591604514832, 71536975286273, 1154047474341511424, 4194304]) (.node [56, 66, 146, 292, 448, 466, 65031, 65097, 65103] 1146355777 .leaf .leaf) .leaf))) (.node [56, 80, 146, 292, 448, 466, 65031, 65097, 65145] 0 (.node [56, 68, 146, 292, 448, 65031, 65097] (limbs64 [4096, 0, 70368744177664, 1090781184]) (.node [56, 68, 146, 292, 448, 484, 65031, 65097, 65103] 0 (.node [56, 68, 146, 292, 448, 484, 65031, 65097] (limbs64 [266240, 4611686018494496768, 268435472]) .leaf .leaf) .leaf) (.node [56, 80, 146, 292, 448, 466, 65031, 65097] (limbs64 [2148016128, 2251799813685248, 8388640]) (.node [56, 68, 146, 292, 448, 65031, 65097, 65103] (limbs64 [4096, 4612829514882351104]) .leaf .leaf) .leaf)) (.node [56, 96, 146, 292, 448, 484, 65031, 65097] (limbs64 [77326458880, 72057873210802436, 2305913377991426050]) (.node [56, 80, 146, 292, 448, 65031, 65097, 65145] (limbs64 [532480, 146402172261629952, 536870912]) (.node [56, 80, 146, 292, 448, 65031, 65097] (limbs64 [571885632880640, 0, 0, 128]) .leaf .leaf) .leaf) (.node [56, 96, 146, 292, 448, 484, 65031, 65097, 65145] 77326192707 .leaf .leaf)))))) (.node [56, 146, 292, 316, 466, 484, 65031, 65097] (limbs64 [285942833483906, 1125899906842880, 288301862128517120, 36314670042710017]) (.node [56, 146, 210, 292, 448, 65031, 65097, 65239] (limbs64 [4098, 1048656]) (.node [56, 146, 150, 292, 448, 65031, 65097, 65145] (limbs64 [68719476866, 279239988224, 288230376151711744, 68719480897]) (.node [56, 132, 146, 292, 448, 484, 65031, 65097] (limbs64 [3485696, 2251799813685248, 4503617075675136]) (.node [56, 120, 146, 292, 380, 448, 65031, 65097] (limbs64 [69793218562, 1048576]) (.node [56, 120, 146, 292, 316, 448, 65031, 65097] (limbs64 [1152921504623890560, 16644, 268435456]) (.node [56, 96, 146, 292, 448, 65031, 65097, 65145] (limbs64 [844634327089152, 9224515528948727808, 2310355404938813440, 8]) .leaf .leaf) .leaf) (.node [56, 128, 292, 466, 65031, 65097, 65319] (limbs64 [14227431424, 1131672410324992, 916116524237824, 16]) (.node [56, 120, 146, 292, 448, 65031, 65097, 65175] (limbs64 [1152921504606851202, 1065220, 288301861587386368]) .leaf .leaf) .leaf)) (.node [56, 132, 146, 292, 448, 65031, 65097, 65175] (limbs64 [8257, 85568942675853312, 66563]) (.node [56, 132, 146, 292, 448, 65031, 65097] (limbs64 [218374144, 0, 0, 1073750016, 16644]) (.node [56, 132, 146, 292, 448, 484, 65031, 65097, 65175] 13958692864 .leaf .leaf) .leaf) (.node [56, 146, 150, 292, 448, 470, 65031, 65097] (limbs64 [1374389534722, 4294967296]) (.node [56, 146, 150, 292, 448, 466, 65031, 65097] (limbs64 [4611686019501129856, 1, 288301844411711488]) .leaf .leaf) .leaf))) (.node [56, 146, 186, 292, 448, 65097, 65103, 65319] (limbs64 [4466799812738, 1125904269967616, 288231475667600384]) (.node [56, 146, 186, 292, 448, 65025, 65103] (limbs64 [584947819618434, 36283883716608, 576460889775939760, 1351079888345366528]) (.node [56, 146, 186, 292, 448, 484, 65031, 65097, 65103] 36028798092705856 (.node [56, 146, 186, 256, 484, 65031, 65097] (limbs64 [5348024598983636, 15492382718157127680, 2053, 275564002199732224]) .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65031, 65103, 65481] (limbs64 [290273233993858, 4683743612465315840]) (.node [56, 146, 186, 292, 448, 65031, 65097, 65319, 65481] 2147745793 .leaf .leaf) .leaf)) (.node [56, 146, 210, 292, 316, 448, 65031, 65097] (limbs64 [285942833479810, 274877906944, 1116691496960, 1]) (.node [56, 146, 186, 448, 484, 65031, 65097, 65319] (limbs64 [1152926042240061570, 1143492092887300, 288231493115838464]) (.node [56, 146, 186, 292, 484, 65031, 65097, 65481] (limbs64 [281476050985090, 4683743612465315840]) .leaf .leaf) .leaf) (.node [56, 146, 210, 292, 448, 65031, 65097, 65175] (limbs64 [1170935903116591232, 17871358918660, 4194304]) .leaf .leaf)))) (.node [56, 146, 292, 316, 448, 466, 484, 65031, 65097] (limbs64 [266305, 256]) (.node [56, 146, 292, 308, 448, 484, 65031, 65097] (limbs64 [69793218626, 17592186044420, 0, 1]) (.node [56, 146, 272, 292, 448, 466, 65031, 65097] (limbs64 [4398046511234, 0, 1055806040572928]) (.node [56, 146, 272, 292, 316, 448, 65031, 65097] (limbs64 [344009700540546, 4611686018427387904, 70368748372992]) (.node [56, 146, 272, 292, 316, 448, 466, 65031, 65097] 62336 .leaf .leaf) .leaf) (.node [56, 146, 292, 300, 448, 65031, 65097, 65327] (limbs64 [2305843009247510664, 4611686023058030592, 1104]) (.node [56, 146, 272, 292, 448, 65031, 65097] (limbs64 [4611686018427920512, 1, 62914560, 18014398509481984, 16640]) .leaf .leaf) .leaf)) (.node [56, 146, 292, 312, 442, 448, 65031, 65097] (limbs64 [2341871806249435284, 17592253169744]) (.node [56, 146, 292, 308, 448, 65031, 65097, 65103] (limbs64 [2305843010287435842, 9297681435068481796]) (.node [56, 146, 292, 308, 448, 500, 65031, 65097] (limbs64 [66, 4]) .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 380, 448, 65031, 65097] (limbs64 [266306, 4]) (.node [56, 146, 292, 316, 356, 448, 65031, 65097] (limbs64 [69810262082, 274877906944, 288230376151711744]) .leaf .leaf) .leaf))) (.node [56, 146, 292, 316, 448, 65031, 65097, 65175, 65481] 1153488852640600129 (.node [56, 146, 292, 316, 448, 65031, 65095, 65097] (limbs64 [2305843009213960258, 2269941823701252]) (.node [56, 146, 292, 316, 448, 484, 65031, 65097, 65145] (limbs64 [4535485469889, 69222400]) (.node [56, 146, 292, 316, 448, 466, 65031, 65097, 65103] (limbs64 [2305843009247248462, 16644]) .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65175, 65471] 528449 (.node [56, 146, 292, 316, 448, 65031, 65097, 65103, 65145] 1152983229729341454 .leaf .leaf) .leaf)) (.node [56, 146, 292, 316, 448, 65031, 65145, 65481] (limbs64 [17309824, 558479998976, 0, 2]) (.node [56, 146, 292, 316, 448, 65031, 65103, 65481] (limbs64 [4466765992846, 60197699844]) (.node [56, 146, 292, 316, 448, 65031, 65103, 65145] (limbs64 [1094246529, 9297699302199541760, 585608689050779875, 270400]) .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65097, 65103, 65175] (limbs64 [1152921643140046978, 15780800835371268, 576460786663292944, 1073745920]) .leaf .leaf))))) (.node [56, 146, 292, 448, 466, 65097, 65103, 65175] (limbs64 [12682136550709133440, 2251799881859116, 577235908068116480, 130]) (.node [56, 146, 292, 448, 452, 65031, 65097, 65145] (limbs64 [562949953425410, 17871358918916, 9147936747291648, 68719476736]) (.node [56, 146, 292, 402, 442, 448, 65031, 65097] (limbs64 [1032973452226, 17592186044672, 1024]) (.node [56, 146, 292, 356, 380, 448, 65031, 65097] (limbs64 [281474976714754, 256]) (.node [56, 146, 292, 316, 484, 65031, 65097, 65481] (limbs64 [69793484865, 1048832, 0, 262144]) (.node [56, 146, 292, 316, 466, 65031, 65097, 65481] (limbs64 [138530005122, 146366987889541120, 0, 33554432]) .leaf .leaf) .leaf) (.node [56, 146, 292, 380, 448, 65031, 65097] (limbs64 [270464, 279172874240, 1040]) (.node [56, 146, 292, 356, 448, 65031, 65097, 65175] (limbs64 [1170935903116595330, 68157444, 4327424]) .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 450, 65031, 65097, 65483] (limbs64 [1188950439065821185, 289357375571230736, 1100585369600]) (.node [56, 146, 292, 442, 448, 65031, 65097] (limbs64 [69793226882, 17867063951360, 71468259999744]) (.node [56, 146, 292, 420, 448, 65031, 65097, 65447] (limbs64 [36028797019226240, 330712481800, 78864]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 452, 470, 65031, 65097] (limbs64 [1074008130, 256]) (.node [56, 146, 292, 448, 452, 466, 65031, 65097] (limbs64 [17039426, 4683743612532424704, 288230376151711744]) .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 466, 65031, 65097, 65101] (limbs64 [528450, 1125904201826308, 4573968648374272, 549755813888]) (.node [56, 146, 292, 448, 464, 65031, 65097, 65103] (limbs64 [33554434, 73201361009770756, 4573968908550144]) (.node [56, 146, 292, 448, 464, 500, 65031, 65097] (limbs64 [1152921504606846978, 17592253497600]) (.node [56, 146, 292, 448, 464, 484, 65031, 65097] (limbs64 [18014399583227906, 4611686018427387904, 288230376151711760, 1]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 466, 484, 65031, 65097, 65175] (limbs64 [1153484454577045504, 2097408]) (.node [56, 146, 292, 448, 466, 470, 65031, 65097] (limbs64 [1152921504606851074, 274945015808]) .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 466, 65031, 65097, 65145, 65531] 524288 (.node [56, 146, 292, 448, 466, 65031, 65097, 65145, 65319] 562951060717568 (.node [56, 146, 292, 448, 466, 65031, 65097, 65103, 65175] (limbs64 [1153203134202687552, 4]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 466, 65031, 65103, 65145] (limbs64 [266370, 162164771697721344, 337842557276979456]) .leaf .leaf)))) (.node [56, 146, 292, 448, 500, 65031, 65097] (limbs64 [4224, 95701492081623040, 272629760]) (.node [56, 146, 292, 448, 484, 65031, 65047, 65097] (limbs64 [281474993754242, 17867063951380, 72602127171584]) (.node [56, 146, 292, 448, 470, 65031, 65097] (limbs64 [17047680, 4294967296, 268435456]) (.node [56, 146, 292, 448, 466, 65097, 65175, 65319] (limbs64 [1170944836665352321, 9368630991902474500, 288301861860017184, 2]) (.node [56, 146, 292, 448, 466, 65097, 65103, 65319] (limbs64 [329853488332865, 17871358918912, 1099557830916]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 484, 500, 65031, 65097] (limbs64 [4398046515264, 17592253153280]) (.node [56, 146, 292, 448, 480, 65031, 65097, 65513] (limbs64 [36028799166451778, 72198331593394176, 564051612532738]) .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65097, 65145, 65175] 1171507717882560515 (.node [56, 146, 292, 448, 484, 65031, 65097, 65113] (limbs64 [36028801314197506, 17867063951360, 9147954195596288, 68719476736]) (.node [56, 146, 292, 448, 484, 65031, 65097, 65103, 65519] 4096 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 484, 65097, 65103, 65175] (limbs64 [18295873486196801, 274877923588, 142970871349248]) (.node [56, 146, 292, 448, 484, 65031, 65103, 65145] (limbs64 [267457, 4612829785398198272, 292876946923146240]) .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65047, 65097, 65103] (limbs64 [21990249332738, 1125899973951748]) (.node [56, 146, 292, 448, 65031, 65041, 65097, 65145] (limbs64 [130, 1143496387854336, 17179869184]) (.node [56, 146, 292, 448, 65031, 65041, 65097] (limbs64 [17309824, 1125899906842624, 292733975779082240, 0, 16384]) (.node [56, 146, 292, 448, 65031, 65039, 65097, 65327] (limbs64 [36028797052518402, 73201090492891140]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65041, 65097, 65175] (limbs64 [1170935903116329090, 1143766970793988, 17179869184]) (.node [56, 146, 292, 448, 65031, 65041, 65097, 65145, 65175] 1076887744 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65095, 65097, 65175] (limbs64 [1171221844859027458, 274945015812]) (.node [56, 146, 292, 448, 65031, 65081, 65097, 65211] (limbs64 [1152921504623624322, 67142152, 1024]) (.node [56, 146, 292, 448, 65031, 65047, 65097, 65119] (limbs64 [1152921509975588866, 0, 2]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65095, 65097, 65239] 18020170945527810 .leaf .leaf))))))) (.node [56, 146, 356, 448, 65031, 65097, 65319] (limbs64 [17039490, 4294967296, 17452564480]) (.node [56, 146, 292, 448, 65097, 65159, 65447] (limbs64 [34078850, 9367487225064849408, 4573968371548160]) (.node [56, 146, 292, 448, 65031, 65101, 65481] (limbs64 [1152921504606851202, 1125899973951488, 272629776, 2251799813685248]) (.node [56, 146, 292, 448, 65031, 65097, 65171, 65211] (limbs64 [72066529717649538, 4611686018427388176, 65536]) (.node [56, 146, 292, 448, 65031, 65097, 65113, 65119] (limbs64 [1152921504606847234, 72057628397682976, 2]) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65113] (limbs64 [1170935903116607490, 4503878868402176]) (.node [56, 146, 292, 448, 65031, 65097, 65101, 65149] (limbs64 [4399138095170, 2199023321088]) (.node [56, 146, 292, 448, 65031, 65097, 65101, 65145] (limbs64 [1152921504606846978, 576478344557641984, 19327352832]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145, 65175] (limbs64 [5235766472899, 256]) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65119] (limbs64 [144453837659308104, 140737489404160, 532608]) .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65145, 65149] (limbs64 [17293826971512356866, 72057611217798148, 64]) (.node [56, 146, 292, 448, 65031, 65097, 65129, 65513] (limbs64 [18577348463427650, 1064960, 268435456]) (.node [56, 146, 292, 448, 65031, 65097, 65119] (limbs64 [8590229632, 67239968, 2305843009486323842, 2286992775709184]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65159, 65447] (limbs64 [1153484456707751938, 1143767038951424]) (.node [56, 146, 292, 448, 65031, 65097, 65149] (limbs64 [4611703885491609728, 4573968371565568, 281543696187408, 72057594038976768]) .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65483] (limbs64 [8796093288450, 73218678451077120, 70385924046848, 1152921504606846976]) (.node [56, 146, 292, 448, 65031, 65097, 65239] (limbs64 [22028416, 85899345920, 1040]) (.node [56, 146, 292, 448, 65031, 65097, 65211] (limbs64 [69793226882, 17867063951360, 1040, 1073741824]) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65239] 1158640339460816898 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65447] (limbs64 [17301570, 74309393985830912, 292804344523259904]) (.node [56, 146, 292, 448, 65031, 65097, 65327] (limbs64 [562949970722882, 74309393851613184, 292804344523259904]) .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65099, 65483] (limbs64 [571746063487106, 4684887658743202052, 292805461219017744, 1171221776156594176, 16644]) (.node [56, 146, 292, 448, 65031, 65099, 65481] (limbs64 [266242, 4686100965529485316, 288300745164324864, 16777216, 274877906944, 1024]) (.node [56, 146, 292, 448, 65031, 65097, 65513] (limbs64 [36028798110007298, 73184043700584448, 70385924046848, 1152921504606846976]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65101, 65145] (limbs64 [2287053997875329, 4692768687910830080, 2310347725805264912, 1153207454973591617, 17592186177568]) .leaf .leaf)))) (.node [56, 146, 292, 448, 65039, 65097, 65327] (limbs64 [562949953945730, 146366987889541120, 4573968371548160]) (.node [56, 146, 292, 448, 65031, 65129, 65481] (limbs64 [70202163202, 4683778796838453248, 4504699143192576, 16777216, 274877906944, 1024]) (.node [56, 146, 292, 448, 65031, 65103, 65175, 65481] (limbs64 [1171221844875804672, 67125252]) (.node [56, 146, 292, 448, 65031, 65103, 65145, 65175] (limbs64 [18859032820060290, 4697272330757538560, 140755213485072, 285942816440320]) (.node [56, 146, 292, 448, 65031, 65103, 65113] (limbs64 [4684887380526899329, 4901078587228045316, 292805461500035088, 286150083219713, 17592186060800]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65113, 65481] (limbs64 [4611686018427658368, 275012124672, 140737760985088, 36028797018963968]) (.node [56, 146, 292, 448, 65031, 65103, 65391, 65481] (limbs64 [1153212876261949454, 4]) .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65145, 65275, 65481] (limbs64 [23415337064071232, 4, 16]) (.node [56, 146, 292, 448, 65031, 65145, 65175, 65481] (limbs64 [2359899605040115842, 2251800631610368, 2233382993920]) (.node [56, 146, 292, 448, 65031, 65129, 65513] (limbs64 [2342153351019892866, 4684905246501126404, 292805461219016704, 18295873503236161, 16640]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65039, 65097, 65319] (limbs64 [2485986994325815362, 4611686018427387904, 288230376151711760, 4161]) (.node [56, 146, 292, 448, 65031, 65145, 65319, 65481] (limbs64 [1, 68173828, 4644337115725840]) .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65097, 65103, 65145, 65175] (limbs64 [13835902483483865218, 9381015891683246084, 2064, 64]) (.node [56, 146, 292, 448, 65081, 65103] (limbs64 [69878423874, 4611775362337079296, 70673]) (.node [56, 146, 292, 448, 65047, 65097, 65319] (limbs64 [1152925972480401537, 4973117759949897732, 292735092743274496, 4466783289344, 69206020]) (.node [56, 146, 292, 448, 65047, 65097, 65103] (limbs64 [2305843009248567424, 360287970189639680, 5200, 130]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65095, 65097, 65319] (limbs64 [262274, 4362076160, 17452564480]) (.node [56, 146, 292, 448, 65095, 65097, 65175] (limbs64 [36970624, 1143771265761280, 34896609280]) .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65097, 65145, 65175, 65319] (limbs64 [1369952114146812034, 4684887431055606020, 4576202031431696, 1]) (.node [56, 146, 292, 448, 65097, 65103, 65319, 65487] (limbs64 [1153009551436415118, 279241048320]) (.node [56, 146, 292, 448, 65097, 65103, 65145, 65319] (limbs64 [1171217378093039617, 1126179147874308, 17179869184]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65097, 65159, 65319] (limbs64 [17301570, 4611686110030987264, 288230376151711760, 4161]) .leaf .leaf))))) (.node [56, 146, 292, 480, 65031, 65097, 65513] (limbs64 [2305847477070729359, 4700667845196923140, 4328030727611416576, 18295873741844545, 249600]) (.node [56, 146, 292, 464, 484, 65031, 65097] (limbs64 [1171217447920083073, 17596481044480, 292804344523326480, 1170940369882316865, 17600910213380]) (.node [56, 146, 292, 448, 65103, 65175, 65481] (limbs64 [1152921504606851200, 4683743891638190080, 34359738368]) (.node [56, 146, 292, 448, 65103, 65145, 65175] (limbs64 [2305856274237497474, 9296767186787942400, 581107305627255824, 2306128884417953793, 4362076160]) (.node [56, 146, 292, 448, 65097, 65175, 65319, 65481] (limbs64 [18295873486192704, 274877906948, 4644354295595008]) (.node [56, 146, 292, 448, 65097, 65175, 65215, 65319] (limbs64 [17871358931073, 9007199254757632, 1099780063232]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65103, 65171] (limbs64 [580817034420482, 4616207502567015440, 4575068957184016]) (.node [56, 146, 292, 448, 65103, 65145, 65319] (limbs64 [18014399600267393, 4684887383731077120, 4575085335674880, 1152921505680855042, 68174084]) .leaf .leaf) .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65483] (limbs64 [571746264862850, 4684904980347358516, 293649886200267795, 1170935904207114240, 16644]) (.node [56, 146, 292, 450, 65031, 65097, 65481] (limbs64 [8796093337602, 4698609009672847364, 58546795210342400, 262144, 1125904201809920, 1024]) (.node [56, 146, 292, 448, 65103, 65319, 65481] (limbs64 [18014398509482048, 72057594105036800, 17448305664]) .leaf .leaf) .leaf) (.node [56, 146, 292, 452, 65031, 65097, 65481] (limbs64 [18014398509486210, 1125899973951488, 272629760, 0, 256]) (.node [56, 146, 292, 452, 466, 65031, 65097] (limbs64 [285964308324481, 4707405102695055368, 292804344527455248, 2306124553983623169, 17596548142344]) .leaf .leaf) .leaf))) (.node [56, 146, 292, 466, 65031, 65097, 65175, 65481] (limbs64 [290408508694656, 35734127902720, 2233382993920]) (.node [56, 146, 292, 466, 484, 65031, 65097, 65145] (limbs64 [4989058, 9297681430774546432, 586806074925907968, 266242]) (.node [56, 146, 292, 466, 484, 65031, 65097, 65103] (limbs64 [1152921504606846977, 73201361008738604, 289357392796254208, 65666]) (.node [56, 146, 292, 464, 65031, 65097, 65481] (limbs64 [36028797019234432, 274877906944, 9007216703045632, 0, 2097152]) .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 506, 65031, 65097, 65481] (limbs64 [16785472, 260, 82463372083200]) (.node [56, 146, 292, 466, 484, 65031, 65097, 65175] (limbs64 [17047681, 4683743616828456960, 292804344523259920, 18014538130002050]) .leaf .leaf) .leaf)) (.node [56, 146, 292, 466, 65031, 65145, 65481] (limbs64 [8935713546370, 35742852055040, 585470151126679552, 562949953421314]) (.node [56, 146, 292, 466, 65031, 65103, 65481] (limbs64 [188809360, 68787634176, 4683813985550674944]) (.node [56, 146, 292, 466, 65031, 65097, 65319, 65481] (limbs64 [262144, 1065216, 4644337119921152]) .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65031, 65097, 65481] (limbs64 [84863090703, 13835058055349272584, 288230376420147219, 251658240, 1125904201809920, 1024]) .leaf .leaf)))) (.node [56, 146, 316, 448, 466, 484, 65031, 65097] (limbs64 [1171221844859293826, 4, 1024, 562952117682178]) (.node [56, 146, 300, 448, 65031, 65097, 65327] (limbs64 [563499743314050, 146367022794670080, 4573970553110528, 2251808537870336]) (.node [56, 146, 292, 484, 65031, 65103, 65481] (limbs64 [1152921504607113281, 73201361008721920, 71485708369936, 266304]) (.node [56, 146, 292, 484, 65031, 65097, 65481, 65511] (limbs64 [290271070003266, 4611686018427387904]) (.node [56, 146, 292, 484, 65031, 65097, 65175, 65481] (limbs64 [1170940370956062720, 9223372036854792448, 4503599627370496]) .leaf .leaf) .leaf) (.node [56, 146, 300, 448, 65031, 65097, 65319] (limbs64 [146367537662394434, 4755803440431630336, 292734113218035712, 65, 140738033616896, 130]) (.node [56, 146, 292, 484, 65031, 65145, 65481] (limbs64 [319033474, 5980785537693253632, 1339531580165136]) .leaf .leaf) .leaf)) (.node [56, 146, 312, 484, 65031, 65097] (limbs64 [70129035156, 6053964159870369792, 5372903424]) (.node [56, 146, 308, 448, 65031, 65097, 65319] (limbs64 [1170935972926595201, 4684904975917137924, 288301861860081664, 1188950302699814912, 69206272]) (.node [56, 146, 308, 448, 484, 65031, 65097] (limbs64 [18295942205677696, 35184372088832, 2064, 0, 33280]) .leaf .leaf) .leaf) (.node [56, 146, 316, 446, 448, 65031, 65097, 65319] (limbs64 [8804819271681, 72075186223972352, 4195328]) (.node [56, 146, 316, 356, 448, 65031, 65097] (limbs64 [69810266240, 9295429630892703744, 0, 36591746972385280]) .leaf .leaf) .leaf))) (.node [56, 146, 316, 448, 65031, 65097, 65319, 65481] (limbs64 [1152925971372834816, 1125899906842624, 4644337384162304]) (.node [56, 146, 316, 448, 484, 65031, 65097, 65145] (limbs64 [4467844788352, 4297064448, 5476447515626700800, 139619999874]) (.node [56, 146, 316, 448, 484, 65031, 65097, 65103] (limbs64 [1312292929, 16644, 70368744177664, 57474]) (.node [56, 146, 316, 448, 466, 65031, 65097, 65319] (limbs64 [18300341342965890, 4683761479598473816, 292806578174689296, 33558592]) .leaf .leaf) .leaf) (.node [56, 146, 316, 448, 65031, 65097, 65145, 65319] (limbs64 [18300273713746049, 1161363519979784, 297378313171697664, 4161]) (.node [56, 146, 316, 448, 484, 65031, 65097, 65175] (limbs64 [4467856773250, 72057868984008968, 585608723406260224, 1073741953]) .leaf .leaf) .leaf)) (.node [56, 146, 316, 466, 484, 65031, 65097] (limbs64 [1171221845966856322, 136314884, 4575067887502336, 1170944767928836096, 8724185604]) (.node [56, 146, 316, 448, 65097, 65175, 65319] (limbs64 [1189522186202259586, 4684887388162392324, 581035855091663888, 1171503320926527554, 260]) (.node [56, 146, 316, 448, 65097, 65103, 65319] (limbs64 [16144903286821228686, 4611813016786190336, 17180328048, 3945131474161678]) .leaf .leaf) .leaf) (.node [56, 146, 316, 484, 65031, 65097, 65481] (limbs64 [1152921504607113344, 1125899906842628, 16, 137438953472]) .leaf .leaf)))))) (.node [56, 292, 466, 65097, 65159] (limbs64 [532610, 33280]) (.node [56, 186, 292, 448, 65031, 65097, 65175, 65481] (limbs64 [68719476738, 144115467248730112, 288232609534705664]) (.node [56, 150, 292, 448, 466, 65031, 65097] (limbs64 [285873045241856, 0, 4503599627370496, 1374406574080, 5200]) (.node [56, 146, 448, 484, 65031, 65097, 65319, 65517] (limbs64 [563088466124865, 279239983104, 66576]) (.node [56, 146, 420, 448, 65031, 65097, 65447] (limbs64 [34078868, 144115196665790464, 4573968371548160]) (.node [56, 146, 420, 448, 65031, 65097, 65319] (limbs64 [17039444, 9223372672509935616, 288230376151711760, 4161]) (.node [56, 146, 402, 484, 65031, 65097] (limbs64 [1094461455, 4377821184, 4030727408]) .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65031, 65097, 65145, 65319] (limbs64 [1170935903116329043, 4611691241174728704, 4503599895938064, 4096]) (.node [56, 146, 448, 466, 484, 65031, 65097, 65319] (limbs64 [18014398509748289, 1125899906859008, 292804344523259920]) .leaf .leaf) .leaf)) (.node [56, 146, 466, 484, 65031, 65097, 65319] (limbs64 [18014468319744129, 1143771332870144, 292735092470579200, 36033264858959937, 4296016132]) (.node [56, 146, 448, 484, 65097, 65175, 65319] (limbs64 [8071013552380711042, 17871426027521, 292736175072304128, 4399126286337]) (.node [56, 146, 448, 484, 65097, 65103, 65319] (limbs64 [17039361, 73183498239737856]) .leaf .leaf) .leaf) (.node [56, 150, 186, 292, 448, 65031, 65097] (limbs64 [285942816972930, 9367487499875647496, 5769181491678479376, 1171221844876066817, 67108868]) (.node [56, 146, 484, 65031, 65097, 65319, 65481] (limbs64 [18014398509482048, 72057594038976512, 1040, 262144]) .leaf .leaf) .leaf))) (.node [56, 186, 292, 448, 466, 65031, 65097, 65499] (limbs64 [4537633214529, 4611686018427387904, 70559064981504]) (.node [56, 186, 292, 448, 466, 484, 65031, 65097] (limbs64 [68753563714, 1048576, 576460786663161856, 129]) (.node [56, 186, 292, 402, 448, 65031, 65097] (limbs64 [139620520000, 0, 0, 1152928101676613632, 17867063951364]) (.node [56, 186, 210, 292, 448, 65031, 65097] (limbs64 [137439486082, 0, 0, 285873023230080]) .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 466, 65031, 65097, 65319] (limbs64 [18014398526525506, 4684869512439267584, 576460769760247824]) (.node [56, 186, 292, 448, 466, 65031, 65097, 65103] (limbs64 [33562754, 4611879532473876480, 3180667271190167584, 64]) .leaf .leaf) .leaf)) (.node [56, 186, 292, 448, 65031, 65097, 65171] (limbs64 [2342434760548159552, 71468255805448, 1090785345, 4612811988128497664, 4611687135118885888, 16]) (.node [56, 186, 292, 448, 65031, 65097, 65103, 65175] (limbs64 [1171226313772507137, 17871427092484, 297378347527242752, 266241]) (.node [56, 186, 292, 448, 484, 65031, 65097, 65175] (limbs64 [1170944838812831810, 13835058334523195652, 585540553689595925, 270337]) .leaf .leaf) .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65175, 65463] (limbs64 [4611686158013825217, 17867063952400, 16]) .leaf .leaf)))) (.node [56, 292, 448, 466, 65031, 65097, 65145, 65175] (limbs64 [2324433551866474689, 2097664, 845541622417600]) (.node [56, 292, 316, 448, 466, 65031, 65097, 65175] (limbs64 [1171217447903301697, 4755801206504292360, 297237593131581440, 1073745985]) (.node [56, 186, 292, 466, 484, 65031, 65097] (limbs64 [2305847477087510657, 9369757166686175236, 1099511693344, 1170944767928836161, 136315400]) (.node [56, 186, 292, 448, 65097, 65175, 65319] (limbs64 [1171507787692511361, 4684887383799251204, 292805461487453200, 2324143351630663745, 1065220]) (.node [56, 186, 292, 448, 65097, 65103, 65175] (limbs64 [36591749153427585, 9296573397931655172, 297237609766324256, 2306414755260141698, 4363141124]) .leaf .leaf) .leaf) (.node [56, 210, 292, 448, 65031, 65097, 65175] (limbs64 [17043520, 1143771265761280, 0, 65]) (.node [56, 186, 292, 466, 65031, 65097, 65481] (limbs64 [8796093554816, 0, 0, 524290, 32768]) .leaf .leaf) .leaf)) (.node [56, 292, 448, 450, 65097, 65175] (limbs64 [4847008037002809421, 4626394241374945540, 58549063452330051]) (.node [56, 292, 420, 466, 65031, 65097] (limbs64 [58551360299860, 361649668096, 5452608512]) (.node [56, 292, 402, 442, 448, 65031, 65097] (limbs64 [532544, 73183498239737856, 17448304640]) .leaf .leaf) .leaf) (.node [56, 292, 448, 466, 65031, 65097, 65103, 65175] (limbs64 [18018797629734913, 18014948265558080, 292746087591117824, 1]) (.node [56, 292, 448, 466, 484, 65031, 65097, 65175] (limbs64 [1170935903116595265, 4297064448, 272695312, 4226]) .leaf .leaf) .leaf))) (.node [56, 292, 448, 65103, 65171] (limbs64 [4684029764729585729, 68224016]) (.node [56, 292, 448, 65031, 65097, 65171, 65211] (limbs64 [72629344446451776, 288301844411711748, 4503600717889600, 17867064217600]) (.node [56, 292, 448, 466, 65097, 65175, 65319] (limbs64 [18018797646778433, 17871358935296, 288301879304192032, 1152925972463620161, 67125760]) (.node [56, 292, 448, 466, 65097, 65103, 65175] (limbs64 [17039361, 2286984185774080, 72059793061183488, 11827937280]) .leaf .leaf) .leaf) (.node [56, 292, 448, 65099, 65175] (limbs64 [1171221915760070721, 68190724]) (.node [56, 292, 448, 65097, 65099, 65175] (limbs64 [36591886559350849, 6755403804197120, 5982460215101440]) .leaf .leaf) .leaf)) (.node [56, 292, 466, 65031, 65097, 65159] (limbs64 [270465, 2292846883263748, 133152]) (.node [56, 292, 466, 484, 65031, 65097, 65175] (limbs64 [18014468319744065, 73201365370798080, 4575067883175936, 18304808108949569, 274945016328]) (.node [56, 292, 450, 65097, 65175] (limbs64 [15225883229434729293, 886080052]) .leaf .leaf) .leaf) (.node [56, 292, 466, 65031, 65097, 65175, 65481] (limbs64 [4097, 144115188076904448, 1056, 8933531975680]) .leaf .leaf))))) (.node [146, 292, 312, 442, 448, 65031, 65097] (limbs64 [1152925971372843136, 4683743887343222788]) (.node [146, 186, 292, 316, 448, 65031, 65097, 65481] (limbs64 [68720001024, 279172874240, 576460769483294752]) (.node [120, 146, 186, 292, 448, 65031, 65097] (limbs64 [532610, 520, 131072, 285873023221760]) (.node [60, 146, 186, 292, 448, 65031, 65097] (limbs64 [1153202979584090242, 9223407770983743748, 292733993231647760, 1171221844876066817, 67108868]) (.node [56, 420, 466, 65031, 65097] (limbs64 [4611686018432714004, 81]) (.node [56, 402, 484, 65031, 65097] (limbs64 [1153207377630068801, 4]) .leaf .leaf) .leaf) (.node [64, 146, 186, 292, 316, 448, 65031, 65097] (limbs64 [2306414757424402560, 142970871349256, 1073741824]) (.node [60, 146, 292, 448, 65031, 65097, 65145] (limbs64 [0, 0, 1116691563520, 1090523201, 67108864]) .leaf .leaf) .leaf)) (.node [146, 186, 292, 316, 448, 484, 65031, 65097] (limbs64 [1171221776173637760, 73201365370798080, 581036937146598416, 524353]) (.node [146, 186, 292, 312, 448, 65031, 65097] (limbs64 [1152921504640934016, 4, 0, 413417462562816, 260]) (.node [120, 146, 292, 316, 448, 65031, 65097] (limbs64 [69810262080, 0, 21206401024, 4160]) .leaf .leaf) .leaf) (.node [146, 186, 292, 316, 448, 65031, 65097, 65343] (limbs64 [9367487364533846016, 17867063951392, 16777232]) (.node [146, 186, 292, 316, 448, 65031, 65097, 65103] (limbs64 [1409068201270583426, 4612829789694197760, 4644577910798352, 290944]) .leaf .leaf) .leaf))) (.node [146, 186, 292, 448, 65031, 65103, 65145] (limbs64 [1189517720526528512, 9223372041216851972, 292735109650581536, 1153493252834599041]) (.node [146, 186, 292, 448, 65031, 65097, 65103, 65145] (limbs64 [8935696240768, 67108864, 545327104]) (.node [146, 186, 292, 448, 65031, 65081, 65097] (limbs64 [2342443622072320000, 0, 0, 18295947574378496, 1213860837064704]) (.node [146, 186, 292, 448, 484, 65031, 65097, 65145] (limbs64 [8935679459456, 76, 9098458728366080, 16777346]) .leaf .leaf) .leaf) (.node [146, 186, 292, 448, 65031, 65097, 65145, 65529] (limbs64 [4537649992448, 13835058055282163712, 17184064532]) (.node [146, 186, 292, 448, 65031, 65097, 65145, 65319] (limbs64 [1152921504623890498, 4684869512439283712, 72602131496976]) .leaf .leaf) .leaf)) (.node [146, 186, 316, 448, 65031, 65097, 65319] (limbs64 [1171221914686066818, 4684887383799251204, 292805461487453200, 1171503320926527553, 1081604]) (.node [146, 186, 316, 448, 484, 65031, 65097] (limbs64 [1189231778783559810, 9369756896170344960, 288301861587451936, 1152930438139088961, 136315400]) (.node [146, 186, 292, 448, 65031, 65145, 65481] (limbs64 [571883485405184, 0, 576460752303423488, 2305843009213694080]) .leaf .leaf) .leaf) (.node [146, 292, 300, 448, 65031, 65145] (limbs64 [9368903538716999680, 578749969947770880, 36591884420057168]) .leaf .leaf)))) (.node [146, 312, 484, 65031, 65097] (limbs64 [1152921574400331776, 4]) (.node [146, 292, 316, 448, 65031, 65145, 65481] (limbs64 [281543696187392, 9367487508465582080, 0, 0, 512]) (.node [146, 292, 316, 448, 65031, 65097, 65103, 65145] (limbs64 [21959514966462528, 3853539885568, 65536]) (.node [146, 292, 316, 448, 484, 65031, 65097, 65145] (limbs64 [2323857407739953152, 68173828, 85569492431667200, 18018866349744129]) (.node [146, 292, 316, 448, 466, 65031, 65097, 65145] (limbs64 [4398046511104, 8658092552, 580964352467664896, 1090781184]) .leaf .leaf) .leaf) (.node [146, 292, 316, 448, 65031, 65103, 65145] (limbs64 [1171221845932769344, 9297699302133481476, 1116695771155, 1153493251744071680, 4]) (.node [146, 292, 316, 448, 65031, 65097, 65145, 65175] (limbs64 [2324191729255715584, 13982603719704855044, 4647635654804480, 262210]) .leaf .leaf) .leaf)) (.node [146, 292, 448, 65039, 65145] 2341871945853173760 (.node [146, 292, 448, 65031, 65081, 65097, 65211] (limbs64 [8934605717504, 68157716, 0, 1]) (.node [146, 292, 448, 65031, 65039, 65145] (limbs64 [1189517789229481984, 35463622574080]) .leaf .leaf) .leaf) (.node [146, 300, 448, 65031, 65145] (limbs64 [2344158930038981128, 545392672]) (.node [146, 292, 448, 65081, 65103] 5856108880782950400 .leaf .leaf) .leaf))) (.node [146, 316, 480, 65031, 65097] (limbs64 [1171222823293481935, 68407100]) (.node [146, 316, 448, 65031, 65097, 65129] (limbs64 [1153207447440588802, 74837717913305092, 4504716323062144]) (.node [146, 316, 448, 484, 65031, 65097, 65145] (limbs64 [1152925902653358080, 4, 0, 2341880739769614400]) (.node [146, 316, 448, 480, 65031, 65097] (limbs64 [1175167375799022095, 13844083156028770364, 5075603435291667]) .leaf .leaf) .leaf) (.node [146, 316, 448, 65031, 65129] (limbs64 [1171221845950079106, 68174344]) (.node [146, 316, 448, 65031, 65097, 65145, 65319] (limbs64 [18300341342961665, 4684887113149202688, 4573968375743488, 1189513251596271682, 68174084]) .leaf .leaf) .leaf)) (.node [186, 292, 448, 466, 65031, 65097, 65145] (limbs64 [0, 0, 34904997920, 2181038080]) (.node [186, 292, 316, 448, 65031, 65097, 65175] (limbs64 [1171221845949812801, 4684887383799251204, 292805461487518736, 1171507718989815937, 260]) (.node [186, 292, 316, 448, 466, 65031, 65097] (limbs64 [2324140394561929282, 9296555530866655492, 675680681862430752, 4400227811330]) .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65097, 65145, 65175] (limbs64 [1369952125035229187, 13981445946980961288, 3472278646147526688, 857622290903171]) .leaf .leaf))))))))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (localTest 6 bank6 (fun i ws => localCut i 6 ws))=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  localSafe _ _ _ safe6 _ (fun i ws h => localCut_ok i 6 ws h) audit7
def bank8 : Cache := (.node [56, 146, 292, 448, 466, 65031, 65097, 65243] (limbs64 [18300340269228161, 4363157504, 17184130048, 1074008128, 1143771265761280, 0, 69810257984]) (.node [56, 146, 150, 292, 448, 65031, 65097] (limbs64 [285941743231106, 1143771333935104, 288301861860016128, 281474993754177]) (.node [16, 56, 146, 292, 448, 65025, 65031, 65097] (limbs64 [33554432, 549756895752, 70369281048576, 1090523136, 256]) (.node [4, 56, 146, 292, 448, 466, 65031, 65097] (limbs64 [1189236244459294785, 9223372041217917188, 4573985824112640, 285942833479680, 72075461102944516]) (.node [4, 16, 56, 146, 292, 448, 65031, 65097] (limbs64 [1189240643579809921, 9369756896171409668, 292875830500066320, 1171221845949812801]) (.node [2, 56, 292, 448, 65097, 65175] (limbs64 [2342157749066141761, 4686030875892138504]) (.node [2, 56, 146, 292, 448, 65031, 65097, 65481] (limbs64 [1152925902670135296, 144115192437964800, 297239774429773824, 18018796572770305, 4611686018428436480, 4194304]) (.node [2, 56, 64, 146, 292, 448, 65031, 65097] (limbs64 [1224983496758398976, 288248243349897216, 18014415693546497, 68786589762]) .leaf .leaf) .leaf) (.node [4, 8, 56, 146, 292, 448, 65031, 65097] (limbs64 [1, 9224497936762667012, 34359743504, 285941742698816]) .leaf .leaf)) (.node [4, 56, 128, 146, 292, 448, 65031, 65097] (limbs64 [4096, 873496580, 9007199258935312, 285941742698560]) (.node [4, 56, 64, 146, 292, 448, 65031, 65097] (limbs64 [4096, 4612811918334246916, 1099511628800, 266304]) .leaf .leaf) (.node [4, 56, 146, 186, 292, 448, 65031, 65097] (limbs64 [2323857408830738561, 4684887388162376196, 292805461755889680, 1153207447440068609, 4684887383799251200, 1040]) .leaf .leaf))) (.node [8, 146, 292, 448, 65031, 65145] (limbs64 [2341871806232657920, 8724152840]) (.node [4, 56, 146, 448, 65097, 65319] (limbs64 [1171221845949812801, 16644]) (.node [4, 56, 146, 292, 448, 65031, 65097, 65481] (limbs64 [2305847407276982272, 1048580, 17179869200, 4467839991809, 17592186044420, 16]) (.node [4, 56, 146, 292, 448, 65031, 65097, 65145] (limbs64 [1189236244459294785, 4611686027017339140, 292804361975825424, 4467856773185, 4362092800]) .leaf .leaf) .leaf) (.node [8, 56, 146, 292, 448, 65031, 65097, 65319] (limbs64 [281474976972801, 144115471544778756, 576460752303423488, 1170935903116328961, 4]) .leaf .leaf)) (.node [16, 56, 146, 256, 292, 448, 65031, 65097] (limbs64 [2, 5497560269320, 1055531162667008, 285873039998977]) (.node [16, 56, 64, 146, 292, 448, 65031, 65097] (limbs64 [2, 8726282248, 576460752840425504]) .leaf .leaf) (.node [16, 56, 146, 292, 448, 484, 65031, 65097] (limbs64 [2342443691899625602, 1143771333952004, 34896609312, 36596213738639489, 2286984322105600]) .leaf .leaf)))) (.node [56, 64, 146, 186, 292, 448, 65031, 65097] (limbs64 [8798274584578, 144132784558964736, 140737488355360]) (.node [32, 56, 64, 146, 292, 448, 65031, 65097] (limbs64 [1152956690052710401, 1144041982935040, 2305844108993822722, 68853698624, 131072]) (.node [16, 56, 146, 292, 448, 65031, 65097, 65481] (limbs64 [1152930300699877376, 558482063364, 9007199523176480, 1073741826, 512, 32]) (.node [16, 56, 146, 292, 448, 65031, 65097, 65319] (limbs64 [18300342416707650, 4684904980348420096, 292875829963195424, 1171221844876070978, 4612829794055241988, 1056]) (.node [16, 56, 146, 292, 448, 65031, 65097, 65103] (limbs64 [2342443691899625602, 35734127919620, 292806578183077888, 2342157817785356353, 18150531792904]) .leaf .leaf) .leaf) (.node [16, 186, 292, 448, 65031, 65097] (limbs64 [2342443691899625602, 33288]) .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65097] (limbs64 [1189522186201993281, 4684905250863202564]) (.node [32, 56, 146, 292, 448, 65031, 65097, 65481] (limbs64 [1152925902653362176, 9223372316161900544, 288371113644261376, 18018796572770305, 4611686018428436480, 4194304]) .leaf .leaf) (.node [56, 60, 146, 292, 448, 65031, 65097] (limbs64 [2341871876042920066, 73201365371846656, 288301861587386368, 281474993754177]) .leaf .leaf))) (.node [56, 64, 146, 292, 65031, 65481] 0 (.node [56, 64, 146, 292, 448, 65031, 65097, 65175] (limbs64 [270336, 0, 288230376155973632]) (.node [56, 64, 146, 292, 316, 448, 65031, 65097] (limbs64 [69827297280, 0, 268435456, 1]) .leaf .leaf) (.node [56, 64, 146, 292, 448, 65031, 65097, 65319] (limbs64 [262145, 144132780329009408, 1099511627792, 4467839729664]) .leaf .leaf)) (.node [56, 128, 146, 292, 448, 65031, 65097, 65319] (limbs64 [70867230721, 1125904201809920, 576460786663227392, 1170935903116328961, 4]) (.node [56, 120, 146, 292, 448, 65031, 65097] (limbs64 [2341871806232662146, 1065220, 1099511627776, 65]) .leaf .leaf) (.node [56, 128, 292, 466, 65031, 65097] (limbs64 [34087040, 558345748480]) .leaf .leaf))))) (.node [56, 146, 292, 316, 448, 65031, 65097, 65145] (limbs64 [18300342433751170, 35734127936000, 288301879308452896, 2342162147129696385, 144115192438996992, 142971416741888, 266240]) (.node [56, 146, 292, 300, 448, 65031, 65097] (limbs64 [36319207708958850, 32768, 4573968371550224, 69793218560]) (.node [56, 146, 186, 292, 448, 65031, 65097, 65319] (limbs64 [2324143350573441154, 4686013558583984388, 4504716587369488, 1171217446829559873, 4684887104559268100, 292806560730645520, 270400]) (.node [56, 146, 186, 292, 448, 65025, 65031, 65097] (limbs64 [8797183549570, 35184372088832, 1040, 128, 279173922816, 65536]) (.node [56, 146, 186, 292, 448, 484, 65031, 65097] (limbs64 [1171221847040336002, 2286984187871236, 1116968386560, 2342443622089359360, 4611686022789464064, 142953959916560, 8933532508225]) (.node [56, 146, 186, 256, 292, 448, 65031, 65097] (limbs64 [285873023754370, 2097152, 8389648, 0, 73183498239738112]) .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65103] (limbs64 [2341871807340224642, 4758071148258787328, 1116964193296, 17043520, 35742853120260, 585609806279147520, 70900514816]) .leaf .leaf)) (.node [56, 146, 210, 292, 448, 65031, 65097] (limbs64 [69810528386, 4294967296, 4259840, 65]) (.node [56, 146, 186, 292, 448, 65031, 65097, 65481] (limbs64 [562949986984066, 9223372586610606080, 4194304, 0, 4362076160, 131072, 8192]) .leaf .leaf) (.node [56, 146, 256, 484, 65031, 65097] (limbs64 [266240, 279172874500]) .leaf .leaf))) (.node [56, 146, 292, 316, 448, 466, 65031, 65097] (limbs64 [2324143351647445122, 9223407221295038728, 288232609534705696, 2342157679255879746, 73183493945835520, 288232610079965184, 69793226881]) (.node [56, 146, 292, 316, 438, 448, 65031, 65097] (limbs64 [571815856709760, 0, 17448304640, 8933532241920, 0, 4503599627370496]) (.node [56, 146, 292, 312, 448, 65031, 65097] (limbs64 [1090785410, 73183502668922880, 292733992963212304]) (.node [56, 146, 292, 308, 448, 65031, 65097] (limbs64 [1189240574860337282, 4755801215227428864, 288232609807336480, 2181562369]) .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 446, 448, 65031, 65097] (limbs64 [69827305600, 145241087982698496, 268435456, 0, 16384]) .leaf .leaf)) (.node [56, 146, 292, 316, 448, 65031, 65087, 65097] (limbs64 [69810266240, 9296555530799546368, 292733975779082240, 65, 279172874240]) (.node [56, 146, 292, 316, 448, 484, 65031, 65097] (limbs64 [1171221845949812866, 9367487224998805764, 292804344523259904, 18581816319410241, 4684887383799234564, 288231510559948800, 281614563151937]) .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65103] (limbs64 [4467856773250, 4611686576773136384, 292735092743275536, 1189240642506068033, 4363141120, 70368744310784, 1091051520]) .leaf .leaf)))) (.node [56, 146, 292, 448, 452, 65031, 65097] (limbs64 [4467856773250, 4684869791613190144, 288231493115905024, 281614563151873]) (.node [56, 146, 292, 402, 448, 65031, 65097] (limbs64 [2181304450, 1143771265761280, 292733992958951424, 285942816440320]) (.node [56, 146, 292, 316, 448, 65031, 65097, 65481] (limbs64 [17047680, 1064960, 1099511693312, 571746046447616, 0, 1116691496960, 8796093022208]) (.node [56, 146, 292, 316, 448, 65031, 65097, 65343] (limbs64 [1090785408, 73183493944770560, 292733975779082272]) (.node [56, 146, 292, 316, 448, 65031, 65097, 65175] (limbs64 [1171221845950079106, 9225659304510521864, 292805461487454240, 18018866383032385, 9369739299690397956, 297380512194887680, 17043457]) .leaf .leaf) .leaf) (.node [56, 146, 292, 356, 448, 65031, 65097] (limbs64 [17043586, 4683743612532424704, 9149053434593280]) .leaf .leaf)) (.node [56, 146, 292, 438, 448, 65031, 65097, 65175] (limbs64 [2164531328, 4683743612465315840, 292733975779083280, 1152921504606846976, 17596481011968]) (.node [56, 146, 292, 420, 448, 65031, 65097] (limbs64 [36596215919681666, 9223372036854775808, 288230376160165888, 285873023221761]) .leaf .leaf) (.node [56, 146, 292, 448, 450, 65031, 65097] (limbs64 [2305847477070467202, 9297681989188452864, 288231492847469584, 18295874576977985, 67108868]) .leaf .leaf))) (.node [56, 146, 292, 448, 466, 506, 65031, 65097] (limbs64 [285942833488001, 4684887104694517768, 4573968371614720, 1171217379183824960, 4683743891706347524, 1024]) (.node [56, 146, 292, 448, 466, 484, 65031, 65097] (limbs64 [1171221915726254210, 260, 4503599627370496, 1152921504606846976, 32772, 288230376697037824, 8321]) (.node [56, 146, 292, 448, 464, 65031, 65097] (limbs64 [18023333149024386, 4755836674345271808, 585609805738017824, 4466766520320]) .leaf .leaf) (.node [56, 146, 292, 448, 466, 504, 65031, 65097] (limbs64 [18300341342969985, 9367487224930631680, 288231493115905040, 1171221845932769280, 4684905246500061440, 1116964193296]) .leaf .leaf)) (.node [56, 146, 292, 448, 466, 65031, 65097, 65145] (limbs64 [2324429155951190146, 0, 141871896725504, 2342443621032132608, 9295429630892703744, 4575067883178016]) (.node [56, 146, 292, 448, 466, 65031, 65097, 65103] (limbs64 [4468947030146, 0, 1116964127760, 2342439222969106432, 144150372447944704, 71468264326160, 266305]) .leaf .leaf) (.node [56, 146, 292, 448, 466, 65031, 65097, 65175] (limbs64 [1171507720047042690, 9367487225066979328, 71485712629760, 2305847478144204800, 9367522409302753800, 292734010679953424, 285873023754370]) .leaf .leaf)))))) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65215] (limbs64 [33824896, 1144050438635520, 288230376155906048]) (.node [56, 146, 292, 448, 65031, 65097, 65099] (limbs64 [36591884428382338, 4684904980212122112, 292805444303389712, 1153202979583823937, 67125508]) (.node [56, 146, 292, 448, 484, 65031, 65097, 65511] (limbs64 [1171221845950075010, 146366987957731328, 9149053975658496, 18300341325926464, 1126458252607744, 2080]) (.node [56, 146, 292, 448, 484, 65031, 65097, 65145] (limbs64 [285942816706690, 0, 1117236757504, 571815840190528, 4683761208946327552, 292734010675693600, 65]) (.node [56, 146, 292, 448, 480, 65031, 65097] (limbs64 [18300341343228034, 2286992777805828, 292804361975826464, 1152925972463620097, 67108868]) (.node [56, 146, 292, 448, 466, 65031, 65097, 65499] (limbs64 [285942816706689, 68174336, 17179935760, 68719480896, 4683761204652425476, 1040]) (.node [56, 146, 292, 448, 466, 65031, 65097, 65319] (limbs64 [285942833483905, 4683744162221129988, 288230376155972624, 1171221845932769281, 4684887388160262144, 4575085335674896, 290271086510080]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 484, 65031, 65097, 65103] (limbs64 [4467856511041, 0, 292805444307582976, 1170940370972835840, 260, 585467951562425360, 2]) .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65097, 65389] (limbs64 [1171221777230598274, 35742852087808, 4575067883175968, 69809995776, 73201361008721920, 0, 69810257920]) (.node [56, 146, 292, 448, 484, 65031, 65097, 65175] (limbs64 [18300341342965890, 33280, 4575085335741440, 4467856773184, 4686030596651106816, 142936515872800, 4466766249984]) .leaf .leaf) (.node [56, 146, 292, 448, 484, 65031, 65097, 65479] (limbs64 [1171221777230598274, 35184372088832, 585610888346664960, 1171217447903035392, 73201361008738564, 292805461487386624, 1]) .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65047, 65097] (limbs64 [571747154010242, 4755836674477392384, 576461869267551264, 532610]) (.node [56, 146, 292, 448, 65025, 65103] (limbs64 [65, 17867063968000]) (.node [56, 146, 292, 448, 504, 65031, 65097, 65145] (limbs64 [1090789505, 73201365437906944, 292804361707389968, 18300341326188609, 0, 0, 64]) (.node [56, 146, 292, 448, 484, 65031, 65097, 65517] (limbs64 [1171221777247375490, 17875788136448, 141836999983136, 69793218560, 4683743612601647360, 2080]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65039, 65097] (limbs64 [528514, 9368648309209563648, 292804344531780624, 1]) .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65087, 65097, 65175] (limbs64 [17047680, 4684887104558202880, 2080, 266304, 0, 140771848093696]) (.node [56, 146, 292, 448, 65031, 65081, 65097] (limbs64 [1090785410, 146384854953492480, 71485708369920, 18014398509481984]) .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65095, 65097] (limbs64 [4226, 4684869512440332288, 133136]) .leaf .leaf)))) (.node [56, 146, 292, 448, 65031, 65097, 65129] (limbs64 [2306406028977639554, 4684904696878498312, 292805461483258896, 1153202979583823873, 68157444]) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65391] (limbs64 [2341871807323705474, 9223372045578928128, 292805461487454224, 18300341342965761, 4686030596787404800]) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65175] (limbs64 [17043586, 4684887104558236160, 292805461487453200, 1171221845949812800, 9223372041283961092, 1117236756512, 285942833479744]) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145] (limbs64 [4226, 4611686018427387904, 292876929743257616, 1189517718379040768, 33284]) (.node [56, 146, 292, 448, 65031, 65097, 65101] (limbs64 [17043586, 4684887108921344260, 17448371216, 281544786710658]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65389] (limbs64 [36028797036269698, 35742852055040, 292805444307649536, 285942833483776, 0, 292805461487386624, 69810262081]) .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65487] (limbs64 [562949953949826, 9295464815264792576, 297379429858935840, 1189517718362259457, 33284]) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65479] (limbs64 [36028797036007554, 4756927656165900288, 585610905522339856, 1171221844876070912, 16644]) .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65113] (limbs64 [1188959098826399874, 9368648592677437448, 585610922702144512, 1090519040]) .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65145, 65319] (limbs64 [562951044206721, 4684869512372158724, 288230393604277264, 18300341342965825, 4612847102774476800, 297378312894808080, 17043521]) (.node [56, 146, 292, 448, 65031, 65097, 65145, 65243] (limbs64 [1090789505, 17871428157440, 71485708370944, 4467856511041, 4611686018427387904, 581035837366468608, 69810262082]) (.node [56, 146, 292, 448, 65031, 65097, 65145, 65175] (limbs64 [2341871877116928130, 9223372036856905728, 292876929743259680, 2342157818859356225, 4611686027151540484, 545259536, 266240]) .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65145, 65275] (limbs64 [2341871876042924161, 4684887383865294848, 292805461487453184, 285873023225921, 4683743612533473540]) .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65159] (limbs64 [528514, 9225659304508424192, 292735092470711328]) (.node [56, 146, 292, 448, 65031, 65097, 65145, 65529] (limbs64 [17043585, 4684887108920279040, 292804361707389984, 285942833483840, 4294967296]) .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65171] (limbs64 [36591746972651650, 1143771265761280, 4259840, 1171217379166781440, 4]) .leaf .leaf))))) (.node [56, 146, 292, 480, 65031, 65097] (limbs64 [2342157749066403970, 4684887383799267844, 66576]) (.node [56, 146, 292, 448, 65039, 65097] (limbs64 [562949953953922, 136314880]) (.node [56, 146, 292, 448, 65031, 65103, 65145] (limbs64 [266370, 73218957556842496, 576603706540229648, 266242]) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65481] (limbs64 [64, 17592186044672, 70369012613120, 68719480897, 274877906944, 16, 66]) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65481] (limbs64 [4224, 4685995412279017472, 17448304640, 36028797018964032, 0, 545259520, 69793218560]) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65463] (limbs64 [266368, 4683743612465316352, 292733975779083280]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65099] (limbs64 [2342162215832129666, 4684887383799251460, 66576]) .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65129] (limbs64 [1189517719436267650, 4684887383799251464, 66576]) (.node [56, 146, 292, 448, 65031, 65103, 65481] (limbs64 [281474976710657, 4611686293373468672, 1040]) .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65145, 65481] (limbs64 [8322, 9367487225066946560, 2048, 524288]) .leaf .leaf))) (.node [56, 146, 292, 448, 65097, 65175, 65319] (limbs64 [2324143420349878402, 4684887383799251204, 292875847679935504, 18300340269486145]) (.node [56, 146, 292, 448, 65097, 65103, 65319] (limbs64 [68719480897, 4683743616828457220, 288230376424408080, 18300271549485056]) (.node [56, 146, 292, 448, 65097, 65103, 65175] (limbs64 [8796093288578, 73201365371863296, 276956192, 281543696711810, 16644]) .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65159] (limbs64 [2305843009214226562, 136314880]) .leaf .leaf)) (.node [56, 146, 292, 466, 484, 65031, 65097] (limbs64 [4467857035394, 73183493944770560, 2216471560192, 36596214812643328, 520]) (.node [56, 146, 292, 450, 65031, 65097] (limbs64 [2342162215832129666, 4684887383799251460, 66576]) .leaf .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65481] (limbs64 [532610, 8, 545261568, 562949953421312]) .leaf .leaf)))) (.node [56, 292, 402, 448, 65031, 65097] (limbs64 [18014398509482049, 17867063968000]) (.node [56, 146, 420, 448, 65031, 65097] (limbs64 [532610, 136314888]) (.node [56, 146, 316, 448, 484, 65031, 65097] (limbs64 [1171221845949812866, 73183493944803328, 292804361707323408, 36596145052975104, 520]) (.node [56, 146, 300, 448, 65031, 65097] (limbs64 [8796093554818, 2129920]) (.node [56, 146, 292, 484, 65031, 65097, 65481] (limbs64 [4398046515265, 73183768823726080, 17179869184]) .leaf .leaf) .leaf) (.node [56, 146, 316, 448, 65031, 65097, 65319] (limbs64 [1171221847023554690, 4684887383799251464, 292804379424130064, 18581816319938625]) .leaf .leaf)) (.node [56, 186, 292, 448, 466, 65031, 65097] (limbs64 [2305851944927240322, 144150372582162440, 2199023388704, 8935679467650]) (.node [56, 146, 448, 484, 65031, 65097, 65319] (limbs64 [4398063554625, 1125904269983744, 292805461483257856, 18018797646774272]) .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65175] (limbs64 [2342443691899621505, 9368631271142490628, 292806578183078928, 18300411153227842]) .leaf .leaf))) (.node [146, 186, 292, 448, 65031, 65097, 65145] (limbs64 [2342443691899625472, 144115196800008200, 585470184949549056, 532610]) (.node [56, 292, 448, 65031, 65097, 65171] (limbs64 [18295873486192705, 4611703610613432320, 16]) (.node [56, 292, 448, 466, 65031, 65097, 65175] (limbs64 [8796110069825, 9369739029174566912, 581105123778887712, 2342153282299895873, 16384]) .leaf .leaf) (.node [146, 186, 292, 316, 448, 65031, 65097] (limbs64 [1189240712316067970, 9369757166821458436, 292805461760082960, 18586284159406210]) .leaf .leaf)) (.node [146, 292, 316, 448, 65031, 65097, 65145] (limbs64 [18304739372433536, 9297699306496622852, 576462951326745600, 1170935905297891392]) (.node [146, 292, 312, 448, 65031, 65097] (limbs64 [18018865292509184, 16640]) .leaf .leaf) (.node [146, 292, 448, 65031, 65081, 65097] (limbs64 [1171217378110078976, 72057594037927940]) .leaf .leaf)))))))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem audit8 : bank8.inspect (localTest 7 bank7 (fun i ws => localCut i 7 ws))=true := by decide +kernel
theorem safe8 : knownSafe minorT 8 bank8 :=
  localSafe _ _ _ safe7 _ (fun i ws h => localCut_ok i 7 ws h) audit8
def bank9 : Cache := (.node [56, 146, 292, 448, 484, 65031, 65097] (limbs64 [69810262081, 4611703889786306560, 9007233887109136]) (.node [56, 128, 146, 292, 448, 65031, 65097] (limbs64 [2181570562, 9367487774686445568]) (.node [16, 56, 146, 292, 448, 65031, 65097] (limbs64 [2342443691899625602, 146402730743726600]) (.node [4, 56, 146, 292, 448, 65031, 65097] (limbs64 [1171221845949812801, 73201365371863300]) (.node [2, 56, 146, 292, 448, 65031, 65097] (limbs64 [1189517719436005442, 4686031150838202628, 4575085335741456]) .leaf .leaf) (.node [8, 56, 146, 292, 448, 65031, 65097] (limbs64 [2342434756186079234, 9367487224932728840]) .leaf .leaf)) (.node [56, 64, 146, 292, 448, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65097] (limbs64 [2342439224042852418, 4686030880254214404, 4575085335741456]) .leaf .leaf) .leaf)) (.node [56, 146, 292, 316, 448, 65031, 65097] (limbs64 [36600612875673730, 4683779350956359944, 297380546277868560]) (.node [56, 146, 256, 292, 448, 65031, 65097] (limbs64 [266240, 72057598333960192, 66560]) (.node [56, 146, 186, 292, 448, 65031, 65097] (limbs64 [2342443691899625602, 4755836399534506504, 585540519862600736, 2]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 466, 65031, 65097] (limbs64 [2305843010321522818, 9369739024744349696, 4503634532433920]) (.node [56, 146, 292, 438, 448, 65031, 65097] (limbs64 [528514, 4683743612466364416, 1099511627776]) .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65175] (limbs64 [1189513391199490178, 9224516083066618116, 292804362248519712]) (.node [56, 146, 292, 448, 65031, 65087, 65097] (limbs64 [4226, 4684869512372158980]) (.node [56, 146, 292, 448, 65025, 65031, 65097] (limbs64 [65, 4683761204652425216, 1099511627776]) (.node [56, 146, 292, 448, 504, 65031, 65097] (limbs64 [2305843009230737538, 4684887108921344260, 1116964193296, 16781376]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65145] (limbs64 [2305843011361185922, 9369774492718481928, 268435456]) (.node [56, 146, 292, 448, 65031, 65097, 65103] (limbs64 [65, 4684869791613206788, 72567767435280]) .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65389] (limbs64 [2342434757293904002, 4686013554220892680, 585467951566619648, 34082880]) (.node [56, 146, 292, 448, 65031, 65097, 65319] (limbs64 [1171221777230336065, 4684887383798202628, 580965468899180560, 1]) (.node [56, 146, 292, 448, 65031, 65097, 65243] (limbs64 [1171226174203105410, 4684887108921327616, 288301844407518224, 17043521]) .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65481] (limbs64 [68719476736, 9223372036855824384, 576460752303423488]) (.node [56, 146, 292, 448, 65031, 65097, 65479] (limbs64 [36028798110011522, 9369774492719546880, 142953968370688, 34078720]) .leaf .leaf) .leaf))))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem audit9 : bank9.inspect (localTest 8 bank8 (fun i ws => localCut i 8 ws))=true := by decide +kernel
theorem safe9 : knownSafe minorT 9 bank9 :=
  localSafe _ _ _ safe8 _ (fun i ws h => localCut_ok i 8 ws h) audit9
def bank10 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem audit10 : bank10.inspect (localTest 9 bank9 (fun i ws => localCut i 9 ws))=true := by decide +kernel
theorem safe10 : knownSafe minorT 10 bank10 :=
  localSafe _ _ _ safe9 _ (fun i ws h => localCut_ok i 9 ws h) audit10
theorem lower : ¬ build basicOps minorT.toFinset 10 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 10 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 10 bank10 safe10 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 10 bank10)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 10 bank10)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor0

namespace Wide
abbrev allBits : W := BitVec.allOnes 16
def constant (w : W) : Prop := w = 0 ∨ w = allBits
instance (w : W) : Decidable (constant w) := inferInstanceAs (Decidable (_ ∨ _))
def weight (φ : W → W) (x : W) : ℕ := if constant (φ x) then 1 else 0
def mass (φ : W → W) (s : Finset W) := ∑ x ∈ s, weight φ x
def stock (φ : W → W) (s : Finset W) := insert 0 (insert allBits (s.image φ))

theorem build_lift {T S U : Finset W} {d : ℕ} (h : build basicOps T d U) (hu : U ⊆ S) :
    build basicOps T d S := by
  induction d generalizing S U with
  | zero => exact Finset.Subset.trans h hu
  | succ d ih =>
    rcases h with skip | ⟨a,ha,b,hb,hn,z,hz,tail⟩
    · exact Or.inl (ih skip hu)
    · exact Or.inr ⟨a,hu ha,b,hu hb,hn,z,hz,ih tail (Finset.insert_subset_insert _ hu)⟩

theorem weight_le (φ : W → W) (x : W) : weight φ x ≤ 1 := by
  unfold weight; split <;> omega

theorem mass_insert_le (φ : W → W) (r : Finset W) (a : W) :
    mass φ (insert a r) ≤ weight φ a + mass φ r := by
  by_cases h : a ∈ r
  · simp [Finset.insert_eq_of_mem h]
  · simp [mass,Finset.sum_insert h]

theorem stock_closed (φ : W → W) {a b z : W} (hz : φ z ∈ basicOps (φ a) (φ b))
    (ha : constant (φ a) ∨ constant (φ b)) :
    constant (φ z) ∨ φ z = φ a ∨ φ z = φ b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  have la (x : W) : allBits &&& x = x := BitVec.allOnes_and
  have ra (x : W) : x &&& allBits = x := BitVec.and_allOnes
  have lo (x : W) : allBits ||| x = allBits := BitVec.allOnes_or
  have ro (x : W) : x ||| allBits = allBits := BitVec.or_allOnes
  rcases hz with h|h <;> rw [h] <;>
    rcases ha with (ca|ca)|(cb|cb) <;> first | rw [ca] | rw [cb]
  all_goals (try simp only [la,ra,lo,ro]) <;> simp [constant]

theorem contract_aux (φ : W → W) (hom : ∀ a b z, z ∈ basicOps a b → φ z ∈ basicOps (φ a) (φ b))
    {T : Finset W} (nc : ∀ t ∈ T, ¬constant (φ t)) {n : ℕ} {s : Finset W}
    (h : live basicOps T n s) :
    ∃ q, build basicOps (T.image φ) q (stock φ s) ∧ q + mass φ s ≤ n := by
  induction n generalizing s with
  | zero =>
    change s = T at h
    subst s
    have zero : mass φ T = 0 := Finset.sum_eq_zero fun i hi => by simp [weight,nc i hi]
    exact ⟨0,fun _ hu => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),by simp [zero]⟩
  | succ n ih =>
    rcases h with skip|⟨a,ha,b,hb,hn,z,hz,hout,r,eq,tail⟩
    · obtain ⟨q,hb,le⟩ := ih skip
      exact ⟨q,hb,by omega⟩
    · subst s
      have nz : z ∉ r := fun hr => hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
      have hz' := hom a b z hz
      obtain ⟨q,hb,le⟩ := ih tail
      have m1 := mass_insert_le φ (insert b r) a
      have m2 := mass_insert_le φ r b
      have mz : mass φ (insert z r) = weight φ z + mass φ r := by simp [mass,nz]
      rw [mz] at le
      let S := stock φ (insert a (insert b r))
      have ha' : φ a ∈ S := by simp [S,stock]
      have hb' : φ b ∈ S := by simp [S,stock]
      have lift (V : Finset W) (hV : S ⊆ V) (hZ : φ z ∈ V) : stock φ (insert z r) ⊆ V := by
        intro x hx
        simp only [stock,Finset.image_insert,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|rfl|hm
        · exact hV (by simp [S,stock])
        · exact hV (by simp [S,stock])
        · exact hZ
        · exact hV (by simp [S,stock,hm])
      by_cases c : constant (φ a) ∨ constant (φ b)
      · have got : φ z ∈ S := by
          rcases stock_closed φ hz' c with (eq|eq)|eq|eq
          · simp [S,stock,eq]
          · simp [S,stock,eq]
          · exact eq ▸ ha'
          · exact eq ▸ hb'
        refine ⟨q,build_lift hb (lift S (fun _ h => h) got),?_⟩
        by_cases ca : constant (φ a) <;> by_cases cb : constant (φ b)
        · have cz : constant (φ z) := by
            rcases stock_closed φ hz' c with h|h|h
            · exact h
            · exact h ▸ ca
            · exact h ▸ cb
          simp only [weight,if_pos ca,if_pos cb,if_pos cz] at m1 m2 le
          omega
        · simp only [weight,if_pos ca,if_neg cb] at m1 m2; omega
        · simp only [weight,if_neg ca,if_pos cb] at m1 m2; omega
        · exact False.elim (c.elim ca cb)
      · have ca : ¬constant (φ a) := fun t => c (.inl t)
        have cb : ¬constant (φ b) := fun t => c (.inr t)
        simp only [weight,if_neg ca,if_neg cb] at m1 m2
        by_cases same : φ a = φ b
        · have eq : φ z = φ a := by
            rw [← same] at hz'
            simpa [basicOps,ops] using hz'
          exact ⟨q,build_lift hb (lift S (fun _ h => h) (eq ▸ ha')),by omega⟩
        · exact ⟨q+1,Or.inr ⟨_,ha',_,hb',same,_,hz',build_lift hb (lift (insert (φ z) S)
             (fun _ h => Finset.mem_insert_of_mem h) (Finset.mem_insert_self _ _))⟩,by omega⟩


def coord (i : Fin 16) (m code : Nat) :=
  (code >>> (4*(if i.val<m then i.val else 0))) % 16
def rectangle (m code : Nat) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 16 => w.getLsbD (coord i m code))).cast List.length_ofFn
theorem rectangle_bit (m code : Nat) (w : W) (i : Fin 16) :
    (rectangle m code w).getLsbD i.val = w.getLsbD (coord i m code) := by
  simp only [rectangle,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
theorem rectangle_hom (m code : Nat) (a b z : W) (hz : z∈basicOps a b) :
    rectangle m code z ∈ basicOps (rectangle m code a) (rectangle m code b) := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
  rcases hz with rfl|rfl
  · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rectangle_bit m code _ ⟨i,hi⟩,BitVec.getLsbD_and,BitVec.getLsbD_and,
      rectangle_bit m code a ⟨i,hi⟩,rectangle_bit m code b ⟨i,hi⟩]
  · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [rectangle_bit m code _ ⟨i,hi⟩,BitVec.getLsbD_or,BitVec.getLsbD_or,
      rectangle_bit m code a ⟨i,hi⟩,rectangle_bit m code b ⟨i,hi⟩]

def rawPlus (R : List W) := 0 :: (BitVec.allOnes 16) :: R
def onceBank (R : List W) := R ++ (R.flatMap fun a => R.flatMap fun b => ops a b)
def expense (R V : List W) := V.countP fun v => !(R.contains v)
theorem makeBank (T : Finset W) (R V : List W)
    (hv : ∀ w∈V, w∈onceBank R) {U : Finset W} (hr : R.toFinset ⊆ U) (q : Nat)
    (tail : build basicOps T q (V.toFinset ∪ U)) :
    build basicOps T (q + expense R V) U := by
  induction V generalizing U with
  | nil => simpa [expense] using tail
  | cons z zs ih =>
    have cut : build basicOps T q (zs.toFinset ∪ insert z U) := by
      have eq : zs.toFinset ∪ insert z U = (z::zs).toFinset ∪ U := by
        ext w
        simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
        tauto
      rw [eq]; exact tail
    have after := ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))
      (U:=insert z U) (fun u hu => Finset.mem_insert_of_mem (hr hu)) cut
    by_cases h : z ∈ R
    · have zz := hr (List.mem_toFinset.mpr h)
      rw [Finset.insert_eq_of_mem zz] at after
      simpa [expense,List.countP_cons,h] using after
    · have got := hv z (by simp)
      simp only [onceBank,List.mem_append,List.mem_flatMap] at got
      rcases got with e|⟨a,ha,b,hb,hop⟩
      · exact False.elim (h e)
      · have ne : a ≠ b := by
          intro same; subst b
          have eq : z=a := by simpa [ops] using hop
          exact h (eq ▸ ha)
        have use : build basicOps T ((q+expense R zs)+1) U :=
          Or.inr ⟨a,hr (List.mem_toFinset.mpr ha),b,hr (List.mem_toFinset.mpr hb),ne,z,List.mem_toFinset.mpr hop,after⟩
        simpa [expense,List.countP_cons,h,Nat.add_assoc] using use

theorem baseWithoutConstants (T R : List W) (k : Nat) (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16)
    (h : build basicOps T.toFinset k (rawPlus R).toFinset) :
    build basicOps T.toFinset k R.toFinset := by
  obtain ⟨S,sub,hr⟩ := compress h
  have small : S ⊆ R.toFinset := by
    intro w hw
    have nn := blockedConst nc hr w hw
    have hm := List.mem_toFinset.mp (sub hw)
    simp only [rawPlus,List.mem_cons] at hm
    exact List.mem_toFinset.mpr ((hm.resolve_left nn.1).resolve_left nn.2)
  have bridge {d : Nat} {Z : Finset W} (run : live basicOps T.toFinset d Z) :
      build basicOps T.toFinset d Z := by
    induction d generalizing Z with
    | zero => change Z=T.toFinset at run; exact run ▸ Finset.Subset.rfl
    | succ d ih =>
      rcases run with skip|⟨a,ha,b,hb,ne,z,hz,hnc,rest,eq,tail⟩
      · exact Or.inl (ih skip)
      · refine Or.inr ⟨a,ha,b,hb,ne,z,hz,build_lift (ih tail) ?_⟩
        apply Finset.insert_subset_insert
        intro x hx; rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  exact build_lift (bridge hr) small

theorem extend_budget_build {T B : Finset W} {d k : Nat} (h : build basicOps T d B) (le : d≤k) : build basicOps T k B := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

def chartCheck (T A R : List W) (k p m code : Nat) (ws : List W) :=
  let V := ws.map (rectangle m code)
  let U := rawPlus R
  decide (V.length ≤ 16) && decide ((T.map (rectangle m code)).toFinset=A.toFinset) &&
    decide (k + expense U V < p + mass (rectangle m code) ws.toFinset) &&
      V.all fun v => (onceBank U).contains v

theorem chartCheck_sound (T A R : List W) (k p m code : Nat) (ws : List W)
    (hbase : ¬ build basicOps A.toFinset (p-1) R.toFinset)
    (nn : ∀ w∈A.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (h : chartCheck T A R k p m code ws=true) :
    ¬live basicOps T.toFinset k ws.toFinset := by
  intro held
  simp only [chartCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  let φ := rectangle m code
  have im : T.toFinset.image φ=A.toFinset := by
    rw [←h.1.1.2]; ext w; simp [φ]
  have nc : ∀ w∈T.toFinset, ¬constant (φ w) := by
    intro w hw cw
    have n := nn _ (im ▸ Finset.mem_image_of_mem φ hw)
    exact cw.elim n.1 n.2
  obtain ⟨q,hb,le⟩ := contract_aux φ (rectangle_hom m code) nc held
  rw [im] at hb
  let V := ws.map φ
  let R' := rawPlus R
  have sub : stock φ ws.toFinset ⊆ V.toFinset ∪ R'.toFinset := by
    intro w hw; simp only [stock,Finset.mem_insert] at hw
    rcases hw with rfl|rfl|hm
    · simp [R',rawPlus]
    · simp [R',rawPlus,allBits]
    · exact Finset.mem_union_left _ (by simpa [V] using hm)
  have gen := makeBank A.toFinset R' V (fun w hw => List.contains_iff_mem.mp (List.all_eq_true.mp h.2 w hw))
    (U:=R'.toFinset) (fun _ hh => hh) q (build_lift hb sub)
  have rel : q+expense R' V ≤ p-1 := by
    have hh := h.1.2
    change k + expense R' V < p + mass φ ws.toFinset at hh
    omega
  apply hbase
  apply baseWithoutConstants A R (p-1) nn
  exact extend_budget_build gen rel


end Wide

set_option maxRecDepth 2000 in
set_option maxHeartbeats 0 in
theorem under10 : inputs.sublists.all (fun ws => !(cover flags ws) ||
  Wide.chartCheck targets Minor0.minorT Minor0.minorRaw 12 11 9 41529274659 ws)=true := by decide +kernel
theorem no_ten (C : Circuit) (j : Nat) (hm : Monotone2 C) (hs : C.size ≤ 12)
    (hf : PEqualNP.Represents.Represents A C)
    (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output:=j}) : False := by
  obtain ⟨S,sub,liveC⟩ := joint_live C j hm hf hc
  let ws := inputs.filter (fun w => decide (w∈S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have alive : live basicOps targets.toFinset 12 ws.toFinset := by
    rw [he]; simpa [targets,goals] using lift_live_budget liveC hs
  have sep := cover_live valid_flags alive
  have checked := List.all_eq_true.mp under10 ws (List.mem_sublists.mpr List.filter_sublist)
  have branch : Wide.chartCheck targets Minor0.minorT Minor0.minorRaw 12 11 9 41529274659 ws=true := by
    simpa [sep] using checked
  exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor0.lower (nonconstantList _ (by decide +kernel)) branch alive
end PEqualNP.Outside.L_clb_211
