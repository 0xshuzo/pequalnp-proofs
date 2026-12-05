import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_209_aux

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


def goals : Finset W := {4972, 60563}
def inputs : List W := [15,240,3840,61440,4369,8738,17476,34952]
def samp (k : Fin 16) : Fin 4 × Fin 4 := (⟨k.val / 4, by omega⟩,⟨k.val % 4, by omega⟩)
def A (u v : Fin 4) := (4972 : ℕ).testBit (4 * u.val + v.val)
theorem input_rows : ∀ k : Fin 16,
  inputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by decide +kernel
theorem goal_rows : ∀ k : Fin 16, bit k 4972 = A (samp k).1 (samp k).2 ∧
    bit k 60563 = !(A (samp k).1 (samp k).2) := by decide +kernel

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
  apply compile C.gates (fun t => if t = 4972 then C.output else j) hg inputs _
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

def targets : List W := [4972,60563]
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

namespace Minor0
def minorT := ([84, 65451] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9

inductive Blob where
  | data (word : Nat)
  | branch (cut : Nat) (left right : Blob)
def Blob.read : Blob → Nat → Nat
  | .data w,_ => w
  | .branch m a b,i => if i < m then a.read i else b.read (i-m)
def grab (t : Blob) (i : Nat) := (t.read (i/8) >>> (7*(i%8))) % 128
def bankHash (ws : List W) := (ws.foldl (fun (h : Nat) w =>
  let x := w.toNat % 512 + 47
  h+(x*x*x*x*x)%4294967291) 0)%4294967291
def coord (i : Fin 16) (m code : Nat) :=
  (code >>> (4*(if i.val<m then i.val else 0))) % 16
def rect (m code : Nat) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 16 => w.getLsbD (coord i m code))).cast List.length_ofFn
theorem rect_bit (m code : Nat) (w : W) (i : Fin 16) :
    (rect m code w).getLsbD i.val = w.getLsbD (coord i m code) := by
  simp only [rect,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def permAnd (f : W → W) := ∀ a b, f (a &&& b) = f a &&& f b
def permOr (f : W → W) := ∀ a b, f (a ||| b) = f a ||| f b
theorem rectAnd (c : Nat) : permAnd (rect 9 c) := by
  intro a b
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rect_bit 9 c _ ⟨i,hi⟩,BitVec.getLsbD_and,BitVec.getLsbD_and,rect_bit 9 c a ⟨i,hi⟩,rect_bit 9 c b ⟨i,hi⟩]
theorem rectOr (c : Nat) : permOr (rect 9 c) := by
  intro a b
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rect_bit 9 c _ ⟨i,hi⟩,BitVec.getLsbD_or,BitVec.getLsbD_or,rect_bit 9 c a ⟨i,hi⟩,rect_bit 9 c b ⟨i,hi⟩]
theorem liveImage (f g : W → W) (fa : permAnd f) (fo : permOr f) (ga : permAnd g) (go : permOr g)
    {k : Nat} {T s : Finset W} (fix : ∀ w∈s, g (f w)=w) (h : live basicOps T k s) :
    live basicOps (T.image f) k (s.image f) := by
  induction k generalizing s with
  | zero => change s=T at h; rw [h]; rfl
  | succ k ih =>
    rcases h with prev|⟨a,ha,b,hb,ab,z,hz,nz,r,eq,tail⟩
    · exact Or.inl (ih fix prev)
    have inj {x y : W} (xfix : g (f x)=x) (yfix : g (f y)=y) (eq : f x=f y) : x=y := by
      exact xfix.symm.trans ((congrArg g eq).trans yfix)
    have facts : f z ∈ basicOps (f a) (f b) ∧ g (f z)=z := by
      simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
      rcases hz with h|h
      · subst z; exact ⟨Or.inl (fa a b),by rw [fa a b,ga (f a) (f b),fix _ ha,fix _ hb]⟩
      · subst z; exact ⟨Or.inr (fo a b),by rw [fo a b,go (f a) (f b),fix _ ha,fix _ hb]⟩
    have remain : ∀ w∈r, w∈s := by intro w hw; rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
    have next := ih (s:=insert z r) (by intro w hw; rcases Finset.mem_insert.mp hw with h|h
                                        · subst w; exact facts.2
                                        · exact fix _ (remain _ h)) tail
    apply Or.inr
    refine ⟨f a,Finset.mem_image_of_mem _ ha,f b,Finset.mem_image_of_mem _ hb,
      (fun he => ab (inj (fix _ ha) (fix _ hb) he)),f z,facts.1,?_,r.image f,?_,?_⟩
    · intro hz'
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hz'
      exact nz ((inj (fix _ hw) facts.2 he) ▸ hw)
    · rw [eq]; simp
    · simpa only [Finset.image_insert] using next
theorem ndImage (f g : W → W) (ws : List W) (hn : ws.Nodup)
    (fix : ∀w∈ws,g (f w)=w) : (ws.map f).Nodup := by
  induction ws with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨notmem,nd⟩:=List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨v,hv,he⟩:=List.mem_map.mp h
      have eq := (fix v (List.mem_cons_of_mem _ hv)).symm.trans ((congrArg g he).trans (fix a (by simp)))
      exact notmem (eq ▸ hv)
    · exact ih nd (fun w hw=>fix _ (List.mem_cons_of_mem _ hw))
def symmetryHit (T : List W) (prev : Cache) (ws : List W) (cs : Nat × Nat) :=
  let f := rect 9 cs.1
  let g := rect 9 cs.2
  (ws.all fun w => g (f w) == w) && decide (T.toFinset.image f = T.toFinset) &&
    prev.contains (sortBank (ws.map f))
theorem symmetrySound {T : List W} {prev : Cache} {k : Nat} (old : knownSafe T k prev)
    {ws : List W} (nd : ws.Nodup) (cs : Nat × Nat) (hit : symmetryHit T prev ws cs=true)
    (h : live basicOps T.toFinset k ws.toFinset) : False := by
  let f:=rect 9 cs.1
  let g:=rect 9 cs.2
  change ((_ && _) && _)=true at hit
  obtain ⟨fg,found⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨valid,goal⟩ := Bool.and_eq_true_iff.mp fg
  have fix : ∀ w∈ws,g (f w)=w := by intro w hw; exact beq_iff_eq.mp (List.all_eq_true.mp valid w hw)
  have eg : T.toFinset.image f=T.toFinset := of_decide_eq_true goal
  have tr := liveImage f g (rectAnd _) (rectOr _) (rectAnd _) (rectOr _) (fun w hw=>fix _ (List.mem_toFinset.mp hw)) h
  rw [eg] at tr
  let ys:=ws.map f
  have sp : (sortBank ys).Perm ys := List.perm_insertionSort _ _
  have mem : (sortBank ys).toFinset=ws.toFinset.image f := by
    ext w
    rw [List.mem_toFinset,sp.mem_iff]
    simp [ys]
  exact old _ found (sp.nodup_iff.mpr (ndImage f g ws nd fix)) (mem.symm ▸ tr)

def symCodes : List (Nat×Nat) := [(36344967696,36344967696),(907309656,907309656),(22356062721,22356062721),(6241530501,6241530501),(32314098771,32314098771),(12990972951,12990972951),(14294324871,4336288821),(30408857091,23659414641),(4336288821,14294324871),(23659414641,30408857091),(305419896,305419896),(35743077936,35743077936)]

def priced (T : List W) (ps : List (Nat×Nat)) (k : Nat) (tree : Cache)
    (hint : List W → Nat) (ws : List W) :=
  candidate T ps k tree ws && (let t:=hint ws
    if 131072 ≤ t then !(symmetryHit T tree ws (symCodes.getD (t-131072) (0,0))) else (t == 0) || !(checkCut T k ws (decide (65536 ≤ t-1)) ((t-1)%65536)))
theorem priced_live (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (tree : Cache) (hint : List W → Nat)
    (old : knownSafe T k tree) {ws : List W} (hn : ws.Nodup) (h : live basicOps T.toFinset k ws.toFinset) :
    priced T ps k tree hint ws=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨candidate_live T ps hp nc k tree old hn h,?_⟩
  let t:=hint ws
  have no := fun eq => checkCut_sound T k ws (decide (65536 ≤ t-1)) ((t-1)%65536) eq h
  dsimp only
  split
  · rename_i high
    cases e : symmetryHit T tree ws (symCodes.getD (hint ws-131072) (0,0)) with
    | false => rfl
    | true => exact (symmetrySound old hn _ e h).elim
  · cases e : checkCut T k ws (decide (65536 ≤ hint ws-1)) ((hint ws-1)%65536) with
    | false => simp
    | true => exact (no e).elim
def pricedAudit (T : List W) (ps : List (Nat×Nat)) (k : Nat) (prev : Cache)
    (hint : List W → Nat) (ws : List W) (_ : Nat) :=
  !(finalBank T ws || stepTest ws (priced T ps k prev hint))
theorem safe_prices (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev next : Cache) (hint : List W → Nat)
    (old : knownSafe T k prev) (ok : next.inspect (pricedAudit T ps k prev hint)=true) :
    knownSafe T (k+1) next := by
  intro ws hit hn h
  obtain ⟨tag,good⟩ := Cache.sound ok ws hit
  have yes : (finalBank T ws || stepTest ws (priced T ps k prev hint))=true := by
    rw [Bool.or_eq_true]
    by_cases done : ws.toFinset=T.toFinset
    · exact Or.inl (finalBank_true done)
    · exact Or.inr (stepTest_pos hn h done _ (fun xs hnd run => priced_live T ps hp nc k prev hint old hnd run))
  change (!(_ || _))=true at good
  rw [yes] at good
  contradiction
def tagTable : List Nat := [0,69699,69731,69733,77891,77923,77925,78147,78179,78181,86083,86115,86117,86339,86851,86885,94275,94307,94309,94531,94565,95075,95077,95555,95587,95589,98403,98627,98659,99139,99171,99173,99651,99683,131072,131073,131074,131075,131076,131077,131078,131079,131080,131081,131082,131083]
def hint0 (_ : List W) := 0
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def hint1 (_ : List W) := 0
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (pricedAudit minorT minorPairs 0 bank0 hint0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ _ safe0 audit1
def hint2 (_ : List W) := 0
def bank2 : Cache := (.node [84, 186, 65319, 65481] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (pricedAudit minorT minorPairs 1 bank1 hint1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ _ safe1 audit2
def tab3 : Blob := (.branch 1 (.data 22113377862587136) (.data 14909440))
def hint3 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab3 (0 + ((h*2531393088+2473248196)%4294967291)%4)) ^^^ (grab tab3 (4 + ((h*3897758960+2935933554)%4294967291)%4)) ^^^ (grab tab3 (8 + ((h*1553120324+208019145)%4294967291)%4))) 0
def bank3 : Cache := (.node [84, 186, 292, 65031, 65481] 0 (.node [4, 80, 186, 65319, 65481] 0 .leaf .leaf) .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (pricedAudit minorT minorPairs 2 bank2 hint2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ _ safe2 audit3
def tab4 : Blob := (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 25895698134615717) (.data 21551699214729217)) (.data 7481149692069294)) (.branch 2 (.branch 1 (.data 6936131692352033) (.data 21449272927519624)) (.data 65981168962828))) (.branch 3 (.branch 2 (.branch 1 (.data 26800611264291) (.data 23287829149487751)) (.data 90177547)) (.branch 1 (.data 6399158485255941) (.data 0))))
def hint4 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab4 (0 + ((h*1691237589+697568963)%4294967291)%27)) ^^^ (grab tab4 (27 + ((h*1937188280+1761626695)%4294967291)%27)) ^^^ (grab tab4 (54 + ((h*1366498744+3846329597)%4294967291)%27))) 0
def bank4 : Cache := (.node [4, 186, 466, 65145, 65319, 65481] 0 (.node [4, 56, 80, 146, 65319, 65481] 0 (.node [4, 16, 64, 186, 65319, 65481] 0 .leaf .leaf) (.node [4, 80, 186, 292, 65031, 65481] 0 .leaf .leaf)) (.node [80, 186, 292, 65031, 65319, 65481] 0 (.node [56, 84, 146, 292, 65031, 65481] 0 .leaf .leaf) (.node [316, 466, 484, 65103, 65145, 65175] 0 .leaf .leaf)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (pricedAudit minorT minorPairs 3 bank3 hint3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ _ safe3 audit4
def tab5 : Blob := (.branch 49 (.branch 25 (.branch 13 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 22633152407535655) (.data 12385586197446912)) (.branch 1 (.data 3972925280175744) (.data 8643229499002259))) (.branch 2 (.branch 1 (.data 9214491674001408) (.data 25558159598820483)) (.data 19967134772465832))) (.branch 3 (.branch 2 (.branch 1 (.data 7437096694533120) (.data 7491350682095006)) (.data 1306569392587648)) (.branch 2 (.branch 1 (.data 22518011366658055) (.data 7318666161003153)) (.data 7416178817564675)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 10190313516253210) (.data 7331647525)) (.data 18643370163748876)) (.branch 2 (.branch 1 (.data 15399662249574795) (.data 123149937377289)) (.data 6812590198951103))) (.branch 3 (.branch 2 (.branch 1 (.data 158779840696192) (.data 83566433011203)) (.data 27585303631894414)) (.branch 2 (.branch 1 (.data 4892656934) (.data 893412643242)) (.data 19140309741158827))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 8475791541290680) (.data 420101505042)) (.data 158570192936358)) (.branch 2 (.branch 1 (.data 1184373099275) (.data 15428798508879387)) (.data 26130279626178560))) (.branch 3 (.branch 2 (.branch 1 (.data 23645341266465329) (.data 30786346549297)) (.data 9571216776827791)) (.branch 2 (.branch 1 (.data 8968095288) (.data 52780920227625)) (.data 35466236838185728)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14743424162859136) (.data 22518584225825025)) (.data 4562050177221906)) (.branch 2 (.branch 1 (.data 1688860161474601) (.data 5068027144618012)) (.data 4059397013897261))) (.branch 3 (.branch 2 (.branch 1 (.data 31525820461744141) (.data 273545437791014)) (.data 5730664029097608)) (.branch 2 (.branch 1 (.data 5631423680121656) (.data 9205561560913665)) (.data 96757023753382)))))) (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 89888574083006) (.data 20266198328154260)) (.data 9768061346072736)) (.branch 2 (.branch 1 (.data 33277007714321305) (.data 137232796008450)) (.data 7579047762906637))) (.branch 3 (.branch 2 (.branch 1 (.data 32651099526104735) (.data 211106232782604)) (.data 24849734384488847)) (.branch 2 (.branch 1 (.data 22536943806040623) (.data 11259377151591936)) (.data 14636710384146209)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 28974332634226339) (.data 13511602577866813)) (.data 8550158095484800)) (.branch 2 (.branch 1 (.data 167125788558634) (.data 123595200418432)) (.data 3940658830791936))) (.branch 3 (.branch 2 (.branch 1 (.data 48731263570701) (.data 7319462929778304)) (.data 16018931489985680)) (.branch 2 (.branch 1 (.data 96757023245119) (.data 15367702320234523)) (.data 24207365813321741))))) (.branch 12 (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 550024266752) (.data 20939356647135367)) (.data 10885165178639524)) (.branch 2 (.branch 1 (.data 30439505089533331) (.data 3940664707219517)) (.data 12615227170478742))) (.branch 3 (.branch 2 (.branch 1 (.data 18185934675640370) (.data 202312045823656)) (.data 13568179645547805)) (.branch 2 (.branch 1 (.data 18121223020249088) (.data 9009260845514777)) (.data 12503647919915008)))) (.branch 6 (.branch 3 (.branch 2 (.branch 1 (.data 14708716857199104) (.data 14645498103662496)) (.data 41165382697997)) (.branch 2 (.branch 1 (.data 23332919170826270) (.data 1728847280226309)) (.data 67314232794902))) (.branch 3 (.branch 2 (.branch 1 (.data 30798408008707) (.data 2886115017104906)) (.data 2061655613069)) (.branch 2 (.branch 1 (.data 16888546736832527) (.data 15935709519023015)) (.data 218890)))))))
def hint5 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab5 (0 + ((h*2691511210+916865011)%4294967291)%257)) ^^^ (grab tab5 (257 + ((h*2746800266+1619609469)%4294967291)%257)) ^^^ (grab tab5 (514 + ((h*1789543985+1058864136)%4294967291)%257))) 0
def bank5 : Cache := (.node [20, 186, 292, 448, 65031, 65097, 65481] 0 (.node [4, 56, 146, 466, 65145, 65319, 65481] 0 (.node [4, 56, 80, 146, 292, 65031, 65481] 0 (.node [4, 16, 186, 448, 65097, 65319, 65481] 0 (.node [4, 16, 64, 186, 292, 65031, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 80, 146, 448, 65097, 65319] 0 .leaf .leaf)) (.node [4, 56, 466, 65097, 65447] 0 (.node [4, 56, 186, 466, 65097, 65319, 65481] 0 .leaf .leaf) (.node [4, 186, 292, 466, 65031, 65145, 65481] 0 .leaf .leaf))) (.node [186, 292, 466, 484, 65031, 65103, 65145] 0 (.node [80, 186, 292, 65031, 65145, 65481] 0 (.node [80, 186, 292, 466, 65031, 65145, 65481] 0 (.node [56, 84, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [80, 186, 292, 65031, 65481] 0 .leaf .leaf)) (.node [186, 466, 484, 65031, 65097, 65145, 65319] 0 (.node [186, 292, 466, 65031, 65145, 65319, 65481] 0 .leaf .leaf) (.node [316, 466, 484, 65031, 65097, 65145, 65175] 0 .leaf .leaf))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (pricedAudit minorT minorPairs 4 bank4 hint4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ _ safe4 audit5
def tab6 : Blob := (.branch 113 (.branch 57 (.branch 29 (.branch 15 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.data 19140312117018648) (.data 7318355837224960)) (.branch 1 (.data 10696058288164224) (.data 14839018122515355))) (.branch 2 (.branch 1 (.data 27642512663758120) (.data 225382500404117)) (.branch 1 (.data 16325564487352378) (.data 7318365500640026)))) (.branch 4 (.branch 2 (.branch 1 (.data 14157768361508864) (.data 791665352638592)) (.branch 1 (.data 11923658996416532) (.data 14298049235535626))) (.branch 2 (.branch 1 (.data 32708718645726250) (.data 10810404278222886)) (.data 25896591317963796)))) (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 7406768877535620) (.data 3017750627058718)) (.branch 1 (.data 27813702871454223) (.data 15226807209246746))) (.branch 2 (.branch 1 (.data 151438936277026) (.data 7032479930486171)) (.data 269222844599063))) (.branch 4 (.branch 2 (.branch 1 (.data 211552932204835) (.data 9078775421636629)) (.branch 1 (.data 27233811635060743) (.data 562909301120))) (.branch 2 (.branch 1 (.data 27809196635180293) (.data 264478181264289)) (.data 167141967929151))))) (.branch 14 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 7442501101230750) (.data 28755988878197014)) (.branch 1 (.data 22201802219160448) (.data 58796573481728))) (.branch 2 (.branch 1 (.data 110327241406) (.data 11474509586497536)) (.data 4503943258587790))) (.branch 4 (.branch 2 (.branch 1 (.data 206758652501504) (.data 7012003873528448)) (.branch 1 (.data 17451627602936854) (.data 15231340501163530))) (.branch 2 (.branch 1 (.data 98653813545600) (.data 11259565593794560)) (.data 766679550720)))) (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 27144819099209128) (.data 21437178206754341)) (.branch 1 (.data 4016863126866327) (.data 647681391941562))) (.branch 2 (.branch 1 (.data 7531418998210588) (.data 12989323048386705)) (.data 29849853907767347))) (.branch 4 (.branch 2 (.branch 1 (.data 18766676602603008) (.data 137613764662148)) (.branch 1 (.data 7328829222600714) (.data 33214056127250442))) (.branch 2 (.branch 1 (.data 25333644524591546) (.data 31124991573499776)) (.data 10297653344813091)))))) (.branch 28 (.branch 14 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 10133477177723904) (.data 12452931257237526)) (.branch 1 (.data 6756447220711940) (.data 6857379268269056))) (.branch 2 (.branch 1 (.data 11821957687494311) (.data 1278298636303)) (.data 12385417943074987))) (.branch 4 (.branch 2 (.branch 1 (.data 62057177710725) (.data 35768487856919)) (.branch 1 (.data 57181918020261) (.data 34960284098347052))) (.branch 2 (.branch 1 (.data 1870005276075) (.data 237504254972472)) (.data 162741679554591)))) (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 529086775355) (.data 16004504682187404)) (.branch 1 (.data 7319220789366704) (.data 8682570965749760))) (.branch 2 (.branch 1 (.data 7320276339744525) (.data 3949445857844511)) (.data 620124595815830))) (.branch 4 (.branch 2 (.branch 1 (.data 119194469276172) (.data 26582384752022784)) (.branch 1 (.data 14636986946521919) (.data 22025221644215))) (.branch 2 (.branch 1 (.data 211106233190960) (.data 12386178070219017)) (.data 7483040472041756))))) (.branch 14 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 29836363117371050) (.data 120224745521300)) (.branch 1 (.data 22104591428911117) (.data 7318357565740715))) (.branch 2 (.branch 1 (.data 278210802353794) (.data 2815505682333752)) (.data 12386461930441508))) (.branch 4 (.branch 2 (.branch 1 (.data 15300807954006016) (.data 35089231919448074)) (.branch 1 (.data 12949540143372319) (.data 7318349419757598))) (.branch 2 (.branch 1 (.data 2913204131318528) (.data 12500863120408621)) (.data 7507987883675520)))) (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 12433277491089280) (.data 13201388060672)) (.branch 1 (.data 12385051446609805) (.data 1130953232010637))) (.branch 2 (.branch 1 (.data 35027314262097920) (.data 21410150309495995)) (.data 25896700256190875))) (.branch 4 (.branch 2 (.branch 1 (.data 27681757646539926) (.data 4844731500928)) (.branch 1 (.data 9564904756099) (.data 1065152204208))) (.branch 2 (.branch 1 (.data 22012222799580928) (.data 22030774701475)) (.data 154351042604))))))) (.branch 56 (.branch 28 (.branch 14 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 826832752483113) (.data 540675)) (.branch 1 (.data 208715842750738) (.data 6962386106188173))) (.branch 2 (.branch 1 (.data 61576140821120) (.data 29392323660974883)) (.data 15799163094777913))) (.branch 4 (.branch 2 (.branch 1 (.data 19765233392436096) (.data 17073218205058350)) (.branch 1 (.data 1821076930561) (.data 22884190633996))) (.branch 2 (.branch 1 (.data 36421406999466) (.data 6857070469143810)) (.data 145204254448151)))) (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 28934990469567398) (.data 28983131466583432)) (.branch 1 (.data 4522062349598729) (.data 1126973445245965))) (.branch 2 (.branch 1 (.data 7588760595192960) (.data 10225472634310016)) (.data 15252433892756352))) (.branch 4 (.branch 2 (.branch 1 (.data 9593070694663808) (.data 17068831394499840)) (.branch 1 (.data 10697080769092992) (.data 27586659524675200))) (.branch 2 (.branch 1 (.data 53536046383117) (.data 14734531702508928)) (.data 10859235887812872))))) (.branch 14 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 562955859122327) (.data 15218971309530428)) (.branch 1 (.data 10401380019735949) (.data 194441816048179))) (.branch 2 (.branch 1 (.data 7375540373685943) (.data 7376898435776540)) (.data 79511673422755))) (.branch 4 (.branch 2 (.branch 1 (.data 115277532500363) (.data 115145411922816)) (.branch 1 (.data 6970912310397827) (.data 33227246760397952))) (.branch 2 (.branch 1 (.data 58311965671424) (.data 12504161698827008)) (.data 10833388504959292)))) (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 10696948120113435) (.data 13468861321)) (.branch 1 (.data 21093449022242860) (.data 15762598700159125))) (.branch 2 (.branch 1 (.data 243782343802909) (.data 29309303561915693)) (.data 14104541135898558))) (.branch 4 (.branch 2 (.branch 1 (.data 19703673944801290) (.data 27118780020836352)) (.branch 1 (.data 6755888394912682) (.data 14636700446068096))) (.branch 2 (.branch 1 (.data 40957183524921) (.data 24208918498941197)) (.data 224334731809716)))))) (.branch 28 (.branch 14 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 80100926160919) (.data 12609199364392587)) (.branch 1 (.data 8501432781111300) (.data 7421057912799232))) (.branch 2 (.branch 1 (.data 29296556172148864) (.data 4747634328049214)) (.data 23080982465514240))) (.branch 4 (.branch 2 (.branch 1 (.data 527065251861) (.data 268297849277211)) (.branch 1 (.data 2812365312) (.data 797790650394))) (.branch 2 (.branch 1 (.data 7421266861457408) (.data 34903451460879903)) (.data 21956079022298406)))) (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 10230718714693888) (.data 7032484693265280)) (.branch 1 (.data 8444540874655367) (.data 115362285393201))) (.branch 2 (.branch 1 (.data 7489873296490523) (.data 28931764604982294)) (.data 114420122388096))) (.branch 4 (.branch 2 (.branch 1 (.data 10331011303392951) (.data 84490653489920)) (.branch 1 (.data 783264700911104) (.data 243888172302358))) (.branch 2 (.branch 1 (.data 15200167682791309) (.data 13585577043558400)) (.data 7318352941321119))))) (.branch 14 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 5772334063689362) (.data 136339442059186)) (.branch 1 (.data 12055846766985273) (.data 23218297180789632))) (.branch 2 (.branch 1 (.data 7442869114355898) (.data 24206998589655464)) (.data 34934613082443189))) (.branch 4 (.branch 2 (.branch 1 (.data 4503855446738688) (.data 6236432981475346)) (.branch 1 (.data 6812587012390912) (.data 14641096863045775))) (.branch 2 (.branch 1 (.data 7411464312735419) (.data 59308411209728)) (.data 1999844967486)))) (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 23234879839797250) (.data 1786723747615)) (.branch 1 (.data 21000882007694848) (.data 65804301))) (.branch 2 (.branch 1 (.data 98581579352832) (.data 118763093493271)) (.data 34903793418164736))) (.branch 4 (.branch 2 (.branch 1 (.data 9127673856) (.data 1184002224455698)) (.branch 1 (.data 25369592876617741) (.data 28790368432642816))) (.branch 2 (.branch 1 (.data 21437184140510875) (.data 9065713922916353)) (.data 1074175123))))))))
def hint6 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab6 (0 + ((h*3448340192+1764587455)%4294967291)%599)) ^^^ (grab tab6 (599 + ((h*228112455+2176441202)%4294967291)%599)) ^^^ (grab tab6 (1198 + ((h*1100489572+3867963966)%4294967291)%599))) 0
def bank6 : Cache := (.node [56, 146, 186, 484, 65031, 65097, 65319, 65481] 0 (.node [4, 56, 420, 466, 65031, 65097] 0 (.node [4, 56, 146, 292, 466, 65031, 65145, 65481] 0 (.node [4, 16, 186, 448, 65097, 65319] 0 (.node [4, 16, 186, 292, 448, 65031, 65097, 65481] 0 (.node [4, 16, 56, 64, 146, 292, 65031, 65481] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 186, 448, 65097, 65319, 65481] 0 (.node [4, 56, 80, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65097, 65327] 0 (.node [4, 56, 146, 448, 65039, 65097, 65327] 0 (.node [4, 56, 146, 448, 466, 65097, 65145, 65319] 0 .leaf .leaf) .leaf) (.node [4, 56, 186, 292, 466, 65031, 65097, 65481] 0 (.node [4, 56, 146, 466, 65097, 65319, 65481] 0 .leaf .leaf) .leaf))) (.node [20, 56, 146, 292, 448, 65031, 65097, 65481] 0 (.node [12, 146, 292, 448, 65031, 65145] 0 (.node [12, 146, 292, 448, 65031, 65103, 65145] 0 (.node [12, 146, 292, 316, 448, 65031, 65103, 65145] 0 .leaf .leaf) .leaf) (.node [20, 56, 146, 292, 448, 65031, 65097, 65471] 0 (.node [16, 186, 292, 448, 65025, 65103] 0 .leaf .leaf) .leaf)) (.node [20, 186, 292, 448, 65031, 65097, 65175] 0 (.node [20, 186, 292, 448, 65031, 65097] 0 (.node [20, 186, 292, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 484, 65031, 65103, 65481] 0 .leaf .leaf)))) (.node [56, 186, 466, 484, 65031, 65097, 65319] 0 (.node [56, 146, 316, 466, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 292, 466, 65031, 65101, 65481] 0 (.node [56, 146, 292, 466, 484, 65031, 65103, 65145] 0 (.node [56, 146, 292, 316, 466, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 316, 466, 484, 65031, 65097, 65103] 0 (.node [56, 146, 292, 466, 65031, 65103, 65175, 65481] 0 .leaf .leaf) .leaf)) (.node [56, 186, 292, 466, 484, 65031, 65097, 65103] 0 (.node [56, 146, 442, 484, 65031, 65097] 0 (.node [56, 146, 316, 484, 65031, 65103, 65481] 0 .leaf .leaf) .leaf) (.node [56, 186, 448, 466, 484, 65031, 65097, 65319] 0 (.node [56, 186, 292, 466, 65031, 65103, 65481] 0 .leaf .leaf) .leaf))) (.node [186, 292, 448, 65031, 65041, 65097] 0 (.node [56, 316, 466, 484, 65031, 65097, 65175] 0 (.node [56, 316, 448, 466, 484, 65031, 65097, 65175] 0 (.node [56, 292, 466, 65031, 65103, 65175, 65481] 0 .leaf .leaf) .leaf) (.node [146, 292, 448, 65031, 65039, 65145, 65327] 0 (.node [56, 402, 442, 484, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [186, 292, 466, 65031, 65145, 65481] 0 (.node [186, 292, 448, 65031, 65041, 65097, 65145, 65175] 0 (.node [186, 292, 448, 65031, 65041, 65097, 65145] 0 .leaf .leaf) .leaf) (.node [186, 316, 466, 484, 65031, 65097] 0 .leaf .leaf)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (pricedAudit minorT minorPairs 5 bank5 hint5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ _ safe5 audit6
def tab7 : Blob := (.branch 75 (.branch 38 (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 17592186046080) (.data 20947899103838233)) (.data 412448982656)) (.branch 1 (.data 782886696275228) (.data 154069092532654))) (.branch 3 (.branch 2 (.branch 1 (.data 15302255538716672) (.data 35650570952350468)) (.data 7421531756650390)) (.branch 1 (.data 24771529091235862) (.data 27585890163362610)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7437903353353878) (.data 20320696136226984)) (.data 33390700356257420)) (.branch 1 (.data 616627118802598) (.data 677302653124608))) (.branch 2 (.branch 1 (.data 14835372997759285) (.data 34046219447912065)) (.branch 1 (.data 24322128992010268) (.data 7467888930100758))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 1861074390426) (.data 26577429481070080)) (.data 25333713493822605)) (.branch 1 (.data 255705200395688) (.data 6298933586512664))) (.branch 3 (.branch 2 (.branch 1 (.data 22742304460639014) (.data 19760426520921728)) (.data 23082562997979964)) (.branch 1 (.data 115589427658752) (.data 272713264545834)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 261593659524762) (.data 17452788714143744)) (.data 12509900064606741)) (.branch 1 (.data 12442496191694464) (.data 13035819877007488))) (.branch 2 (.branch 1 (.data 256780284580389) (.data 158776351004672)) (.branch 1 (.data 620571235092736) (.data 27216486204866618)))))) (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 277804122357760) (.data 14638055499747729)) (.data 3472195261748096)) (.branch 1 (.data 12947865119212476) (.data 21392993753764391))) (.branch 3 (.branch 2 (.branch 1 (.data 13146221237539772) (.data 5906025344)) (.data 34569991512653834)) (.branch 1 (.data 7415563341008896) (.data 18697819665730337)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 15199652232926234) (.data 5630130672114944)) (.data 12642150604872508)) (.branch 1 (.data 22113827804534026) (.data 902058475542))) (.branch 2 (.branch 1 (.data 25165824) (.data 18014783794053147)) (.branch 1 (.data 37896230400) (.data 15953442352663952))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 24981701168368175) (.data 7319314755864347)) (.data 7437102556236570)) (.branch 1 (.data 24317871309980826) (.data 32242538802839552))) (.branch 2 (.branch 1 (.data 24295648056581659) (.data 7318465709182848)) (.branch 1 (.data 27206728051326999) (.data 7359111943458198)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7591034211391363) (.data 5157566267415)) (.data 102884933042184)) (.branch 1 (.data 17548652379638066) (.data 58899885459072))) (.branch 2 (.branch 1 (.data 115277027528320) (.data 21393507069467544)) (.branch 1 (.data 7319242775379970) (.data 1312918175758))))))) (.branch 38 (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 765270080012289) (.data 21956497533916544)) (.data 13169165909098518)) (.branch 1 (.data 35022881331593239) (.data 118748646658816))) (.branch 3 (.branch 2 (.branch 1 (.data 35573097560014989) (.data 20927629198625686)) (.data 265944400139904)) (.branch 1 (.data 682185300383128) (.data 1552226145713)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 15208452352409601) (.data 33884343001647912)) (.data 12947858909564310)) (.branch 1 (.data 28421619751845902) (.data 14637252034431804))) (.branch 2 (.branch 1 (.data 620983597663770) (.data 27022766079642908)) (.branch 1 (.data 7415494306958655) (.data 14757005711578752))))) (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 212992) (.data 5949626496)) (.data 6311202684670230)) (.branch 1 (.data 96772112275584) (.data 28768385419101846))) (.branch 3 (.branch 2 (.branch 1 (.data 12516840452390947) (.data 15210097592926208)) (.data 34465021952)) (.branch 1 (.data 1689231038830848) (.data 12623149430474381)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 28710663182352397) (.data 32752252368194434)) (.data 12488218721124480)) (.branch 1 (.data 15245044961248525) (.data 57174976139943))) (.branch 2 (.branch 1 (.data 7451906060322432) (.data 6755399840317473)) (.branch 1 (.data 3377699807035392) (.data 1345948911254)))))) (.branch 19 (.branch 10 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 8444250107485824) (.data 22012232452112384)) (.data 13512551275109788)) (.branch 1 (.data 15298207801019264) (.data 33777559845997312))) (.branch 3 (.branch 2 (.branch 1 (.data 16326991758229504) (.data 15411002797461530)) (.data 704615274254848)) (.branch 1 (.data 17451455535794048) (.data 159085588792854)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 7472287464816646) (.data 34511478004383744)) (.data 32184907858889627)) (.branch 1 (.data 6808187005656192) (.data 7318591538617743))) (.branch 2 (.branch 1 (.data 84515213) (.data 9380209363712)) (.branch 1 (.data 25004285773221168) (.data 106003014518428))))) (.branch 9 (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 12570868643725312) (.data 20829912512331831)) (.data 15319152017281055)) (.branch 1 (.data 12632953488542989) (.data 27150734915010586))) (.branch 2 (.branch 1 (.data 14733455860629526) (.data 7438040496848930)) (.branch 1 (.data 27695398974244992) (.data 12385738104504346)))) (.branch 5 (.branch 3 (.branch 2 (.branch 1 (.data 4503607469329190) (.data 6922541100695552)) (.data 194338756153472)) (.branch 1 (.data 49175765259520) (.data 211876644998400))) (.branch 2 (.branch 1 (.data 7592437046674944) (.data 1414655052544)) (.branch 1 (.data 679470906213929) (.data 7296))))))))
def hint7 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab7 (0 + ((h*1598555368+2314565849)%4294967291)%398)) ^^^ (grab tab7 (398 + ((h*612482196+27919628)%4294967291)%398)) ^^^ (grab tab7 (796 + ((h*475819196+3161566098)%4294967291)%398))) 0
def bank7 : Cache := (.node [56, 146, 292, 448, 484, 65031, 65097, 65103, 65519] 0 (.node [12, 56, 146, 292, 448, 65031, 65097, 65103] 0 (.node [4, 56, 146, 292, 448, 466, 65031, 65097, 65145] 0 (.node [4, 16, 186, 292, 448, 65031, 65097] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097, 65481] 0 (.node [4, 16, 56, 64, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 186, 448, 65097, 65319] 0 (.node [4, 56, 146, 186, 292, 448, 65031, 65097, 65481] 0 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65097, 65145, 65319] 0 (.node [4, 56, 146, 300, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 466, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [12, 56, 146, 292, 448, 65031, 65097] 0 (.node [12, 56, 146, 292, 316, 448, 65031, 65097, 65103] 0 .leaf .leaf) .leaf))) (.node [56, 146, 186, 292, 448, 484, 65031, 65097, 65103] 0 (.node [20, 56, 146, 292, 316, 448, 65031, 65097, 65175] 0 (.node [16, 186, 292, 448, 65025, 65031, 65097] 0 (.node [16, 56, 146, 292, 448, 65025, 65103] 0 .leaf .leaf) .leaf) (.node [20, 56, 146, 292, 448, 65031, 65097, 65175] 0 (.node [20, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 186, 292, 484, 65031, 65097, 65481] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 186, 292, 448, 65025, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 484, 65031, 65047, 65097] 0 (.node [56, 146, 292, 316, 448, 466, 65031, 65097, 65103] 0 .leaf .leaf) .leaf)))) (.node [56, 146, 292, 466, 484, 65031, 65097, 65103] 0 (.node [56, 146, 292, 448, 65031, 65097, 65119] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65119] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097, 65103] 0 (.node [56, 146, 292, 448, 65031, 65039, 65097, 65327] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145, 65175] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65119] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65483] 0 (.node [56, 146, 292, 450, 65031, 65097, 65481] 0 (.node [56, 146, 292, 448, 65031, 65097, 65211] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 452, 65031, 65097, 65481] 0 (.node [56, 146, 292, 452, 466, 65031, 65097] 0 .leaf .leaf) .leaf))) (.node [56, 146, 484, 65031, 65097, 65319, 65481] 0 (.node [56, 146, 292, 484, 65031, 65103, 65481] 0 (.node [56, 146, 292, 466, 65031, 65103, 65481] 0 (.node [56, 146, 292, 466, 506, 65031, 65097, 65481] 0 .leaf .leaf) .leaf) (.node [56, 146, 466, 484, 65031, 65097, 65319] 0 (.node [56, 146, 316, 466, 484, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 292, 448, 466, 65031, 65097, 65103, 65175] 0 (.node [56, 186, 292, 448, 65031, 65097, 65103, 65175] 0 (.node [56, 186, 292, 448, 466, 65031, 65097, 65103] 0 .leaf .leaf) .leaf) (.node [146, 292, 448, 65031, 65039, 65145] 0 (.node [56, 402, 484, 65031, 65097] 0 .leaf .leaf) .leaf)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (pricedAudit minorT minorPairs 6 bank6 hint6)=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ _ safe6 audit7
def tab8 : Blob := (.branch 14 (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 8000493282803760) (.data 1374390174080)) (.branch 1 (.data 137064520384666) (.data 6858041644269612))) (.branch 2 (.branch 1 (.data 57186952675328) (.data 180331043509271)) (.data 4152805014))) (.branch 4 (.branch 2 (.branch 1 (.data 8558598511400767) (.data 27642037465892493)) (.branch 1 (.data 9165528975951488) (.data 20539786437596310))) (.branch 2 (.branch 1 (.data 7432715540373274) (.data 168025321930752)) (.data 11985132891096726)))) (.branch 7 (.branch 4 (.branch 2 (.branch 1 (.data 12003681512082201) (.data 29906218)) (.branch 1 (.data 265291597597440) (.data 12386276905240228))) (.branch 2 (.branch 1 (.data 8507993680235265) (.data 18797250789294080)) (.data 674553900777856))) (.branch 4 (.branch 2 (.branch 1 (.data 20886336674204465) (.data 30963565483966491)) (.branch 1 (.data 7434870247194624) (.data 1689))) (.branch 2 (.branch 1 (.data 14726755764328892) (.data 7019295702745110)) (.data 196608)))))
def hint8 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab8 (0 + ((h*858592090+1558853856)%4294967291)%73)) ^^^ (grab tab8 (73 + ((h*2070051003+2282239685)%4294967291)%73)) ^^^ (grab tab8 (146 + ((h*4083917502+1311234912)%4294967291)%73))) 0
def bank8 : Cache := (.node [56, 146, 292, 448, 484, 65031, 65097, 65103] 0 (.node [16, 56, 146, 292, 448, 65025, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65145] 0 (.node [4, 56, 146, 186, 292, 448, 65031, 65097] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65319] 0 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65103] 0 (.node [56, 146, 186, 292, 448, 65025, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65103] 0 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65145] 0 (.node [56, 146, 292, 448, 65031, 65047, 65097] 0 (.node [56, 146, 292, 448, 65031, 65039, 65097] 0 (.node [56, 146, 292, 448, 65025, 65103] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65087, 65097, 65175] 0 .leaf .leaf)) (.node [56, 146, 292, 466, 484, 65031, 65097] 0 (.node [56, 146, 292, 450, 65031, 65097] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65391] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 466, 65031, 65097, 65481] 0 .leaf .leaf))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit8 : bank8.inspect (pricedAudit minorT minorPairs 7 bank7 hint7)=true := by decide +kernel
theorem safe8 : knownSafe minorT 8 bank8 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 _ _ _ safe7 audit8
def tab9 : Blob := (.branch 2 (.branch 1 (.data 168646991349410) (.data 23833127055578112)) (.branch 1 (.data 2491421227) (.data 573741)))
def hint9 (ws : List W) :=
  let h := bankHash ws
  tagTable.getD ((grab tab9 (0 + ((h*1692413218+678849731)%4294967291)%9)) ^^^ (grab tab9 (9 + ((h*4192623069+3982447036)%4294967291)%9)) ^^^ (grab tab9 (18 + ((h*3190262152+761680006)%4294967291)%9))) 0
def bank9 : Cache := (.node [56, 146, 292, 448, 65025, 65031, 65097] 0 (.node [56, 146, 186, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103] 0 (.node [56, 146, 292, 448, 65031, 65087, 65097] 0 .leaf .leaf) .leaf))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit9 : bank9.inspect (pricedAudit minorT minorPairs 8 bank8 hint8)=true := by decide +kernel
theorem safe9 : knownSafe minorT 9 bank9 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 8 _ _ _ safe8 audit9
def hint10 (_ : List W) := 0
def bank10 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit10 : bank10.inspect (pricedAudit minorT minorPairs 9 bank9 hint9)=true := by decide +kernel
theorem safe10 : knownSafe minorT 10 bank10 :=
  safe_prices minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 9 _ _ _ safe9 audit10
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
  Wide.chartCheck targets Minor0.minorT Minor0.minorRaw 12 11 9 68123181840 ws)=true := by decide +kernel
theorem no_twelve (C : Circuit) (j : Nat) (hm : Monotone2 C) (hs : C.size ≤ 12)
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
  have branch : Wide.chartCheck targets Minor0.minorT Minor0.minorRaw 12 11 9 68123181840 ws=true := by
    simpa [sep] using checked
  exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor0.lower (nonconstantList _ (by decide +kernel)) branch alive
end PEqualNP.Outside.L_clb_209_aux
