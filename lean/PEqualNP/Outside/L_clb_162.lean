import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_162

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


def goals : Finset W := {855, 64680}
def inputs : List W := [15,240,3840,61440,4369,8738,17476,34952]
def samp (k : Fin 16) : Fin 4 × Fin 4 := (⟨k.val / 4, by omega⟩,⟨k.val % 4, by omega⟩)
def A (u v : Fin 4) := (855 : ℕ).testBit (4 * u.val + v.val)
theorem input_rows : ∀ k : Fin 16,
  inputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by decide +kernel
theorem goal_rows : ∀ k : Fin 16, bit k 855 = A (samp k).1 (samp k).2 ∧
    bit k 64680 = !(A (samp k).1 (samp k).2) := by decide +kernel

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
  apply compile C.gates (fun t => if t = 855 then C.output else j) hg inputs _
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

def targets : List W := [855,64680]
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
def minorT := ([65053, 482] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := (.node [316, 482, 65097, 65175] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := (.node [34, 316, 448, 65097, 65175] 0 (.node [20, 186, 448, 65097, 65319] 90417 (.node [2, 316, 480, 65097, 65175] 0 .leaf .leaf) (.node [32, 316, 450, 65097, 65175] 0 .leaf .leaf)) (.node [146, 316, 482, 65031, 65097] 0 (.node [56, 292, 482, 65097, 65175] 0 .leaf .leaf) .leaf))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := (.node [56, 146, 480, 65031, 65097, 65405] 86339 (.node [32, 146, 316, 480, 65031, 65097] 86339 (.node [8, 56, 292, 450, 65097, 65175] 86339 (.node [2, 186, 292, 448, 65031, 65113] 86323 (.node [2, 56, 292, 450, 65097, 65175] 86339 (.node [2, 56, 292, 448, 65031, 65113] 86323 (.node [2, 56, 146, 448, 65101, 65319] 86337 (.node [2, 32, 316, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [2, 56, 292, 450, 65031, 65113] 91443 (.node [2, 56, 292, 448, 65031, 65497] 86323 .leaf .leaf) .leaf)) (.node [2, 58, 292, 448, 65031, 65113] 86323 (.node [2, 56, 448, 484, 65031, 65113] 86323 (.node [2, 56, 292, 480, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [2, 146, 316, 480, 65031, 65097] 0 .leaf .leaf))) (.node [4, 56, 292, 450, 65097, 65175] 86339 (.node [4, 56, 146, 450, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65113, 65319] 90433 (.node [4, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 480, 65031, 65101] 86337 (.node [4, 56, 146, 480, 65031, 65097] 86337 .leaf .leaf) .leaf)) (.node [4, 186, 292, 448, 65031, 65113] 90417 (.node [4, 146, 316, 480, 65031, 65097] 86337 (.node [4, 60, 146, 480, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [8, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf)))) (.node [20, 56, 146, 448, 65097, 65319] 91441 (.node [16, 56, 292, 450, 65097, 65175] 86323 (.node [16, 56, 292, 450, 65031, 65097] 86323 (.node [16, 56, 146, 448, 65101, 65319] 91441 (.node [8, 146, 316, 480, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [16, 56, 292, 450, 65047, 65097] 86323 (.node [16, 56, 292, 450, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 448, 65031, 65113] 86323 (.node [16, 186, 292, 448, 65031, 65101] 90417 (.node [16, 146, 316, 480, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 186, 292, 480, 65031, 65097] 86323 .leaf .leaf))) (.node [32, 56, 146, 448, 65101, 65319] 86337 (.node [32, 56, 146, 448, 65031, 65101] 86337 (.node [24, 186, 292, 448, 65031, 65113] 86323 (.node [20, 186, 292, 448, 65031, 65097] 90417 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 65063, 65101] 86337 (.node [32, 56, 146, 448, 65031, 65485] 86337 .leaf .leaf) .leaf)) (.node [32, 56, 448, 466, 65031, 65101] 86337 (.node [32, 56, 292, 450, 65097, 65175] 0 (.node [32, 56, 146, 480, 65031, 65101] 90433 .leaf .leaf) .leaf) (.node [32, 146, 316, 450, 65031, 65097] 0 .leaf .leaf))))) (.node [56, 146, 448, 504, 65101, 65319] 86337 (.node [56, 146, 256, 448, 65101, 65319] 86337 (.node [56, 64, 146, 448, 65101, 65319] 86337 (.node [34, 146, 316, 448, 65031, 65097] 0 (.node [34, 56, 292, 448, 65097, 65175] 0 (.node [32, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [56, 60, 146, 480, 65031, 65097] 86339 (.node [56, 58, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [56, 130, 292, 450, 65097, 65175] 86339 (.node [56, 128, 146, 448, 65101, 65319] 86337 (.node [56, 64, 292, 450, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [56, 146, 186, 448, 65101, 65319] 91441 .leaf .leaf))) (.node [56, 146, 316, 448, 65101, 65319] 86337 (.node [56, 146, 292, 480, 65031, 65113] 90433 (.node [56, 146, 292, 450, 65031, 65101] 91443 (.node [56, 146, 292, 448, 65031, 65117] 90433 .leaf .leaf) .leaf) (.node [56, 146, 308, 480, 65031, 65097] 86339 (.node [56, 146, 292, 482, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 448, 480, 65031, 65101] 86337 (.node [56, 146, 448, 466, 65101, 65319] 86337 (.node [56, 146, 438, 448, 65101, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65101, 65319] 86337 .leaf .leaf)))) (.node [56, 146, 448, 65101, 65319, 65343] 86337 (.node [56, 146, 448, 65087, 65101, 65319] 86337 (.node [56, 146, 448, 65031, 65101, 65511] 86337 (.node [56, 146, 448, 65031, 65063, 65101] 86337 (.node [56, 146, 448, 65029, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65063, 65101] 86337 (.node [56, 146, 448, 65031, 65319, 65485] 86337 .leaf .leaf) .leaf)) (.node [56, 146, 448, 65101, 65175, 65319] 86337 (.node [56, 146, 448, 65101, 65149, 65319] 86337 (.node [56, 146, 448, 65101, 65103, 65319] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65247, 65319] 86337 .leaf .leaf))) (.node [56, 146, 448, 65101, 65319, 65485] 86337 (.node [56, 146, 448, 65101, 65319, 65463] 86337 (.node [56, 146, 448, 65101, 65319, 65391] 86337 (.node [56, 146, 448, 65101, 65319, 65389] 86337 .leaf .leaf) .leaf) (.node [56, 146, 448, 65101, 65319, 65479] 86337 .leaf .leaf)) (.node [56, 146, 480, 508, 65031, 65097] 86339 (.node [56, 146, 480, 484, 65031, 65097] 86339 (.node [56, 146, 448, 65101, 65319, 65511] 86337 .leaf .leaf) .leaf) (.node [56, 146, 480, 65031, 65097, 65101] 86339 .leaf .leaf)))))) (.node [146, 186, 316, 480, 65031, 65097] 86339 (.node [56, 292, 450, 65047, 65097] 86339 (.node [56, 292, 448, 506, 65031, 65113] 86323 (.node [56, 256, 292, 450, 65097, 65175] 86323 (.node [56, 186, 292, 448, 65031, 65497] 86323 (.node [56, 150, 292, 450, 65031, 65097] 86339 (.node [56, 146, 480, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 186, 448, 484, 65031, 65113] 86323 (.node [56, 186, 292, 450, 65097, 65175] 86339 .leaf .leaf) .leaf)) (.node [56, 292, 448, 450, 65031, 65113] 86323 (.node [56, 292, 438, 450, 65097, 65175] 86339 (.node [56, 292, 316, 450, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [56, 292, 448, 466, 65101, 65319] 86337 .leaf .leaf))) (.node [56, 292, 450, 65031, 65047, 65097] 86339 (.node [56, 292, 450, 486, 65097, 65175] 86339 (.node [56, 292, 450, 466, 65097, 65175] 86339 (.node [56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65025, 65097, 65175] 86323 (.node [56, 292, 450, 506, 65097, 65175] 86339 .leaf .leaf) .leaf)) (.node [56, 292, 450, 65031, 65097, 65495] 86339 (.node [56, 292, 450, 65031, 65097, 65247] 86339 (.node [56, 292, 450, 65031, 65097, 65113] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65031, 65113] 0 .leaf .leaf)))) (.node [56, 292, 450, 65097, 65175, 65483] 86339 (.node [56, 292, 450, 65097, 65175, 65247] 86339 (.node [56, 292, 450, 65097, 65145, 65175] 86339 (.node [56, 292, 450, 65097, 65103, 65175] 86339 (.node [56, 292, 450, 65087, 65097, 65175] 86323 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65243] 86339 (.node [56, 292, 450, 65097, 65175, 65215] 86323 .leaf .leaf) .leaf)) (.node [56, 292, 450, 65097, 65175, 65463] 86339 (.node [56, 292, 450, 65097, 65175, 65389] 86339 (.node [56, 292, 450, 65097, 65175, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175, 65479] 86339 .leaf .leaf))) (.node [60, 146, 480, 65031, 65097] 86339 (.node [56, 448, 466, 65101, 65319] 86337 (.node [56, 448, 466, 65031, 65101, 65319] 86337 (.node [56, 292, 450, 65097, 65175, 65495] 86339 .leaf .leaf) .leaf) (.node [58, 292, 448, 65031, 65113] 86323 .leaf .leaf)) (.node [128, 146, 316, 480, 65031, 65097] 86337 (.node [64, 186, 292, 448, 65031, 65113] 86323 (.node [64, 146, 316, 480, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [128, 186, 292, 448, 65031, 65113] 86323 .leaf .leaf))))) (.node [186, 292, 316, 448, 65031, 65113] 86323 (.node [146, 316, 480, 65031, 65097, 65103] 86339 (.node [146, 316, 480, 498, 65031, 65097] 86339 (.node [146, 316, 438, 480, 65031, 65097] 86339 (.node [146, 288, 316, 480, 65031, 65097] 86339 (.node [146, 186, 448, 484, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [146, 316, 480, 484, 65031, 65097] 86339 (.node [146, 316, 446, 480, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [146, 316, 480, 65025, 65031, 65097] 86339 (.node [146, 316, 480, 508, 65031, 65097] 86339 (.node [146, 316, 480, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65087, 65097] 86337 .leaf .leaf))) (.node [146, 316, 480, 65031, 65097, 65389] 86339 (.node [146, 316, 480, 65031, 65097, 65243] 86339 (.node [146, 316, 480, 65031, 65097, 65175] 0 (.node [146, 316, 480, 65031, 65097, 65145] 86339 .leaf .leaf) .leaf) (.node [146, 316, 480, 65031, 65097, 65343] 86337 (.node [146, 316, 480, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf)) (.node [146, 316, 480, 65031, 65097, 65513] 86339 (.node [146, 316, 480, 65031, 65097, 65511] 86339 (.node [146, 316, 480, 65031, 65097, 65405] 86339 .leaf .leaf) .leaf) (.node [186, 256, 292, 448, 65031, 65113] 86323 .leaf .leaf)))) (.node [186, 292, 448, 65031, 65113, 65175] 86323 (.node [186, 292, 448, 506, 65031, 65113] 86323 (.node [186, 292, 448, 466, 65031, 65113] 86323 (.node [186, 292, 446, 448, 65031, 65113] 86323 (.node [186, 292, 438, 448, 65031, 65113] 86339 .leaf .leaf) .leaf) (.node [186, 292, 448, 504, 65031, 65113] 86323 (.node [186, 292, 448, 484, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65113, 65119] 86323 (.node [186, 292, 448, 65031, 65087, 65113] 86323 (.node [186, 292, 448, 65025, 65031, 65113] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65145] 86323 .leaf .leaf))) (.node [186, 292, 448, 65031, 65113, 65405] 86323 (.node [186, 292, 448, 65031, 65113, 65275] 86323 (.node [186, 292, 448, 65031, 65113, 65243] 86323 (.node [186, 292, 448, 65031, 65113, 65215] 86323 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113, 65319] 90417 .leaf .leaf)) (.node [186, 316, 448, 65097, 65175, 65319] 0 (.node [186, 292, 448, 65031, 65113, 65497] 86323 (.node [186, 292, 448, 65031, 65113, 65479] 86323 .leaf .leaf) .leaf) (.node [186, 448, 484, 65031, 65113] 86323 .leaf .leaf)))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := (.node [32, 146, 316, 448, 466, 65031, 65097] 86339 (.node [4, 56, 146, 448, 65097, 65103, 65319] 86337 (.node [2, 56, 292, 448, 65097, 65175, 65389] 86339 (.node [2, 56, 256, 292, 448, 65097, 65175] 86323 (.node [2, 32, 56, 292, 448, 65097, 65175] 0 (.node [2, 16, 56, 292, 448, 65047, 65097] 86323 (.node [2, 16, 56, 292, 448, 65031, 65097] 86323 (.node [2, 4, 56, 292, 448, 65097, 65175] 86339 (.node [2, 4, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf) (.node [2, 8, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 16, 56, 292, 448, 65031, 65481] 86323 (.node [2, 16, 56, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [2, 16, 58, 292, 448, 65031, 65097] 86323 (.node [2, 16, 56, 292, 450, 65031, 65097] 91443 (.node [2, 16, 56, 292, 448, 65097, 65175] 86323 .leaf .leaf) (.node [2, 16, 56, 448, 484, 65031, 65097] 86323 .leaf .leaf)) (.node [2, 18, 56, 292, 448, 65031, 65097] 86339 (.node [2, 16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf))) (.node [2, 56, 146, 292, 448, 65097, 65175] 86339 (.node [2, 56, 128, 292, 448, 65097, 65175] 86323 (.node [2, 56, 58, 292, 448, 65097, 65175] 86339 (.node [2, 32, 146, 316, 448, 65031, 65097] 0 .leaf .leaf) (.node [2, 56, 64, 292, 448, 65097, 65175] 86323 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 65031, 65113] 91443 (.node [2, 56, 146, 292, 448, 65031, 65101] 91443 .leaf .leaf) .leaf)) (.node [2, 56, 146, 292, 480, 65031, 65097] 0 (.node [2, 56, 146, 292, 450, 65097, 65175] 91443 (.node [2, 56, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 186, 292, 448, 65097, 65175] 86339 (.node [2, 56, 150, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)))) (.node [2, 56, 292, 448, 65031, 65097, 65495] 86339 (.node [2, 56, 292, 448, 484, 65097, 65175] 86339 (.node [2, 56, 292, 448, 450, 65097, 65175] 86339 (.node [2, 56, 292, 316, 448, 65097, 65175] 0 (.node [2, 56, 292, 294, 448, 65097, 65175] 86339 .leaf .leaf) (.node [2, 56, 292, 438, 448, 65097, 65175] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 466, 65097, 65175] 86339 (.node [2, 56, 292, 448, 464, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [2, 56, 292, 448, 65031, 65097, 65113] 86339 (.node [2, 56, 292, 448, 65025, 65097, 65175] 86323 (.node [2, 56, 292, 448, 504, 65097, 65175] 86339 .leaf .leaf) (.node [2, 56, 292, 448, 65031, 65047, 65097] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 65031, 65097, 65247] 86339 (.node [2, 56, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf))) (.node [2, 56, 292, 448, 65097, 65145, 65175] 86339 (.node [2, 56, 292, 448, 65087, 65097, 65175] 86323 (.node [2, 56, 292, 448, 65031, 65175, 65481] 86339 (.node [2, 56, 292, 448, 65031, 65113] 0 .leaf .leaf) (.node [2, 56, 292, 448, 65047, 65097] 86339 .leaf .leaf)) (.node [2, 56, 292, 448, 65097, 65103, 65175] 86339 (.node [2, 56, 292, 448, 65097, 65099, 65175] 86339 .leaf .leaf) .leaf)) (.node [2, 56, 292, 448, 65097, 65175, 65243] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65215] 86323 (.node [2, 56, 292, 448, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [2, 56, 292, 448, 65097, 65175, 65319] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65247] 86339 .leaf .leaf) .leaf))))) (.node [4, 56, 146, 186, 448, 65097, 65319] 91441 (.node [4, 32, 56, 146, 448, 65031, 65101] 86337 (.node [2, 56, 292, 450, 65031, 65097, 65243] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65495] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65479] 86339 (.node [2, 56, 292, 448, 65097, 65175, 65463] 86339 .leaf .leaf) (.node [2, 56, 292, 448, 65097, 65175, 65481] 86339 .leaf .leaf)) (.node [2, 56, 292, 450, 65031, 65097, 65175] 95555 (.node [2, 56, 292, 450, 466, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [4, 16, 56, 146, 448, 65097, 65319] 91441 (.node [2, 56, 448, 484, 65031, 65097, 65175] 86339 (.node [2, 56, 292, 450, 65097, 65175] 95555 .leaf .leaf) (.node [4, 8, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 32, 56, 146, 448, 65031, 65097] 86337 (.node [4, 16, 186, 292, 448, 65031, 65097] 90417 .leaf .leaf) .leaf))) (.node [4, 32, 146, 316, 448, 65031, 65097] 86337 (.node [4, 32, 56, 146, 480, 65031, 65097] 90433 (.node [4, 32, 56, 146, 448, 65063, 65097] 86337 (.node [4, 32, 56, 146, 448, 65031, 65481] 86337 .leaf .leaf) (.node [4, 32, 56, 146, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 32, 60, 146, 448, 65031, 65097] 86337 (.node [4, 32, 56, 448, 466, 65031, 65097] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 64, 146, 448, 65097, 65319] 86337 (.node [4, 56, 60, 146, 448, 65097, 65319] 86337 (.node [4, 36, 56, 146, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 150, 448, 65097, 65319] 86337 (.node [4, 56, 128, 146, 448, 65097, 65319] 86337 .leaf .leaf) .leaf)))) (.node [4, 56, 146, 448, 480, 65031, 65097] 86337 (.node [4, 56, 146, 292, 450, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65485] 86337 (.node [4, 56, 146, 292, 448, 65031, 65101] 86337 (.node [4, 56, 146, 256, 448, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65113] 90433 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65101, 65319] 86337 (.node [4, 56, 146, 292, 448, 65097, 65319] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 146, 438, 448, 65097, 65319] 86339 (.node [4, 56, 146, 294, 448, 65031, 65097] 86339 (.node [4, 56, 146, 292, 480, 65031, 65097] 90433 .leaf .leaf) (.node [4, 56, 146, 316, 448, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 466, 65097, 65319] 86337 (.node [4, 56, 146, 448, 452, 65097, 65319] 86337 .leaf .leaf) .leaf))) (.node [4, 56, 146, 448, 65031, 65097, 65511] 86337 (.node [4, 56, 146, 448, 65025, 65097, 65319] 86337 (.node [4, 56, 146, 448, 484, 65097, 65319] 86337 (.node [4, 56, 146, 448, 484, 65031, 65101] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 504, 65097, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65031, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65031, 65063, 65097] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65063, 65097] 86337 (.node [4, 56, 146, 448, 65031, 65319, 65481] 86337 (.node [4, 56, 146, 448, 65031, 65101, 65319] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 448, 65097, 65101, 65319] 86337 (.node [4, 56, 146, 448, 65087, 65097, 65319] 86337 .leaf .leaf) .leaf)))))) (.node [16, 186, 292, 448, 464, 65031, 65097] 86323 (.node [16, 56, 58, 292, 448, 65031, 65097] 86323 (.node [4, 56, 292, 448, 466, 65031, 65101] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65391] 86337 (.node [4, 56, 146, 448, 65097, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65175, 65319] 86337 (.node [4, 56, 146, 448, 65097, 65145, 65319] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65243, 65319] 86337 .leaf .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65389] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65343] 86337 .leaf .leaf) .leaf)) (.node [4, 56, 146, 448, 65097, 65319, 65511] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65479] 86337 (.node [4, 56, 146, 448, 65097, 65319, 65463] 86337 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319, 65481] 86337 .leaf .leaf)) (.node [4, 56, 146, 480, 65031, 65097] 0 (.node [4, 56, 146, 448, 65101, 65319] 86337 .leaf .leaf) .leaf))) (.node [8, 56, 146, 292, 448, 65031, 65101] 86337 (.node [6, 56, 146, 292, 448, 65031, 65097] 86339 (.node [4, 56, 448, 466, 65031, 65097, 65319] 86337 (.node [4, 56, 292, 448, 466, 65097, 65319] 86337 .leaf .leaf) (.node [4, 56, 448, 466, 65097, 65319] 86337 .leaf .leaf)) (.node [8, 32, 146, 316, 448, 65031, 65097] 86337 (.node [8, 16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [16, 18, 56, 292, 448, 65031, 65097] 86323 (.node [8, 56, 146, 292, 480, 65031, 65097] 86339 (.node [8, 56, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 32, 186, 292, 448, 65031, 65097] 86323 (.node [16, 32, 146, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)))) (.node [16, 56, 292, 448, 506, 65031, 65097] 86323 (.node [16, 56, 178, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 450, 65031, 65097] 91443 (.node [16, 56, 146, 292, 448, 65031, 65113] 86323 (.node [16, 56, 146, 292, 448, 65031, 65101] 91443 .leaf .leaf) (.node [16, 56, 146, 292, 448, 65031, 65497] 86323 .leaf .leaf)) (.node [16, 56, 146, 448, 484, 65031, 65113] 86323 (.node [16, 56, 146, 292, 480, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [16, 56, 186, 448, 484, 65031, 65097] 86323 (.node [16, 56, 186, 292, 448, 65031, 65113] 86323 (.node [16, 56, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) (.node [16, 56, 186, 292, 448, 65031, 65481] 86323 .leaf .leaf)) (.node [16, 56, 292, 448, 466, 65031, 65113] 86323 (.node [16, 56, 292, 448, 450, 65031, 65097] 86323 .leaf .leaf) .leaf))) (.node [16, 146, 186, 448, 484, 65031, 65097] 86323 (.node [16, 128, 186, 292, 448, 65031, 65097] 86323 (.node [16, 58, 292, 448, 65031, 65097] 86323 (.node [16, 56, 292, 450, 65031, 65097] 0 .leaf .leaf) (.node [16, 64, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 146, 186, 292, 448, 65031, 65113] 86323 (.node [16, 146, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 316, 448, 65031, 65097] 86323 (.node [16, 186, 292, 308, 448, 65031, 65097] 86323 (.node [16, 186, 256, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf) (.node [16, 186, 292, 446, 448, 65031, 65097] 86323 (.node [16, 186, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))) (.node [32, 56, 146, 292, 448, 65031, 65101] 90433 (.node [16, 186, 292, 448, 65031, 65097, 65243] 86323 (.node [16, 186, 292, 448, 65031, 65087, 65097] 86323 (.node [16, 186, 292, 448, 506, 65031, 65097] 86323 (.node [16, 186, 292, 448, 484, 65031, 65097] 86323 (.node [16, 186, 292, 448, 466, 65031, 65097] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 504, 65031, 65097] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65047, 65097] 86323 (.node [16, 186, 292, 448, 65025, 65031, 65097] 86323 .leaf .leaf) .leaf)) (.node [16, 186, 292, 448, 65031, 65097, 65145] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65103] 86323 (.node [16, 186, 292, 448, 65031, 65097] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 65031, 65097, 65113] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65097, 65215] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65175] 86323 .leaf .leaf) .leaf))) (.node [16, 186, 448, 484, 65031, 65097] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65479] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65319] 90417 (.node [16, 186, 292, 448, 65031, 65097, 65275] 86323 .leaf .leaf) (.node [16, 186, 292, 448, 65031, 65097, 65389] 86323 .leaf .leaf)) (.node [16, 186, 292, 448, 65031, 65113] 86323 (.node [16, 186, 292, 448, 65031, 65097, 65481] 86323 .leaf .leaf) .leaf)) (.node [24, 56, 146, 292, 448, 65031, 65113] 86339 (.node [20, 56, 146, 292, 448, 65031, 65097] 0 (.node [18, 56, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 60, 146, 448, 65031, 65097] 86339 (.node [32, 36, 56, 146, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)))) (.node [32, 56, 146, 480, 484, 65031, 65097] 86339 (.node [32, 56, 146, 316, 480, 65031, 65097] 98627 (.node [32, 56, 146, 308, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 450, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65113] 90433 .leaf .leaf) (.node [32, 56, 146, 292, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 316, 448, 65031, 65481] 86339 (.node [32, 56, 146, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [32, 56, 146, 448, 65031, 65097, 65101] 86339 (.node [32, 56, 146, 448, 508, 65031, 65097] 86339 (.node [32, 56, 146, 448, 452, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [32, 56, 146, 448, 65031, 65101] 0 (.node [32, 56, 146, 448, 65031, 65097, 65405] 86339 .leaf .leaf) .leaf))) (.node [32, 146, 186, 316, 448, 65031, 65097] 86339 (.node [32, 64, 146, 316, 448, 65031, 65097] 86337 (.node [32, 56, 316, 448, 466, 65031, 65097] 86339 (.node [32, 56, 146, 480, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [32, 60, 146, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 146, 178, 316, 448, 65031, 65097] 86339 (.node [32, 128, 146, 316, 448, 65031, 65097] 86337 .leaf .leaf) .leaf)) (.node [32, 146, 292, 316, 480, 65031, 65097] 90433 (.node [32, 146, 292, 316, 448, 65031, 65097] 86339 (.node [32, 146, 256, 316, 448, 65031, 65097] 86337 .leaf .leaf) .leaf) (.node [32, 146, 316, 446, 448, 65031, 65097] 86339 (.node [32, 146, 316, 438, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))))) (.node [56, 146, 292, 448, 65097, 65101, 65319] 86339 (.node [56, 146, 292, 316, 448, 65031, 65113] 86339 (.node [56, 60, 146, 448, 65031, 65097, 65319] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65319] 86339 (.node [32, 146, 316, 448, 65031, 65087, 65097] 86337 (.node [32, 146, 316, 448, 508, 65031, 65097] 86339 (.node [32, 146, 316, 448, 484, 65031, 65097] 86339 (.node [32, 146, 316, 448, 480, 65031, 65097] 86339 .leaf .leaf) (.node [32, 146, 316, 448, 504, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65063, 65097] 86339 (.node [32, 146, 316, 448, 65025, 65031, 65097] 86339 .leaf .leaf) .leaf)) (.node [32, 146, 316, 448, 65031, 65097, 65145] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65103] 86339 (.node [32, 146, 316, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 146, 316, 448, 65031, 65097, 65129] 86339 .leaf .leaf)) (.node [32, 146, 316, 448, 65031, 65097, 65243] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf))) (.node [34, 56, 146, 292, 448, 65031, 65097] 0 (.node [32, 146, 316, 448, 65031, 65097, 65479] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65389] 86339 (.node [32, 146, 316, 448, 65031, 65097, 65343] 86337 .leaf .leaf) (.node [32, 146, 316, 448, 65031, 65097, 65405] 86339 .leaf .leaf)) (.node [32, 146, 316, 480, 65031, 65097] 98627 (.node [32, 146, 316, 448, 65031, 65097, 65481] 86339 .leaf .leaf) .leaf)) (.node [56, 58, 146, 292, 450, 65031, 65097] 86339 (.node [48, 56, 146, 292, 448, 65031, 65097] 86339 (.node [36, 56, 146, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 60, 146, 292, 448, 65031, 65101] 86339 (.node [56, 58, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf)))) (.node [56, 146, 186, 292, 448, 65031, 65113] 0 (.node [56, 128, 146, 292, 480, 65031, 65097] 86339 (.node [56, 64, 146, 292, 480, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65113] 86323 (.node [56, 64, 146, 292, 448, 65031, 65101] 86337 .leaf .leaf) (.node [56, 64, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 128, 146, 292, 448, 65031, 65113] 86323 (.node [56, 128, 146, 292, 448, 65031, 65101] 86337 .leaf .leaf) .leaf)) (.node [56, 146, 178, 292, 480, 65031, 65097] 86339 (.node [56, 146, 150, 292, 448, 65031, 65101] 86339 (.node [56, 130, 146, 292, 450, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 150, 292, 448, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65101] 0 (.node [56, 146, 186, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 288, 292, 480, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65101] 86337 (.node [56, 146, 186, 292, 480, 65031, 65097] 86339 (.node [56, 146, 186, 292, 450, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 190, 292, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 146, 256, 292, 450, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65113] 86323 .leaf .leaf) .leaf)) (.node [56, 146, 292, 308, 448, 65031, 65113] 86339 (.node [56, 146, 292, 294, 450, 65031, 65097] 86339 (.node [56, 146, 292, 294, 448, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65101] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) .leaf))))) (.node [56, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 484, 65031, 65101] 86339 (.node [56, 146, 292, 438, 480, 65031, 65097] 86339 (.node [56, 146, 292, 438, 448, 65031, 65101] 86339 (.node [56, 146, 292, 316, 480, 65031, 65097] 0 (.node [56, 146, 292, 316, 450, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 318, 448, 65031, 65097] 86323 .leaf .leaf)) (.node [56, 146, 292, 438, 450, 65031, 65097] 86339 (.node [56, 146, 292, 438, 448, 65031, 65113] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 464, 65031, 65113] 86323 (.node [56, 146, 292, 448, 450, 65097, 65175] 86339 (.node [56, 146, 292, 446, 448, 65031, 65097] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 452, 65031, 65101] 86337 .leaf .leaf)) (.node [56, 146, 292, 448, 466, 65031, 65113] 86339 (.node [56, 146, 292, 448, 466, 65031, 65101] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65087, 65101] 86337 (.node [56, 146, 292, 448, 65025, 65031, 65113] 86323 (.node [56, 146, 292, 448, 504, 65031, 65101] 86339 (.node [56, 146, 292, 448, 484, 65031, 65113] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 504, 65031, 65113] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65047, 65113] 86339 (.node [56, 146, 292, 448, 65029, 65031, 65101] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65113] 86323 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65215] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65207] 86337 .leaf .leaf) .leaf)))) (.node [56, 146, 292, 448, 65031, 65113, 65119] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65471] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65343] 86323 (.node [56, 146, 292, 448, 65031, 65097, 65335] 86337 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65463] 86337 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65101, 65149] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65103] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65101, 65389] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65319] 0 (.node [56, 146, 292, 448, 65031, 65101, 65247] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65101, 65485] 86339 (.node [56, 146, 292, 448, 65031, 65101, 65479] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65113, 65497] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65319] 0 (.node [56, 146, 292, 448, 65031, 65113, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65145] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65113, 65243] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65113, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65113, 65405] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65047, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65497] 86339 (.node [56, 146, 292, 448, 65031, 65485] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65097, 65099, 65175] 86339 (.node [56, 146, 292, 448, 65063, 65097, 65175] 86339 .leaf .leaf) .leaf)))))) (.node [56, 146, 448, 65097, 65175, 65319, 65389] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65175] 0 (.node [56, 146, 292, 450, 486, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65101, 65319] 0 (.node [56, 146, 292, 448, 65097, 65175, 65511] 86339 (.node [56, 146, 292, 448, 65097, 65175, 65391] 86323 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65247, 65319] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 466, 65031, 65097] 86339 (.node [56, 146, 292, 448, 65175, 65319, 65481] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65099] 86339 (.node [56, 146, 292, 450, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 450, 506, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65087, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65103] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 480, 484, 65031, 65097] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 450, 65031, 65097, 65243] 86339 .leaf .leaf) (.node [56, 146, 292, 450, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 146, 292, 450, 65097, 65175] 0 (.node [56, 146, 292, 450, 65031, 65097, 65483] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 292, 480, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 480, 504, 65031, 65097] 86339 (.node [56, 146, 292, 480, 498, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 480, 65031, 65087, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65063, 65097] 86339 .leaf .leaf) .leaf)))) (.node [56, 146, 316, 448, 65031, 65319, 65481] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65243] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65129] 86339 .leaf .leaf) (.node [56, 146, 292, 480, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [56, 146, 292, 480, 65031, 65097, 65389] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 316, 448, 480, 65031, 65097] 86339 (.node [56, 146, 294, 316, 448, 65031, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65097, 65513] 86339 .leaf .leaf) (.node [56, 146, 308, 448, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [56, 146, 316, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 316, 448, 65031, 65063, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 448, 484, 65097, 65175, 65319] 86339 (.node [56, 146, 448, 452, 65031, 65097, 65319] 86337 (.node [56, 146, 316, 448, 65097, 65175, 65319] 0 (.node [56, 146, 316, 448, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 316, 480, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 448, 484, 65031, 65113] 86339 (.node [56, 146, 448, 484, 65031, 65101] 86339 .leaf .leaf) .leaf)) (.node [56, 146, 448, 65031, 65097, 65319, 65405] 86339 (.node [56, 146, 448, 65031, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 508, 65031, 65097, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 448, 65097, 65101, 65319] 86339 (.node [56, 146, 448, 65031, 65101, 65319] 0 .leaf .leaf) .leaf))))) (.node [56, 316, 448, 466, 65031, 65097, 65319] 86339 (.node [56, 186, 292, 448, 65097, 65175, 65319] 0 (.node [56, 186, 292, 448, 65031, 65047, 65097] 86339 (.node [56, 150, 186, 292, 448, 65031, 65097] 86339 (.node [56, 146, 480, 484, 65031, 65097] 86339 (.node [56, 146, 448, 65101, 65319] 0 .leaf .leaf) (.node [56, 146, 480, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 464, 65031, 65097] 86323 (.node [56, 178, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf)) (.node [56, 186, 292, 448, 65031, 65113] 0 (.node [56, 186, 292, 448, 65031, 65097, 65247] 86339 (.node [56, 186, 292, 448, 65031, 65097, 65113] 86339 .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65495] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 65097, 65103, 65175] 86339 (.node [56, 186, 292, 448, 65031, 65175, 65481] 86339 .leaf .leaf) .leaf))) (.node [56, 292, 448, 466, 65097, 65175, 65319] 86339 (.node [56, 292, 448, 450, 65097, 65175] 86339 (.node [56, 186, 448, 484, 65031, 65097, 65175] 86339 (.node [56, 186, 292, 448, 65097, 65175, 65479] 86339 .leaf .leaf) (.node [56, 292, 448, 450, 65031, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65113] 86339 (.node [56, 292, 448, 466, 65031, 65101] 86339 .leaf .leaf) .leaf)) (.node [56, 292, 450, 65031, 65097, 65175] 0 (.node [56, 292, 450, 466, 65031, 65097] 86339 (.node [56, 292, 448, 506, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 292, 450, 65097, 65175] 0 (.node [56, 292, 450, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf)))) (.node [146, 292, 316, 448, 65031, 65097, 65129] 86339 (.node [146, 186, 292, 448, 65031, 65097, 65405] 86339 (.node [146, 186, 292, 308, 448, 65031, 65097] 86339 (.node [60, 146, 186, 292, 448, 65031, 65097] 86339 (.node [58, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf) (.node [146, 178, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 186, 292, 448, 65031, 65097, 65113] 86339 (.node [146, 186, 292, 316, 448, 65031, 65481] 86339 .leaf .leaf) .leaf)) (.node [146, 186, 316, 448, 65031, 65097, 65319] 0 (.node [146, 186, 316, 448, 484, 65031, 65097] 86339 (.node [146, 186, 292, 448, 65031, 65113] 0 .leaf .leaf) .leaf) (.node [146, 292, 316, 448, 506, 65031, 65097] 86339 (.node [146, 292, 316, 448, 480, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [186, 292, 316, 448, 466, 65031, 65097] 86339 (.node [146, 316, 448, 504, 65031, 65097, 65319] 86339 (.node [146, 292, 316, 480, 65031, 65097] 0 (.node [146, 292, 316, 448, 65031, 65097, 65275] 86337 .leaf .leaf) (.node [146, 316, 448, 480, 65031, 65097] 86339 .leaf .leaf)) (.node [146, 316, 480, 65031, 65097] 0 (.node [146, 316, 448, 65031, 65097, 65145, 65319] 86305 .leaf .leaf) .leaf)) (.node [186, 292, 448, 65031, 65097, 65113] 86339 (.node [186, 292, 316, 448, 65031, 65097, 65243] 86339 (.node [186, 292, 316, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [186, 292, 448, 65031, 65113] 0 (.node [186, 292, 448, 65031, 65097, 65145, 65175] 86339 .leaf .leaf) .leaf))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := (.node [32, 146, 316, 448, 65031, 65097] 0 (.node [4, 56, 292, 448, 466, 65031, 65097] 86339 (.node [2, 56, 292, 448, 65031, 65097, 65243] 86339 (.node [2, 56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [2, 56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [2, 32, 56, 146, 292, 448, 65031, 65097] 0 (.node [2, 16, 56, 146, 292, 448, 65031, 65097] 91443 (.node [2, 8, 56, 146, 292, 448, 65031, 65097] 86339 (.node [2, 4, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [2, 16, 56, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [2, 56, 64, 146, 292, 448, 65031, 65097] 86339 (.node [2, 56, 58, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 128, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [2, 56, 146, 292, 448, 450, 65031, 65097] 86339 (.node [2, 56, 146, 292, 316, 448, 65031, 65097] 0 (.node [2, 56, 146, 292, 294, 448, 65031, 65097] 86339 (.node [2, 56, 146, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [2, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf)))) (.node [2, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65099] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097] 86339 (.node [2, 56, 146, 292, 448, 65031, 65087, 65097] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [2, 56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf) (.node [2, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [2, 56, 146, 292, 450, 65031, 65097] 0 (.node [2, 56, 146, 292, 448, 65031, 65481] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [2, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [2, 56, 146, 292, 448, 65097, 65175] 0 .leaf .leaf)) (.node [2, 56, 292, 448, 466, 65031, 65097] 86339 (.node [2, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [2, 56, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))))) (.node [4, 56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [4, 56, 146, 150, 292, 448, 65031, 65097] 86339 (.node [4, 32, 56, 146, 448, 65031, 65097] 0 (.node [4, 16, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 8, 56, 146, 292, 448, 65031, 65097] 86337 (.node [2, 56, 292, 448, 65097, 65175] 0 .leaf .leaf) .leaf) (.node [4, 32, 56, 146, 292, 448, 65031, 65097] 90433 .leaf .leaf)) (.node [4, 56, 64, 146, 292, 448, 65031, 65097] 86337 (.node [4, 56, 60, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 128, 146, 292, 448, 65031, 65097] 86337 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 452, 65031, 65097] 86337 (.node [4, 56, 146, 292, 316, 448, 65031, 65097] 86339 (.node [4, 56, 146, 256, 292, 448, 65031, 65097] 86337 (.node [4, 56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf)))) (.node [4, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65101] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097] 86339 (.node [4, 56, 146, 292, 448, 65031, 65087, 65097] 86337 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [4, 56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [4, 56, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf))) (.node [4, 56, 146, 292, 448, 65097, 65319] 0 (.node [4, 56, 146, 292, 448, 65031, 65101] 0 (.node [4, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [4, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf) .leaf) (.node [4, 56, 146, 292, 448, 65031, 65481] 86339 .leaf .leaf)) (.node [4, 56, 146, 448, 65031, 65097, 65319] 0 (.node [4, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319] 0 .leaf .leaf)))))) (.node [16, 56, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [16, 56, 64, 146, 292, 448, 65031, 65097] 86323 (.node [8, 56, 146, 292, 448, 65031, 65097] 86339 (.node [8, 56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [8, 32, 56, 146, 292, 448, 65031, 65097] 86339 (.node [8, 16, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [8, 56, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [8, 56, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [8, 56, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [16, 32, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf))) (.node [16, 56, 146, 292, 316, 448, 65031, 65097] 86339 (.node [16, 56, 146, 256, 292, 448, 65031, 65097] 86323 (.node [16, 56, 146, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 128, 146, 292, 448, 65031, 65097] 86323 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 308, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 464, 65031, 65097] 86323 (.node [16, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [16, 56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf)))) (.node [16, 56, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 448, 65031, 65047, 65097] 86339 (.node [16, 56, 146, 292, 448, 65025, 65031, 65097] 86323 (.node [16, 56, 146, 292, 448, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65031, 65087, 65097] 86323 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 65031, 65097, 65113] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) (.node [16, 56, 146, 292, 448, 65031, 65097, 65145] 86339 .leaf .leaf))) (.node [16, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097, 65319] 0 (.node [16, 56, 146, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf) (.node [16, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [16, 56, 146, 292, 448, 65031, 65481] 86339 (.node [16, 56, 146, 292, 448, 65031, 65113] 0 .leaf .leaf) (.node [16, 56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf))))) (.node [32, 56, 146, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 316, 448, 65031, 65097] 0 (.node [32, 56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [16, 186, 292, 448, 65031, 65097] 0 (.node [16, 146, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 64, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 186, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 178, 292, 448, 65031, 65097] 86339 .leaf .leaf) (.node [32, 56, 146, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [32, 56, 146, 292, 448, 504, 65031, 65097] 86339 (.node [32, 56, 146, 292, 448, 480, 65031, 65097] 86339 (.node [32, 56, 146, 292, 448, 466, 65031, 65097] 86339 (.node [32, 56, 146, 292, 438, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [32, 56, 146, 292, 448, 484, 65031, 65097] 86339 .leaf .leaf)) (.node [32, 56, 146, 292, 448, 65031, 65063, 65097] 86339 (.node [32, 56, 146, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf) (.node [32, 56, 146, 292, 448, 65031, 65087, 65097] 86339 .leaf .leaf)))) (.node [32, 56, 146, 292, 448, 65031, 65097, 65481] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65129] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) .leaf) (.node [32, 56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [32, 56, 146, 292, 448, 65031, 65097, 65389] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [32, 56, 146, 292, 448, 65031, 65097, 65479] 86339 .leaf .leaf))) (.node [32, 56, 146, 448, 484, 65031, 65097] 86339 (.node [32, 56, 146, 292, 480, 65031, 65097] 0 (.node [32, 56, 146, 292, 448, 65031, 65481] 86339 .leaf .leaf) (.node [32, 56, 146, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [32, 56, 292, 448, 466, 65031, 65097] 86339 (.node [32, 56, 146, 448, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [32, 146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf))))))) (.node [56, 146, 292, 448, 484, 65031, 65097, 65319] 86339 (.node [56, 146, 256, 292, 316, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 466, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 64, 146, 186, 292, 448, 65031, 65097] 86339 (.node [56, 60, 146, 292, 448, 65031, 65097] 86339 (.node [56, 58, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 64, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 128, 146, 186, 292, 448, 65031, 65097] 86339 (.node [56, 64, 146, 292, 448, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 128, 146, 292, 316, 448, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 186, 256, 292, 448, 65031, 65097] 86339 (.node [56, 146, 150, 292, 448, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 178, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 438, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 316, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 186, 292, 446, 448, 65031, 65097] 86339 .leaf .leaf)))) (.node [56, 146, 186, 292, 448, 65031, 65097, 65215] 86339 (.node [56, 146, 186, 292, 448, 65031, 65087, 65097] 86339 (.node [56, 146, 186, 292, 448, 506, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 504, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65097, 65145] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))) (.node [56, 146, 186, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 186, 292, 448, 65031, 65097, 65275] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65243] 86339 .leaf .leaf) .leaf) (.node [56, 146, 186, 292, 448, 65031, 65097, 65389] 86339 .leaf .leaf)) (.node [56, 146, 186, 292, 448, 65031, 65481] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097, 65481] 86339 .leaf .leaf) (.node [56, 146, 186, 448, 484, 65031, 65097] 86339 .leaf .leaf))))) (.node [56, 146, 292, 316, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 316, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 308, 448, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097, 65319] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097, 65175] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 294, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 316, 446, 448, 65031, 65097] 86339 (.node [56, 146, 292, 316, 438, 448, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 316, 448, 466, 65031, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 316, 448, 65031, 65097, 65103] 86339 (.node [56, 146, 292, 316, 448, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 508, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 504, 65031, 65097] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65087, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 316, 448, 65031, 65097, 65175] 0 (.node [56, 146, 292, 316, 448, 65031, 65097, 65145] 86339 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65243] 86339 .leaf .leaf)))) (.node [56, 146, 292, 446, 448, 65031, 65097] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65481] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65405] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65389] 86339 (.node [56, 146, 292, 316, 448, 65031, 65097, 65343] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097, 65479] 86339 .leaf .leaf)) (.node [56, 146, 292, 438, 448, 65031, 65097, 65175] 86339 (.node [56, 146, 292, 316, 448, 65031, 65481] 86339 .leaf .leaf) (.node [56, 146, 292, 438, 448, 65031, 65097, 65319] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 466, 65031, 65097, 65175] 86339 (.node [56, 146, 292, 448, 452, 65031, 65097] 86339 (.node [56, 146, 292, 448, 450, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 464, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 480, 65031, 65097] 86339 (.node [56, 146, 292, 448, 466, 65031, 65097, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 484, 65031, 65097, 65175] 86339 .leaf .leaf)))))) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65463] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65063, 65097] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097] 86339 (.node [56, 146, 292, 448, 506, 65031, 65097] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 504, 65031, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 508, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65025, 65031, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097, 65175] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65047, 65097] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65103, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65099] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097, 65175] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65101] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65113] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65129] 86339 .leaf .leaf)))) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65243] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65215] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65145, 65319] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65247] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65463] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65389] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175, 65479] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65275] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65243, 65319] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65215] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175, 65495] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65247] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65389] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65343] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65319, 65391] 86339 .leaf .leaf))))) (.node [56, 146, 292, 450, 65031, 65097] 0 (.node [56, 146, 292, 448, 65031, 65097, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65391] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65511] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65319, 65479] 86339 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65343] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65463] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65405] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65495] 86339 .leaf .leaf))) (.node [56, 146, 292, 448, 65097, 65103, 65175] 86339 (.node [56, 146, 292, 448, 65031, 65175, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65113] 0 (.node [56, 146, 292, 448, 65031, 65101] 0 .leaf .leaf) .leaf) (.node [56, 146, 292, 448, 65031, 65319, 65481] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65097, 65175, 65319] 0 (.node [56, 146, 292, 448, 65097, 65103, 65319] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65097, 65175, 65479] 86339 .leaf .leaf)))) (.node [56, 186, 292, 448, 65031, 65097, 65243] 86339 (.node [56, 146, 448, 484, 65031, 65097, 65319] 86339 (.node [56, 146, 316, 448, 65031, 65097, 65319] 0 (.node [56, 146, 316, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 480, 65031, 65097] 0 .leaf .leaf) .leaf) (.node [56, 146, 448, 484, 65031, 65097, 65175] 86339 .leaf .leaf)) (.node [56, 186, 292, 448, 466, 65031, 65097] 86339 (.node [56, 146, 448, 65031, 65097, 65319, 65389] 86339 .leaf .leaf) (.node [56, 186, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf))) (.node [146, 186, 292, 316, 448, 65031, 65097] 0 (.node [56, 292, 448, 466, 65031, 65097, 65175] 86339 (.node [56, 292, 316, 448, 466, 65031, 65097] 86339 .leaf .leaf) (.node [56, 292, 448, 466, 65031, 65097, 65319] 86339 .leaf .leaf)) (.node [146, 292, 316, 448, 504, 65031, 65097] 86339 (.node [146, 186, 292, 448, 65031, 65097, 65145] 86339 .leaf .leaf) (.node [146, 292, 316, 448, 65031, 65097, 65145] 86339 .leaf .leaf))))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
def bank7 : Cache := (.node [56, 146, 292, 448, 504, 65031, 65097] 86339 (.node [56, 128, 146, 292, 448, 65031, 65097] 86339 (.node [16, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 0 (.node [2, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [8, 56, 146, 292, 448, 65031, 65097] 86339 .leaf .leaf)) (.node [56, 64, 146, 292, 448, 65031, 65097] 86339 (.node [32, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 438, 448, 65031, 65097] 86339 (.node [56, 146, 256, 292, 448, 65031, 65097] 86339 (.node [56, 146, 186, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 484, 65031, 65097] 86339 (.node [56, 146, 292, 448, 466, 65031, 65097] 86339 .leaf .leaf) .leaf))) (.node [56, 146, 292, 448, 65031, 65097, 65319] 0 (.node [56, 146, 292, 448, 65031, 65097, 65145] 86339 (.node [56, 146, 292, 448, 65031, 65087, 65097] 86339 (.node [56, 146, 292, 448, 65025, 65031, 65097] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65103] 86339 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65243] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf) .leaf)) (.node [56, 146, 292, 448, 65031, 65481] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65479] 86339 (.node [56, 146, 292, 448, 65031, 65097, 65389] 86339 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65481] 86339 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65097] 86339 (.node [56, 146, 448, 484, 65031, 65097] 86339 .leaf .leaf) .leaf))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (audit minorT minorPairs 6 bank6)=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ safe6 audit7
def bank8 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit8 : bank8.inspect (audit minorT minorPairs 7 bank7)=true := by decide +kernel
theorem safe8 : knownSafe minorT 8 bank8 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 _ _ safe7 audit8
theorem lower : ¬ build basicOps minorT.toFinset 8 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 8 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 8 bank8 safe8 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 8 bank8)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 8 bank8)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor0

namespace Minor1
def minorT := ([10, 65525] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
def bank7 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 81970 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (audit minorT minorPairs 6 bank6)=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ safe6 audit7
theorem lower : ¬ build basicOps minorT.toFinset 7 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 7 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 bank7 safe7 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 7 bank7)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 7 bank7)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor1

namespace Minor2
def minorT := ([65035, 500] : List W)
def minorRaw := ([65031, 56, 448, 65097, 146, 292] : List W)
def minorPairs := pairList minorT 9
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := (.node [186, 500, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := (.node [56, 146, 484, 65031, 65099] 91186 (.node [16, 186, 484, 65031, 65097] 0 (.node [8, 146, 484, 65031, 65145] 82449 (.node [2, 56, 484, 65097, 65175] 91185 .leaf .leaf) .leaf) (.node [56, 146, 484, 65025, 65103] 82482 .leaf .leaf)) (.node [186, 292, 464, 65031, 65097] 0 (.node [56, 146, 500, 65031, 65097] 0 (.node [56, 146, 484, 65039, 65097] 82482 .leaf .leaf) .leaf) (.node [186, 308, 448, 65031, 65097] 0 .leaf .leaf)))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := (.node [56, 146, 484, 504, 65031, 65097] 0 (.node [56, 146, 256, 484, 65031, 65097] 82482 (.node [16, 186, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 484, 65031, 65097] 91186 (.node [2, 56, 292, 448, 65097, 65175] 91185 (.node [2, 56, 146, 484, 65031, 65097] 0 .leaf .leaf) (.node [4, 56, 146, 448, 65097, 65319] 82482 .leaf .leaf)) (.node [8, 146, 292, 448, 65031, 65145] 82449 (.node [8, 56, 146, 484, 65031, 65097] 0 .leaf .leaf) (.node [16, 56, 146, 484, 65031, 65097] 0 .leaf .leaf))) (.node [56, 64, 146, 484, 65031, 65097] 82482 (.node [32, 146, 316, 448, 65031, 65097] 82482 (.node [32, 56, 146, 484, 65031, 65097] 82482 .leaf .leaf) (.node [56, 64, 146, 292, 65031, 65481] 82482 .leaf .leaf)) (.node [56, 128, 292, 466, 65031, 65097] 82482 (.node [56, 128, 146, 484, 65031, 65097] 82482 .leaf .leaf) (.node [56, 146, 186, 484, 65031, 65097] 0 .leaf .leaf)))) (.node [56, 146, 308, 448, 65031, 65097] 0 (.node [56, 146, 292, 464, 65031, 65097] 0 (.node [56, 146, 292, 448, 65031, 65099] 91186 (.node [56, 146, 292, 448, 65025, 65103] 82482 .leaf .leaf) (.node [56, 146, 292, 448, 65039, 65097] 82482 .leaf .leaf)) (.node [56, 146, 292, 484, 65031, 65481] 91186 (.node [56, 146, 292, 466, 65031, 65481] 90641 .leaf .leaf) (.node [56, 146, 292, 484, 65097, 65319] 91186 .leaf .leaf))) (.node [56, 146, 448, 484, 65031, 65481] 82482 (.node [56, 146, 316, 484, 65031, 65097] 0 (.node [56, 146, 316, 448, 65097, 65319] 82482 .leaf .leaf) (.node [56, 146, 438, 484, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 466, 484, 65031, 65097] 0 (.node [56, 146, 448, 484, 65097, 65319] 82482 .leaf .leaf) (.node [56, 146, 484, 502, 65031, 65097] 0 .leaf .leaf))))) (.node [56, 292, 448, 466, 65031, 65481] 82482 (.node [56, 146, 484, 65031, 65097, 65319] 0 (.node [56, 146, 484, 65031, 65097, 65103] 0 (.node [56, 146, 484, 65025, 65031, 65097] 82482 (.node [56, 146, 484, 508, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 484, 65031, 65087, 65097] 82482 .leaf .leaf)) (.node [56, 146, 484, 65031, 65097, 65175] 0 (.node [56, 146, 484, 65031, 65097, 65145] 0 .leaf .leaf) (.node [56, 146, 484, 65031, 65097, 65243] 91186 .leaf .leaf))) (.node [56, 146, 484, 65031, 65097, 65511] 0 (.node [56, 146, 484, 65031, 65097, 65479] 0 (.node [56, 146, 484, 65031, 65097, 65389] 0 .leaf .leaf) (.node [56, 146, 484, 65031, 65097, 65481] 0 .leaf .leaf)) (.node [56, 146, 484, 65031, 65481] 0 (.node [56, 146, 484, 65031, 65097, 65517] 0 .leaf .leaf) (.node [56, 146, 484, 65097, 65319] 0 .leaf .leaf)))) (.node [146, 292, 316, 484, 65031, 65097] 91186 (.node [56, 292, 466, 65031, 65481] 90641 (.node [56, 292, 466, 504, 65031, 65097] 0 (.node [56, 292, 466, 484, 65031, 65097] 91186 .leaf .leaf) (.node [56, 292, 466, 65031, 65097, 65481] 90641 .leaf .leaf)) (.node [56, 466, 484, 65031, 65097] 0 (.node [56, 448, 466, 484, 65031, 65097] 82482 .leaf .leaf) (.node [146, 292, 316, 448, 65097, 65319] 82482 .leaf .leaf))) (.node [146, 316, 448, 65097, 65319] 82482 (.node [146, 316, 448, 484, 65031, 65097] 82482 (.node [146, 316, 438, 448, 65031, 65097] 0 .leaf .leaf) (.node [146, 316, 448, 65031, 65097, 65319] 82482 .leaf .leaf)) (.node [292, 316, 448, 466, 65031, 65097] 82482 (.node [146, 316, 484, 65031, 65097] 0 .leaf .leaf) .leaf)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := (.node [56, 146, 292, 448, 65031, 65087, 65097] 82482 (.node [56, 146, 186, 292, 448, 65031, 65097] 0 (.node [16, 56, 146, 292, 448, 65031, 65097] 0 (.node [4, 56, 146, 292, 448, 65031, 65097] 91186 (.node [2, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf) (.node [8, 56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 64, 146, 292, 448, 65031, 65097] 82482 (.node [32, 56, 146, 292, 448, 65031, 65097] 82482 .leaf .leaf) (.node [56, 128, 146, 292, 448, 65031, 65097] 82482 .leaf .leaf))) (.node [56, 146, 292, 448, 466, 65031, 65097] 0 (.node [56, 146, 292, 316, 448, 65031, 65097] 0 (.node [56, 146, 256, 292, 448, 65031, 65097] 82482 .leaf .leaf) (.node [56, 146, 292, 438, 448, 65031, 65097] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 504, 65031, 65097] 0 (.node [56, 146, 292, 448, 484, 65031, 65097] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65025, 65031, 65097] 82482 .leaf .leaf)))) (.node [56, 146, 292, 448, 65031, 65097, 65481] 0 (.node [56, 146, 292, 448, 65031, 65097, 65243] 91186 (.node [56, 146, 292, 448, 65031, 65097, 65145] 0 (.node [56, 146, 292, 448, 65031, 65097, 65103] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65175] 0 .leaf .leaf)) (.node [56, 146, 292, 448, 65031, 65097, 65389] 0 (.node [56, 146, 292, 448, 65031, 65097, 65319] 0 .leaf .leaf) (.node [56, 146, 292, 448, 65031, 65097, 65479] 0 .leaf .leaf))) (.node [56, 146, 448, 484, 65031, 65097] 0 (.node [56, 146, 292, 448, 65097, 65319] 0 (.node [56, 146, 292, 448, 65031, 65481] 0 .leaf .leaf) (.node [56, 146, 292, 484, 65031, 65097] 0 .leaf .leaf)) (.node [56, 292, 448, 466, 65031, 65097] 0 (.node [56, 146, 484, 65031, 65097] 0 .leaf .leaf) (.node [146, 292, 316, 448, 65031, 65097] 0 .leaf .leaf)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := (.node [56, 146, 292, 448, 65031, 65097] 0 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
theorem lower : ¬ build basicOps minorT.toFinset 6 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 6 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 bank6 safe6 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 6 bank6)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 6 bank6)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor2

namespace Minor3
def minorT := ([65333, 202] : List W)
def minorRaw := ([65295, 240, 65297, 34, 68, 136] : List W)
def minorPairs := pairList minorT 8
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
def bank7 : Cache := (.node [34, 68, 136, 240, 65295, 65297] 90451 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit7 : bank7.inspect (audit minorT minorPairs 6 bank6)=true := by decide +kernel
theorem safe7 : knownSafe minorT 7 bank7 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 _ _ safe6 audit7
theorem lower : ¬ build basicOps minorT.toFinset 7 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 7 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 7 bank7 safe7 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 7 bank7)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 7 bank7)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor3

namespace Minor4
def minorT := ([10, 65525] : List W)
def minorRaw := ([65479, 56, 65481, 18, 36] : List W)
def minorPairs := pairList minorT 6
def bank0 : Cache := .leaf
theorem safe0 : knownSafe minorT 0 bank0 := by intro w h; simp [bank0, Cache.contains] at h
def bank1 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit1 : bank1.inspect (audit minorT minorPairs 0 bank0)=true := by decide +kernel
theorem safe1 : knownSafe minorT 1 bank1 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 0 _ _ safe0 audit1
def bank2 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit2 : bank2.inspect (audit minorT minorPairs 1 bank1)=true := by decide +kernel
theorem safe2 : knownSafe minorT 2 bank2 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 1 _ _ safe1 audit2
def bank3 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit3 : bank3.inspect (audit minorT minorPairs 2 bank2)=true := by decide +kernel
theorem safe3 : knownSafe minorT 3 bank3 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 2 _ _ safe2 audit3
def bank4 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit4 : bank4.inspect (audit minorT minorPairs 3 bank3)=true := by decide +kernel
theorem safe4 : knownSafe minorT 4 bank4 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 3 _ _ safe3 audit4
def bank5 : Cache := .leaf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit5 : bank5.inspect (audit minorT minorPairs 4 bank4)=true := by decide +kernel
theorem safe5 : knownSafe minorT 5 bank5 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 4 _ _ safe4 audit5
def bank6 : Cache := (.node [18, 36, 56, 65479, 65481] 81970 .leaf .leaf)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem audit6 : bank6.inspect (audit minorT minorPairs 5 bank5)=true := by decide +kernel
theorem safe6 : knownSafe minorT 6 bank6 :=
  safe_layer minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 5 _ _ safe5 audit6
theorem lower : ¬ build basicOps minorT.toFinset 6 minorRaw.toFinset := by
  intro h
  obtain ⟨S,sub,hrun⟩ := compress h
  let ws := minorRaw.filter (fun w => decide (w ∈ S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : minorRaw.Nodup).filter _
  have hr : live basicOps minorT.toFinset 6 ws.toFinset := he.symm ▸ hrun
  have go := candidate_live minorT minorPairs (pairList_ok _ _) (nonconstantList _ (by decide +kernel)) 6 bank6 safe6 hnd hr
  have yes : minorRaw.sublists.any (candidate minorT minorPairs 6 bank6)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,go⟩
  have no : minorRaw.sublists.any (candidate minorT minorPairs 6 bank6)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end Minor4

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

def nodeTest (T : List W) (ps : List (Nat×Nat)) (k : Nat) (prev : Cache)
    (tags : Nat → List Nat) (cut : Nat → List W → Bool) (ws : List W) (i : Nat) :=
  !(finalBank T ws) && zipReject cut (tags i) ((moves ws).filter (candidate T ps k prev))
theorem certifiedNode (T : List W) (ps : List (Nat × Nat)) (hp : validPairs T.toFinset ps)
    (nc : ∀ w∈T.toFinset,w≠0 ∧ w≠BitVec.allOnes 16) (k : Nat) (prev next : Cache)
    (old : knownSafe T k prev) (tags : Nat → List Nat) (cut : Nat → List W → Bool)
    (sound : ∀ tag ws, cut tag ws=true → ¬live basicOps T.toFinset k ws.toFinset)
    (ok : next.inspect (nodeTest T ps k prev tags cut)=true) : knownSafe T (k+1) next := by
  intro ws hit hn h
  obtain ⟨i,good⟩ := Cache.sound ok ws hit
  have checked := Bool.and_eq_true_iff.mp good
  by_cases done : ws.toFinset=T.toFinset
  · have e := finalBank_true done
    simpa [e] using checked.1
  · classical
    have yes := stepTest_pos hn h done
      (fun xs => decide (xs.Nodup ∧ live basicOps T.toFinset k xs.toFinset))
      (fun xs hh hr => decide_eq_true ⟨hh,hr⟩)
    obtain ⟨xs,hm,test⟩ := (moves_spec _ _).mp yes
    obtain ⟨hnd,hl⟩ := of_decide_eq_true test
    have could := candidate_live T ps hp nc k prev old hnd hl
    obtain ⟨tag,rr⟩ := zipReject_mem cut checked.2 (List.mem_filter.mpr ⟨hm,could⟩)
    exact sound tag xs rr hl

def cutMain : Nat → Nat → List W → Bool
  | 0, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68396156772 ws
  | 1, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68123184024 ws
  | 2, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68412936993 ws
  | 3, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68396155680 ws
  | 4, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68156744466 ws
  | 5, k, ws => Wide.chartCheck targets Minor2.minorT Minor2.minorRaw k 7 9 68123181840 ws
  | 6, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 15363477 ws
  | 7, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 1659558 ws
  | 8, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 12228453 ws
  | 9, k, ws => Wide.chartCheck targets Minor4.minorT Minor4.minorRaw k 7 6 9020502 ws
  | 10, k, ws => Wide.chartCheck targets Minor3.minorT Minor3.minorRaw k 8 8 3932346705 ws
  | 11, k, ws => Wide.chartCheck targets Minor1.minorT Minor1.minorRaw k 8 9 68412938085 ws
  | 12, k, ws => Wide.chartCheck targets Minor1.minorT Minor1.minorRaw k 8 9 311010390 ws
  | 13, k, ws => Wide.chartCheck targets Minor3.minorT Minor3.minorRaw k 8 8 3130553940 ws
  | 14, k, ws => Wide.chartCheck targets Minor0.minorT Minor0.minorRaw k 9 9 63831639636 ws
  | 15, k, ws => Wide.chartCheck targets Minor0.minorT Minor0.minorRaw k 9 9 49184909649 ws
  | 16, k, ws => checkCut targets k ws true 21281
  | 17, k, ws => checkCut targets k ws true 21313
  | 18, k, ws => checkCut targets k ws true 21345
  | 19, k, ws => checkCut targets k ws true 30017
  | 20, k, ws => checkCut targets k ws true 21377
  | 21, k, ws => checkCut targets k ws true 21393
  | 22, k, ws => checkCut targets k ws true 21394
  | 23, k, ws => checkCut targets k ws true 21398
  | 24, k, ws => checkCut targets k ws true 30100
  | 25, k, ws => checkCut targets k ws true 30102
  | 26, k, ws => checkCut targets k ws true 41761
  | 27, k, ws => checkCut targets k ws true 41794
  | 28, k, ws => checkCut targets k ws true 41825
  | 29, k, ws => checkCut targets k ws true 41826
  | 30, k, ws => checkCut targets k ws true 42337
  | 31, k, ws => checkCut targets k ws true 41858
  | 32, k, ws => checkCut targets k ws true 42374
  | 33, k, ws => checkCut targets k ws true 42886
  | 34, k, ws => checkCut targets k ws true 41874
  | 35, k, ws => checkCut targets k ws true 42386
  | 36, k, ws => checkCut targets k ws true 42388
  | 37, k, ws => checkCut targets k ws true 42390
  | 38, k, ws => checkCut targets k ws true 42902
  | 39, k, ws => checkCut targets k ws true 46486
  | 40, k, ws => checkCut targets k ws true 47746
  | 41, k, ws => checkCut targets k ws true 47750
  | 42, k, ws => checkCut targets k ws true 49936
  | 43, k, ws => checkCut targets k ws true 49952
  | 44, k, ws => checkCut targets k ws true 50497
  | 45, k, ws => checkCut targets k ws true 50564
  | 46, k, ws => checkCut targets k ws true 50566
  | 47, k, ws => checkCut targets k ws true 51076
  | 48, k, ws => checkCut targets k ws true 51842
  | 49, k, ws => checkCut targets k ws true 51844
  | 50, k, ws => checkCut targets k ws true 51860
  | 51, k, ws => checkCut targets k ws true 54049
  | 52, k, ws => checkCut targets k ws true 54593
  | 53, k, ws => checkCut targets k ws true 54625
  | 54, k, ws => checkCut targets k ws true 55958
  | 55, k, ws => checkCut targets k ws true 58774
  | 56, k, ws => checkCut targets k ws true 60034
  | 57, k, ws => checkCut targets k ws true 60050
  | _, k, ws => false
theorem cutMain_ok (tag k : Nat) (ws : List W) (hh : cutMain tag k ws=true) : ¬live basicOps targets.toFinset k ws.toFinset := by
  by_cases lim : tag < 58
  · interval_cases tag <;> first
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor0.lower (nonconstantList _ (by decide +kernel)) hh
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor1.lower (nonconstantList _ (by decide +kernel)) hh
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor2.lower (nonconstantList _ (by decide +kernel)) hh
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor3.lower (nonconstantList _ (by decide +kernel)) hh
    | exact Wide.chartCheck_sound _ _ _ _ _ _ _ _ Minor4.lower (nonconstantList _ (by decide +kernel)) hh
    | exact checkCut_sound _ _ _ _ _ hh
  · have e : ∃ n, tag=n+58 := ⟨tag-58,by omega⟩
    obtain ⟨n,rfl⟩ := e
    simp [cutMain] at hh
def root0 : Cache := .leaf
theorem rootSafe0 : knownSafe targets 0 root0 := by intro w h; simp [root0, Cache.contains] at h
def root1 : Cache := .leaf
set_option maxRecDepth 2400 in
def hints1 : Array (List Nat) := #[]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem rootCheck1 : root1.inspect (nodeTest targets flags 0 root0
    (fun i => hints1[i]?.getD []) (fun tag ws => cutMain tag 0 ws))=true := by decide +kernel
theorem rootSafe1 : knownSafe targets 1 root1 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 0 _ _ rootSafe0 _ _ (fun t w => cutMain_ok t _ w) rootCheck1
def root2 : Cache := .leaf
set_option maxRecDepth 2400 in
def hints2 : Array (List Nat) := #[]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem rootCheck2 : root2.inspect (nodeTest targets flags 1 root1
    (fun i => hints2[i]?.getD []) (fun tag ws => cutMain tag 1 ws))=true := by decide +kernel
theorem rootSafe2 : knownSafe targets 2 root2 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 1 _ _ rootSafe1 _ _ (fun t w => cutMain_ok t _ w) rootCheck2
def root3 : Cache := (.node [15, 4369, 8946, 20292, 64680] 0 .leaf .leaf)
set_option maxRecDepth 2400 in
def hints3 : Array (List Nat) := #[[]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem rootCheck3 : root3.inspect (nodeTest targets flags 2 root2
    (fun i => hints3[i]?.getD []) (fun tag ws => cutMain tag 2 ws))=true := by decide +kernel
theorem rootSafe3 : knownSafe targets 3 root3 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 2 _ _ rootSafe2 _ _ (fun t w => cutMain_ok t _ w) rootCheck3
def root4 : Cache := (.node [15, 4369, 8946, 20292, 35976, 62496] 33 (.node [15, 4369, 8224, 8946, 20292, 64648] 16 (.node [15, 1024, 4369, 8946, 20292, 64680] 8 (.node [15, 240, 4369, 8946, 20292, 64680] 4 (.node [15, 240, 3840, 13107, 21845, 64680] 2 (.node [15, 160, 4369, 8946, 20292, 64648] 1 (.node [15, 32, 4369, 8946, 20292, 64680] 0 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 20292, 64680] 3 .leaf .leaf)) (.node [15, 240, 4881, 12066, 17476, 64680] 6 (.node [15, 240, 4369, 13107, 20292, 64680] 5 .leaf .leaf) (.node [15, 255, 4369, 8738, 20292, 64680] 7 .leaf .leaf))) (.node [15, 3840, 4369, 8946, 20292, 64680] 12 (.node [15, 3072, 4369, 8946, 20292, 63656] 10 (.node [15, 1056, 4369, 8946, 20292, 64680] 9 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 64680] 11 .leaf .leaf)) (.node [15, 3840, 4433, 8738, 17652, 64680] 14 (.node [15, 3840, 4369, 8946, 21845, 64680] 13 .leaf .leaf) (.node [15, 3855, 4369, 8946, 17476, 64680] 15 .leaf .leaf)))) (.node [15, 4369, 8946, 20292, 34952, 62624] 25 (.node [15, 4369, 8946, 17476, 20292, 64680] 21 (.node [15, 4369, 8946, 12066, 20292, 64680] 19 (.node [15, 4369, 8946, 11296, 20292, 63624] 18 (.node [15, 4369, 8738, 8946, 20292, 64680] 17 .leaf .leaf) .leaf) (.node [15, 4369, 8946, 17408, 20292, 63656] 20 .leaf .leaf)) (.node [15, 4369, 8946, 17652, 20292, 64680] 23 (.node [15, 4369, 8946, 17568, 20292, 63624] 22 .leaf .leaf) (.node [15, 4369, 8946, 20292, 34952, 62496] 24 .leaf .leaf))) (.node [15, 4369, 8946, 20292, 34984, 62496] 29 (.node [15, 4369, 8946, 20292, 34952, 64680] 27 (.node [15, 4369, 8946, 20292, 34952, 64544] 26 .leaf .leaf) (.node [15, 4369, 8946, 20292, 34984, 62464] 28 .leaf .leaf)) (.node [15, 4369, 8946, 20292, 34984, 64680] 31 (.node [15, 4369, 8946, 20292, 34984, 64648] 30 .leaf .leaf) (.node [15, 4369, 8946, 20292, 35976, 61472] 32 .leaf .leaf))))) (.node [15, 4369, 8946, 20292, 62464, 64680] 50 (.node [15, 4369, 8946, 20292, 36008, 64648] 42 (.node [15, 4369, 8946, 20292, 36008, 62464] 38 (.node [15, 4369, 8946, 20292, 36008, 61440] 36 (.node [15, 4369, 8946, 20292, 35976, 64680] 35 (.node [15, 4369, 8946, 20292, 35976, 63656] 34 .leaf .leaf) .leaf) (.node [15, 4369, 8946, 20292, 36008, 61472] 37 .leaf .leaf)) (.node [15, 4369, 8946, 20292, 36008, 63624] 40 (.node [15, 4369, 8946, 20292, 36008, 62496] 39 .leaf .leaf) (.node [15, 4369, 8946, 20292, 36008, 63656] 41 .leaf .leaf))) (.node [15, 4369, 8946, 20292, 61440, 64680] 46 (.node [15, 4369, 8946, 20292, 44200, 61440] 44 (.node [15, 4369, 8946, 20292, 36008, 64680] 43 .leaf .leaf) (.node [15, 4369, 8946, 20292, 52392, 61440] 45 .leaf .leaf)) (.node [15, 4369, 8946, 20292, 61472, 64680] 48 (.node [15, 4369, 8946, 20292, 61472, 64648] 47 .leaf .leaf) (.node [15, 4369, 8946, 20292, 62464, 63656] 49 .leaf .leaf)))) (.node [15, 4369, 8946, 20292, 64648, 64680] 58 (.node [15, 4369, 8946, 20292, 62496, 64680] 54 (.node [15, 4369, 8946, 20292, 62496, 63656] 52 (.node [15, 4369, 8946, 20292, 62496, 63624] 51 .leaf .leaf) (.node [15, 4369, 8946, 20292, 62496, 64648] 53 .leaf .leaf)) (.node [15, 4369, 8946, 20292, 63656, 64648] 56 (.node [15, 4369, 8946, 20292, 63624, 64680] 55 .leaf .leaf) (.node [15, 4369, 8946, 20292, 63656, 64680] 57 .leaf .leaf))) (.node [15, 4369, 8946, 20292, 64764, 65450] 62 (.node [15, 4369, 8946, 20292, 64748, 65448] 60 (.node [15, 4369, 8946, 20292, 64680] 59 .leaf .leaf) (.node [15, 4369, 8946, 20292, 64760, 65194] 61 .leaf .leaf)) (.node [240, 527, 4369, 12066, 17476, 64680] 64 (.node [79, 3840, 4369, 8738, 17652, 64680] 63 .leaf .leaf) (.node [255, 3855, 4369, 8738, 17476, 64680] 65 .leaf .leaf))))))
set_option maxRecDepth 2400 in
def hints4 : Array (List Nat) := #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem rootCheck4 : root4.inspect (nodeTest targets flags 3 root3
    (fun i => hints4[i]?.getD []) (fun tag ws => cutMain tag 3 ws))=true := by decide +kernel
theorem rootSafe4 : knownSafe targets 4 root4 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 3 _ _ rootSafe3 _ _ (fun t w => cutMain_ok t _ w) rootCheck4
def root5 : Cache := (.node [15, 3840, 4369, 8224, 8946, 17476, 64648] 129 (.node [15, 240, 4369, 8738, 20292, 44200, 61440] 64 (.node [15, 240, 3840, 13107, 21845, 34984, 62464] 32 (.node [15, 160, 240, 4369, 8738, 20292, 64648] 16 (.node [15, 32, 4369, 8946, 20292, 35976, 64648] 8 (.node [15, 32, 4369, 8946, 20292, 34952, 62496] 4 (.node [15, 32, 3840, 4369, 8946, 17476, 64680] 2 (.node [15, 32, 240, 4369, 8946, 20292, 64648] 1 (.node [15, 32, 240, 4369, 8738, 20292, 64680] 0 .leaf .leaf) .leaf) (.node [15, 32, 4369, 8738, 8946, 20292, 64648] 3 .leaf .leaf)) (.node [15, 32, 4369, 8946, 20292, 34984, 62464] 6 (.node [15, 32, 4369, 8946, 20292, 34952, 64648] 5 .leaf .leaf) (.node [15, 32, 4369, 8946, 20292, 35976, 61472] 7 .leaf .leaf))) (.node [15, 32, 4369, 8946, 20292, 63624, 64648] 12 (.node [15, 32, 4369, 8946, 20292, 61440, 64648] 10 (.node [15, 32, 4369, 8946, 20292, 36008, 61440] 9 .leaf .leaf) (.node [15, 32, 4369, 8946, 20292, 62464, 64648] 11 .leaf .leaf)) (.node [15, 32, 4369, 8946, 20292, 64716, 65416] 14 (.node [15, 32, 4369, 8946, 20292, 64648] 13 .leaf .leaf) (.node [15, 64, 3840, 4369, 8738, 17652, 64680] 15 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8738, 20292, 64680] 24 (.node [15, 240, 1024, 4369, 8738, 20292, 64680] 20 (.node [15, 160, 4369, 8946, 20292, 34952, 62464] 18 (.node [15, 160, 3840, 4369, 8946, 17476, 64648] 17 .leaf .leaf) (.node [15, 240, 512, 4369, 12066, 17476, 64680] 19 .leaf .leaf)) (.node [15, 240, 3072, 4369, 8738, 20292, 63656] 22 (.node [15, 240, 1056, 4369, 8738, 20292, 64680] 21 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 64680] 23 .leaf .leaf))) (.node [15, 240, 3840, 4369, 13107, 17476, 64680] 28 (.node [15, 240, 3840, 4369, 8738, 62532, 64680] 26 (.node [15, 240, 3840, 4369, 8738, 21845, 64680] 25 .leaf .leaf) (.node [15, 240, 3840, 4369, 8946, 17476, 64680] 27 .leaf .leaf)) (.node [15, 240, 3840, 8738, 17476, 61713, 64680] 30 (.node [15, 240, 3840, 4369, 17476, 61986, 64680] 29 .leaf .leaf) (.node [15, 240, 3840, 13107, 21845, 34952, 62496] 31 .leaf .leaf))))) (.node [15, 240, 4369, 8738, 20292, 34984, 62464] 48 (.node [15, 240, 4369, 8738, 17476, 20292, 64680] 40 (.node [15, 240, 4369, 8224, 8738, 20292, 64648] 36 (.node [15, 240, 3840, 13107, 21845, 36008, 61440] 34 (.node [15, 240, 3840, 13107, 21845, 35976, 61472] 33 .leaf .leaf) (.node [15, 240, 3855, 4369, 8738, 17476, 64680] 35 .leaf .leaf)) (.node [15, 240, 4369, 8738, 12066, 20292, 64680] 38 (.node [15, 240, 4369, 8738, 11296, 20292, 63624] 37 .leaf .leaf) (.node [15, 240, 4369, 8738, 17408, 20292, 63656] 39 .leaf .leaf))) (.node [15, 240, 4369, 8738, 20292, 34952, 62496] 44 (.node [15, 240, 4369, 8738, 17568, 20292, 63624] 42 (.node [15, 240, 4369, 8738, 17476, 36744, 64680] 41 .leaf .leaf) (.node [15, 240, 4369, 8738, 17652, 20292, 64680] 43 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 34952, 64544] 46 (.node [15, 240, 4369, 8738, 20292, 34952, 62624] 45 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 34952, 64680] 47 .leaf .leaf)))) (.node [15, 240, 4369, 8738, 20292, 36008, 61440] 56 (.node [15, 240, 4369, 8738, 20292, 35976, 61472] 52 (.node [15, 240, 4369, 8738, 20292, 34984, 64648] 50 (.node [15, 240, 4369, 8738, 20292, 34984, 62496] 49 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 34984, 64680] 51 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 35976, 63656] 54 (.node [15, 240, 4369, 8738, 20292, 35976, 62496] 53 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 35976, 64680] 55 .leaf .leaf))) (.node [15, 240, 4369, 8738, 20292, 36008, 63624] 60 (.node [15, 240, 4369, 8738, 20292, 36008, 62464] 58 (.node [15, 240, 4369, 8738, 20292, 36008, 61472] 57 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 36008, 62496] 59 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 36008, 64648] 62 (.node [15, 240, 4369, 8738, 20292, 36008, 63656] 61 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 36008, 64680] 63 .leaf .leaf)))))) (.node [15, 240, 4369, 13107, 20292, 36008, 61440] 97 (.node [15, 240, 4369, 8738, 20292, 64760, 65194] 81 (.node [15, 240, 4369, 8738, 20292, 62496, 64648] 73 (.node [15, 240, 4369, 8738, 20292, 62464, 63656] 69 (.node [15, 240, 4369, 8738, 20292, 61472, 64648] 67 (.node [15, 240, 4369, 8738, 20292, 61440, 64680] 66 (.node [15, 240, 4369, 8738, 20292, 52392, 61440] 65 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 20292, 61472, 64680] 68 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 62496, 63624] 71 (.node [15, 240, 4369, 8738, 20292, 62464, 64680] 70 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 62496, 63656] 72 .leaf .leaf))) (.node [15, 240, 4369, 8738, 20292, 63656, 64680] 77 (.node [15, 240, 4369, 8738, 20292, 63624, 64680] 75 (.node [15, 240, 4369, 8738, 20292, 62496, 64680] 74 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 63656, 64648] 76 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 64680] 79 (.node [15, 240, 4369, 8738, 20292, 64648, 64680] 78 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 64748, 65448] 80 .leaf .leaf)))) (.node [15, 240, 4369, 8946, 20292, 61986, 64648] 89 (.node [15, 240, 4369, 8946, 20292, 35976, 61472] 85 (.node [15, 240, 4369, 8946, 20292, 34952, 62496] 83 (.node [15, 240, 4369, 8738, 20292, 64764, 65450] 82 .leaf .leaf) (.node [15, 240, 4369, 8946, 20292, 34984, 62464] 84 .leaf .leaf)) (.node [15, 240, 4369, 8946, 20292, 43690, 64648] 87 (.node [15, 240, 4369, 8946, 20292, 36008, 61440] 86 .leaf .leaf) (.node [15, 240, 4369, 8946, 20292, 44714, 64648] 88 .leaf .leaf))) (.node [15, 240, 4369, 8946, 20292, 64716, 65450] 93 (.node [15, 240, 4369, 8946, 20292, 64170, 64648] 91 (.node [15, 240, 4369, 8946, 20292, 63010, 64648] 90 .leaf .leaf) (.node [15, 240, 4369, 8946, 20292, 64648, 65194] 92 .leaf .leaf)) (.node [15, 240, 4369, 13107, 20292, 34984, 62464] 95 (.node [15, 240, 4369, 13107, 20292, 34952, 62496] 94 .leaf .leaf) (.node [15, 240, 4369, 13107, 20292, 35976, 61472] 96 .leaf .leaf))))) (.node [15, 1024, 4369, 8946, 20292, 36008, 61440] 113 (.node [15, 1024, 3840, 4369, 8946, 17476, 64680] 105 (.node [15, 255, 4369, 8738, 20292, 34952, 62496] 101 (.node [15, 240, 4881, 12066, 17476, 36008, 61440] 99 (.node [15, 240, 4881, 12066, 17476, 34952, 62496] 98 .leaf .leaf) (.node [15, 255, 3840, 4369, 8738, 17476, 64680] 100 .leaf .leaf)) (.node [15, 255, 4369, 8738, 20292, 35976, 61472] 103 (.node [15, 255, 4369, 8738, 20292, 34984, 62464] 102 .leaf .leaf) (.node [15, 255, 4369, 8738, 20292, 36008, 61440] 104 .leaf .leaf))) (.node [15, 1024, 4369, 8946, 20292, 34952, 63656] 109 (.node [15, 1024, 4369, 8946, 17476, 20292, 63656] 107 (.node [15, 1024, 3840, 4369, 8946, 20292, 63656] 106 .leaf .leaf) (.node [15, 1024, 4369, 8946, 20292, 34952, 62496] 108 .leaf .leaf)) (.node [15, 1024, 4369, 8946, 20292, 34984, 63656] 111 (.node [15, 1024, 4369, 8946, 20292, 34984, 62464] 110 .leaf .leaf) (.node [15, 1024, 4369, 8946, 20292, 35976, 61472] 112 .leaf .leaf)))) (.node [15, 1056, 4369, 8946, 17652, 20292, 63624] 121 (.node [15, 1024, 4369, 8946, 20292, 63656] 117 (.node [15, 1024, 4369, 8946, 20292, 61472, 63656] 115 (.node [15, 1024, 4369, 8946, 20292, 61440, 63656] 114 .leaf .leaf) (.node [15, 1024, 4369, 8946, 20292, 63624, 63656] 116 .leaf .leaf)) (.node [15, 1056, 3840, 4369, 8946, 17476, 64680] 119 (.node [15, 1024, 4369, 8946, 20292, 63736, 64170] 118 .leaf .leaf) (.node [15, 1056, 4369, 8946, 12066, 20292, 63624] 120 .leaf .leaf))) (.node [15, 1056, 4369, 8946, 20292, 61440, 63624] 125 (.node [15, 1056, 4369, 8946, 20292, 34952, 63624] 123 (.node [15, 1056, 4369, 8946, 20292, 34952, 62496] 122 .leaf .leaf) (.node [15, 1056, 4369, 8946, 20292, 36008, 61440] 124 .leaf .leaf)) (.node [15, 3072, 3840, 4369, 8946, 17476, 63656] 127 (.node [15, 1056, 4369, 8946, 20292, 63624] 126 .leaf .leaf) (.node [15, 3072, 4369, 8946, 20292, 34952, 61472] 128 .leaf .leaf))))))) (.node [15, 3855, 4369, 8946, 17476, 34984, 62464] 194 (.node [15, 3840, 4369, 8946, 17476, 62464, 63656] 162 (.node [15, 3840, 4369, 8946, 17476, 35976, 62496] 146 (.node [15, 3840, 4369, 8946, 17476, 34952, 62624] 138 (.node [15, 3840, 4369, 8946, 17408, 17476, 63656] 134 (.node [15, 3840, 4369, 8946, 11296, 17476, 63624] 132 (.node [15, 3840, 4369, 8738, 17476, 35064, 64680] 131 (.node [15, 3840, 4369, 8738, 8946, 17476, 64680] 130 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8946, 12066, 17476, 64680] 133 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 17652, 64680] 136 (.node [15, 3840, 4369, 8946, 17476, 17568, 63624] 135 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 34952, 62496] 137 .leaf .leaf))) (.node [15, 3840, 4369, 8946, 17476, 34984, 62496] 142 (.node [15, 3840, 4369, 8946, 17476, 34952, 64680] 140 (.node [15, 3840, 4369, 8946, 17476, 34952, 64544] 139 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 34984, 62464] 141 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 34984, 64680] 144 (.node [15, 3840, 4369, 8946, 17476, 34984, 64648] 143 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 35976, 61472] 145 .leaf .leaf)))) (.node [15, 3840, 4369, 8946, 17476, 36008, 63656] 154 (.node [15, 3840, 4369, 8946, 17476, 36008, 61472] 150 (.node [15, 3840, 4369, 8946, 17476, 35976, 64680] 148 (.node [15, 3840, 4369, 8946, 17476, 35976, 63656] 147 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 36008, 61440] 149 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 36008, 62496] 152 (.node [15, 3840, 4369, 8946, 17476, 36008, 62464] 151 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 36008, 63624] 153 .leaf .leaf))) (.node [15, 3840, 4369, 8946, 17476, 52392, 61440] 158 (.node [15, 3840, 4369, 8946, 17476, 36008, 64680] 156 (.node [15, 3840, 4369, 8946, 17476, 36008, 64648] 155 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 44200, 61440] 157 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 61472, 64648] 160 (.node [15, 3840, 4369, 8946, 17476, 61440, 64680] 159 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 61472, 64680] 161 .leaf .leaf))))) (.node [15, 3840, 4369, 8946, 20292, 35976, 61472] 178 (.node [15, 3840, 4369, 8946, 17476, 63656, 64680] 170 (.node [15, 3840, 4369, 8946, 17476, 62496, 64648] 166 (.node [15, 3840, 4369, 8946, 17476, 62496, 63624] 164 (.node [15, 3840, 4369, 8946, 17476, 62464, 64680] 163 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 62496, 63656] 165 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 63624, 64680] 168 (.node [15, 3840, 4369, 8946, 17476, 62496, 64680] 167 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 63656, 64648] 169 .leaf .leaf))) (.node [15, 3840, 4369, 8946, 17476, 64760, 65194] 174 (.node [15, 3840, 4369, 8946, 17476, 64680] 172 (.node [15, 3840, 4369, 8946, 17476, 64648, 64680] 171 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 64748, 65448] 173 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 20292, 34952, 62496] 176 (.node [15, 3840, 4369, 8946, 17476, 64764, 65450] 175 .leaf .leaf) (.node [15, 3840, 4369, 8946, 20292, 34984, 62464] 177 .leaf .leaf)))) (.node [15, 3840, 4369, 8946, 20292, 64170, 64764] 186 (.node [15, 3840, 4369, 8946, 20292, 62532, 63656] 182 (.node [15, 3840, 4369, 8946, 20292, 52428, 63656] 180 (.node [15, 3840, 4369, 8946, 20292, 36008, 61440] 179 .leaf .leaf) (.node [15, 3840, 4369, 8946, 20292, 52460, 63656] 181 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 20292, 63656, 64716] 184 (.node [15, 3840, 4369, 8946, 20292, 62564, 63656] 183 .leaf .leaf) (.node [15, 3840, 4369, 8946, 20292, 63656, 64748] 185 .leaf .leaf))) (.node [15, 3840, 4369, 8946, 21845, 36008, 61440] 190 (.node [15, 3840, 4369, 8946, 21845, 34984, 62464] 188 (.node [15, 3840, 4369, 8946, 21845, 34952, 62496] 187 .leaf .leaf) (.node [15, 3840, 4369, 8946, 21845, 35976, 61472] 189 .leaf .leaf)) (.node [15, 3840, 4433, 8738, 17652, 36008, 61440] 192 (.node [15, 3840, 4433, 8738, 17652, 34952, 62496] 191 .leaf .leaf) (.node [15, 3855, 4369, 8946, 17476, 34952, 62496] 193 .leaf .leaf)))))) (.node [15, 4369, 8946, 17652, 20292, 63624, 65450] 226 (.node [15, 4369, 8946, 12066, 20292, 36008, 61440] 210 (.node [15, 4369, 8738, 8946, 20292, 36008, 61440] 202 (.node [15, 4369, 8738, 8946, 20292, 34952, 62496] 198 (.node [15, 3855, 4369, 8946, 17476, 36008, 61440] 196 (.node [15, 3855, 4369, 8946, 17476, 35976, 61472] 195 .leaf .leaf) (.node [15, 4369, 8224, 8946, 20292, 35976, 61440] 197 .leaf .leaf)) (.node [15, 4369, 8738, 8946, 20292, 35064, 64648] 200 (.node [15, 4369, 8738, 8946, 20292, 34984, 62464] 199 .leaf .leaf) (.node [15, 4369, 8738, 8946, 20292, 35976, 61472] 201 .leaf .leaf))) (.node [15, 4369, 8738, 8946, 20292, 63736, 64648] 206 (.node [15, 4369, 8738, 8946, 20292, 61680, 64648] 204 (.node [15, 4369, 8738, 8946, 20292, 36088, 64648] 203 .leaf .leaf) (.node [15, 4369, 8738, 8946, 20292, 62704, 64648] 205 .leaf .leaf)) (.node [15, 4369, 8738, 8946, 20292, 64764, 65416] 208 (.node [15, 4369, 8738, 8946, 20292, 64648, 64760] 207 .leaf .leaf) (.node [15, 4369, 8946, 12066, 20292, 34952, 62496] 209 .leaf .leaf)))) (.node [15, 4369, 8946, 17476, 20292, 36776, 63656] 218 (.node [15, 4369, 8946, 17476, 20292, 34984, 62464] 214 (.node [15, 4369, 8946, 17408, 20292, 34984, 61440] 212 (.node [15, 4369, 8946, 12066, 20292, 63624, 64764] 211 .leaf .leaf) (.node [15, 4369, 8946, 17476, 20292, 34952, 62496] 213 .leaf .leaf)) (.node [15, 4369, 8946, 17476, 20292, 36008, 61440] 216 (.node [15, 4369, 8946, 17476, 20292, 35976, 61472] 215 .leaf .leaf) (.node [15, 4369, 8946, 17476, 20292, 36744, 63656] 217 .leaf .leaf))) (.node [15, 4369, 8946, 17476, 20292, 63656, 65448] 222 (.node [15, 4369, 8946, 17476, 20292, 63656, 65312] 220 (.node [15, 4369, 8946, 17476, 20292, 63656, 65280] 219 .leaf .leaf) (.node [15, 4369, 8946, 17476, 20292, 63656, 65416] 221 .leaf .leaf)) (.node [15, 4369, 8946, 17652, 20292, 34952, 62496] 224 (.node [15, 4369, 8946, 17476, 20292, 63736, 65450] 223 .leaf .leaf) (.node [15, 4369, 8946, 17652, 20292, 36008, 61440] 225 .leaf .leaf))))) (.node [15, 4369, 8946, 20292, 35976, 61440, 61472] 242 (.node [15, 4369, 8946, 20292, 34952, 62564, 65312] 234 (.node [15, 4369, 8946, 20292, 34952, 61440, 62496] 230 (.node [15, 4369, 8946, 20292, 34952, 35976, 61472] 228 (.node [15, 4369, 8946, 20292, 34952, 34984, 62464] 227 .leaf .leaf) (.node [15, 4369, 8946, 20292, 34952, 36008, 61440] 229 .leaf .leaf)) (.node [15, 4369, 8946, 20292, 34952, 62464, 62496] 232 (.node [15, 4369, 8946, 20292, 34952, 61472, 62496] 231 .leaf .leaf) (.node [15, 4369, 8946, 20292, 34952, 62496] 233 .leaf .leaf))) (.node [15, 4369, 8946, 20292, 34984, 62464] 238 (.node [15, 4369, 8946, 20292, 34984, 36008, 61440] 236 (.node [15, 4369, 8946, 20292, 34952, 62704, 63010] 235 .leaf .leaf) (.node [15, 4369, 8946, 20292, 34984, 61440, 62464] 237 .leaf .leaf)) (.node [15, 4369, 8946, 20292, 35064, 43690, 62464] 240 (.node [15, 4369, 8946, 20292, 34984, 62532, 65280] 239 .leaf .leaf) (.node [15, 4369, 8946, 20292, 35976, 36008, 61440] 241 .leaf .leaf)))) (.node [79, 3840, 4369, 8738, 17652, 36008, 61440] 250 (.node [15, 4369, 8946, 20292, 36088, 44714, 61440] 246 (.node [15, 4369, 8946, 20292, 35976, 61680, 61986] 244 (.node [15, 4369, 8946, 20292, 35976, 61472] 243 .leaf .leaf) (.node [15, 4369, 8946, 20292, 36008, 61440] 245 .leaf .leaf)) (.node [15, 4369, 8946, 20292, 36776, 52460, 61440] 248 (.node [15, 4369, 8946, 20292, 36744, 52428, 61472] 247 .leaf .leaf) (.node [79, 3840, 4369, 8738, 17652, 34952, 62496] 249 .leaf .leaf))) (.node [255, 3855, 4369, 8738, 17476, 34952, 62496] 254 (.node [240, 527, 4369, 12066, 17476, 36008, 61440] 252 (.node [240, 527, 4369, 12066, 17476, 34952, 62496] 251 .leaf .leaf) (.node [240, 3840, 4369, 8738, 17476, 34959, 64680] 253 .leaf .leaf)) (.node [255, 3855, 4369, 8738, 17476, 35976, 61472] 256 (.node [255, 3855, 4369, 8738, 17476, 34984, 62464] 255 .leaf .leaf) (.node [255, 3855, 4369, 8738, 17476, 36008, 61440] 257 .leaf .leaf))))))))
set_option maxRecDepth 2400 in
def hints5 : Array (List Nat) := #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [5], [], [12], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [12], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [12], [12], [5, 12], [5, 12], [12], [12], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3], [], [], [], [], [], [], [], [], [12], [], [], [], [], [], [], [12], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [12], [12], [3, 12], [3, 12], [12], [12], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [5, 12], [], [], [5, 12], [12], [12], [12], [12], [], [], [], [], [], [], [], [], [], [3, 12], [3, 12], [12], [12], [12], [12], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem rootCheck5 : root5.inspect (nodeTest targets flags 4 root4
    (fun i => hints5[i]?.getD []) (fun tag ws => cutMain tag 4 ws))=true := by decide +kernel
theorem rootSafe5 : knownSafe targets 5 root5 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 4 _ _ rootSafe4 _ _ (fun t w => cutMain_ok t _ w) rootCheck5
def root6 : Cache := (.node [15, 240, 4369, 8738, 20292, 34984, 62464] 263 (.node [15, 240, 3840, 4369, 8738, 20292, 52460, 63656] 131 (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 64680] 65 (.node [15, 32, 3840, 4369, 8946, 17476, 64716, 65416] 32 (.node [15, 32, 240, 4369, 8738, 20292, 64716, 65416] 16 (.node [15, 32, 240, 4369, 8738, 20292, 34984, 62464] 8 (.node [15, 32, 240, 3840, 8738, 17476, 61713, 64648] 4 (.node [15, 32, 240, 3840, 4369, 8946, 17476, 64648] 2 (.node [15, 32, 240, 3840, 4369, 8738, 62532, 64648] 1 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 64680] 0 .leaf .leaf) .leaf) (.node [15, 32, 240, 3840, 4369, 17476, 61986, 64648] 3 .leaf .leaf)) (.node [15, 32, 240, 4369, 8738, 20292, 34952, 62496] 6 (.node [15, 32, 240, 4369, 8738, 17476, 36744, 64648] 5 .leaf .leaf) (.node [15, 32, 240, 4369, 8738, 20292, 34952, 64648] 7 .leaf .leaf))) (.node [15, 32, 240, 4369, 8738, 20292, 61440, 64648] 12 (.node [15, 32, 240, 4369, 8738, 20292, 35976, 64648] 10 (.node [15, 32, 240, 4369, 8738, 20292, 35976, 61472] 9 .leaf .leaf) (.node [15, 32, 240, 4369, 8738, 20292, 36008, 61440] 11 .leaf .leaf)) (.node [15, 32, 240, 4369, 8738, 20292, 63624, 64648] 14 (.node [15, 32, 240, 4369, 8738, 20292, 62464, 64648] 13 .leaf .leaf) (.node [15, 32, 240, 4369, 8738, 20292, 64648] 15 .leaf .leaf)))) (.node [15, 32, 3840, 4369, 8946, 17476, 34984, 62464] 24 (.node [15, 32, 3840, 4369, 8738, 8946, 17476, 64648] 20 (.node [15, 32, 240, 4369, 8946, 20292, 35976, 61440] 18 (.node [15, 32, 240, 4369, 8946, 20292, 34952, 62464] 17 .leaf .leaf) (.node [15, 32, 1024, 4369, 8946, 20292, 63624] 19 .leaf .leaf)) (.node [15, 32, 3840, 4369, 8946, 17476, 34952, 62496] 22 (.node [15, 32, 3840, 4369, 8738, 17476, 35064, 64648] 21 .leaf .leaf) (.node [15, 32, 3840, 4369, 8946, 17476, 34952, 64648] 23 .leaf .leaf))) (.node [15, 32, 3840, 4369, 8946, 17476, 61440, 64648] 28 (.node [15, 32, 3840, 4369, 8946, 17476, 35976, 64648] 26 (.node [15, 32, 3840, 4369, 8946, 17476, 35976, 61472] 25 .leaf .leaf) (.node [15, 32, 3840, 4369, 8946, 17476, 36008, 61440] 27 .leaf .leaf)) (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 64648] 30 (.node [15, 32, 3840, 4369, 8946, 17476, 62464, 64648] 29 .leaf .leaf) (.node [15, 32, 3840, 4369, 8946, 17476, 64648] 31 .leaf .leaf))))) (.node [15, 240, 1024, 3840, 4369, 17476, 61986, 63656] 49 (.node [15, 160, 240, 3840, 4369, 8738, 17476, 64648] 41 (.node [15, 32, 4369, 8946, 20292, 34952, 62464] 37 (.node [15, 32, 4369, 8738, 8946, 20292, 35976, 61440] 35 (.node [15, 32, 4369, 8738, 8946, 20292, 34952, 62464] 34 (.node [15, 32, 3840, 4369, 8946, 20292, 63624, 64716] 33 .leaf .leaf) .leaf) (.node [15, 32, 4369, 8946, 17476, 20292, 63624, 65416] 36 .leaf .leaf)) (.node [15, 64, 3840, 4369, 8738, 17652, 34952, 62496] 39 (.node [15, 32, 4369, 8946, 20292, 35976, 61440] 38 .leaf .leaf) (.node [15, 64, 3840, 4369, 8738, 17652, 36008, 61440] 40 .leaf .leaf))) (.node [15, 240, 512, 4369, 12066, 17476, 36008, 61440] 45 (.node [15, 160, 3840, 4369, 8946, 17476, 34952, 62464] 43 (.node [15, 160, 240, 4369, 8738, 20292, 34952, 62464] 42 .leaf .leaf) (.node [15, 240, 512, 4369, 12066, 17476, 34952, 62496] 44 .leaf .leaf)) (.node [15, 240, 1024, 3840, 4369, 8738, 20292, 63656] 47 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 64680] 46 .leaf .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 62532, 63656] 48 .leaf .leaf)))) (.node [15, 240, 1024, 4369, 8738, 20292, 35976, 61472] 57 (.node [15, 240, 1024, 4369, 8738, 20292, 34952, 62496] 53 (.node [15, 240, 1024, 4369, 8738, 17476, 20292, 63656] 51 (.node [15, 240, 1024, 3840, 8738, 17476, 61713, 63656] 50 .leaf .leaf) (.node [15, 240, 1024, 4369, 8738, 17476, 36744, 63656] 52 .leaf .leaf)) (.node [15, 240, 1024, 4369, 8738, 20292, 34984, 62464] 55 (.node [15, 240, 1024, 4369, 8738, 20292, 34952, 63656] 54 .leaf .leaf) (.node [15, 240, 1024, 4369, 8738, 20292, 34984, 63656] 56 .leaf .leaf))) (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 63656] 61 (.node [15, 240, 1024, 4369, 8738, 20292, 61440, 63656] 59 (.node [15, 240, 1024, 4369, 8738, 20292, 36008, 61440] 58 .leaf .leaf) (.node [15, 240, 1024, 4369, 8738, 20292, 61472, 63656] 60 .leaf .leaf)) (.node [15, 240, 1024, 4369, 8738, 20292, 63736, 64170] 63 (.node [15, 240, 1024, 4369, 8738, 20292, 63656] 62 .leaf .leaf) (.node [15, 240, 1024, 4369, 8946, 20292, 63624, 64170] 64 .leaf .leaf)))))) (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 61472] 98 (.node [15, 240, 3840, 4369, 8738, 17408, 17476, 63656] 82 (.node [15, 240, 1056, 4369, 8738, 20292, 36008, 61440] 74 (.node [15, 240, 1056, 4369, 8738, 17476, 36744, 63624] 70 (.node [15, 240, 1056, 3840, 8738, 17476, 61713, 63624] 68 (.node [15, 240, 1056, 3840, 4369, 17476, 61986, 63624] 67 (.node [15, 240, 1056, 3840, 4369, 8738, 62532, 63624] 66 .leaf .leaf) .leaf) (.node [15, 240, 1056, 4369, 8738, 12066, 20292, 63624] 69 .leaf .leaf)) (.node [15, 240, 1056, 4369, 8738, 20292, 34952, 62496] 72 (.node [15, 240, 1056, 4369, 8738, 17652, 20292, 63624] 71 .leaf .leaf) (.node [15, 240, 1056, 4369, 8738, 20292, 34952, 63624] 73 .leaf .leaf))) (.node [15, 240, 3072, 4369, 8738, 20292, 34952, 61472] 78 (.node [15, 240, 1056, 4369, 8738, 20292, 63624] 76 (.node [15, 240, 1056, 4369, 8738, 20292, 61440, 63624] 75 .leaf .leaf) (.node [15, 240, 3072, 3840, 4369, 8738, 17476, 63656] 77 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 11296, 17476, 63624] 80 (.node [15, 240, 3840, 4369, 8224, 8738, 17476, 64648] 79 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 64680] 81 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 62496] 90 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62624] 86 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 64680] 84 (.node [15, 240, 3840, 4369, 8738, 17476, 17568, 63624] 83 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62496] 85 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 64680] 88 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 64544] 87 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 62464] 89 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 62496] 94 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 64680] 92 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 64648] 91 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61472] 93 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64680] 96 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 63656] 95 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 61440] 97 .leaf .leaf))))) (.node [15, 240, 3840, 4369, 8738, 17476, 62496, 64680] 115 (.node [15, 240, 3840, 4369, 8738, 17476, 61440, 64680] 107 (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 64648] 103 (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 63624] 101 (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 62496] 100 (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 62464] 99 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 63656] 102 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 44200, 61440] 105 (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 64680] 104 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 52392, 61440] 106 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64680] 111 (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 64680] 109 (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 64648] 108 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 63656] 110 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 62496, 63656] 113 (.node [15, 240, 3840, 4369, 8738, 17476, 62496, 63624] 112 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 62496, 64648] 114 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8738, 17476, 64748, 65448] 123 (.node [15, 240, 3840, 4369, 8738, 17476, 63688, 65450] 119 (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 64648] 117 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64680] 116 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 64680] 118 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 64680] 121 (.node [15, 240, 3840, 4369, 8738, 17476, 64136, 64764] 120 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 64680] 122 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 20292, 34984, 62464] 127 (.node [15, 240, 3840, 4369, 8738, 17476, 64764, 65450] 125 (.node [15, 240, 3840, 4369, 8738, 17476, 64760, 65194] 124 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 20292, 34952, 62496] 126 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 20292, 36008, 61440] 129 (.node [15, 240, 3840, 4369, 8738, 20292, 35976, 61472] 128 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 20292, 52428, 63656] 130 .leaf .leaf))))))) (.node [15, 240, 3840, 8738, 13073, 17476, 64716, 65416] 197 (.node [15, 240, 3840, 4369, 8946, 17476, 63656, 65448] 164 (.node [15, 240, 3840, 4369, 8738, 34952, 62496, 62532] 148 (.node [15, 240, 3840, 4369, 8738, 20292, 64648, 64760] 140 (.node [15, 240, 3840, 4369, 8738, 20292, 63736, 64648] 136 (.node [15, 240, 3840, 4369, 8738, 20292, 63656, 64716] 134 (.node [15, 240, 3840, 4369, 8738, 20292, 62564, 63656] 133 (.node [15, 240, 3840, 4369, 8738, 20292, 62532, 63656] 132 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 20292, 63656, 64748] 135 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 20292, 64170, 64764] 138 (.node [15, 240, 3840, 4369, 8738, 20292, 64170, 64648] 137 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 20292, 64648, 64655] 139 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 21845, 34952, 62496] 144 (.node [15, 240, 3840, 4369, 8738, 20292, 64716, 65450] 142 (.node [15, 240, 3840, 4369, 8738, 20292, 64648, 65194] 141 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 20292, 64764, 65416] 143 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 21845, 35976, 61472] 146 (.node [15, 240, 3840, 4369, 8738, 21845, 34984, 62464] 145 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 21845, 36008, 61440] 147 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8946, 17476, 43690, 64648] 156 (.node [15, 240, 3840, 4369, 8946, 17476, 34952, 62496] 152 (.node [15, 240, 3840, 4369, 8738, 35976, 61472, 62532] 150 (.node [15, 240, 3840, 4369, 8738, 34984, 62464, 62532] 149 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 36008, 61440, 62532] 151 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8946, 17476, 35976, 61472] 154 (.node [15, 240, 3840, 4369, 8946, 17476, 34984, 62464] 153 .leaf .leaf) (.node [15, 240, 3840, 4369, 8946, 17476, 36008, 61440] 155 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8946, 17476, 63656, 63663] 160 (.node [15, 240, 3840, 4369, 8946, 17476, 61986, 64648] 158 (.node [15, 240, 3840, 4369, 8946, 17476, 44714, 64648] 157 .leaf .leaf) (.node [15, 240, 3840, 4369, 8946, 17476, 63010, 64648] 159 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8946, 17476, 63656, 64748] 162 (.node [15, 240, 3840, 4369, 8946, 17476, 63656, 64716] 161 .leaf .leaf) (.node [15, 240, 3840, 4369, 8946, 17476, 63656, 65416] 163 .leaf .leaf))))) (.node [15, 240, 3840, 4433, 8738, 17476, 63736, 65416] 181 (.node [15, 240, 3840, 4369, 13107, 17476, 35976, 61472] 173 (.node [15, 240, 3840, 4369, 8946, 17476, 64716, 65450] 169 (.node [15, 240, 3840, 4369, 8946, 17476, 64170, 64764] 167 (.node [15, 240, 3840, 4369, 8946, 17476, 64170, 64648] 166 (.node [15, 240, 3840, 4369, 8946, 17476, 63736, 65450] 165 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8946, 17476, 64648, 65194] 168 .leaf .leaf)) (.node [15, 240, 3840, 4369, 13107, 17476, 34952, 62496] 171 (.node [15, 240, 3840, 4369, 8946, 20292, 64170, 64716] 170 .leaf .leaf) (.node [15, 240, 3840, 4369, 13107, 17476, 34984, 62464] 172 .leaf .leaf))) (.node [15, 240, 3840, 4369, 17476, 35976, 61472, 61986] 177 (.node [15, 240, 3840, 4369, 17476, 34952, 61986, 62496] 175 (.node [15, 240, 3840, 4369, 13107, 17476, 36008, 61440] 174 .leaf .leaf) (.node [15, 240, 3840, 4369, 17476, 34984, 61986, 62464] 176 .leaf .leaf)) (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 64764] 179 (.node [15, 240, 3840, 4369, 17476, 36008, 61440, 61986] 178 .leaf .leaf) (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 65450] 180 .leaf .leaf)))) (.node [15, 240, 3840, 4881, 8738, 17476, 63736, 65416] 189 (.node [15, 240, 3840, 4433, 8738, 17652, 63624, 64764] 185 (.node [15, 240, 3840, 4433, 8738, 17476, 64170, 64716] 183 (.node [15, 240, 3840, 4433, 8738, 17476, 63961, 64170] 182 .leaf .leaf) (.node [15, 240, 3840, 4433, 8738, 17652, 63624, 64716] 184 .leaf .leaf)) (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 64764] 187 (.node [15, 240, 3840, 4433, 8738, 17652, 63624, 65416] 186 .leaf .leaf) (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 65450] 188 .leaf .leaf))) (.node [15, 240, 3840, 4881, 12066, 17476, 63624, 64170] 193 (.node [15, 240, 3840, 4881, 8738, 17476, 64409, 64716] 191 (.node [15, 240, 3840, 4881, 8738, 17476, 64170, 64716] 190 .leaf .leaf) (.node [15, 240, 3840, 4881, 12066, 17476, 63624, 63736] 192 .leaf .leaf)) (.node [15, 240, 3840, 8738, 13073, 17476, 63624, 65450] 195 (.node [15, 240, 3840, 4881, 12066, 17476, 63624, 65450] 194 .leaf .leaf) (.node [15, 240, 3840, 8738, 13073, 17476, 63736, 65416] 196 .leaf .leaf)))))) (.node [15, 240, 4369, 8738, 17476, 20292, 36776, 63656] 230 (.node [15, 240, 4369, 8738, 8946, 20292, 61440, 64648] 214 (.node [15, 240, 3840, 12066, 13073, 17476, 63624, 65416] 206 (.node [15, 240, 3840, 8738, 17476, 34984, 61713, 62464] 202 (.node [15, 240, 3840, 8738, 17476, 20817, 63736, 65416] 200 (.node [15, 240, 3840, 8738, 17476, 20817, 63736, 64170] 199 (.node [15, 240, 3840, 8738, 17476, 20817, 63624, 64764] 198 .leaf .leaf) .leaf) (.node [15, 240, 3840, 8738, 17476, 34952, 61713, 62496] 201 .leaf .leaf)) (.node [15, 240, 3840, 8738, 17476, 36008, 61440, 61713] 204 (.node [15, 240, 3840, 8738, 17476, 35976, 61472, 61713] 203 .leaf .leaf) (.node [15, 240, 3840, 8738, 17652, 20817, 63624, 63736] 205 .leaf .leaf))) (.node [15, 240, 3855, 4369, 8738, 17476, 36008, 61440] 210 (.node [15, 240, 3855, 4369, 8738, 17476, 34984, 62464] 208 (.node [15, 240, 3855, 4369, 8738, 17476, 34952, 62496] 207 .leaf .leaf) (.node [15, 240, 3855, 4369, 8738, 17476, 35976, 61472] 209 .leaf .leaf)) (.node [15, 240, 4369, 8738, 8946, 20292, 34952, 64648] 212 (.node [15, 240, 4369, 8224, 8738, 20292, 35976, 61440] 211 .leaf .leaf) (.node [15, 240, 4369, 8738, 8946, 20292, 35976, 64648] 213 .leaf .leaf)))) (.node [15, 240, 4369, 8738, 12066, 20292, 64170, 64716] 222 (.node [15, 240, 4369, 8738, 8946, 20292, 64716, 65416] 218 (.node [15, 240, 4369, 8738, 8946, 20292, 63624, 64648] 216 (.node [15, 240, 4369, 8738, 8946, 20292, 62464, 64648] 215 .leaf .leaf) (.node [15, 240, 4369, 8738, 8946, 20292, 64648] 217 .leaf .leaf)) (.node [15, 240, 4369, 8738, 12066, 20292, 36008, 61440] 220 (.node [15, 240, 4369, 8738, 12066, 20292, 34952, 62496] 219 .leaf .leaf) (.node [15, 240, 4369, 8738, 12066, 20292, 63624, 64764] 221 .leaf .leaf))) (.node [15, 240, 4369, 8738, 17476, 20292, 34984, 62464] 226 (.node [15, 240, 4369, 8738, 17408, 20292, 34984, 61440] 224 (.node [15, 240, 4369, 8738, 12066, 20292, 64716, 65450] 223 .leaf .leaf) (.node [15, 240, 4369, 8738, 17476, 20292, 34952, 62496] 225 .leaf .leaf)) (.node [15, 240, 4369, 8738, 17476, 20292, 36008, 61440] 228 (.node [15, 240, 4369, 8738, 17476, 20292, 35976, 61472] 227 .leaf .leaf) (.node [15, 240, 4369, 8738, 17476, 20292, 36744, 63656] 229 .leaf .leaf))))) (.node [15, 240, 4369, 8738, 17652, 20292, 34952, 62496] 247 (.node [15, 240, 4369, 8738, 17476, 20292, 64648, 64921] 239 (.node [15, 240, 4369, 8738, 17476, 20292, 63736, 64648] 235 (.node [15, 240, 4369, 8738, 17476, 20292, 63656, 65416] 233 (.node [15, 240, 4369, 8738, 17476, 20292, 63656, 65312] 232 (.node [15, 240, 4369, 8738, 17476, 20292, 63656, 65280] 231 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 17476, 20292, 63656, 65448] 234 .leaf .leaf)) (.node [15, 240, 4369, 8738, 17476, 20292, 64170, 64648] 237 (.node [15, 240, 4369, 8738, 17476, 20292, 63736, 65450] 236 .leaf .leaf) (.node [15, 240, 4369, 8738, 17476, 20292, 64648, 64760] 238 .leaf .leaf))) (.node [15, 240, 4369, 8738, 17476, 34952, 36744, 62496] 243 (.node [15, 240, 4369, 8738, 17476, 20292, 64716, 65450] 241 (.node [15, 240, 4369, 8738, 17476, 20292, 64648, 65194] 240 .leaf .leaf) (.node [15, 240, 4369, 8738, 17476, 20292, 64764, 65416] 242 .leaf .leaf)) (.node [15, 240, 4369, 8738, 17476, 35976, 36744, 61472] 245 (.node [15, 240, 4369, 8738, 17476, 34984, 36744, 62464] 244 .leaf .leaf) (.node [15, 240, 4369, 8738, 17476, 36008, 36744, 61440] 246 .leaf .leaf)))) (.node [15, 240, 4369, 8738, 20292, 34952, 61440, 62496] 255 (.node [15, 240, 4369, 8738, 17652, 20292, 64764, 65416] 251 (.node [15, 240, 4369, 8738, 17652, 20292, 63624, 65450] 249 (.node [15, 240, 4369, 8738, 17652, 20292, 36008, 61440] 248 .leaf .leaf) (.node [15, 240, 4369, 8738, 17652, 20292, 63736, 65416] 250 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 34952, 35976, 61472] 253 (.node [15, 240, 4369, 8738, 20292, 34952, 34984, 62464] 252 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 34952, 36008, 61440] 254 .leaf .leaf))) (.node [15, 240, 4369, 8738, 20292, 34952, 62564, 65312] 259 (.node [15, 240, 4369, 8738, 20292, 34952, 62464, 62496] 257 (.node [15, 240, 4369, 8738, 20292, 34952, 61472, 62496] 256 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 34952, 62496] 258 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 34984, 36008, 61440] 261 (.node [15, 240, 4369, 8738, 20292, 34952, 62704, 63010] 260 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 34984, 61440, 62464] 262 .leaf .leaf)))))))) (.node [15, 3840, 4369, 8946, 17476, 34952, 36008, 61440] 395 (.node [15, 1024, 3840, 4369, 8946, 17476, 63624, 63656] 329 (.node [15, 240, 4369, 8738, 20292, 64716, 65450] 296 (.node [15, 240, 4369, 8738, 20292, 62704, 64648] 280 (.node [15, 240, 4369, 8738, 20292, 36088, 44714, 61440] 272 (.node [15, 240, 4369, 8738, 20292, 35976, 61440, 61472] 268 (.node [15, 240, 4369, 8738, 20292, 35064, 64648] 266 (.node [15, 240, 4369, 8738, 20292, 35064, 43690, 62464] 265 (.node [15, 240, 4369, 8738, 20292, 34984, 62532, 65280] 264 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 20292, 35976, 36008, 61440] 267 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 35976, 61680, 61986] 270 (.node [15, 240, 4369, 8738, 20292, 35976, 61472] 269 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 36008, 61440] 271 .leaf .leaf))) (.node [15, 240, 4369, 8738, 20292, 43690, 64648] 276 (.node [15, 240, 4369, 8738, 20292, 36744, 52428, 61472] 274 (.node [15, 240, 4369, 8738, 20292, 36088, 64648] 273 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 36776, 52460, 61440] 275 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 61680, 64648] 278 (.node [15, 240, 4369, 8738, 20292, 44714, 64648] 277 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 61986, 64648] 279 .leaf .leaf)))) (.node [15, 240, 4369, 8738, 20292, 64648, 64716, 65416] 288 (.node [15, 240, 4369, 8738, 20292, 64170, 64648] 284 (.node [15, 240, 4369, 8738, 20292, 63736, 64648] 282 (.node [15, 240, 4369, 8738, 20292, 63010, 64648] 281 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 63736, 64764, 65416] 283 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 64648, 64655] 286 (.node [15, 240, 4369, 8738, 20292, 64170, 64716, 65450] 285 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 64648, 64716] 287 .leaf .leaf))) (.node [15, 240, 4369, 8738, 20292, 64648, 65416] 292 (.node [15, 240, 4369, 8738, 20292, 64648, 64921] 290 (.node [15, 240, 4369, 8738, 20292, 64648, 64760] 289 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 64648, 65194] 291 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 64716, 64764, 65416] 294 (.node [15, 240, 4369, 8738, 20292, 64648, 65484] 293 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 64716, 65416, 65450] 295 .leaf .leaf))))) (.node [15, 240, 4881, 12066, 17476, 63624, 65314] 313 (.node [15, 240, 4881, 8738, 12066, 17476, 63624, 64716] 305 (.node [15, 240, 4369, 8946, 20292, 34952, 62464, 63010] 301 (.node [15, 240, 4369, 8946, 17476, 20292, 63624, 65450] 299 (.node [15, 240, 4369, 8946, 12066, 20292, 63624, 64716] 298 (.node [15, 240, 4369, 8738, 20292, 64764, 65416] 297 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8946, 20292, 34952, 43690, 62464] 300 .leaf .leaf)) (.node [15, 240, 4369, 8946, 20292, 35976, 61440, 61986] 303 (.node [15, 240, 4369, 8946, 20292, 35976, 44714, 61440] 302 .leaf .leaf) (.node [15, 240, 4433, 8738, 17476, 36744, 44970, 63624] 304 .leaf .leaf))) (.node [15, 240, 4881, 12066, 17476, 44970, 63624] 309 (.node [15, 240, 4881, 8738, 12066, 17476, 63624, 65450] 307 (.node [15, 240, 4881, 8738, 12066, 17476, 63624, 65416] 306 .leaf .leaf) (.node [15, 240, 4881, 8738, 17476, 36744, 44970, 63624] 308 .leaf .leaf)) (.node [15, 240, 4881, 12066, 17476, 63624, 64170] 311 (.node [15, 240, 4881, 12066, 17476, 63624, 63736] 310 .leaf .leaf) (.node [15, 240, 4881, 12066, 17476, 63624, 64716] 312 .leaf .leaf)))) (.node [15, 1024, 3840, 4369, 8946, 17476, 34952, 62496] 321 (.node [15, 255, 3840, 4369, 8738, 17476, 34984, 62464] 317 (.node [15, 240, 4881, 12066, 17476, 63624, 65450] 315 (.node [15, 240, 4881, 12066, 17476, 63624, 65416] 314 .leaf .leaf) (.node [15, 255, 3840, 4369, 8738, 17476, 34952, 62496] 316 .leaf .leaf)) (.node [15, 255, 3840, 4369, 8738, 17476, 36008, 61440] 319 (.node [15, 255, 3840, 4369, 8738, 17476, 35976, 61472] 318 .leaf .leaf) (.node [15, 1024, 3840, 4369, 8738, 17476, 35064, 63656] 320 .leaf .leaf))) (.node [15, 1024, 3840, 4369, 8946, 17476, 35976, 61472] 325 (.node [15, 1024, 3840, 4369, 8946, 17476, 34984, 62464] 323 (.node [15, 1024, 3840, 4369, 8946, 17476, 34952, 63656] 322 .leaf .leaf) (.node [15, 1024, 3840, 4369, 8946, 17476, 34984, 63656] 324 .leaf .leaf)) (.node [15, 1024, 3840, 4369, 8946, 17476, 61440, 63656] 327 (.node [15, 1024, 3840, 4369, 8946, 17476, 36008, 61440] 326 .leaf .leaf) (.node [15, 1024, 3840, 4369, 8946, 17476, 61472, 63656] 328 .leaf .leaf)))))) (.node [15, 3840, 4369, 8738, 8946, 17476, 63656, 64748] 362 (.node [15, 1056, 3840, 4369, 8946, 17476, 63624] 346 (.node [15, 1024, 4369, 8946, 20292, 34984, 61440] 338 (.node [15, 1024, 4369, 8738, 8946, 20292, 63624, 63736] 334 (.node [15, 1024, 3840, 4369, 8946, 20292, 34952, 61472] 332 (.node [15, 1024, 3840, 4369, 8946, 17476, 63736, 64170] 331 (.node [15, 1024, 3840, 4369, 8946, 17476, 63656] 330 .leaf .leaf) .leaf) (.node [15, 1024, 3840, 4369, 8946, 20292, 34984, 61440] 333 .leaf .leaf)) (.node [15, 1024, 4369, 8946, 17476, 20292, 34984, 61440] 336 (.node [15, 1024, 4369, 8946, 17476, 20292, 34952, 61472] 335 .leaf .leaf) (.node [15, 1024, 4369, 8946, 20292, 34952, 61472] 337 .leaf .leaf))) (.node [15, 1056, 3840, 4369, 8946, 17476, 34952, 62496] 342 (.node [15, 1056, 3840, 4369, 8946, 12066, 17476, 63624] 340 (.node [15, 1056, 3840, 4369, 8738, 17476, 35064, 63624] 339 .leaf .leaf) (.node [15, 1056, 3840, 4369, 8946, 17476, 17652, 63624] 341 .leaf .leaf)) (.node [15, 1056, 3840, 4369, 8946, 17476, 36008, 61440] 344 (.node [15, 1056, 3840, 4369, 8946, 17476, 34952, 63624] 343 .leaf .leaf) (.node [15, 1056, 3840, 4369, 8946, 17476, 61440, 63624] 345 .leaf .leaf)))) (.node [15, 3840, 4369, 8738, 8946, 17476, 35064, 64648] 354 (.node [15, 3072, 3840, 4369, 8946, 17476, 34952, 61472] 350 (.node [15, 1056, 4369, 8946, 17652, 20292, 34952, 61440] 348 (.node [15, 1056, 4369, 8946, 12066, 20292, 34952, 61440] 347 .leaf .leaf) (.node [15, 1056, 4369, 8946, 20292, 34952, 61440] 349 .leaf .leaf)) (.node [15, 3840, 4369, 8738, 8946, 17476, 34952, 62496] 352 (.node [15, 3840, 4369, 8224, 8946, 17476, 35976, 61440] 351 .leaf .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 34984, 62464] 353 .leaf .leaf))) (.node [15, 3840, 4369, 8738, 8946, 17476, 61680, 64648] 358 (.node [15, 3840, 4369, 8738, 8946, 17476, 36008, 61440] 356 (.node [15, 3840, 4369, 8738, 8946, 17476, 35976, 61472] 355 .leaf .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 36088, 64648] 357 .leaf .leaf)) (.node [15, 3840, 4369, 8738, 8946, 17476, 63656, 63929] 360 (.node [15, 3840, 4369, 8738, 8946, 17476, 62704, 64648] 359 .leaf .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 63656, 64716] 361 .leaf .leaf))))) (.node [15, 3840, 4369, 8946, 12066, 17476, 63736, 65450] 379 (.node [15, 3840, 4369, 8738, 17476, 34952, 35064, 62496] 371 (.node [15, 3840, 4369, 8738, 8946, 17476, 64170, 64764] 367 (.node [15, 3840, 4369, 8738, 8946, 17476, 63736, 64648] 365 (.node [15, 3840, 4369, 8738, 8946, 17476, 63656, 65448] 364 (.node [15, 3840, 4369, 8738, 8946, 17476, 63656, 65416] 363 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 63736, 65450] 366 .leaf .leaf)) (.node [15, 3840, 4369, 8738, 8946, 17476, 64764, 65416] 369 (.node [15, 3840, 4369, 8738, 8946, 17476, 64648, 64760] 368 .leaf .leaf) (.node [15, 3840, 4369, 8738, 8946, 20292, 63624, 64764] 370 .leaf .leaf))) (.node [15, 3840, 4369, 8946, 12066, 17476, 34952, 62496] 375 (.node [15, 3840, 4369, 8738, 17476, 35064, 35976, 61472] 373 (.node [15, 3840, 4369, 8738, 17476, 34984, 35064, 62464] 372 .leaf .leaf) (.node [15, 3840, 4369, 8738, 17476, 35064, 36008, 61440] 374 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 12066, 17476, 63624, 64764] 377 (.node [15, 3840, 4369, 8946, 12066, 17476, 36008, 61440] 376 .leaf .leaf) (.node [15, 3840, 4369, 8946, 12066, 17476, 63736, 65416] 378 .leaf .leaf)))) (.node [15, 3840, 4369, 8946, 17476, 20292, 34984, 63656] 387 (.node [15, 3840, 4369, 8946, 17476, 17652, 63624, 65450] 383 (.node [15, 3840, 4369, 8946, 17476, 17652, 34952, 62496] 381 (.node [15, 3840, 4369, 8946, 17408, 17476, 34984, 61440] 380 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 17652, 36008, 61440] 382 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 17652, 64170, 64764] 385 (.node [15, 3840, 4369, 8946, 17476, 17652, 64170, 64716] 384 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 20292, 34952, 63656] 386 .leaf .leaf))) (.node [15, 3840, 4369, 8946, 17476, 20292, 63656] 391 (.node [15, 3840, 4369, 8946, 17476, 20292, 61472, 63656] 389 (.node [15, 3840, 4369, 8946, 17476, 20292, 61440, 63656] 388 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 20292, 63624, 63656] 390 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 34952, 34984, 62464] 393 (.node [15, 3840, 4369, 8946, 17476, 20292, 63736, 64170] 392 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 34952, 35976, 61472] 394 .leaf .leaf))))))) (.node [15, 4369, 8738, 8946, 20292, 35976, 61440, 61680] 461 (.node [15, 3840, 4369, 8946, 17476, 63656, 64748] 428 (.node [15, 3840, 4369, 8946, 17476, 36088, 44714, 61440] 412 (.node [15, 3840, 4369, 8946, 17476, 34984, 62464] 404 (.node [15, 3840, 4369, 8946, 17476, 34952, 62564, 65312] 400 (.node [15, 3840, 4369, 8946, 17476, 34952, 62464, 62496] 398 (.node [15, 3840, 4369, 8946, 17476, 34952, 61472, 62496] 397 (.node [15, 3840, 4369, 8946, 17476, 34952, 61440, 62496] 396 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8946, 17476, 34952, 62496] 399 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 34984, 36008, 61440] 402 (.node [15, 3840, 4369, 8946, 17476, 34952, 62704, 63010] 401 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 34984, 61440, 62464] 403 .leaf .leaf))) (.node [15, 3840, 4369, 8946, 17476, 35976, 61440, 61472] 408 (.node [15, 3840, 4369, 8946, 17476, 35064, 43690, 62464] 406 (.node [15, 3840, 4369, 8946, 17476, 34984, 62532, 65280] 405 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 35976, 36008, 61440] 407 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 35976, 61680, 61986] 410 (.node [15, 3840, 4369, 8946, 17476, 35976, 61472] 409 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 36008, 61440] 411 .leaf .leaf)))) (.node [15, 3840, 4369, 8946, 17476, 62564, 63656] 420 (.node [15, 3840, 4369, 8946, 17476, 36776, 63656] 416 (.node [15, 3840, 4369, 8946, 17476, 36744, 63656] 414 (.node [15, 3840, 4369, 8946, 17476, 36744, 52428, 61472] 413 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 36776, 52460, 61440] 415 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 52460, 63656] 418 (.node [15, 3840, 4369, 8946, 17476, 52428, 63656] 417 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 62532, 63656] 419 .leaf .leaf))) (.node [15, 3840, 4369, 8946, 17476, 63656, 63929] 424 (.node [15, 3840, 4369, 8946, 17476, 63656, 63736] 422 (.node [15, 3840, 4369, 8946, 17476, 63656, 63663] 421 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 63656, 63736, 64170] 423 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 63656, 64250] 426 (.node [15, 3840, 4369, 8946, 17476, 63656, 64170] 425 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 63656, 64716] 427 .leaf .leaf))))) (.node [15, 3840, 4433, 8738, 17476, 17652, 63624, 64170] 445 (.node [15, 3840, 4369, 8946, 17476, 64170, 64716, 64764] 437 (.node [15, 3840, 4369, 8946, 17476, 63736, 64170, 64764] 433 (.node [15, 3840, 4369, 8946, 17476, 63656, 65416] 431 (.node [15, 3840, 4369, 8946, 17476, 63656, 65312] 430 (.node [15, 3840, 4369, 8946, 17476, 63656, 65280] 429 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8946, 17476, 63656, 65448] 432 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 63736, 65416, 65450] 435 (.node [15, 3840, 4369, 8946, 17476, 63736, 64170, 65450] 434 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 63736, 65450] 436 .leaf .leaf))) (.node [15, 3840, 4369, 8946, 20292, 34952, 61472, 62564] 441 (.node [15, 3840, 4369, 8946, 17652, 20292, 63624, 64170] 439 (.node [15, 3840, 4369, 8946, 17476, 64170, 64764] 438 .leaf .leaf) (.node [15, 3840, 4369, 8946, 20292, 34952, 52428, 61472] 440 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 20292, 34984, 61440, 62532] 443 (.node [15, 3840, 4369, 8946, 20292, 34984, 52460, 61440] 442 .leaf .leaf) (.node [15, 3840, 4433, 8738, 17476, 17652, 63624, 63736] 444 .leaf .leaf)))) (.node [15, 3840, 4433, 8738, 17652, 63624, 64764] 453 (.node [15, 3840, 4433, 8738, 17652, 62708, 63624] 449 (.node [15, 3840, 4433, 8738, 17476, 35064, 52476, 63624] 447 (.node [15, 3840, 4433, 8738, 17476, 17652, 63624, 64764] 446 .leaf .leaf) (.node [15, 3840, 4433, 8738, 17652, 52476, 63624] 448 .leaf .leaf)) (.node [15, 3840, 4433, 8738, 17652, 63624, 64170] 451 (.node [15, 3840, 4433, 8738, 17652, 63624, 63736] 450 .leaf .leaf) (.node [15, 3840, 4433, 8738, 17652, 63624, 64716] 452 .leaf .leaf))) (.node [15, 4369, 8738, 8946, 17652, 20292, 63624, 65416] 457 (.node [15, 3840, 4881, 8738, 17476, 35064, 52476, 63624] 455 (.node [15, 3840, 4433, 8738, 17652, 63624, 65416] 454 .leaf .leaf) (.node [15, 4369, 8738, 8946, 17476, 20292, 63736, 65416] 456 .leaf .leaf)) (.node [15, 4369, 8738, 8946, 20292, 34952, 62464, 62704] 459 (.node [15, 4369, 8738, 8946, 20292, 34952, 35064, 62464] 458 .leaf .leaf) (.node [15, 4369, 8738, 8946, 20292, 35976, 36088, 61440] 460 .leaf .leaf)))))) (.node [207, 240, 3840, 4369, 8738, 17476, 64716, 65416] 494 (.node [79, 240, 3840, 4369, 8738, 17652, 63624, 65416] 478 (.node [32, 240, 3840, 4369, 8738, 17476, 34959, 64648] 470 (.node [15, 4369, 8946, 17476, 20292, 34984, 36776, 61440] 466 (.node [15, 4369, 8946, 17476, 20292, 34952, 36744, 61472] 464 (.node [15, 4369, 8946, 12066, 17652, 20292, 63624] 463 (.node [15, 4369, 8946, 12066, 17476, 20292, 63624, 63736] 462 .leaf .leaf) .leaf) (.node [15, 4369, 8946, 17476, 20292, 34952, 61472, 65312] 465 .leaf .leaf)) (.node [15, 4433, 8738, 17652, 36744, 63624] 468 (.node [15, 4369, 8946, 17476, 20292, 34984, 61440, 65280] 467 .leaf .leaf) (.node [15, 4881, 12066, 17476, 35064, 63624] 469 .leaf .leaf))) (.node [79, 240, 3840, 4369, 8738, 17476, 63736, 65416] 474 (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 65450] 472 (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 64764] 471 .leaf .leaf) (.node [79, 240, 3840, 4369, 8738, 17476, 63695, 65416] 473 .leaf .leaf)) (.node [79, 240, 3840, 4369, 8738, 17652, 63624, 64716] 476 (.node [79, 240, 3840, 4369, 8738, 17476, 64170, 64716] 475 .leaf .leaf) (.node [79, 240, 3840, 4369, 8738, 17652, 63624, 64764] 477 .leaf .leaf)))) (.node [79, 3840, 4369, 8738, 17652, 63624, 63736] 486 (.node [79, 3840, 4369, 8738, 17476, 17652, 63624, 64170] 482 (.node [79, 240, 3840, 4369, 17476, 61986, 63624, 65314] 480 (.node [79, 240, 3840, 4369, 8738, 62532, 62708, 63624] 479 .leaf .leaf) (.node [79, 3840, 4369, 8738, 17476, 17652, 63624, 63736] 481 .leaf .leaf)) (.node [79, 3840, 4369, 8738, 17652, 52476, 63624] 484 (.node [79, 3840, 4369, 8738, 17476, 17652, 63624, 64764] 483 .leaf .leaf) (.node [79, 3840, 4369, 8738, 17652, 62708, 63624] 485 .leaf .leaf))) (.node [79, 3840, 4369, 8738, 17652, 63624, 65416] 490 (.node [79, 3840, 4369, 8738, 17652, 63624, 64716] 488 (.node [79, 3840, 4369, 8738, 17652, 63624, 64170] 487 .leaf .leaf) (.node [79, 3840, 4369, 8738, 17652, 63624, 64764] 489 .leaf .leaf)) (.node [207, 240, 3840, 4369, 8738, 17476, 63624, 64764] 492 (.node [79, 3840, 4369, 17652, 61986, 63624] 491 .leaf .leaf) (.node [207, 240, 3840, 4369, 8738, 17476, 64170, 64716] 493 .leaf .leaf))))) (.node [240, 527, 4369, 12066, 17476, 63624, 64170] 511 (.node [240, 527, 3840, 4369, 12066, 17476, 63624, 64170] 503 (.node [240, 527, 3840, 4369, 8738, 17476, 63736, 65416] 499 (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 65450] 497 (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 64764] 496 (.node [207, 3840, 4369, 8738, 17476, 17652, 63624, 64716] 495 .leaf .leaf) .leaf) (.node [240, 527, 3840, 4369, 8738, 17476, 63736, 64143] 498 .leaf .leaf)) (.node [240, 527, 3840, 4369, 8738, 62532, 62708, 63624] 501 (.node [240, 527, 3840, 4369, 8738, 17476, 64170, 64716] 500 .leaf .leaf) (.node [240, 527, 3840, 4369, 12066, 17476, 63624, 63736] 502 .leaf .leaf))) (.node [240, 527, 4369, 8738, 12066, 17476, 63624, 65416] 507 (.node [240, 527, 3840, 4369, 17476, 61986, 63624, 65314] 505 (.node [240, 527, 3840, 4369, 12066, 17476, 63624, 65450] 504 .leaf .leaf) (.node [240, 527, 4369, 8738, 12066, 17476, 63624, 64716] 506 .leaf .leaf)) (.node [240, 527, 4369, 12066, 17476, 44970, 63624] 509 (.node [240, 527, 4369, 8738, 12066, 17476, 63624, 65450] 508 .leaf .leaf) (.node [240, 527, 4369, 12066, 17476, 63624, 63736] 510 .leaf .leaf)))) (.node [240, 2575, 3840, 4369, 8738, 17476, 63624, 65450] 519 (.node [240, 527, 4369, 12066, 17476, 63624, 65450] 515 (.node [240, 527, 4369, 12066, 17476, 63624, 65314] 513 (.node [240, 527, 4369, 12066, 17476, 63624, 64716] 512 .leaf .leaf) (.node [240, 527, 4369, 12066, 17476, 63624, 65416] 514 .leaf .leaf)) (.node [240, 1024, 3840, 4369, 8738, 17476, 34959, 63656] 517 (.node [240, 527, 4369, 12066, 62532, 63624] 516 .leaf .leaf) (.node [240, 1056, 3840, 4369, 8738, 17476, 34959, 63624] 518 .leaf .leaf))) (.node [240, 3840, 4369, 8738, 17476, 34952, 34959, 62496] 523 (.node [240, 2575, 3840, 4369, 8738, 17476, 64170, 64716] 521 (.node [240, 2575, 3840, 4369, 8738, 17476, 63736, 64170] 520 .leaf .leaf) (.node [240, 2575, 4369, 8738, 12066, 17476, 63624, 64170] 522 .leaf .leaf)) (.node [240, 3840, 4369, 8738, 17476, 34959, 35976, 61472] 525 (.node [240, 3840, 4369, 8738, 17476, 34959, 34984, 62464] 524 .leaf .leaf) (.node [240, 3840, 4369, 8738, 17476, 34959, 36008, 61440] 526 .leaf .leaf)))))))))
set_option maxRecDepth 2400 in
def hints6 : Array (List Nat) := #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 1, 4, 5, 4], [18, 7, 9, 5], [], [], [3, 5, 3, 5], [], [], [], [], [], [], [], [], [], [], [], [1, 5, 5, 4], [5], [14, 14], [], [], [15, 15], [], [], [], [], [12], [12], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 3, 3, 2], [3], [14, 14], [], [], [], [], [], [], [], [], [], [], [], [1, 3, 3, 15, 4], [12], [], [12], [], [], [12], [], [], [], [17], [21], [], [], [], [12], [], [], [], [12], [], [], [], [], [], [], [], [], [], [42], [43], [], [12], [], [12], [], [], [], [], [], [], [15], [], [15], [15], [], [], [], [], [], [], [], [], [], [12], [12], [3, 12], [3, 12], [9, 12], [12], [12, 9], [5, 37], [], [9, 5, 9], [9, 5, 9], [7, 37], [12], [12], [], [], [], [], [], [], [14], [43, 51], [], [], [], [], [12], [12], [5, 12], [5, 12], [9, 3, 9], [3, 37], [7, 37], [12, 9], [9, 3, 9], [12], [9, 12], [12], [12], [], [], [], [], [], [], [], [14], [], [42, 51], [16], [16], [8, 49, 15], [16, 17, 15], [16, 10, 15], [5, 16, 10], [], [8, 49, 15, 11], [26], [26], [8, 45, 15], [26, 10, 15], [26, 31, 15], [8, 45, 15, 11], [5, 26, 10], [], [], [8, 15], [37, 4], [], [37, 2], [8, 15], [], [14], [14], [42, 43], [], [], [], [], [], [], [12], [12, 17], [12, 17], [12, 44], [12, 30], [12, 17], [1, 9, 1, 4, 7, 4, 5, 9, 12, 17], [5], [], [], [], [12], [5], [], [], [], [], [], [3, 12], [3, 12], [12], [12], [7, 12], [12], [5, 37], [], [12, 7], [9, 37], [7, 5, 7], [7, 5, 7], [12], [12], [21, 24], [15], [], [], [], [], [], [12], [5], [], [], [], [], [], [], [], [], [], [], [], [], [12], [], [9, 12, 9, 7, 5, 7, 7, 5, 17, 5, 9, 12, 37], [], [], [], [], [], [], [1, 12, 1, 4, 5, 7, 4, 5, 17, 9, 9, 5, 37], [12], [], [9, 9, 17, 7, 7, 5, 7, 12, 37], [9, 1, 17, 4, 5, 7, 7, 37, 37], [9, 9, 7, 7, 44, 5, 9, 12, 37], [9, 9, 9, 5, 44, 7, 12, 7, 5, 5, 7, 12, 37], [1, 5, 7, 4, 30, 9, 9, 17, 37], [1, 9, 1, 5, 30, 4, 12, 4, 5, 7, 7, 5, 37], [9, 12, 9, 7, 7, 17, 5, 9, 12, 37], [12], [9, 9, 17, 7, 12, 7, 5, 7, 12, 37], [12], [17, 37, 12, 5, 9, 37, 9, 37, 5, 37], [9, 9, 5, 37, 7, 12, 7, 7, 12, 7, 12, 5], [5], [17, 37, 12, 5, 7, 37, 17, 9, 9], [9, 37, 7, 37, 44, 37, 12, 5, 5, 37], [9, 37, 17, 37, 37, 12, 5, 7, 7], [9, 12, 9, 9, 12, 9, 7, 7, 5, 37, 12, 5], [9, 37, 5, 9, 7, 37, 5, 7], [37, 12], [37, 12], [7, 7, 12, 12, 37], [9, 9, 12, 37, 12], [], [], [12], [15, 15], [14, 14], [14, 14], [22], [10, 26, 15, 15], [15, 26, 15], [], [], [6, 11, 0, 3, 3, 8, 4, 15, 5, 10, 15, 15, 15, 26], [17, 26, 15, 5, 8, 15, 26, 26, 3, 11, 15, 26], [11, 0, 3, 3, 3, 15, 15, 10, 26, 26, 15, 15], [11, 26, 5, 26, 26, 26, 15, 3, 10, 45, 5, 15], [0, 15, 3, 8, 15, 11, 15, 15, 15, 7, 15, 10, 15, 26], [32, 15, 3, 45, 15, 11, 15, 15, 15, 26, 5, 15, 5], [11, 3, 26, 26, 3, 11, 15, 5, 7, 45, 15, 15], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 2, 3, 2], [30, 9, 7, 3], [], [], [15, 15], [], [], [], [], [], [], [], [], [], [], [], [1, 15, 5, 5, 4], [], [], [], [12], [], [], [], [5, 12], [], [], [5, 12], [12], [12], [7, 3, 7], [12, 7], [7, 3, 7], [3, 37], [9, 37], [7, 12], [12], [12], [12], [], [], [17, 24], [], [15], [], [], [], [], [12], [3], [12], [], [], [], [12], [3], [12, 31], [12, 31], [12, 48], [12, 32], [12, 31], [0, 9, 0, 2, 7, 2, 3, 9, 12, 31], [3], [], [], [], [], [], [], [], [], [], [], [], [], [], [12], [], [], [], [12], [], [], [], [9, 12, 9, 7, 3, 7, 7, 3, 9, 3, 31, 12, 37], [], [0, 12, 0, 2, 3, 7, 2, 9, 9, 3, 31, 3, 37], [9, 9, 31, 7, 7, 3, 7, 12, 37], [9, 0, 31, 2, 3, 7, 7, 37, 37], [9, 9, 9, 3, 48, 7, 12, 7, 3, 3, 7, 12, 37], [0, 9, 0, 3, 32, 2, 12, 2, 3, 7, 7, 3, 37], [31, 37, 12, 3, 9, 37, 3, 37, 9, 37], [9, 12, 9, 9, 12, 9, 7, 7, 12, 3, 3, 37], [3], [9, 37, 7, 37, 48, 3, 37, 37, 12, 3], [9, 9, 3, 37, 7, 12, 7, 12, 3, 7, 12, 7], [9, 37, 3, 9, 7, 37, 3, 7], [9, 9, 31, 7, 12, 7, 3, 7, 12, 37], [9, 37, 31, 37, 37, 12, 3, 7, 7], [9, 9, 7, 7, 3, 9, 48, 12, 37], [0, 3, 7, 2, 9, 9, 32, 31, 37], [9, 12, 9, 7, 7, 3, 9, 31, 12, 37], [31, 37, 12, 3, 7, 37, 9, 9, 31], [37, 12], [37, 12], [12], [9, 9, 12, 12, 37], [12], [7, 7, 12, 12, 37], [], [12], [15, 15], [14, 14], [14, 14], [15, 16, 15], [10, 16, 15, 15], [], [], [6, 11, 1, 5, 5, 8, 2, 15, 3, 10, 15, 15, 15, 16], [1, 15, 5, 8, 15, 11, 15, 15, 15, 7, 15, 10, 15, 16], [36, 15, 5, 49, 15, 11, 15, 15, 3, 15, 3, 15, 16], [11, 16, 5, 16, 16, 16, 15, 5, 10, 49, 3, 15], [11, 1, 5, 5, 5, 15, 15, 16, 15, 15, 10, 16], [11, 5, 16, 16, 5, 11, 15, 3, 7, 49, 15, 15], [31, 16, 15, 3, 8, 15, 16, 15, 16, 16, 5, 11], [28], [], [], [15, 15], [15, 15], [14, 14], [12], [], [14, 14, 15, 15, 5, 5, 5], [15, 15], [15, 15], [14, 14], [12], [15, 2, 11, 6, 11, 1, 11, 6, 11, 7, 3, 3, 2, 15, 22, 15, 22, 3, 10, 5, 22, 15, 7, 16, 8, 7, 22, 15, 7], [15, 4, 11, 0, 11, 6, 11, 6, 11, 7, 5, 4, 5, 15, 28, 15, 28, 5, 10, 26, 8, 7, 28, 5, 28, 15, 7, 15, 7], [], [16], [16], [23, 16, 14], [13, 18, 14], [16, 6, 14], [14, 16, 14], [], [13, 18, 14, 14], [], [16], [5, 16, 13], [6, 16, 14, 11], [], [14, 14, 14, 9, 14, 13, 2, 14, 3, 6, 14, 11, 14, 16], [1, 14, 5, 13, 14, 14, 8, 11, 2, 3, 3, 6, 14, 16], [14, 14, 18, 14, 14, 11, 2, 3, 3, 3, 13, 16], [14, 16, 14, 16, 16, 16, 14, 5, 6, 49, 3, 11], [14, 14, 5, 14, 5, 16, 14, 3, 16, 14, 11, 14, 16], [14, 5, 9, 16, 14, 14, 11, 3, 35, 49, 3, 11], [31, 16, 14, 3, 13, 11, 16, 5, 16, 16, 5, 14], [5, 14, 2, 5, 1, 14, 16, 14, 16, 11, 8, 5, 13, 5, 16, 14, 9, 11, 2, 13, 8, 13, 9, 31, 6, 9, 16, 14, 9], [], [6, 14], [37, 1], [], [26], [26], [17, 26, 14], [13, 34, 14], [26, 6, 14], [26], [13, 34, 14, 14], [14, 26, 14], [], [], [6, 26, 14, 11], [5, 26, 13], [], [9, 14, 13, 14, 14, 14, 4, 14, 5, 6, 14, 11, 14, 26], [17, 13, 26, 14, 5, 11, 26, 26, 3, 14, 5, 26], [3, 14, 3, 14, 14, 26, 14, 5, 14, 26, 26, 14, 11], [14, 26, 14, 26, 26, 26, 14, 3, 6, 45, 5, 11], [13, 14, 14, 0, 14, 3, 8, 11, 4, 5, 5, 6, 14, 26], [34, 14, 14, 14, 14, 11, 4, 13, 26, 5, 5, 5], [9, 26, 14, 14, 14, 3, 11, 5, 30, 45, 5, 11], [3, 11, 8, 3, 13, 5, 26, 14, 9, 14, 4, 3, 0, 14, 26, 14, 26, 11, 4, 13, 8, 13, 9, 17, 6, 9, 26, 14, 9], [], [], [], [37, 0], [6, 14], [], [17, 21], [15], [15], []]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem rootCheck6 : root6.inspect (nodeTest targets flags 5 root5
    (fun i => hints6[i]?.getD []) (fun tag ws => cutMain tag 5 ws))=true := by decide +kernel
theorem rootSafe6 : knownSafe targets 6 root6 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 5 _ _ rootSafe5 _ _ (fun t w => cutMain_ok t _ w) rootCheck6
def root7 : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 64170, 64648] 310 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 65450] 155 (.node [15, 240, 512, 4369, 8738, 12066, 17476, 63624, 65450] 77 (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 63656] 38 (.node [15, 32, 240, 3840, 4369, 8946, 17476, 35976, 61440] 19 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 64648] 9 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 35976, 61472] 4 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34952, 64648] 2 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34952, 62496] 1 (.node [15, 32, 240, 1024, 4369, 8738, 20292, 63624] 0 .leaf .leaf) .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34984, 62464] 3 .leaf .leaf)) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 61440, 64648] 7 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 36008, 61440] 6 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 35976, 64648] 5 .leaf .leaf) .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 62464, 64648] 8 .leaf .leaf))) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 64648] 14 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63736, 65416] 12 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63656, 65416] 11 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63656, 64716] 10 .leaf .leaf) .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 64170, 64716] 13 .leaf .leaf)) (.node [15, 32, 240, 3840, 4369, 8738, 35976, 61440, 62532] 17 (.node [15, 32, 240, 3840, 4369, 8738, 20292, 63624, 64716] 16 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 64716, 65416] 15 .leaf .leaf) .leaf) (.node [15, 32, 240, 3840, 4369, 8946, 17476, 34952, 62464] 18 .leaf .leaf)))) (.node [15, 32, 1024, 4369, 8946, 20292, 34952, 61440] 29 (.node [15, 32, 240, 4369, 8738, 17476, 20292, 63624, 65416] 24 (.node [15, 32, 240, 3840, 4369, 17476, 35976, 61440, 61986] 22 (.node [15, 32, 240, 3840, 4369, 8946, 17476, 63624, 65416] 21 (.node [15, 32, 240, 3840, 4369, 8946, 17476, 63624, 64716] 20 .leaf .leaf) .leaf) (.node [15, 32, 240, 3840, 8738, 17476, 35976, 61440, 61713] 23 .leaf .leaf)) (.node [15, 32, 240, 4369, 8738, 20292, 35976, 61440] 27 (.node [15, 32, 240, 4369, 8738, 20292, 34952, 62464] 26 (.node [15, 32, 240, 4369, 8738, 17476, 34952, 36744, 62464] 25 .leaf .leaf) .leaf) (.node [15, 32, 1024, 3840, 4369, 8946, 17476, 63624] 28 .leaf .leaf))) (.node [15, 32, 3840, 4369, 8738, 17476, 34952, 35064, 62464] 34 (.node [15, 32, 3840, 4369, 8738, 8946, 17476, 63624, 64716] 32 (.node [15, 32, 3840, 4369, 8738, 8946, 17476, 35976, 61440] 31 (.node [15, 32, 3840, 4369, 8738, 8946, 17476, 34952, 62464] 30 .leaf .leaf) .leaf) (.node [15, 32, 3840, 4369, 8738, 8946, 17476, 63624, 65416] 33 .leaf .leaf)) (.node [15, 32, 3840, 4369, 8946, 17476, 34952, 62464] 36 (.node [15, 32, 3840, 4369, 8946, 17476, 20292, 63624] 35 .leaf .leaf) (.node [15, 32, 3840, 4369, 8946, 17476, 35976, 61440] 37 .leaf .leaf))))) (.node [15, 64, 3840, 4369, 8738, 17652, 63624, 64716] 58 (.node [15, 64, 240, 3840, 4369, 8738, 17652, 63624, 64716] 48 (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 65416] 43 (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 64250] 41 (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 64170] 40 (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 63736] 39 .leaf .leaf) .leaf) (.node [15, 32, 3840, 4369, 8946, 17476, 63624, 64716] 42 .leaf .leaf)) (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63736, 65416] 46 (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 65450] 45 (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 64764] 44 .leaf .leaf) .leaf) (.node [15, 64, 240, 3840, 4369, 8738, 17476, 64170, 64716] 47 .leaf .leaf))) (.node [15, 64, 3840, 4369, 8738, 17476, 17652, 63624, 64764] 53 (.node [15, 64, 3840, 4369, 8738, 17476, 17652, 63624, 63736] 51 (.node [15, 64, 240, 3840, 4369, 8738, 17652, 63624, 65416] 50 (.node [15, 64, 240, 3840, 4369, 8738, 17652, 63624, 64764] 49 .leaf .leaf) .leaf) (.node [15, 64, 3840, 4369, 8738, 17476, 17652, 63624, 64170] 52 .leaf .leaf)) (.node [15, 64, 3840, 4369, 8738, 17652, 63624, 63736] 56 (.node [15, 64, 3840, 4369, 8738, 17652, 62708, 63624] 55 (.node [15, 64, 3840, 4369, 8738, 17652, 52476, 63624] 54 .leaf .leaf) .leaf) (.node [15, 64, 3840, 4369, 8738, 17652, 63624, 64170] 57 .leaf .leaf)))) (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 64764] 68 (.node [15, 160, 3840, 4369, 8946, 17476, 63624, 64170] 63 (.node [15, 160, 240, 3840, 4369, 8738, 17476, 34952, 62464] 61 (.node [15, 64, 3840, 4369, 8738, 17652, 63624, 65416] 60 (.node [15, 64, 3840, 4369, 8738, 17652, 63624, 64764] 59 .leaf .leaf) .leaf) (.node [15, 160, 240, 3840, 4369, 8738, 17476, 64170, 64716] 62 .leaf .leaf)) (.node [15, 192, 240, 3840, 4369, 8738, 17476, 64716, 65416] 66 (.node [15, 192, 240, 3840, 4369, 8738, 17476, 64170, 64716] 65 (.node [15, 192, 240, 3840, 4369, 8738, 17476, 63624, 64764] 64 .leaf .leaf) .leaf) (.node [15, 192, 3840, 4369, 8738, 17476, 17652, 63624, 64716] 67 .leaf .leaf))) (.node [15, 240, 512, 3840, 4369, 12066, 17476, 63624, 64170] 73 (.node [15, 240, 512, 3840, 4369, 8738, 17476, 64170, 64716] 71 (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63736, 65416] 70 (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 65450] 69 .leaf .leaf) .leaf) (.node [15, 240, 512, 3840, 4369, 12066, 17476, 63624, 63736] 72 .leaf .leaf)) (.node [15, 240, 512, 4369, 8738, 12066, 17476, 63624, 64716] 75 (.node [15, 240, 512, 3840, 4369, 12066, 17476, 63624, 65450] 74 .leaf .leaf) (.node [15, 240, 512, 4369, 8738, 12066, 17476, 63624, 65416] 76 .leaf .leaf)))))) (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 63736] 116 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63736, 65416] 97 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34984, 62464] 87 (.node [15, 240, 512, 4369, 12066, 17476, 63624, 65314] 82 (.node [15, 240, 512, 4369, 12066, 17476, 63624, 64170] 80 (.node [15, 240, 512, 4369, 12066, 17476, 63624, 63736] 79 (.node [15, 240, 512, 4369, 12066, 17476, 44970, 63624] 78 .leaf .leaf) .leaf) (.node [15, 240, 512, 4369, 12066, 17476, 63624, 64716] 81 .leaf .leaf)) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34952, 62496] 85 (.node [15, 240, 512, 4369, 12066, 17476, 63624, 65450] 84 (.node [15, 240, 512, 4369, 12066, 17476, 63624, 65416] 83 .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34952, 63656] 86 .leaf .leaf))) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 61472, 63656] 92 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 36008, 61440] 90 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 35976, 61472] 89 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34984, 63656] 88 .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 61440, 63656] 91 .leaf .leaf)) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63736, 64170] 95 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63656] 94 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 63656] 93 .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63736, 64648] 96 .leaf .leaf)))) (.node [15, 240, 1024, 3840, 8738, 17476, 34984, 61440, 61713] 107 (.node [15, 240, 1024, 3840, 4369, 8738, 20292, 63624, 63736] 102 (.node [15, 240, 1024, 3840, 4369, 8738, 20292, 34952, 61472] 100 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 64170, 64716] 99 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 64170, 64648] 98 .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 20292, 34984, 61440] 101 .leaf .leaf)) (.node [15, 240, 1024, 3840, 4369, 8946, 17476, 63624, 64170] 105 (.node [15, 240, 1024, 3840, 4369, 8738, 34984, 61440, 62532] 104 (.node [15, 240, 1024, 3840, 4369, 8738, 20292, 63624, 64170] 103 .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 17476, 34984, 61440, 61986] 106 .leaf .leaf))) (.node [15, 240, 1024, 4369, 8738, 17476, 20292, 63624, 64170] 112 (.node [15, 240, 1024, 4369, 8738, 17476, 20292, 34984, 61440] 110 (.node [15, 240, 1024, 4369, 8738, 17476, 20292, 34952, 61472] 109 (.node [15, 240, 1024, 4369, 8738, 8946, 20292, 63624] 108 .leaf .leaf) .leaf) (.node [15, 240, 1024, 4369, 8738, 17476, 20292, 63624, 63736] 111 .leaf .leaf)) (.node [15, 240, 1024, 4369, 8738, 20292, 34952, 61472] 114 (.node [15, 240, 1024, 4369, 8738, 17476, 34952, 36744, 61472] 113 .leaf .leaf) (.node [15, 240, 1024, 4369, 8738, 20292, 34984, 61440] 115 .leaf .leaf))))) (.node [15, 240, 2560, 3840, 4369, 8738, 17476, 63624, 65450] 136 (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 36008, 61440] 126 (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 65484] 121 (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 64716] 119 (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 64648] 118 (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 64170] 117 .leaf .leaf) .leaf) (.node [15, 240, 1024, 4369, 8738, 20292, 63624, 65416] 120 .leaf .leaf)) (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 34952, 62496] 124 (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 17652, 63624] 123 (.node [15, 240, 1056, 3840, 4369, 8738, 12066, 17476, 63624] 122 .leaf .leaf) .leaf) (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 34952, 63624] 125 .leaf .leaf))) (.node [15, 240, 1056, 3840, 8738, 17476, 34952, 61440, 61713] 131 (.node [15, 240, 1056, 3840, 4369, 8738, 34952, 61440, 62532] 129 (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 63624] 128 (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 61440, 63624] 127 .leaf .leaf) .leaf) (.node [15, 240, 1056, 3840, 4369, 17476, 34952, 61440, 61986] 130 .leaf .leaf)) (.node [15, 240, 1056, 4369, 8738, 17652, 20292, 34952, 61440] 134 (.node [15, 240, 1056, 4369, 8738, 17476, 34952, 36744, 61440] 133 (.node [15, 240, 1056, 4369, 8738, 12066, 20292, 34952, 61440] 132 .leaf .leaf) .leaf) (.node [15, 240, 1056, 4369, 8738, 20292, 34952, 61440] 135 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8704, 8738, 17476, 63736, 65416] 146 (.node [15, 240, 3072, 3840, 4369, 8738, 17476, 64170, 64716] 141 (.node [15, 240, 2560, 4369, 8738, 12066, 17476, 63624, 64170] 139 (.node [15, 240, 2560, 3840, 4369, 8738, 17476, 64170, 64716] 138 (.node [15, 240, 2560, 3840, 4369, 8738, 17476, 63736, 64170] 137 .leaf .leaf) .leaf) (.node [15, 240, 3072, 3840, 4369, 8738, 17476, 34952, 61472] 140 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8224, 8738, 17476, 63736, 65416] 144 (.node [15, 240, 3840, 4369, 8224, 8738, 17476, 35976, 61440] 143 (.node [15, 240, 3072, 4369, 8738, 20292, 63624, 64716] 142 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8704, 8738, 17476, 63624, 65450] 145 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 61440, 64648] 151 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 34952, 64648] 149 (.node [15, 240, 3840, 4369, 8704, 12066, 17476, 63624, 65416] 148 (.node [15, 240, 3840, 4369, 8704, 8738, 17476, 64716, 65416] 147 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 35976, 64648] 150 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64648] 153 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 62464, 64648] 152 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64764] 154 .leaf .leaf))))))) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 44714, 64648] 233 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34952, 63656] 194 (.node [15, 240, 3840, 4369, 8738, 16448, 17476, 63624, 64764] 175 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 64250] 165 (.node [15, 240, 3840, 4369, 8738, 8946, 20292, 63624, 64716] 160 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 64648] 158 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 64170, 64716] 157 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63736, 65416] 156 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 64716, 65416] 159 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 63688] 163 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 36008, 61440] 162 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 34952, 62496] 161 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 64136] 164 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63736, 65450] 170 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63736, 64170] 168 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 65484] 167 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 64764] 166 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63736, 65416] 169 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 64716, 65450] 173 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 64716, 65416] 172 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 64170, 64716] 171 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 12066, 20292, 63624, 64716] 174 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 64250] 185 (.node [15, 240, 3840, 4369, 8738, 17408, 17476, 63736, 65416] 180 (.node [15, 240, 3840, 4369, 8738, 16448, 17652, 63624, 63736] 178 (.node [15, 240, 3840, 4369, 8738, 16448, 17476, 63736, 65416] 177 (.node [15, 240, 3840, 4369, 8738, 16448, 17476, 63736, 64170] 176 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17408, 17476, 34984, 61440] 179 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 63688] 183 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 36008, 61440] 182 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 34952, 62496] 181 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 64136] 184 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 64170, 64716] 190 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63736, 64170] 188 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 65484] 187 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 65450] 186 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63736, 65416] 189 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 64716, 65416] 192 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 64170, 64764] 191 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 64764, 65416] 193 .leaf .leaf))))) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 36008, 61440] 214 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 64170, 64716] 204 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 64764] 199 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 61472, 63656] 197 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 61440, 63656] 196 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34984, 63656] 195 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 63656] 198 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63736, 64170] 202 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63656] 201 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 65450] 200 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63736, 65416] 203 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 61472, 62496] 209 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 36008, 61440] 207 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 35976, 61472] 206 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 34984, 62464] 205 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 61440, 62496] 208 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62564, 65312] 212 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62496] 211 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62464, 62496] 210 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62704, 63010] 213 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656, 64170] 224 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 62532, 63656] 219 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 61440, 62464] 217 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 52460, 63656] 216 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 36776, 63656] 215 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 62464] 218 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656, 63736] 222 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656, 63663] 221 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 62532, 65280] 220 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656, 63929] 223 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 35064, 62464, 64648] 229 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656, 65448] 227 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656, 65280] 226 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656, 64748] 225 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 35064, 43690, 62464] 228 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 36008, 61440] 231 (.node [15, 240, 3840, 4369, 8738, 17476, 35064, 64648] 230 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 36088, 64648] 232 .leaf .leaf)))))) (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648, 64716] 272 (.node [15, 240, 3840, 4369, 8738, 17476, 43690, 62464, 64648] 253 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648, 65194] 243 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61986, 64648] 238 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61680, 61986] 236 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61472] 235 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61440, 61472] 234 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61680, 64648] 237 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648, 64760] 241 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648, 64716] 240 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648, 64655] 239 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648, 64921] 242 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 36744, 52428, 61472] 248 (.node [15, 240, 3840, 4369, 8738, 17476, 36088, 44714, 61440] 246 (.node [15, 240, 3840, 4369, 8738, 17476, 36008, 61440] 245 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648, 65416] 244 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 36088, 64648] 247 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 36776, 52460, 61440] 251 (.node [15, 240, 3840, 4369, 8738, 17476, 36744, 63656] 250 (.node [15, 240, 3840, 4369, 8738, 17476, 36744, 61472, 63656] 249 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 36776, 63656] 252 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656, 64170] 263 (.node [15, 240, 3840, 4369, 8738, 17476, 52460, 63656] 258 (.node [15, 240, 3840, 4369, 8738, 17476, 52428, 61472, 63656] 256 (.node [15, 240, 3840, 4369, 8738, 17476, 44714, 64648] 255 (.node [15, 240, 3840, 4369, 8738, 17476, 43690, 64648] 254 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 52428, 63656] 257 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656, 63736] 261 (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656, 63663] 260 (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 62564, 63656] 259 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656, 63929] 262 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 61986, 64648] 268 (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656, 65448] 266 (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656, 65312] 265 (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656, 64748] 264 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 61680, 64648] 267 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 63010, 64648] 270 (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 62704, 64648] 269 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648, 64655] 271 .leaf .leaf))))) (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 64748] 291 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64250, 65450] 282 (.node [15, 240, 3840, 4369, 8738, 17476, 62532, 63656] 277 (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648, 65194] 275 (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648, 64921] 274 (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648, 64760] 273 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648, 65416] 276 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 63010, 64648] 280 (.node [15, 240, 3840, 4369, 8738, 17476, 62704, 64648] 279 (.node [15, 240, 3840, 4369, 8738, 17476, 62564, 63656] 278 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64250, 64764] 281 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 63736, 64170] 287 (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 63663] 285 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65450, 65484] 284 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64764, 65484] 283 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 63736] 286 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 64170] 289 (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 63929] 288 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 64716] 290 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64170, 65450] 301 (.node [15, 240, 3840, 4369, 8738, 17476, 63688, 64170] 296 (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 65416] 294 (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 65312] 293 (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 65280] 292 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63656, 65448] 295 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64170, 64250] 299 (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64136] 298 (.node [15, 240, 3840, 4369, 8738, 17476, 63688, 65416] 297 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64170, 64764] 300 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 65416, 65484] 306 (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64764, 65416] 304 (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64648] 303 (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64250, 65416] 302 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 65416, 65450] 305 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 64136, 64716] 308 (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 65450] 307 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 64170, 64250, 64716] 309 .leaf .leaf)))))))) (.node [15, 240, 4369, 8738, 20292, 62464, 64648] 466 (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 63736] 388 (.node [15, 240, 3840, 4369, 8738, 34984, 62532, 65280] 349 (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 52476, 63624] 330 (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 65194] 320 (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 64655] 315 (.node [15, 240, 3840, 4369, 8738, 17476, 64170, 64716, 65484] 313 (.node [15, 240, 3840, 4369, 8738, 17476, 64170, 64716, 65450] 312 (.node [15, 240, 3840, 4369, 8738, 17476, 64170, 64716, 64764] 311 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 64170, 64764] 314 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 64760] 318 (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 64716, 65416] 317 (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 64716] 316 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 64921] 319 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 64716, 65450] 325 (.node [15, 240, 3840, 4369, 8738, 17476, 64716, 65416, 65450] 323 (.node [15, 240, 3840, 4369, 8738, 17476, 64716, 64764, 65416] 322 (.node [15, 240, 3840, 4369, 8738, 17476, 64648, 65416] 321 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 64716, 65416, 65484] 324 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17652, 17663, 20292, 63624] 328 (.node [15, 240, 3840, 4369, 8738, 17508, 20292, 63624] 327 (.node [15, 240, 3840, 4369, 8738, 17476, 64764, 65416] 326 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 22005, 63624] 329 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8738, 20292, 34984, 52460, 61440] 340 (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 64764] 335 (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 64170] 333 (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 63736] 332 (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 62708, 63624] 331 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 64716] 334 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 20292, 34952, 52428, 61472] 338 (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 65484] 337 (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624, 65416] 336 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 20292, 34952, 61472, 62564] 339 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 64764] 345 (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 64648] 343 (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 63736, 64764] 342 (.node [15, 240, 3840, 4369, 8738, 20292, 34984, 61440, 62532] 341 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 64716, 64764] 344 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 20292, 64716, 65416] 347 (.node [15, 240, 3840, 4369, 8738, 20292, 64170, 64716] 346 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 34984, 62532, 63656] 348 .leaf .leaf))))) (.node [15, 240, 3840, 4369, 8946, 17476, 34952, 62464, 63010] 369 (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 63736] 359 (.node [15, 240, 3840, 4369, 8738, 62532, 64648] 354 (.node [15, 240, 3840, 4369, 8738, 62464, 62532, 64648] 352 (.node [15, 240, 3840, 4369, 8738, 35976, 62532, 64648] 351 (.node [15, 240, 3840, 4369, 8738, 35976, 61986, 62532] 350 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 62532, 63656] 353 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8946, 12066, 16179, 17476, 63624] 357 (.node [15, 240, 3840, 4369, 8946, 12066, 12079, 17476, 63624] 356 (.node [15, 240, 3840, 4369, 8946, 9762, 17476, 63624] 355 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 44970, 63624] 358 .leaf .leaf))) (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 65416] 364 (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 64716] 362 (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 64250] 361 (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 64170] 360 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 65314] 363 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8946, 17476, 20292, 63624, 64170] 367 (.node [15, 240, 3840, 4369, 8946, 17476, 17652, 63624, 64170] 366 (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624, 65450] 365 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8946, 17476, 34952, 43690, 62464] 368 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 17476, 34984, 61986, 63656] 379 (.node [15, 240, 3840, 4369, 8946, 17476, 63624, 65416, 65450] 374 (.node [15, 240, 3840, 4369, 8946, 17476, 63624, 63656] 372 (.node [15, 240, 3840, 4369, 8946, 17476, 35976, 61440, 61986] 371 (.node [15, 240, 3840, 4369, 8946, 17476, 35976, 44714, 61440] 370 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8946, 17476, 63624, 64170, 65450] 373 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8946, 17476, 64170, 64716] 377 (.node [15, 240, 3840, 4369, 8946, 17476, 63736, 64170] 376 (.node [15, 240, 3840, 4369, 8946, 17476, 63624, 65450] 375 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 17476, 34984, 61986, 62532] 378 .leaf .leaf))) (.node [15, 240, 3840, 4369, 17476, 61986, 64648] 384 (.node [15, 240, 3840, 4369, 17476, 61472, 61986, 63656] 382 (.node [15, 240, 3840, 4369, 17476, 35976, 61986, 64648] 381 (.node [15, 240, 3840, 4369, 17476, 35976, 61680, 61986] 380 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 17476, 61986, 63656] 383 .leaf .leaf)) (.node [15, 240, 3840, 4369, 35976, 61986, 62532] 386 (.node [15, 240, 3840, 4369, 34984, 61986, 62532] 385 .leaf .leaf) (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 63688] 387 .leaf .leaf)))))) (.node [15, 240, 4369, 8738, 12066, 17652, 20292, 63624] 427 (.node [15, 240, 3840, 8738, 17476, 61713, 64648] 408 (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 65416] 398 (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 63736] 393 (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 64716] 391 (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 64170] 390 (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 63961] 389 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4433, 8738, 17476, 63624, 65416] 392 .leaf .leaf)) (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 64409] 396 (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 64170] 395 (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 64136] 394 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4881, 8738, 17476, 63624, 64716] 397 .leaf .leaf))) (.node [15, 240, 3840, 8738, 17476, 34984, 61713, 62532] 403 (.node [15, 240, 3840, 8738, 16448, 17476, 20817, 63624, 63736] 401 (.node [15, 240, 3840, 8738, 13073, 17476, 63624, 65416] 400 (.node [15, 240, 3840, 8704, 8738, 13073, 17476, 63624, 65416] 399 .leaf .leaf) .leaf) (.node [15, 240, 3840, 8738, 17476, 20817, 63624, 63736] 402 .leaf .leaf)) (.node [15, 240, 3840, 8738, 17476, 35976, 61713, 64648] 406 (.node [15, 240, 3840, 8738, 17476, 35976, 61713, 61986] 405 (.node [15, 240, 3840, 8738, 17476, 34984, 61713, 63656] 404 .leaf .leaf) .leaf) (.node [15, 240, 3840, 8738, 17476, 61713, 63656] 407 .leaf .leaf)))) (.node [15, 240, 4369, 8738, 12066, 16179, 17476, 20292, 63624] 418 (.node [15, 240, 3872, 4369, 8738, 17476, 20292, 63624] 413 (.node [15, 240, 3840, 17476, 34984, 61713, 61986] 411 (.node [15, 240, 3840, 8738, 35976, 61713, 62532] 410 (.node [15, 240, 3840, 8738, 34984, 61713, 62532] 409 .leaf .leaf) .leaf) (.node [15, 240, 3840, 17476, 35976, 61713, 61986] 412 .leaf .leaf)) (.node [15, 240, 4369, 8738, 8946, 20292, 35976, 61440] 416 (.node [15, 240, 4369, 8738, 8946, 20292, 34952, 62464] 415 (.node [15, 240, 4369, 8738, 8946, 17476, 20292, 63624, 65416] 414 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 12066, 12079, 17476, 20292, 63624] 417 .leaf .leaf))) (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 65314] 423 (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 64170] 421 (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 63736] 420 (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 44970, 63624] 419 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 64716] 422 .leaf .leaf)) (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 65450] 425 (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 65416] 424 .leaf .leaf) (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624, 65484] 426 .leaf .leaf))))) (.node [15, 240, 4369, 8738, 17476, 36744, 62464, 64648] 447 (.node [15, 240, 4369, 8738, 17476, 20292, 63624, 64170, 65450] 437 (.node [15, 240, 4369, 8738, 17476, 17652, 20292, 63624, 65416] 432 (.node [15, 240, 4369, 8738, 12066, 20292, 63624, 64716] 430 (.node [15, 240, 4369, 8738, 12066, 20292, 44970, 52428, 61440] 429 (.node [15, 240, 4369, 8738, 12066, 20292, 34952, 62532, 65314] 428 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 17408, 20292, 63624, 65416] 431 .leaf .leaf)) (.node [15, 240, 4369, 8738, 17476, 20292, 34984, 36776, 61440] 435 (.node [15, 240, 4369, 8738, 17476, 20292, 34952, 61472, 65312] 434 (.node [15, 240, 4369, 8738, 17476, 20292, 34952, 36744, 61472] 433 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 17476, 20292, 34984, 61440, 65280] 436 .leaf .leaf))) (.node [15, 240, 4369, 8738, 17476, 20292, 64716, 65416] 442 (.node [15, 240, 4369, 8738, 17476, 20292, 63624, 65450] 440 (.node [15, 240, 4369, 8738, 17476, 20292, 63624, 65416, 65450] 439 (.node [15, 240, 4369, 8738, 17476, 20292, 63624, 64648] 438 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 17476, 20292, 63736, 65416] 441 .leaf .leaf)) (.node [15, 240, 4369, 8738, 17476, 36744, 52428, 61472] 445 (.node [15, 240, 4369, 8738, 17476, 35976, 36744, 64648] 444 (.node [15, 240, 4369, 8738, 17476, 35064, 36744, 62464] 443 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 17476, 36744, 61472, 63656] 446 .leaf .leaf)))) (.node [15, 240, 4369, 8738, 20292, 34952, 62464, 64648] 457 (.node [15, 240, 4369, 8738, 17652, 20292, 63624, 65416] 452 (.node [15, 240, 4369, 8738, 17652, 20292, 34952, 62708, 65280] 450 (.node [15, 240, 4369, 8738, 17476, 36744, 64648] 449 (.node [15, 240, 4369, 8738, 17476, 36744, 63656] 448 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 17652, 20292, 36744, 52476, 61440] 451 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 34952, 62464, 62704] 455 (.node [15, 240, 4369, 8738, 20292, 34952, 43690, 62464] 454 (.node [15, 240, 4369, 8738, 20292, 34952, 35064, 62464] 453 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 20292, 34952, 62464, 63010] 456 .leaf .leaf))) (.node [15, 240, 4369, 8738, 20292, 35976, 61440, 61986] 462 (.node [15, 240, 4369, 8738, 20292, 35976, 44714, 61440] 460 (.node [15, 240, 4369, 8738, 20292, 35976, 36088, 61440] 459 (.node [15, 240, 4369, 8738, 20292, 34952, 64648] 458 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8738, 20292, 35976, 61440, 61680] 461 .leaf .leaf)) (.node [15, 240, 4369, 8738, 20292, 35976, 64648] 464 (.node [15, 240, 4369, 8738, 20292, 35976, 61440, 64648] 463 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 61440, 64648] 465 .leaf .leaf))))))) (.node [15, 3840, 4369, 8946, 17476, 63736, 64170] 544 (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 63656] 505 (.node [15, 1056, 3840, 4369, 8946, 17476, 34952, 61440] 486 (.node [15, 240, 4881, 12066, 17476, 34952, 61440, 65314] 476 (.node [15, 240, 4433, 8738, 17476, 34952, 36744, 44970, 61440] 471 (.node [15, 240, 4369, 8738, 20292, 64716, 65416] 469 (.node [15, 240, 4369, 8738, 20292, 64648] 468 (.node [15, 240, 4369, 8738, 20292, 63624, 64648] 467 .leaf .leaf) .leaf) (.node [15, 240, 4369, 8946, 12066, 17476, 20292, 63624] 470 .leaf .leaf)) (.node [15, 240, 4881, 8738, 17476, 36744, 63624] 474 (.node [15, 240, 4881, 8738, 17476, 34952, 36744, 44970, 61440] 473 (.node [15, 240, 4433, 8738, 17476, 36744, 63624] 472 .leaf .leaf) .leaf) (.node [15, 240, 4881, 12066, 17476, 34952, 44970, 61440] 475 .leaf .leaf))) (.node [15, 1024, 3840, 4369, 8946, 17476, 34952, 61472] 481 (.node [15, 1024, 3840, 4369, 8738, 8946, 17476, 63624, 63736] 479 (.node [15, 240, 4881, 12066, 17476, 63624] 478 (.node [15, 240, 4881, 12066, 17476, 34952, 63624] 477 .leaf .leaf) .leaf) (.node [15, 1024, 3840, 4369, 8738, 17476, 34952, 35064, 61472] 480 .leaf .leaf)) (.node [15, 1056, 3840, 4369, 8946, 12066, 17476, 34952, 61440] 484 (.node [15, 1056, 3840, 4369, 8738, 17476, 34952, 35064, 61440] 483 (.node [15, 1024, 3840, 4369, 8946, 17476, 34984, 61440] 482 .leaf .leaf) .leaf) (.node [15, 1056, 3840, 4369, 8946, 17476, 17652, 34952, 61440] 485 .leaf .leaf)))) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 64250] 496 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 22005, 63624] 491 (.node [15, 3840, 4369, 8738, 8946, 12066, 17476, 63624, 63736] 489 (.node [15, 3840, 4369, 8224, 8946, 17476, 63624, 63736] 488 (.node [15, 1264, 3840, 4369, 8738, 8946, 17476, 63624] 487 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 17663, 63624] 490 .leaf .leaf)) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 63736] 494 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 62708, 63624] 493 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 52476, 63624] 492 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 64170] 495 .leaf .leaf))) (.node [15, 3840, 4369, 8738, 8946, 17476, 34952, 35064, 62464] 501 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 65416] 499 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 64764] 498 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624, 64716] 497 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 20292, 63624, 63736] 500 .leaf .leaf)) (.node [15, 3840, 4369, 8738, 8946, 17476, 35976, 36088, 61440] 503 (.node [15, 3840, 4369, 8738, 8946, 17476, 34952, 62464, 62704] 502 .leaf .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 35976, 61440, 61680] 504 .leaf .leaf))))) (.node [15, 3840, 4369, 8946, 17476, 17652, 63624, 64170] 525 (.node [15, 3840, 4369, 8738, 17476, 35064, 61472, 63656] 515 (.node [15, 3840, 4369, 8738, 8946, 17476, 63736, 65416] 510 (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 64764] 508 (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 64716, 64764] 507 (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 63736, 64764] 506 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 63736, 64170] 509 .leaf .leaf)) (.node [15, 3840, 4369, 8738, 17476, 35064, 36744, 61472] 513 (.node [15, 3840, 4369, 8738, 17476, 34984, 35064, 63656] 512 (.node [15, 3840, 4369, 8738, 8946, 17652, 20292, 63624] 511 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8738, 17476, 35064, 43690, 62464] 514 .leaf .leaf))) (.node [15, 3840, 4369, 8946, 12066, 17476, 34952, 61680, 65314] 520 (.node [15, 3840, 4369, 8738, 17476, 35064, 64648] 518 (.node [15, 3840, 4369, 8738, 17476, 35064, 63656] 517 (.node [15, 3840, 4369, 8738, 17476, 35064, 62464, 64648] 516 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8946, 12066, 17476, 17652, 63624] 519 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 17652, 34952, 61986, 62708] 523 (.node [15, 3840, 4369, 8946, 12066, 17476, 63624, 63736] 522 (.node [15, 3840, 4369, 8946, 12066, 17476, 35064, 44970, 61440] 521 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8946, 17476, 17652, 43690, 52476, 61440] 524 .leaf .leaf)))) (.node [15, 3840, 4369, 8946, 17476, 34984, 52460, 61440] 535 (.node [15, 3840, 4369, 8946, 17476, 34952, 61472, 62564] 530 (.node [15, 3840, 4369, 8946, 17476, 34952, 36744, 61472] 528 (.node [15, 3840, 4369, 8946, 17476, 20292, 34984, 61440] 527 (.node [15, 3840, 4369, 8946, 17476, 20292, 34952, 61472] 526 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8946, 17476, 34952, 52428, 61472] 529 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 34952, 63656] 533 (.node [15, 3840, 4369, 8946, 17476, 34952, 61472, 65312] 532 (.node [15, 3840, 4369, 8946, 17476, 34952, 61472, 63656] 531 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8946, 17476, 34984, 36776, 61440] 534 .leaf .leaf))) (.node [15, 3840, 4369, 8946, 17476, 61440, 63656] 540 (.node [15, 3840, 4369, 8946, 17476, 34984, 61440, 65280] 538 (.node [15, 3840, 4369, 8946, 17476, 34984, 61440, 63656] 537 (.node [15, 3840, 4369, 8946, 17476, 34984, 61440, 62532] 536 .leaf .leaf) .leaf) (.node [15, 3840, 4369, 8946, 17476, 34984, 63656] 539 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 63624, 63656] 542 (.node [15, 3840, 4369, 8946, 17476, 61472, 63656] 541 .leaf .leaf) (.node [15, 3840, 4369, 8946, 17476, 63656] 543 .leaf .leaf)))))) (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 64136] 583 (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 64170] 564 (.node [15, 4369, 8738, 17476, 35064, 36744, 62464] 554 (.node [15, 3840, 4433, 8738, 17652, 34952, 63624] 549 (.node [15, 3840, 4433, 8738, 17652, 34952, 52476, 61440] 547 (.node [15, 3840, 4433, 8738, 17476, 35064, 63624] 546 (.node [15, 3840, 4433, 8738, 17476, 34952, 35064, 52476, 61440] 545 .leaf .leaf) .leaf) (.node [15, 3840, 4433, 8738, 17652, 34952, 61440, 62708] 548 .leaf .leaf)) (.node [15, 3840, 4881, 8738, 17476, 35064, 63624] 552 (.node [15, 3840, 4881, 8738, 17476, 34952, 35064, 52476, 61440] 551 (.node [15, 3840, 4433, 8738, 17652, 63624] 550 .leaf .leaf) .leaf) (.node [15, 4369, 8738, 17476, 35064, 36744, 61472] 553 .leaf .leaf))) (.node [15, 4881, 12066, 17476, 34952, 35064, 61440] 559 (.node [15, 4433, 8738, 17652, 34952, 36744, 61440] 557 (.node [15, 4433, 8738, 17476, 35064, 36744, 61440] 556 (.node [15, 4369, 8946, 12066, 17652, 20292, 34952, 61440] 555 .leaf .leaf) .leaf) (.node [15, 4881, 8738, 17476, 35064, 36744, 61440] 558 .leaf .leaf)) (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 63695] 562 (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 63688] 561 (.node [32, 240, 3840, 4369, 8738, 17476, 34952, 34959, 62464] 560 .leaf .leaf) .leaf) (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 63736] 563 .leaf .leaf)))) (.node [79, 240, 3840, 17476, 34952, 61713, 61986] 574 (.node [79, 240, 3840, 4369, 17476, 34952, 61440, 61986, 65314] 569 (.node [79, 240, 3840, 4369, 8738, 34952, 61440, 62532, 62708] 567 (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 65416] 566 (.node [79, 240, 3840, 4369, 8738, 17476, 63624, 64716] 565 .leaf .leaf) .leaf) (.node [79, 240, 3840, 4369, 8738, 62532, 63624] 568 .leaf .leaf)) (.node [79, 240, 3840, 8738, 17476, 61713, 63624] 572 (.node [79, 240, 3840, 4369, 34952, 61986, 62532] 571 (.node [79, 240, 3840, 4369, 17476, 61986, 63624] 570 .leaf .leaf) .leaf) (.node [79, 240, 3840, 8738, 34952, 61713, 62532] 573 .leaf .leaf))) (.node [79, 3840, 4369, 17652, 34952, 61440, 61986] 579 (.node [79, 3840, 4369, 8738, 17652, 61440, 63624] 577 (.node [79, 3840, 4369, 8738, 17652, 34952, 61440, 62708] 576 (.node [79, 3840, 4369, 8738, 17652, 34952, 52476, 61440] 575 .leaf .leaf) .leaf) (.node [79, 3840, 4369, 8738, 17652, 63624] 578 .leaf .leaf)) (.node [207, 240, 3840, 4369, 8738, 17476, 63624, 64716] 581 (.node [192, 207, 240, 3840, 4369, 8738, 17476, 63624, 64716] 580 .leaf .leaf) (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 63736] 582 .leaf .leaf))))) (.node [240, 1056, 3840, 4369, 8738, 17476, 34952, 34959, 61440] 602 (.node [240, 527, 3840, 8738, 17476, 61713, 63624] 593 (.node [240, 527, 3840, 4369, 8738, 34952, 61440, 62532, 62708] 588 (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 64716] 586 (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 64170] 585 (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 64143] 584 .leaf .leaf) .leaf) (.node [240, 527, 3840, 4369, 8738, 17476, 63624, 65416] 587 .leaf .leaf)) (.node [240, 527, 3840, 4369, 17476, 61986, 63624] 591 (.node [240, 527, 3840, 4369, 17476, 34952, 61440, 61986, 65314] 590 (.node [240, 527, 3840, 4369, 8738, 62532, 63624] 589 .leaf .leaf) .leaf) (.node [240, 527, 3840, 4369, 34952, 61986, 62532] 592 .leaf .leaf))) (.node [240, 527, 4369, 12066, 17476, 61440, 63624] 598 (.node [240, 527, 4369, 12066, 17476, 34952, 44970, 61440] 596 (.node [240, 527, 3840, 17476, 34952, 61713, 61986] 595 (.node [240, 527, 3840, 8738, 34952, 61713, 62532] 594 .leaf .leaf) .leaf) (.node [240, 527, 4369, 12066, 17476, 34952, 61440, 65314] 597 .leaf .leaf)) (.node [240, 527, 4369, 12066, 34952, 61440, 62532] 600 (.node [240, 527, 4369, 12066, 17476, 63624] 599 .leaf .leaf) (.node [240, 1024, 3840, 4369, 8738, 17476, 34952, 34959, 61472] 601 .leaf .leaf)))) (.node [240, 3840, 4881, 8738, 17476, 34959, 63624] 612 (.node [240, 3840, 4369, 8738, 17476, 34959, 61472, 63656] 607 (.node [240, 3840, 4369, 8738, 17476, 34959, 35064, 62464] 605 (.node [240, 2575, 3840, 4369, 8738, 17476, 63624, 64170] 604 (.node [240, 2560, 2575, 3840, 4369, 8738, 17476, 63624, 64170] 603 .leaf .leaf) .leaf) (.node [240, 3840, 4369, 8738, 17476, 34959, 36744, 61472] 606 .leaf .leaf)) (.node [240, 3840, 4369, 8738, 17476, 34959, 64648] 610 (.node [240, 3840, 4369, 8738, 17476, 34959, 63656] 609 (.node [240, 3840, 4369, 8738, 17476, 34959, 62464, 64648] 608 .leaf .leaf) .leaf) (.node [240, 3840, 4433, 8738, 17476, 34959, 63624] 611 .leaf .leaf))) (.node [3840, 4369, 8738, 17476, 34959, 35064, 61472] 617 (.node [240, 4433, 8738, 17476, 34959, 36744, 61440] 615 (.node [240, 4369, 8738, 17476, 34959, 36744, 62464] 614 (.node [240, 4369, 8738, 17476, 34959, 36744, 61472] 613 .leaf .leaf) .leaf) (.node [240, 4881, 8738, 17476, 34959, 36744, 61440] 616 .leaf .leaf)) (.node [3840, 4433, 8738, 17476, 34959, 35064, 61440] 619 (.node [3840, 4369, 8738, 17476, 34959, 35064, 62464] 618 .leaf .leaf) (.node [3840, 4881, 8738, 17476, 34959, 35064, 61440] 620 .leaf .leaf)))))))))
set_option maxRecDepth 2400 in
def hints7 : Array (List Nat) := #[[14, 14, 3, 5, 15, 5, 3, 3, 3, 5, 15], [], [], [], [], [], [], [], [], [], [37, 37, 38, 15], [37, 37, 38, 15], [9, 9, 13, 38, 15], [7, 7, 38, 10, 15], [1, 1, 1, 5, 4, 5, 5, 5, 4, 4], [9, 7, 7, 9, 5], [9, 18, 7, 14, 14], [43, 51], [], [], [14, 37], [9, 9, 38, 15, 14], [42, 51], [42, 43], [7, 32, 9, 15, 15], [21, 24], [1, 1, 15, 5, 15], [14, 14, 4, 5, 4], [14, 14, 3, 5, 3, 15, 3, 5, 5, 5, 15], [3, 5, 3, 14, 3, 15, 5, 14, 5, 15, 14, 15], [], [], [7, 7, 38, 15, 15], [15, 37], [17, 24], [14, 15, 14, 3, 3, 3, 3, 15, 5, 5, 15, 15, 5, 13, 15, 31], [1, 5, 5, 15], [14, 5, 5, 4], [0, 3, 0, 15, 0, 37, 2, 37, 3, 38, 15, 37, 3, 2, 15, 2, 3, 3, 3, 3, 3, 38, 15, 37], [14, 14, 15, 14, 9, 3, 12, 38, 15, 14, 15, 15, 15, 3, 15, 37], [14, 14, 15, 7, 3, 12, 14, 37, 15, 15, 15, 14, 3, 38, 15, 15], [14, 5, 3, 37, 14, 14, 15, 5, 15, 15], [14, 14, 37, 38, 12, 37, 14, 31, 15, 15, 15, 15, 3, 15], [14, 14, 15, 14, 37, 38, 12, 37, 15, 15, 3, 14, 15, 31], [16], [9, 7, 11, 16], [9, 13, 49, 15], [7, 16, 10, 15], [14, 16, 14], [], [9, 13, 49, 15, 14], [15, 16, 15], [7, 10, 16, 15, 15], [], [14, 5, 14, 14, 14, 5, 2, 9, 14, 13, 2, 15, 3, 10, 15, 15, 15, 16], [1, 5, 1, 15, 5, 5, 15, 13, 15, 14, 15, 15, 15, 7, 15, 10, 15, 16], [14, 3, 14, 15, 14, 9, 3, 15, 49, 15, 14, 15, 15, 3, 15, 3, 15, 16], [14, 3, 14, 14, 3, 15, 3, 3, 3, 14, 16, 15, 15, 15, 15, 10, 49, 3, 15], [14, 5, 14, 14, 5, 15, 7, 5, 14, 5, 15, 15, 15, 16, 15, 15, 14, 16], [36, 16, 14, 5, 16, 16, 9, 16, 14, 14, 15, 3, 7, 49, 15, 15], [14, 5, 14, 14, 15, 14, 5, 5, 15, 5, 5, 13, 15, 15, 15, 16, 16, 5, 14], [12, 17], [14, 7, 54, 10, 14], [14, 14, 7, 15, 3, 12, 14, 37, 7, 14, 7, 14, 3, 54, 14, 10], [], [15, 10, 14], [9, 37, 5], [15], [9, 7, 11, 26], [26], [9, 13, 45, 15], [7, 26, 10, 15], [9, 13, 45, 15, 14], [14, 26, 14], [], [7, 10, 26, 15, 15], [15, 26, 15], [], [14, 5, 14, 14, 14, 9, 14, 13, 5, 4, 4, 15, 5, 10, 15, 15, 15, 26], [14, 14, 3, 14, 15, 14, 3, 13, 3, 15, 3, 3, 15, 15, 26, 3, 14, 15, 26], [14, 3, 14, 14, 3, 14, 3, 3, 15, 7, 15, 15, 15, 14, 26, 26, 15, 15], [14, 5, 14, 14, 14, 26, 5, 15, 5, 5, 5, 15, 15, 15, 15, 10, 45, 5, 15], [0, 5, 0, 15, 3, 13, 15, 14, 5, 15, 15, 15, 15, 7, 15, 10, 15, 26], [14, 5, 14, 15, 14, 9, 45, 15, 14, 5, 15, 15, 15, 15, 26, 5, 15, 5], [32, 26, 14, 3, 9, 26, 14, 14, 26, 26, 15, 5, 7, 45, 15, 15], [], [], [], [], [], [], [], [], [], [0, 0, 0, 3, 3, 3, 2, 3, 2, 2], [9, 7, 9, 7, 3], [37, 37, 39, 15], [9, 13, 9, 39, 15], [37, 37, 39, 15], [7, 7, 39, 10, 15], [], [], [9, 9, 39, 15, 14], [14, 37], [43, 51], [9, 14, 30, 7, 14], [42, 51], [42, 43], [14, 15, 14, 5, 15, 3, 3, 5, 5, 5, 15, 15, 5, 13, 15, 17], [], [], [15, 37], [7, 7, 39, 15, 15], [21, 24], [0, 3, 3, 15], [14, 3, 3, 2], [14, 14, 15, 14, 37, 39, 12, 37, 15, 15, 15, 17, 5, 14], [14, 14, 14, 17, 37, 39, 12, 37, 15, 15, 15, 15, 5, 15], [1, 5, 1, 15, 1, 37, 5, 39, 15, 37, 4, 37, 5, 4, 15, 4, 5, 39, 15, 37, 5, 5, 5, 5], [14, 14, 14, 37, 15, 7, 5, 12, 15, 15, 15, 39, 15, 15, 14, 5], [14, 14, 15, 14, 9, 39, 15, 14, 5, 12, 15, 15, 15, 37, 15, 5], [14, 3, 14, 14, 5, 37, 15, 3, 15, 15], [5], [5], [], [], [], [], [1, 1, 1, 15, 13, 3, 3, 15, 13, 4, 15, 10, 15, 10, 5, 5, 4, 4], [43, 51], [42, 51], [42, 43], [], [21, 24], [], [1, 3, 3, 15, 4], [], [9, 37, 3], [15, 10, 14], [15], [12, 21], [14, 7, 55, 10, 14], [14, 14, 14, 37, 7, 15, 5, 12, 7, 14, 7, 55, 14, 10, 14, 5], [12, 42], [13, 15, 38, 9, 15], [], [13, 14, 15], [37, 7, 5], [15], [19, 24, 12, 17], [24, 12, 17], [52, 12, 44, 53], [12, 37, 53], [9, 7, 12, 17, 15, 11], [37, 15, 15, 15], [37, 14, 14, 14], [13, 38, 15], [38, 10, 15], [1, 1, 9, 1, 4, 5, 5, 5, 9, 5, 5, 7, 4, 4, 5, 7, 12, 17], [5], [14, 14], [], [], [5, 15, 11], [5, 14, 15, 12, 12], [3, 14, 14, 14], [26, 15], [5, 15, 15, 15], [38, 13, 3, 12, 3], [13, 13, 45, 12, 15], [9, 26, 3], [26, 10, 10, 12, 15], [5, 55, 10, 12, 5], [45, 7, 5], [5, 55, 14, 10, 12, 14], [], [37, 7, 3], [13, 14, 15], [15], [12, 43], [13, 15, 39, 9, 15], [], [], [5, 14, 15, 12, 12], [5, 15, 11], [3, 15, 15, 15], [16, 15], [5, 14, 14, 14], [54, 3, 10, 12, 3], [13, 49, 13, 12, 15], [16, 10, 10, 12, 15], [49, 7, 3], [5, 39, 13, 12, 5], [16, 9, 5], [40, 41, 12, 31], [41, 12, 31], [56, 57, 12, 48], [57, 12, 37], [9, 7, 12, 31, 15, 11], [37, 14, 14, 14], [37, 15, 15, 15], [0, 0, 9, 0, 3, 3, 3, 3, 9, 2, 3, 2, 7, 2, 3, 7, 12, 31], [3], [13, 39, 15], [39, 10, 15], [15], [15], [], [], [], [], [], [], [], [], [54, 37], [54, 37], [14], [], [54, 12, 37, 14, 12, 37, 14], [43], [54, 37], [54, 12], [54, 37], [54, 12], [54, 37], [54, 12, 37, 12, 37, 14], [54, 37], [17], [37, 15, 39, 12, 12, 37, 15], [9, 9, 12, 9, 9, 7, 7, 5, 5, 12, 37, 5, 5, 12, 9, 7, 7, 7, 5, 17, 5, 5, 12, 37], [], [55, 37], [55, 37], [14], [], [42], [37, 55, 12, 12, 37, 14], [55, 12, 37, 14, 12, 37, 14], [55, 37], [55, 12], [55, 37], [55, 37], [55, 37], [55, 12], [], [], [1, 1, 12, 1, 4, 5, 5, 5, 5, 9, 4, 7, 4, 5, 17, 9, 5, 5, 37], [21], [38, 37, 15, 12, 12, 37, 15], [9, 9, 12, 9, 9, 3, 3, 12, 9, 7, 7, 3, 3, 12, 37, 7, 7, 7, 3, 3, 3, 31, 12, 37], [], [0, 0, 12, 0, 3, 3, 3, 9, 2, 3, 2, 7, 2, 9, 3, 3, 31, 3, 37], [39, 37, 12, 12, 37, 15], [9, 9, 9, 17, 5, 5, 5, 5, 7, 7, 7, 7, 7, 12, 37], [1, 9, 1, 17, 5, 5, 7, 5, 4, 4, 5, 5, 7, 37, 37], [38, 12, 37, 12, 37, 15], [9, 9, 9, 3, 3, 3, 3, 31, 7, 7, 7, 7, 7, 12, 37], [0, 9, 0, 3, 3, 7, 3, 31, 2, 2, 3, 3, 7, 37, 37], [38, 37], [38, 37], [38, 12], [38, 37], [38, 12], [38, 37], [38, 37], [38, 37], [9, 9, 9, 9, 5, 5, 9, 7, 7, 7, 44, 5, 5, 12, 37], [9, 9, 9, 9, 9, 5, 44, 5, 5, 5, 5, 5, 5, 7, 7, 12, 7, 7, 12, 37, 12, 7, 12, 37], [39, 37], [39, 37], [39, 37], [39, 12], [39, 37], [39, 37], [39, 37], [39, 12], [9, 9, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 48, 7, 7, 12, 7, 7, 12, 7, 12, 37, 12, 37], [0, 0, 9, 0, 3, 3, 3, 7, 3, 3, 37, 2, 2, 12, 2, 3, 7, 3, 37], [1, 1, 5, 5, 5, 5, 9, 4, 7, 4, 37, 9, 5, 17, 37], [1, 1, 9, 1, 5, 37, 5, 5, 5, 7, 5, 4, 4, 12, 4, 5, 7, 5, 37], [15, 15], [15, 14], [15, 14], [15, 15], [0, 31, 0, 9, 3, 9, 37, 12, 3, 37, 9, 37, 3, 9, 9, 37], [9, 9, 12, 9, 9, 3, 3, 9, 12, 9, 7, 7, 7, 15, 3, 3, 3, 37], [3], [37, 9, 37, 2, 3, 7, 7, 37, 2, 48, 7, 3, 7, 37, 12, 3], [9, 9, 9, 3, 3, 15, 3, 3, 3, 37, 7, 7, 12, 7, 7, 7, 12, 7], [9, 9, 9, 3, 37, 9, 31, 7, 7, 7, 12, 7, 7, 15, 12, 7, 15, 12, 15, 37], [37, 9, 37, 7, 37, 31, 37, 37, 37, 12, 3, 7, 3, 7], [9, 9, 9, 9, 3, 3, 9, 7, 7, 7, 3, 3, 48, 12, 37], [0, 0, 3, 3, 3, 3, 9, 2, 7, 2, 9, 3, 37, 31, 37], [9, 9, 9, 12, 9, 9, 15, 12, 9, 7, 7, 7, 3, 37, 7, 31, 15, 12, 15, 37], [37, 31, 37, 12, 3, 9, 3, 9, 37, 7, 37, 9, 37, 31], [9, 3, 15, 7, 7, 7, 7, 15, 15, 12, 15], [9, 9, 9, 9, 15, 5, 7, 15, 15, 12, 15], [9, 9, 9, 9, 3, 15, 7, 15, 15, 15, 12], [37, 3], [37, 12], [37, 12], [9, 12, 12], [9, 9, 12, 9, 9, 9, 12, 9, 15, 7, 7, 7, 17, 7, 5, 37, 15, 15, 12, 37], [9, 12, 12], [9, 12, 12], [9, 12, 12], [9, 9, 9, 9, 7, 12, 12, 37], [9, 5, 15, 7, 7, 7, 7, 15, 15, 12, 15], [7, 12, 12], [9, 9, 9, 17, 9, 5, 37, 7, 7, 12, 7, 7, 7, 12, 7, 15, 15, 15, 12, 37], [7, 12, 12], [7, 12, 12], [7, 12, 12], [9, 7, 7, 7, 7, 12, 12, 37], [17, 1, 37, 12, 5, 1, 9, 5, 9, 37, 9, 37, 9, 37, 5, 9], [9, 9, 9, 5, 37, 5, 5, 15, 5, 5, 7, 7, 12, 7, 7, 7, 12, 7], [5], [17, 37, 37, 12, 5, 9, 5, 9, 37, 7, 37, 17, 9, 37], [37, 9, 37, 7, 37, 4, 5, 7, 44, 4, 37, 12, 5, 7, 5, 7], [37, 9, 37, 17, 7, 37, 37, 37, 37, 12, 5, 7, 5, 7], [9, 9, 12, 9, 9, 9, 12, 9, 5, 5, 7, 7, 7, 5, 37, 15, 5, 5], [37, 12], [37, 12], [37, 5], [9, 7, 7, 7, 7, 12, 12, 37], [9, 9, 9, 9, 7, 12, 37, 12], [6, 6, 6, 3, 15, 10, 10, 3, 15, 15, 5, 7, 10, 10, 15, 10, 15, 7, 7], [14, 14, 15, 14, 15], [15, 15, 15, 15, 15], [14, 14, 14, 14, 14], [15, 15, 15, 15, 15], [15, 15, 15, 12, 12], [15, 15, 15], [15, 14, 15, 39, 14, 15, 14, 12, 14], [16, 37, 14, 12, 14], [15, 15, 15, 12], [5, 14, 5, 12, 14], [12], [15, 7, 15], [14, 14], [14, 43, 51, 14, 14], [14, 14], [9, 12, 9, 9, 9, 12, 9, 7, 7, 5, 37, 12, 12, 12, 5, 12, 14, 14, 5, 12, 7, 12, 7, 12, 12, 5, 12], [37, 14, 12, 14], [9, 9, 7, 12, 14, 14, 37, 7, 14, 14, 12], [15, 55, 15, 15, 15, 10, 14, 15], [14, 14, 13, 15, 15, 5, 55, 5, 37, 15, 15, 10, 14, 5, 5, 5], [0, 12, 0, 3, 3, 12, 12, 37, 37, 2, 2, 2, 3, 12, 14, 12, 37, 14], [14, 14, 9, 3, 37, 7, 7, 3, 37], [14, 14, 14, 51, 51, 5, 5, 14, 5, 7, 7, 7, 37, 12, 10, 37, 14], [1, 12, 1, 12, 37, 5, 12, 12, 37, 5, 14, 4, 4, 4, 37, 37, 17, 12, 5], [1, 1, 37, 5, 12, 5, 12, 4, 4, 12, 37], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 37, 9, 7, 7, 3, 3, 3, 3, 37, 3, 12, 7, 7, 3, 3, 48, 12, 37, 7, 7, 12, 7, 12, 37, 12, 7, 3, 12, 12, 37], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 37, 9, 7, 7, 53, 5, 37, 12, 37, 7, 7, 5, 5, 5, 5, 5, 5, 12, 7, 12, 7, 7, 12, 37, 12, 7, 12, 37, 5, 12], [6, 6, 6, 10, 15, 15, 3, 5, 7, 10, 15, 5, 10, 10, 15, 15, 10, 7, 7], [14, 15, 14, 14, 15], [15, 15, 15, 15, 15], [14, 14, 14, 14, 14], [15, 15, 15, 12], [15, 38, 14, 15, 14, 15, 14, 14, 12], [3, 3, 14, 12, 14], [15, 15, 15], [15, 15, 15, 15, 15], [15, 15, 15, 12, 12], [37, 14, 26, 12, 14], [3, 54, 14, 10, 14, 12], [14, 14], [12], [15, 15, 7], [14, 14], [14, 42, 14, 14, 51], [9, 12, 9, 9, 9, 7, 7, 3, 37, 12, 12, 12, 3, 12, 14, 14, 3, 12, 12, 9, 7, 12, 7, 12, 3, 12, 12], [37, 14, 12, 14], [14, 14], [9, 9, 7, 12, 14, 14, 37, 7, 14, 14, 12], [14, 14, 13, 15, 15, 3, 54, 3, 37, 15, 15, 10, 14, 3, 3, 3], [15, 54, 15, 15, 15, 10, 14, 15], [14, 14, 14, 3, 3, 14, 3, 51, 51, 7, 7, 7, 37, 12, 10, 37, 14], [0, 12, 0, 3, 12, 12, 37, 3, 14, 12, 37, 2, 2, 2, 37, 37, 31, 12, 3], [14, 14, 9, 37, 5, 7, 7, 5, 37], [1, 12, 1, 12, 37, 37, 5, 5, 12, 4, 4, 4, 5, 12, 14, 12, 37, 14], [0, 0, 3, 12, 3, 37, 12, 2, 2, 12, 37], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 37, 9, 7, 7, 3, 3, 3, 3, 3, 3, 12, 7, 7, 57, 3, 37, 12, 37, 7, 12, 7, 7, 12, 37, 12, 7, 12, 37, 3, 12], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 37, 9, 7, 7, 5, 5, 44, 12, 37, 7, 7, 5, 5, 5, 5, 37, 5, 12, 7, 7, 12, 7, 12, 37, 12, 7, 5, 12, 12, 37], [14, 14, 14, 14, 14, 14, 0, 14, 9, 14, 9, 9, 10, 7, 3, 14, 3, 3, 3, 37, 10, 7, 14, 37, 3, 37, 51, 48, 2, 12, 7, 7, 12, 7, 31, 12, 14, 37, 14, 10], [14, 14, 14, 14, 14, 14, 1, 14, 9, 14, 9, 9, 10, 7, 14, 37, 51, 44, 5, 37, 10, 7, 5, 14, 5, 37, 5, 5, 4, 12, 7, 12, 7, 7, 14, 37, 17, 12, 14, 10], [1, 15, 1, 35, 3, 5, 5, 15, 5, 15, 5, 15, 2, 3, 15, 3, 15, 15], [17, 37, 15, 5, 8, 3, 3, 3, 15, 11, 15, 15, 3, 15, 3, 15], [15, 37, 35, 2, 35, 3, 15, 15, 37, 37, 7, 15, 5, 15, 15], [11, 37, 3, 3, 3, 3, 3, 5, 37, 15, 5, 10, 15, 15], [8, 11, 1, 5, 5, 5, 5, 5, 5, 15, 15, 15, 10, 15, 15], [31, 37, 15, 3, 8, 5, 15, 11, 5, 15, 37, 15, 5, 15, 5], [17, 37, 15, 5, 8, 3, 3, 15, 11, 15, 37, 3, 15, 3, 15], [0, 15, 0, 3, 15, 3, 30, 5, 3, 5, 15, 15, 4, 15, 15, 5, 15, 5], [8, 11, 0, 3, 3, 3, 3, 3, 5, 15, 15, 15, 10, 15, 15], [15, 37, 15, 37, 30, 4, 30, 5, 15, 7, 37, 15, 15, 15, 3], [11, 37, 5, 5, 5, 5, 5, 5, 37, 15, 3, 10, 15, 15], [31, 37, 15, 3, 8, 15, 11, 5, 5, 5, 15, 15, 15, 5, 15, 5], [], [31, 37, 15, 3, 8, 15, 8, 30, 37, 15, 15, 15, 15, 31], [], [17, 37, 15, 5, 8, 37, 35, 15, 8, 15, 17, 15, 15, 15], [14, 14, 14, 3, 3, 3, 43, 43, 10, 7, 10, 37, 12, 7, 37, 14], [0, 12, 0, 3, 3, 12, 12, 37, 3, 12, 37, 14, 37, 37, 12, 37, 14], [14, 14, 14, 42, 42, 5, 5, 5, 10, 37, 12, 7, 7, 10, 37, 14], [1, 12, 1, 12, 37, 5, 5, 12, 37, 37, 5, 12, 37, 14, 12, 37, 14], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 37, 9, 3, 3, 3, 3, 3, 7, 7, 3, 12, 3, 3, 56, 7, 7, 12, 37, 7, 12, 7, 7, 3, 12, 12, 7, 12, 37, 12, 37], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 37, 9, 52, 5, 5, 7, 7, 12, 37, 5, 5, 5, 5, 5, 7, 7, 5, 12, 7, 12, 7, 12, 37, 12, 7, 7, 5, 12, 12, 37], [14, 14, 14, 14, 14, 14, 0, 14, 9, 14, 9, 9, 3, 3, 3, 3, 14, 10, 7, 3, 37, 3, 3, 14, 37, 10, 7, 43, 43, 3, 14, 12, 7, 7, 12, 10, 14, 37, 14, 37, 14, 7], [14, 14, 14, 14, 14, 14, 1, 14, 9, 14, 9, 9, 43, 43, 14, 37, 10, 7, 5, 37, 5, 5, 5, 14, 10, 7, 5, 5, 37, 12, 7, 12, 10, 14, 37, 17, 12, 14, 7], [14, 14, 14, 14, 14, 14, 0, 14, 9, 14, 9, 9, 3, 3, 3, 14, 10, 7, 3, 3, 42, 42, 14, 37, 10, 7, 3, 37, 37, 12, 7, 12, 10, 14, 37, 31, 12, 14, 7], [14, 14, 14, 14, 14, 14, 1, 14, 9, 14, 9, 9, 5, 5, 14, 37, 10, 7, 42, 42, 5, 5, 5, 5, 14, 10, 7, 5, 37, 5, 14, 12, 7, 7, 12, 10, 14, 37, 14, 37, 14, 7], [13, 13, 13, 3, 3, 8, 15, 15, 5, 15, 15, 13, 15, 9, 8, 8, 13, 9, 9], [15, 15], [1, 15, 1, 15, 15, 15, 5, 13, 15, 17, 15, 30], [14, 14, 14, 4, 14, 4, 5, 10, 14, 17, 14, 44], [14, 14, 14, 14, 14], [15, 15, 15, 15, 15], [14, 14, 14, 15, 15], [15, 15, 15], [15, 15, 15, 12, 12], [15, 15, 15, 12], [15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 12, 55, 15, 15], [26, 37, 12, 15, 15], [5, 15, 5, 12, 15], [14, 14, 14, 14, 15, 3, 3, 5, 15, 15, 15, 5, 15, 15], [15, 15, 15, 15], [14], [14, 14, 15, 15, 15, 15, 5, 15, 12, 12, 37, 12, 14], [9, 9, 15, 9, 14, 39, 15, 13, 15, 15, 15, 37, 5, 12, 15, 5], [5, 39, 15, 13, 12, 15], [31, 33, 15, 15, 15], [15, 15], [9, 14, 14], [12], [15, 15], [9, 9, 9, 12, 9, 5, 37, 12, 7, 12, 7, 7, 7, 12, 7, 12, 12, 12, 5, 12, 15, 15, 5, 12, 12, 5, 12], [37, 15, 12, 15], [9, 9, 7, 7, 12, 15, 15, 37, 15, 15, 12], [14, 14, 14, 14, 13, 39, 15, 15], [14, 14, 14, 14, 5, 39, 13, 15, 15, 10, 5, 37, 15, 5, 5, 5], [9, 9, 9, 15, 15, 24, 24, 5, 5, 12, 13, 24, 15, 5, 15, 15, 24], [12, 1, 1, 12, 37, 4, 4, 37, 5, 12, 5], [9, 9, 3, 3, 15, 15, 7, 25, 37], [0, 0, 0, 3, 3, 12, 15, 2, 12, 2, 3, 12, 12, 37, 37, 12, 37, 15], [1, 1, 1, 37, 24, 4, 12, 4, 12, 37, 5, 5, 12, 12, 24, 15, 24, 12, 5], [9, 9, 9, 9, 9, 9, 9, 9, 12, 9, 12, 37, 7, 7, 3, 3, 3, 3, 3, 12, 9, 3, 12, 7, 7, 7, 7, 7, 12, 37, 7, 3, 37, 3, 12, 31, 12, 37, 12, 37], [9, 9, 9, 9, 9, 9, 9, 12, 9, 9, 12, 37, 7, 7, 24, 5, 5, 12, 9, 12, 37, 7, 7, 7, 7, 7, 12, 37, 7, 5, 37, 12, 37, 5, 5, 5, 5, 12, 5, 12], [15], [14, 14, 14, 14], [14, 14, 14, 14, 15, 5, 15, 15, 12, 12, 37, 12, 15], [9, 9, 15, 9, 15, 5, 37, 15, 15, 15, 17, 5, 13, 12, 39, 15, 37], [13, 9, 17, 15, 15, 15, 37, 5, 15, 12, 39, 15, 37], [1, 1, 5, 37, 15, 4, 15, 30, 13, 13, 37, 39, 15, 37], [1, 15, 1, 15, 30, 4, 4, 15, 4, 5, 37, 7, 7, 37, 39, 15, 37], [1, 1, 1, 15, 1, 17, 39, 37, 15, 37, 4, 12, 4, 15, 4, 39, 12, 37, 15, 37, 5, 5, 5, 5, 5, 5, 12, 12, 17], [9, 9, 9, 9, 9, 9, 5, 12, 12, 9, 12, 12, 37, 7, 7, 5, 9, 12, 12, 12, 12, 37, 7, 7, 5, 7, 12, 12, 37, 5, 7, 12, 12, 37, 12, 12, 5, 5, 5, 37], [1, 1, 14, 1, 4, 5, 37, 14, 4, 14, 17, 9, 9, 55, 37, 14, 37], [14, 1, 14, 17, 4, 4, 5, 37, 10, 10, 55, 37, 14, 37], [14, 14, 14, 37, 10, 7, 44, 5, 14, 55, 12, 14, 37], [14, 14, 14, 14, 44, 7, 7, 14, 7, 5, 37, 5, 10, 55, 12, 14, 37], [12, 1, 1, 14, 1, 12, 37, 55, 14, 37, 4, 4, 4, 14, 4, 37, 37, 55, 14, 37, 5, 5, 5, 5, 5, 5, 12, 37, 12], [1, 4, 4, 1, 1, 5, 5, 12, 1, 1, 1, 1, 55, 4, 4, 5, 5, 12, 37, 55, 37, 55, 4, 5, 5, 4, 4, 4, 55, 5, 5, 55, 37, 55, 5, 5, 5, 5, 5, 55], [9, 9, 9, 9, 9, 9, 5, 9, 12, 12, 37, 7, 7, 5, 9, 12, 12, 37, 7, 7, 5, 12, 12, 7, 12, 12, 37, 5, 7, 12, 12, 12, 12, 37, 12, 12, 5, 5, 5, 37], [1, 4, 4, 1, 1, 5, 5, 1, 1, 1, 39, 4, 4, 5, 5, 39, 17, 39, 4, 5, 5, 12, 4, 4, 4, 4, 39, 5, 5, 12, 17, 39, 17, 39, 5, 5, 5, 5, 5, 39], [9, 9, 9, 9, 9, 9, 37, 12, 12, 9, 12, 12, 37, 7, 7, 5, 9, 12, 12, 12, 12, 37, 7, 7, 37, 12, 12, 7, 12, 12, 37, 5, 7, 12, 12, 12, 12, 37, 12, 12, 37, 12, 5, 37], [1, 9, 4, 9, 1, 9, 5, 12, 7, 4, 5, 9, 12, 4, 7, 5, 12, 5, 7, 12, 5], [14, 15, 15, 14, 14, 14, 37, 14, 14, 9, 14, 9, 15, 15, 5, 13, 37, 14, 14, 15, 15, 37, 15, 7, 15, 15, 7, 5, 10, 15, 15, 37, 14, 37, 15, 37, 5, 37], [14, 14, 14, 15, 3, 3, 5, 15, 15, 15, 5, 5, 5, 5, 15], [20, 22, 47], [6, 15, 2, 11, 6, 11, 6, 11, 6, 11, 7, 3, 15, 3, 3, 5, 3, 5, 5, 10, 8, 10, 7, 3, 5, 15, 15, 37, 15, 35, 10, 5, 15, 7, 5, 5, 15, 7, 15, 7], [20, 33], [6, 15, 4, 11, 6, 11, 6, 11, 6, 11, 7, 15, 4, 3, 3, 5, 5, 10, 8, 10, 7, 5, 15, 5, 5, 10, 15, 30, 10, 5, 3, 15, 7, 5, 5, 15, 7, 15, 7], [6, 11, 0, 3, 28, 3, 28, 3, 8, 4, 15, 5, 10, 26, 5, 15, 15, 26, 30, 26, 15, 26], [0, 15, 3, 8, 28, 3, 15, 11, 15, 15, 15, 7, 26, 46, 5, 15, 15, 10, 30, 15, 15, 26], [6, 15, 4, 11, 0, 11, 6, 11, 11, 6, 10, 11, 7, 15, 4, 3, 8, 5, 5, 10, 10, 3, 10, 10, 10, 7, 5, 4, 5, 4, 4, 15, 30, 5, 10, 10, 10, 30, 7, 30, 5, 10, 15, 7], [3, 15, 4, 11, 0, 11, 5, 11, 32, 15, 4, 3, 8, 5, 5, 10, 5, 4, 5, 15, 30, 5, 10, 7, 15], [7, 30, 9, 15, 15], [17, 24], [0, 0, 15, 3, 15], [14, 14, 2, 3, 2], [17, 24], [], [], [1, 15, 5, 5, 4], [13, 13, 13, 8, 15, 3, 15, 15, 13, 15, 15, 9, 5, 5, 8, 8, 9, 13, 9], [9, 9, 15, 9, 14, 38, 15, 13, 15, 15, 3, 12, 15, 3, 15, 37], [3, 38, 15, 13, 15, 12], [14, 14, 14, 14, 14], [15, 15, 15, 15, 15], [14, 15, 14, 14, 15], [15, 15, 15, 15, 15], [15, 54, 15, 15, 15, 15, 15, 15, 12], [15, 15, 15, 12], [3, 3, 12, 15, 15], [15, 15, 15, 12, 12], [37, 15, 16, 12, 15], [15, 15, 15], [15, 15], [17, 24, 15, 15, 15], [15, 15], [9, 14, 14], [12], [9, 9, 9, 12, 9, 3, 37, 12, 7, 12, 7, 7, 7, 12, 12, 12, 3, 12, 15, 15, 3, 12, 12, 3, 12, 12, 7], [37, 15, 12, 15], [15, 15], [9, 9, 7, 7, 12, 15, 15, 37, 15, 15, 12], [14, 14, 14, 14, 3, 38, 13, 15, 15, 10, 3, 37, 15, 3, 3, 3], [14, 14, 14, 14, 13, 38, 15, 15], [14, 14, 14, 15, 5, 3, 5, 15, 15, 3, 15, 5, 5, 5, 15], [12, 0, 0, 12, 37, 2, 2, 3, 12, 3, 37], [9, 9, 9, 15, 15, 3, 3, 24, 33, 12, 13, 33, 15, 3, 15, 15, 33], [9, 9, 5, 5, 15, 15, 7, 37, 37], [0, 0, 0, 37, 33, 2, 12, 2, 3, 3, 12, 12, 33, 15, 12, 37, 33, 12, 3], [1, 1, 1, 5, 5, 12, 15, 4, 12, 4, 12, 37, 37, 5, 12, 12, 37, 15], [9, 9, 9, 9, 9, 9, 9, 12, 9, 9, 12, 37, 7, 7, 3, 3, 41, 12, 9, 12, 37, 7, 7, 7, 7, 7, 12, 37, 7, 3, 3, 3, 3, 12, 3, 37, 12, 37, 3, 12], [9, 9, 9, 9, 9, 9, 9, 9, 12, 9, 12, 37, 7, 7, 5, 5, 5, 5, 5, 12, 9, 5, 12, 7, 7, 7, 7, 7, 12, 37, 7, 17, 12, 37, 5, 37, 5, 12, 12, 37], [14, 14, 14, 14, 15, 5, 5, 5, 15, 15, 15, 15, 5, 15], [15], [14, 14, 14, 14], [14, 14, 14, 14, 15, 3, 15, 15, 15, 12, 12, 37, 12], [15, 15, 15, 15], [14], [14, 14, 15, 15, 15, 15, 3, 15, 14, 12, 12, 37, 12], [0, 15, 0, 15, 15, 15, 3, 13, 15, 31, 15, 32], [14, 14, 14, 2, 14, 2, 3, 10, 14, 31, 14, 48], [9, 9, 15, 9, 15, 3, 37, 15, 15, 3, 13, 15, 31, 12, 38, 15, 37], [13, 9, 31, 15, 15, 15, 3, 15, 37, 12, 38, 15, 37], [0, 15, 0, 15, 32, 2, 2, 15, 2, 3, 7, 7, 37, 37, 38, 15, 37], [0, 0, 0, 15, 0, 31, 38, 37, 15, 37, 2, 12, 2, 15, 2, 3, 3, 3, 3, 3, 3, 38, 12, 37, 15, 37, 12, 12, 31], [0, 0, 3, 37, 15, 2, 13, 13, 15, 32, 37, 38, 15, 37], [9, 9, 9, 9, 3, 9, 9, 12, 12, 9, 12, 12, 37, 7, 7, 3, 9, 12, 12, 12, 12, 37, 7, 3, 7, 7, 12, 12, 37, 3, 7, 12, 12, 3, 3, 3, 37, 12, 12, 37], [0, 0, 14, 0, 2, 3, 37, 14, 2, 9, 9, 14, 31, 54, 37, 14, 37], [14, 0, 14, 31, 2, 2, 3, 10, 10, 37, 54, 37, 14, 37], [14, 14, 14, 14, 48, 7, 7, 14, 7, 3, 3, 10, 37, 54, 12, 14, 37], [12, 0, 0, 14, 0, 12, 37, 54, 14, 37, 2, 2, 2, 14, 2, 3, 3, 3, 3, 3, 3, 37, 37, 54, 14, 37, 12, 37, 12], [14, 14, 14, 37, 10, 7, 3, 14, 48, 54, 12, 14, 37], [0, 2, 2, 3, 3, 0, 0, 12, 0, 0, 0, 0, 54, 2, 2, 3, 3, 12, 37, 54, 37, 54, 3, 3, 2, 2, 2, 2, 54, 3, 3, 3, 3, 3, 3, 3, 54, 54, 37, 54], [9, 9, 9, 9, 3, 9, 9, 9, 12, 12, 37, 7, 7, 3, 9, 12, 12, 37, 7, 3, 7, 12, 12, 7, 12, 12, 37, 3, 7, 12, 12, 3, 3, 3, 37, 12, 12, 12, 12, 37], [0, 2, 2, 3, 3, 0, 0, 0, 0, 0, 38, 2, 2, 3, 3, 38, 31, 38, 3, 3, 2, 12, 2, 2, 2, 2, 38, 3, 3, 3, 3, 3, 3, 3, 38, 12, 31, 38, 31, 38], [9, 9, 9, 9, 37, 9, 9, 12, 12, 9, 12, 12, 37, 7, 7, 3, 9, 12, 12, 12, 12, 37, 7, 37, 7, 12, 12, 7, 12, 12, 37, 3, 7, 12, 12, 37, 12, 3, 37, 12, 12, 12, 12, 37], [0, 9, 2, 9, 3, 9, 0, 12, 7, 2, 3, 9, 12, 7, 3, 2, 12, 3, 7, 3, 12], [14, 15, 15, 14, 37, 14, 14, 14, 9, 14, 14, 9, 15, 15, 3, 13, 14, 14, 37, 15, 37, 15, 15, 15, 7, 15, 7, 3, 10, 15, 37, 14, 37, 37, 15, 15, 3, 37], [17, 24], [6, 15, 2, 11, 6, 11, 6, 11, 6, 11, 7, 15, 5, 5, 5, 5, 5, 10, 8, 10, 7, 3, 5, 15, 3, 10, 15, 35, 10, 3, 3, 15, 7, 5, 5, 15, 7, 15, 7], [6, 11, 1, 5, 22, 5, 22, 5, 8, 2, 15, 3, 10, 3, 15, 15, 16, 16, 35, 16, 15, 16], [1, 15, 5, 8, 22, 5, 15, 11, 15, 15, 15, 7, 50, 3, 15, 15, 10, 16, 35, 15, 15, 16], [6, 15, 2, 11, 6, 11, 1, 11, 11, 6, 10, 11, 7, 15, 5, 5, 5, 5, 8, 10, 10, 5, 10, 10, 10, 7, 3, 3, 2, 2, 2, 15, 35, 3, 10, 3, 10, 15, 7, 10, 10, 35, 7, 35], [5, 15, 2, 11, 3, 11, 1, 11, 36, 15, 5, 5, 5, 5, 8, 10, 3, 3, 2, 15, 35, 3, 10, 15, 7], [17, 28, 47], [6, 15, 4, 11, 6, 11, 6, 11, 6, 11, 7, 5, 15, 5, 5, 3, 5, 5, 5, 10, 8, 10, 7, 5, 15, 5, 15, 37, 15, 30, 10, 3, 3, 15, 7, 5, 15, 7, 15, 7], [15, 15, 13, 9, 13, 9, 13, 9, 9, 13, 9, 0, 15, 15, 15, 15, 7, 15, 7, 15, 2, 7, 3, 3, 3, 33, 3, 15, 3, 37, 24, 31, 15, 33, 15, 13, 31, 12, 15, 33], [15, 15, 13, 9, 13, 9, 13, 9, 13, 9, 9, 1, 15, 15, 15, 15, 7, 15, 7, 15, 4, 7, 24, 17, 5, 37, 15, 24, 5, 24, 5, 5, 5, 15, 15, 13, 15, 24, 17, 12], [14, 14, 14, 15, 15, 15, 5, 5, 5, 14, 15, 14, 15, 14, 15], [15, 2, 11, 6, 11, 6, 11, 6, 11, 6, 15, 3, 5, 15, 3, 10, 15, 24, 15, 2, 10, 3, 3, 5, 47, 15, 15, 5, 5, 24, 5, 5, 15, 15, 15, 15, 8, 15, 7, 15, 7], [15, 2, 11, 6, 11, 1, 11, 6, 10, 11, 6, 15, 3, 3, 2, 2, 15, 22, 15, 2, 3, 10, 10, 5, 22, 15, 15, 10, 22, 22, 16, 8, 15, 22, 15, 10, 15, 15, 15, 7], [15, 4, 11, 6, 11, 6, 11, 6, 11, 6, 15, 5, 15, 5, 15, 33, 5, 10, 15, 4, 10, 3, 3, 5, 3, 33, 15, 15, 15, 5, 47, 5, 5, 15, 15, 15, 8, 15, 7, 15, 7], [15, 4, 11, 0, 11, 6, 11, 6, 10, 11, 6, 15, 5, 4, 5, 4, 15, 28, 15, 4, 5, 10, 10, 28, 28, 26, 8, 15, 28, 10, 5, 28, 15, 15, 15, 10, 15, 15, 15, 7], [17, 21], [14, 1, 35, 3, 5, 14, 14, 5, 14, 5, 2, 14, 2, 3, 14, 3, 5, 14], [9, 31, 36, 36, 1, 14, 14, 14, 3, 14, 37, 14, 18, 5, 14], [14, 14, 14, 13, 8, 3, 3, 14, 14, 11, 2, 3, 3, 3, 5], [14, 18, 3, 3, 3, 14, 3, 14, 37, 37, 14, 5, 6, 14, 11], [5, 14, 14, 5, 14, 5, 5, 14, 5, 37, 37, 14, 3, 6, 14, 11], [31, 14, 3, 13, 5, 14, 14, 5, 11, 37, 5, 5, 5, 5], [43, 51], [5, 14, 5, 14, 2, 14, 3, 5, 13, 14, 36, 13, 11, 8, 3, 3, 5, 3, 14, 9, 11, 8, 5, 5, 5, 5, 14, 9, 8, 13, 8, 13, 9, 13, 6, 13, 9, 14, 9], [16, 42, 51], [5, 14, 5, 14, 2, 5, 14, 14, 18, 14, 36, 13, 11, 8, 5, 3, 5, 5, 3, 3, 14, 9, 11, 8, 5, 5, 5, 14, 9, 8, 13, 8, 13, 9, 13, 6, 13, 9, 14, 9], [5, 14, 5, 14, 2, 14, 1, 14, 18, 5, 13, 13, 11, 8, 14, 14, 14, 3, 3, 5, 3, 51, 11, 8, 14, 14, 5, 51, 5, 5, 14, 13, 8, 13, 8, 14, 9, 14, 9, 14, 6], [5, 14, 5, 14, 3, 5, 14, 14, 37, 14, 36, 13, 3, 3, 5, 3, 5, 11, 8, 14, 9, 5, 5, 5, 5, 11, 8, 14, 9, 6, 13, 8, 13, 9, 13, 8, 13, 9, 14, 9], [5, 14, 5, 14, 3, 14, 1, 14, 37, 5, 13, 13, 3, 3, 14, 14, 11, 8, 5, 43, 5, 5, 14, 14, 11, 8, 5, 5, 14, 13, 8, 13, 6, 14, 9, 14, 9, 14, 8], [5, 14, 5, 5, 14, 14, 1, 14, 37, 14, 18, 13, 5, 3, 5, 14, 14, 11, 8, 3, 3, 5, 5, 14, 14, 11, 8, 5, 42, 14, 13, 8, 13, 6, 14, 9, 14, 9, 14, 8], [14, 14, 14, 9, 22, 5, 14, 14, 13, 2, 14, 3, 6, 3, 14, 11, 16, 16, 14, 16, 14, 16], [1, 14, 5, 13, 22, 5, 14, 14, 8, 11, 2, 3, 50, 3, 16, 3, 6, 16, 35, 16, 14, 16], [5, 14, 2, 14, 3, 5, 1, 1, 1, 14, 16, 11, 8, 5, 5, 5, 13, 5, 13, 14, 9, 8, 11, 2, 13, 13, 8, 13, 13, 9, 3, 6, 13, 13, 3, 13, 13, 13, 9, 13, 13, 16, 9, 16], [5, 14, 2, 14, 3, 5, 1, 14, 36, 11, 5, 5, 5, 5, 13, 14, 3, 11, 2, 13, 35, 3, 6, 13, 9], [5, 14, 2, 5, 1, 14, 1, 1, 14, 16, 11, 8, 5, 13, 14, 14, 13, 5, 16, 11, 2, 14, 13, 8, 13, 13, 8, 14, 16, 13, 50, 16, 31, 6, 14, 14, 13, 14, 14, 9], [], [36, 14, 14, 14, 37, 14, 31, 37, 37, 14, 3, 6, 14, 6], [17, 13, 3, 14, 5, 3, 14, 14, 11, 37, 3, 3, 3, 5], [3, 14, 3, 14, 0, 30, 5, 3, 14, 14, 4, 14, 4, 5, 14, 5, 14, 5], [17, 14, 5, 9, 32, 32, 0, 14, 14, 14, 37, 3, 14, 14, 34], [3, 3, 14, 3, 3, 14, 14, 3, 14, 37, 37, 14, 5, 6, 14, 11], [14, 14, 34, 5, 5, 5, 14, 5, 37, 37, 14, 3, 6, 14, 11], [13, 14, 14, 14, 14, 14, 8, 5, 5, 11, 4, 5, 5, 5, 5], [26, 43, 51], [3, 13, 11, 8, 3, 3, 5, 14, 9, 5, 14, 14, 4, 3, 14, 14, 34, 14, 32, 11, 8, 5, 5, 3, 5, 5, 5, 14, 9, 8, 13, 8, 13, 9, 13, 6, 13, 9, 14, 9], [42, 51], [3, 13, 11, 8, 5, 5, 3, 3, 14, 9, 5, 14, 14, 4, 14, 5, 3, 13, 14, 32, 11, 8, 5, 5, 5, 5, 14, 9, 8, 13, 8, 13, 9, 13, 6, 13, 9, 14, 9], [3, 13, 11, 8, 14, 14, 3, 3, 5, 51, 5, 14, 14, 4, 14, 0, 3, 13, 14, 34, 11, 8, 14, 14, 14, 5, 5, 51, 5, 5, 14, 13, 8, 13, 8, 14, 9, 14, 9, 14, 6], [3, 13, 3, 3, 5, 5, 11, 8, 14, 9, 5, 14, 3, 14, 14, 5, 14, 37, 14, 32, 5, 5, 5, 5, 5, 11, 8, 14, 9, 6, 13, 8, 13, 9, 13, 8, 13, 9, 14, 9], [3, 13, 3, 3, 14, 14, 11, 8, 5, 43, 5, 14, 3, 14, 14, 0, 14, 37, 14, 34, 5, 5, 5, 14, 14, 11, 8, 5, 5, 14, 13, 8, 13, 6, 14, 9, 14, 9, 14, 8], [3, 13, 5, 5, 14, 14, 11, 8, 3, 3, 5, 14, 14, 5, 14, 0, 14, 37, 3, 13, 5, 5, 14, 14, 11, 8, 5, 42, 14, 13, 8, 13, 6, 14, 9, 14, 9, 14, 8], [9, 28, 3, 14, 14, 13, 14, 14, 14, 4, 14, 5, 6, 26, 5, 14, 11, 26, 14, 26, 14, 26], [13, 28, 3, 14, 14, 0, 14, 3, 8, 11, 4, 5, 26, 46, 5, 26, 5, 6, 30, 26, 14, 26], [3, 11, 8, 3, 13, 5, 5, 3, 13, 14, 9, 14, 4, 3, 0, 14, 5, 0, 0, 14, 26, 11, 4, 8, 13, 13, 8, 13, 13, 9, 5, 6, 13, 13, 26, 9, 26, 13, 13, 5, 13, 13, 13, 9], [3, 11, 4, 3, 13, 5, 5, 14, 14, 4, 3, 0, 14, 5, 14, 32, 11, 4, 5, 13, 30, 5, 6, 9, 13], [3, 11, 8, 3, 13, 14, 14, 13, 5, 26, 14, 4, 3, 0, 14, 0, 0, 14, 26, 11, 4, 14, 13, 8, 13, 13, 8, 14, 26, 13, 46, 26, 17, 6, 14, 14, 13, 14, 14, 9], [17, 21], [17, 21], [], [37, 14, 17, 32, 14, 14, 14, 37, 37, 14, 5, 6, 14, 6], [13, 15, 15, 17, 17, 5, 5, 12, 9, 17, 5, 9, 13, 15, 15, 17], [13, 3, 9, 13, 15, 15, 3, 3, 21, 31, 12, 9, 31, 15, 15, 31], [3, 37, 3, 12, 15, 37, 31, 2, 12, 2, 3, 12, 12, 37, 12, 37, 15], [37, 17, 5, 37, 5, 12, 15, 4, 12, 4, 12, 37, 5, 12, 12, 37, 15], [9, 7, 7, 3, 3, 3, 3, 3, 12, 9, 9, 3, 12, 7, 7, 3, 3, 40, 12, 9, 12, 37, 7, 7, 7, 9, 9, 12, 37, 7, 9, 9, 3, 12, 9, 9, 12, 37, 12, 37], [9, 7, 7, 19, 5, 5, 12, 9, 12, 37, 7, 7, 5, 5, 5, 5, 5, 12, 9, 9, 5, 12, 7, 7, 7, 9, 9, 12, 37, 7, 9, 9, 12, 37, 9, 9, 5, 12, 12, 37], [8, 3, 15, 3, 3, 5, 5, 5, 10, 6, 10, 7, 15, 5, 5, 5, 5, 5, 10, 6, 10, 7, 3, 5, 15, 15, 37, 15, 35, 10, 11, 6, 15, 7, 11, 6, 15, 7, 15, 7], [8, 15, 4, 3, 3, 5, 5, 10, 6, 10, 7, 5, 15, 5, 3, 5, 5, 5, 10, 6, 10, 7, 5, 15, 5, 15, 37, 15, 30, 10, 11, 6, 15, 7, 11, 6, 15, 7, 15, 7], [15, 15, 3, 3, 3, 3, 3, 12, 9, 9, 12, 13, 3, 15, 15, 15, 15, 15, 9, 15, 7, 15, 2, 7, 13, 9, 3, 21, 3, 15, 13, 9, 21, 31, 15, 31, 15, 9, 15, 31, 15, 31], [15, 15, 21, 19, 5, 5, 12, 9, 12, 13, 21, 15, 15, 15, 15, 9, 15, 7, 15, 4, 7, 13, 9, 5, 20, 15, 21, 13, 9, 5, 5, 5, 15, 15, 9, 15, 21, 17, 12], [3, 15, 3, 3, 5, 5, 5, 10, 6, 10, 8, 15, 3, 5, 15, 15, 21, 15, 21, 15, 2, 10, 11, 6, 5, 20, 15, 15, 11, 6, 5, 5, 15, 15, 15, 6, 15, 7, 15, 7], [15, 4, 3, 3, 5, 5, 10, 6, 10, 8, 15, 5, 15, 5, 15, 31, 5, 10, 15, 4, 10, 11, 6, 5, 20, 15, 15, 11, 6, 5, 5, 15, 15, 15, 6, 15, 7, 15, 7], [15, 15, 3, 3, 17, 17, 12, 9, 12, 13, 29, 15, 15, 15, 15, 9, 15, 7, 15, 2, 7, 13, 9, 3, 3, 3, 15, 13, 9, 3, 27, 15, 29, 15, 9, 15, 29, 27, 12], [15, 15, 5, 5, 5, 5, 5, 12, 9, 9, 12, 13, 5, 15, 15, 15, 15, 15, 9, 15, 7, 15, 4, 7, 13, 9, 17, 17, 15, 17, 13, 9, 5, 17, 5, 15, 15, 9, 15, 17, 15, 17], [15, 5, 5, 5, 5, 5, 10, 6, 10, 8, 15, 3, 5, 15, 15, 17, 3, 10, 15, 2, 10, 11, 6, 3, 3, 15, 15, 11, 6, 5, 17, 15, 15, 15, 6, 15, 7, 15, 7], [5, 15, 5, 3, 5, 5, 5, 10, 6, 10, 8, 15, 5, 15, 5, 15, 17, 15, 17, 15, 4, 10, 11, 6, 3, 3, 15, 15, 11, 6, 5, 17, 15, 15, 15, 6, 15, 7, 15, 7]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem rootCheck7 : root7.inspect (nodeTest targets flags 6 root6
    (fun i => hints7[i]?.getD []) (fun tag ws => cutMain tag 6 ws))=true := by decide +kernel
theorem rootSafe7 : knownSafe targets 7 root7 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 6 _ _ rootSafe6 _ _ (fun t w => cutMain_ok t _ w) rootCheck7
def root8 : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 61440, 62532] 111 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64250] 55 (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 65416] 27 (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 63688] 13 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 63736] 6 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34952, 62464] 3 (.node [15, 32, 240, 1024, 4369, 8738, 20292, 34952, 61440] 1 (.node [15, 32, 240, 1024, 3840, 4369, 8738, 17476, 63624] 0 .leaf .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 20292, 63624] 2 .leaf .leaf)) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 63656] 5 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 35976, 61440] 4 .leaf .leaf) .leaf)) (.node [15, 32, 1024, 3840, 4369, 8946, 17476, 34952, 61440] 10 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 64716] 8 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 64170] 7 .leaf .leaf) (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624, 65416] 9 .leaf .leaf)) (.node [15, 32, 3840, 4369, 8946, 17476, 63624] 12 (.node [15, 32, 3840, 4369, 8946, 17476, 20292, 34952, 61440] 11 .leaf .leaf) .leaf))) (.node [15, 64, 3840, 4369, 8738, 17652, 63624] 20 (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 65416] 17 (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 64170] 15 (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 63736] 14 .leaf .leaf) (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624, 64716] 16 .leaf .leaf)) (.node [15, 64, 3840, 4369, 8738, 17652, 34952, 61440, 62708] 19 (.node [15, 64, 3840, 4369, 8738, 17652, 34952, 52476, 61440] 18 .leaf .leaf) .leaf)) (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 64136] 24 (.node [15, 192, 240, 3840, 4369, 8738, 17476, 63624, 64716] 22 (.node [15, 160, 240, 3840, 4369, 8738, 17476, 63624, 64170] 21 .leaf .leaf) (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 63736] 23 .leaf .leaf)) (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 64716] 26 (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624, 64170] 25 .leaf .leaf) .leaf)))) (.node [15, 240, 1056, 3840, 4369, 8738, 12066, 17476, 34952, 61440] 41 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 63736] 34 (.node [15, 240, 1024, 3840, 4369, 8738, 8946, 17476, 63624] 31 (.node [15, 240, 512, 4369, 12066, 17476, 34952, 61440, 65314] 29 (.node [15, 240, 512, 4369, 12066, 17476, 34952, 44970, 61440] 28 .leaf .leaf) (.node [15, 240, 512, 4369, 12066, 17476, 63624] 30 .leaf .leaf)) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34984, 61440] 33 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34952, 61472] 32 .leaf .leaf) .leaf)) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 65416] 38 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 64648] 36 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 64170] 35 .leaf .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624, 64716] 37 .leaf .leaf)) (.node [15, 240, 1024, 4369, 8738, 20292, 63624] 40 (.node [15, 240, 1024, 4369, 8738, 8946, 20292, 34952, 61440] 39 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4369, 8224, 8738, 17476, 63624, 63736] 48 (.node [15, 240, 2560, 3840, 4369, 8738, 17476, 63624, 64170] 45 (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 34952, 61440] 43 (.node [15, 240, 1056, 3840, 4369, 8738, 17476, 17652, 34952, 61440] 42 .leaf .leaf) (.node [15, 240, 1264, 3840, 4369, 8738, 17476, 63624] 44 .leaf .leaf)) (.node [15, 240, 3840, 3872, 4369, 8738, 17476, 63624] 47 (.node [15, 240, 3072, 3840, 4369, 8738, 17476, 63624, 64716] 46 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 35976, 61440] 52 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 20292, 63624] 50 (.node [15, 240, 3840, 4369, 8704, 8738, 17476, 63624, 65416] 49 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 34952, 62464] 51 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64170] 54 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 63736] 53 .leaf .leaf) .leaf))))) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 52476, 63624] 83 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 64716] 69 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 34952, 61680, 65314] 62 (.node [15, 240, 3840, 4369, 8738, 12066, 12079, 17476, 63624] 59 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 65416] 57 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624, 64716] 56 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 9762, 17476, 63624] 58 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 17652, 63624] 61 (.node [15, 240, 3840, 4369, 8738, 12066, 16179, 17476, 63624] 60 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 44970, 63624] 66 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 35064, 44970, 61440] 64 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 34952, 62532, 65314] 63 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 44970, 52428, 61440] 65 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 64170] 68 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 63736] 67 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 17508, 63624] 76 (.node [15, 240, 3840, 4369, 8738, 12066, 34952, 62532, 65314] 73 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 65416] 71 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 65314] 70 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624, 65450] 72 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17408, 17476, 63624, 65416] 75 (.node [15, 240, 3840, 4369, 8738, 16448, 17476, 63624, 63736] 74 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 34952, 62708, 65280] 80 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 22005, 63624] 78 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 17663, 63624] 77 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 34952, 61986, 62708] 79 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 43690, 52476, 61440] 82 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 36744, 52476, 61440] 81 .leaf .leaf) .leaf)))) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 35064, 62464] 97 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34952, 61472] 90 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 64716] 87 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 63736] 85 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 62708, 63624] 84 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 64170] 86 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 65416] 89 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624, 64764] 88 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 64716] 94 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 63736] 92 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34984, 61440] 91 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 64170] 93 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 65484] 96 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624, 65416] 95 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62464, 62704] 104 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 61472, 62564] 101 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 43690, 62464] 99 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 36744, 61472] 98 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 52428, 61472] 100 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 61472, 65312] 103 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 61472, 63656] 102 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 64648] 108 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62464, 64648] 106 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62464, 63010] 105 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 63656] 107 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 52460, 61440] 110 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 36776, 61440] 109 .leaf .leaf) .leaf)))))) (.node [15, 240, 3840, 4433, 8738, 17476, 63624] 167 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65450] 139 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63656] 125 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61440, 61986] 118 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 36088, 61440] 115 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 61440, 65280] 113 (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 61440, 63656] 112 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 63656] 114 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61440, 61680] 117 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 44714, 61440] 116 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 61440, 64648] 122 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 64648] 120 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61440, 64648] 119 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 61440, 63656] 121 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 62464, 64648] 124 (.node [15, 240, 3840, 4369, 8738, 17476, 61472, 63656] 123 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64250] 132 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64136] 129 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63736, 64250] 127 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63688] 126 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63736, 64764] 128 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64170, 65450] 131 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64170, 64250] 130 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64764] 136 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64716, 64764] 134 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64648] 133 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64716, 65484] 135 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65416, 65484] 138 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65416, 65450] 137 .leaf .leaf) .leaf)))) (.node [15, 240, 3840, 4369, 8738, 20292, 63624, 64716] 153 (.node [15, 240, 3840, 4369, 8738, 17476, 64716, 65416] 146 (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 65416] 143 (.node [15, 240, 3840, 4369, 8738, 17476, 63656] 141 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65484] 140 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63736, 64170] 142 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 64648] 145 (.node [15, 240, 3840, 4369, 8738, 17476, 64170, 64716] 144 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 34952, 52476, 61440] 150 (.node [15, 240, 3840, 4369, 8738, 17652, 17663, 20292, 34952, 61440] 148 (.node [15, 240, 3840, 4369, 8738, 17508, 20292, 34952, 61440] 147 .leaf .leaf) (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 22005, 34952, 61440] 149 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 63624] 152 (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 34952, 61440, 62708] 151 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 34952, 61440, 65314] 160 (.node [15, 240, 3840, 4369, 8946, 12066, 12079, 17476, 34952, 61440] 157 (.node [15, 240, 3840, 4369, 8738, 35976, 61440, 62532] 155 (.node [15, 240, 3840, 4369, 8738, 34984, 61440, 62532] 154 .leaf .leaf) (.node [15, 240, 3840, 4369, 8946, 9762, 17476, 34952, 61440] 156 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 34952, 44970, 61440] 159 (.node [15, 240, 3840, 4369, 8946, 12066, 16179, 17476, 34952, 61440] 158 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 17476, 34984, 61440, 61986] 164 (.node [15, 240, 3840, 4369, 8946, 17476, 63624, 64170] 162 (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 63624] 161 .leaf .leaf) (.node [15, 240, 3840, 4369, 17476, 17652, 34952, 61986, 62708] 163 .leaf .leaf)) (.node [15, 240, 3840, 4433, 8738, 17476, 34952, 63624] 166 (.node [15, 240, 3840, 4369, 17476, 35976, 61440, 61986] 165 .leaf .leaf) .leaf))))) (.node [15, 3840, 4369, 8738, 8946, 17476, 63624, 63736] 195 (.node [15, 240, 4369, 8738, 17476, 34952, 36744, 61472] 181 (.node [15, 240, 4369, 8738, 12066, 16179, 17476, 20292, 34952, 61440] 174 (.node [15, 240, 3840, 8738, 17476, 35976, 61440, 61713] 171 (.node [15, 240, 3840, 4881, 8738, 17476, 63624] 169 (.node [15, 240, 3840, 4881, 8738, 17476, 34952, 63624] 168 .leaf .leaf) (.node [15, 240, 3840, 8738, 17476, 34984, 61440, 61713] 170 .leaf .leaf)) (.node [15, 240, 4369, 8738, 12066, 12079, 17476, 20292, 34952, 61440] 173 (.node [15, 240, 3872, 4369, 8738, 17476, 20292, 34952, 61440] 172 .leaf .leaf) .leaf)) (.node [15, 240, 4369, 8738, 12066, 17652, 20292, 34952, 61440] 178 (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 34952, 61440, 65314] 176 (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 34952, 44970, 61440] 175 .leaf .leaf) (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 63624] 177 .leaf .leaf)) (.node [15, 240, 4369, 8738, 17476, 20292, 63624, 65416] 180 (.node [15, 240, 4369, 8738, 17476, 17652, 36744, 52476, 61440] 179 .leaf .leaf) .leaf))) (.node [15, 240, 4881, 12066, 17476, 34952, 61440] 188 (.node [15, 240, 4369, 8946, 12066, 17476, 20292, 34952, 61440] 185 (.node [15, 240, 4369, 8738, 20292, 34952, 62464] 183 (.node [15, 240, 4369, 8738, 17476, 34952, 36744, 62464] 182 .leaf .leaf) (.node [15, 240, 4369, 8738, 20292, 35976, 61440] 184 .leaf .leaf)) (.node [15, 240, 4881, 8738, 17476, 34952, 36744, 61440] 187 (.node [15, 240, 4433, 8738, 17476, 34952, 36744, 61440] 186 .leaf .leaf) .leaf)) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 34952, 52476, 61440] 192 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 17663, 34952, 61440] 190 (.node [15, 1264, 3840, 4369, 8738, 8946, 17476, 34952, 61440] 189 .leaf .leaf) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 22005, 34952, 61440] 191 .leaf .leaf)) (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 63624] 194 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 34952, 61440, 62708] 193 .leaf .leaf) .leaf)))) (.node [79, 240, 3840, 4369, 17476, 34952, 61440, 61986] 209 (.node [15, 3840, 4369, 8946, 17476, 34984, 61440] 202 (.node [15, 3840, 4369, 8738, 17476, 34952, 35064, 62464] 199 (.node [15, 3840, 4369, 8738, 12066, 17476, 35064, 44970, 61440] 197 (.node [15, 3840, 4369, 8738, 8946, 17652, 20292, 34952, 61440] 196 .leaf .leaf) (.node [15, 3840, 4369, 8738, 17476, 34952, 35064, 61472] 198 .leaf .leaf)) (.node [15, 3840, 4369, 8946, 17476, 34952, 61472] 201 (.node [15, 3840, 4369, 8946, 12066, 17476, 17652, 34952, 61440] 200 .leaf .leaf) .leaf)) (.node [79, 240, 3840, 4369, 8738, 17476, 61440, 63624] 206 (.node [15, 3840, 4433, 8738, 17652, 34952, 61440] 204 (.node [15, 3840, 4433, 8738, 17476, 34952, 35064, 61440] 203 .leaf .leaf) (.node [15, 3840, 4881, 8738, 17476, 34952, 35064, 61440] 205 .leaf .leaf)) (.node [79, 240, 3840, 4369, 8738, 34952, 61440, 62532] 208 (.node [79, 240, 3840, 4369, 8738, 17476, 63624] 207 .leaf .leaf) .leaf))) (.node [240, 527, 3840, 8738, 17476, 34952, 61440, 61713] 216 (.node [240, 527, 3840, 4369, 8738, 17476, 63624] 213 (.node [79, 3840, 4369, 8738, 17652, 34952, 61440] 211 (.node [79, 240, 3840, 8738, 17476, 34952, 61440, 61713] 210 .leaf .leaf) (.node [240, 527, 3840, 4369, 8738, 17476, 61440, 63624] 212 .leaf .leaf)) (.node [240, 527, 3840, 4369, 17476, 34952, 61440, 61986] 215 (.node [240, 527, 3840, 4369, 8738, 34952, 61440, 62532] 214 .leaf .leaf) .leaf)) (.node [240, 3840, 4369, 8738, 17476, 34952, 34959, 62464] 219 (.node [240, 3840, 4369, 8738, 17476, 34952, 34959, 61472] 218 (.node [240, 527, 4369, 12066, 17476, 34952, 61440] 217 .leaf .leaf) .leaf) (.node [240, 3840, 4881, 8738, 17476, 34952, 34959, 61440] 221 (.node [240, 3840, 4433, 8738, 17476, 34952, 34959, 61440] 220 .leaf .leaf) .leaf)))))))
set_option maxRecDepth 2400 in
def hints8 : Array (List Nat) := #[[14, 14, 14, 14, 3, 5, 5, 15, 5, 3, 3, 3, 3, 15, 3, 5, 5, 5, 15, 15], [14, 14, 3, 5, 15, 5, 3, 14, 3, 15, 3, 3, 5, 14, 5, 15, 15, 14, 15], [14, 14, 14, 15, 14, 3, 5, 15, 3, 5, 37, 3, 5, 3, 3, 3, 3, 15, 13, 15, 3, 5, 5, 15, 15, 15, 15, 10, 15, 31], [1, 1, 1, 5, 15, 5, 5, 5, 15, 15, 15], [14, 14, 14, 5, 4, 5, 5, 5, 14, 4, 4], [0, 0, 3, 0, 15, 0, 37, 2, 37, 3, 3, 3, 3, 14, 15, 3, 15, 37, 2, 3, 2, 15, 2, 3, 3, 15, 15, 3, 15, 37], [14, 14, 14, 15, 14, 9, 15, 7, 3, 12, 13, 3, 3, 15, 14, 15, 15, 15, 3, 15, 3, 15, 37], [14, 14, 14, 14, 9, 15, 7, 3, 12, 3, 3, 3, 14, 3, 14, 37, 15, 15, 15, 15, 10, 15, 15], [14, 14, 14, 14, 9, 15, 7, 37, 7, 12, 7, 37, 7, 14, 37, 14, 31, 15, 15, 15, 15, 15, 10, 15, 15], [14, 14, 14, 14, 15, 14, 9, 37, 9, 15, 7, 12, 9, 37, 9, 13, 15, 14, 15, 15, 15, 15, 37, 15, 31], [14, 14, 3, 5, 3, 14, 3, 15, 15, 3, 5, 14, 5, 15, 5, 5, 15, 14, 15], [14, 15, 14, 3, 3, 3, 3, 14, 3, 15, 15, 5, 5, 14, 15, 15, 15, 5, 13, 14, 15, 15, 14, 15, 15, 14, 15], [3, 14, 15, 15, 14, 3, 14, 14, 14, 14, 3, 3, 3, 3, 15, 15, 3, 13, 14, 15, 3, 15, 15, 15, 3, 10, 12, 15], [1, 5, 1, 15, 1, 5, 5, 2, 3, 35, 3, 5, 14, 15, 5, 15, 5, 2, 15, 2, 3, 15, 3, 15, 15], [14, 3, 14, 14, 15, 14, 9, 3, 15, 7, 12, 13, 15, 3, 3, 15, 14, 15, 15, 3, 15, 3, 15], [14, 3, 14, 14, 9, 3, 15, 7, 3, 7, 3, 12, 7, 3, 7, 3, 3, 3, 14, 3, 14, 15, 15, 15, 15, 10, 15, 15], [14, 5, 14, 14, 14, 9, 5, 15, 7, 12, 5, 14, 5, 5, 14, 5, 15, 15, 15, 15, 10, 15, 15], [14, 5, 14, 14, 15, 14, 9, 5, 9, 5, 15, 7, 5, 12, 9, 5, 9, 13, 5, 15, 14, 5, 15, 15, 15, 5, 15, 5], [14, 5, 14, 14, 14, 5, 2, 9, 22, 5, 14, 14, 13, 2, 15, 3, 10, 3, 15, 15, 16, 16, 14, 16, 15, 16], [1, 5, 1, 15, 5, 5, 15, 13, 22, 5, 15, 14, 15, 15, 15, 7, 50, 3, 15, 15, 10, 16, 35, 15, 15, 16], [14, 5, 5, 14, 15, 15, 14, 14, 14, 1, 14, 14, 5, 5, 15, 5, 5, 35, 15, 15, 5, 5, 5, 13, 14, 15, 15, 2, 15, 15, 3, 10, 15, 12], [14, 14, 14, 14, 9, 7, 15, 14, 14, 14, 15, 15, 3, 12, 3, 3, 3, 3, 14, 37, 7, 7, 14, 7, 10, 14, 10], [14, 14, 14, 9, 7, 15, 15, 14, 15, 12, 37, 14, 31, 7, 7, 14, 7, 10, 14, 10], [14, 14, 3, 14, 15, 14, 9, 9, 3, 13, 3, 3, 15, 7, 3, 12, 9, 3, 9, 3, 15, 14, 15, 15, 3, 15, 3, 15], [0, 5, 0, 15, 0, 3, 3, 15, 3, 5, 4, 5, 30, 5, 3, 14, 15, 4, 15, 4, 15, 15, 5, 15, 5], [14, 3, 14, 14, 14, 9, 3, 3, 14, 3, 3, 15, 7, 12, 3, 14, 15, 15, 15, 15, 10, 15, 15], [14, 5, 14, 14, 9, 14, 5, 15, 7, 5, 7, 5, 12, 7, 5, 7, 5, 5, 5, 14, 5, 15, 15, 15, 15, 10, 15, 15], [14, 5, 14, 14, 15, 14, 9, 13, 15, 14, 5, 15, 7, 12, 15, 5, 5, 15, 15, 15, 5, 15, 5], [14, 5, 14, 14, 14, 9, 28, 3, 14, 14, 13, 5, 4, 4, 15, 5, 10, 26, 5, 15, 15, 26, 14, 26, 15, 26], [0, 5, 0, 15, 3, 13, 28, 3, 15, 14, 5, 15, 15, 15, 15, 7, 26, 46, 5, 15, 15, 10, 30, 15, 15, 26], [14, 14, 5, 5, 15, 15, 14, 0, 14, 14, 14, 14, 5, 15, 15, 3, 13, 5, 5, 14, 5, 15, 5, 5, 30, 15, 4, 15, 15, 15, 5, 10, 12, 15], [14, 14, 14, 15, 14, 3, 5, 15, 3, 3, 5, 15, 5, 3, 37, 5, 3, 5, 5, 15, 13, 5, 5, 15, 15, 15, 15, 10, 15, 17], [0, 0, 0, 3, 3, 3, 15, 3, 15, 15, 15], [14, 14, 14, 3, 3, 3, 14, 2, 3, 2, 2], [14, 14, 14, 14, 15, 14, 9, 9, 37, 13, 15, 7, 12, 9, 37, 9, 15, 14, 15, 15, 15, 15, 17, 15, 37], [14, 14, 14, 14, 9, 14, 17, 15, 7, 37, 7, 12, 7, 37, 7, 14, 37, 15, 15, 15, 15, 15, 10, 15, 15], [1, 1, 5, 1, 15, 1, 37, 5, 15, 37, 4, 37, 5, 5, 5, 5, 14, 15, 4, 5, 4, 15, 4, 5, 15, 37, 5, 5, 15, 15], [14, 14, 14, 14, 9, 14, 37, 15, 7, 5, 12, 5, 5, 5, 14, 5, 15, 15, 15, 15, 10, 15, 15], [14, 14, 14, 15, 14, 9, 13, 15, 14, 15, 7, 5, 12, 5, 5, 15, 15, 15, 15, 37, 5, 15, 5], [14, 15, 14, 5, 15, 3, 3, 14, 15, 5, 5, 5, 14, 5, 15, 15, 15, 14, 15, 5, 13, 15, 14, 15, 15, 14, 15], [14, 5, 15, 15, 14, 14, 14, 5, 14, 14, 5, 15, 15, 5, 13, 14, 5, 5, 5, 15, 15, 5, 15, 15, 5, 10, 15, 12], [5], [5], [1, 1, 1, 15, 13, 3, 3, 15, 13, 4, 15, 10, 15, 10, 5, 5, 4, 4], [13, 13, 13, 1, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 8, 8, 8, 3, 3, 5, 5, 5, 9, 9, 9, 15, 5, 15, 13, 15, 8, 8, 4, 15, 3, 37, 37, 13, 13, 15, 5, 15, 9, 9, 37, 8, 8, 5, 5, 5, 5, 5, 9, 9, 8, 8, 8, 13, 9, 5, 13, 9, 13, 9], [14, 14, 14, 9, 37, 14, 17, 7, 15, 14, 15, 15, 12, 7, 7, 14, 7, 10, 14, 10], [14, 14, 14, 14, 9, 14, 37, 7, 15, 15, 14, 14, 14, 15, 5, 12, 5, 5, 5, 5, 7, 7, 14, 7, 10, 14, 10], [13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 15, 3, 15, 13, 8, 8, 3, 3, 3, 5, 3, 9, 9, 8, 8, 8, 3, 5, 3, 5, 5, 9, 9, 9, 15, 8, 8, 2, 13, 13, 15, 3, 15, 5, 37, 37, 15, 9, 9, 37, 8, 8, 8, 13, 9, 3, 13, 9, 13, 9], [9, 9, 9, 15, 9, 13, 15, 15, 15, 15, 3, 3, 14, 15, 13, 15, 15, 15, 15, 7, 15, 3, 12, 3, 3, 15, 37], [9, 9, 9, 15, 9, 13, 14, 15, 13, 15, 15, 37, 15, 15, 15, 7, 15, 12, 15, 31], [14, 15, 14, 14, 15, 14, 15, 3, 3, 3, 5, 15, 13, 15, 5, 3, 15, 13, 5, 5, 15, 15, 15, 15, 15, 10, 15, 10, 5, 5, 5, 13, 13, 13, 15, 17, 15, 31], [1, 1, 15, 1, 19, 15, 5, 5, 15, 13, 5, 5, 24, 15, 15, 15, 15, 7, 15, 17, 15, 37, 15], [14, 14, 14, 14, 4, 5, 5, 14, 9, 5, 5, 14, 14, 4, 4, 52, 14, 10, 14, 17, 14, 44, 53], [14, 14, 15, 14, 14, 15, 14, 13, 15, 15, 3, 3, 3, 14, 15, 13, 15, 14, 15, 15, 15, 15, 3, 12, 15, 15, 3, 3, 15, 10, 15, 12, 15, 15, 15, 12, 3, 12, 15], [14, 14, 15, 14, 14, 14, 15, 3, 3, 3, 12, 14, 14, 3, 3, 3, 15, 13, 14, 15, 15, 15, 15, 15, 15, 10, 15, 15, 10, 15, 12, 14, 14, 14, 12, 3, 12, 15, 15], [37, 9, 17, 14, 5, 37, 3, 3, 37, 3, 9, 14, 14, 7, 37, 15, 5, 37, 3, 7, 12, 15, 15], [14, 15, 14, 14, 14, 15, 12, 14, 15, 13, 14, 31, 15, 15, 15, 15, 15, 15, 10, 12, 15, 15, 15, 10, 15, 12, 12, 3, 12, 15, 15, 15], [14, 14, 15, 14, 14, 15, 14, 13, 15, 12, 15, 14, 15, 13, 15, 15, 15, 15, 12, 15, 15, 10, 15, 12, 12, 3, 12, 14, 14, 14, 15, 31], [6, 6, 6, 10, 10, 6, 6, 6, 15, 6, 6, 1, 6, 6, 10, 7, 5, 10, 10, 3, 3, 15, 3, 37, 37, 5, 5, 10, 7, 10, 10, 5, 5, 5, 10, 10, 15, 5, 5, 5, 5, 10, 7, 10, 10, 10, 4, 10, 10, 10, 10, 10, 7, 7, 7, 15, 5, 15, 10, 15, 7, 7, 37, 7, 7], [14, 37, 14, 14, 14, 13, 15, 15, 37, 0, 5, 3, 37, 14, 37, 15, 37, 14, 6, 14, 37, 14, 10, 14, 3], [37, 37, 37, 15, 37, 15, 37, 15, 8, 15, 13, 15, 4, 5, 4, 15, 15, 15, 10, 15, 37, 15, 14, 15, 5], [14, 14, 14, 15, 14, 14, 15, 14, 15, 3, 3, 15, 13, 5, 5, 5, 15, 5, 5, 5, 5, 5, 15, 13, 15, 15, 15, 15, 15, 15, 15, 10, 15, 10, 13, 13, 13, 15, 15], [13, 3, 15], [5, 15, 7, 15, 15], [14, 9, 14, 3, 14], [5, 10, 14], [14, 14, 14, 14, 14, 14, 14, 9, 14, 13, 37, 5, 3, 37, 14, 37, 15, 5, 14, 10, 14, 37, 15, 15, 15, 37], [14, 14, 14, 15, 14, 14, 15, 14, 13, 15, 13, 13, 13, 15, 3, 15, 14, 15, 15, 15, 15, 15, 15, 15, 10, 15, 12, 12, 37, 12, 14, 14, 14, 15], [14, 14, 15, 14, 14, 14, 15, 13, 14, 15, 3, 14, 14, 37, 15, 15, 15, 15, 15, 15, 10, 15, 10, 15, 12, 14, 14, 14, 12, 37, 12, 15, 15], [14, 14, 15, 14, 14, 14, 15, 13, 14, 15, 5, 14, 15, 15, 15, 15, 15, 15, 15, 10, 15, 15, 15, 10, 10, 10, 15, 12, 12, 37, 12, 15, 15, 15], [37, 37, 15, 37, 15, 3, 15, 13, 15, 14, 15, 5, 3, 15, 15, 15, 15, 15, 15, 7, 15, 37, 15, 10, 15, 37], [14, 14, 15, 14, 14, 15, 14, 13, 15, 13, 15, 14, 15, 5, 15, 15, 15, 15, 15, 15, 15, 37, 15, 10, 15, 12, 15, 15, 15, 12, 37, 12, 15], [37, 37, 9, 37, 14, 3, 37, 9, 14, 14, 37, 37, 7, 37, 15, 5, 37, 7, 12, 15, 15], [37, 37, 15, 37, 53, 15, 13, 15, 46, 5, 3, 37, 15, 15, 15, 15, 15, 37, 15, 7, 37, 15], [9, 9, 9, 15, 9, 13, 37, 15, 15, 14, 15, 13, 15, 15, 15, 7, 15, 17, 15, 12], [9, 9, 9, 15, 9, 13, 14, 15, 13, 15, 15, 15, 15, 5, 5, 15, 15, 15, 15, 7, 15, 37, 15, 5, 12, 5, 5], [6, 6, 6, 10, 10, 6, 6, 6, 6, 6, 15, 6, 6, 0, 10, 7, 3, 10, 10, 3, 3, 3, 3, 5, 3, 10, 10, 15, 3, 10, 7, 10, 10, 5, 3, 5, 5, 15, 5, 37, 37, 10, 7, 10, 10, 10, 10, 10, 2, 10, 10, 10, 15, 3, 15, 10, 7, 7, 7, 7, 7, 15, 7, 7, 37], [14, 37, 14, 14, 37, 1, 3, 5, 14, 13, 15, 15, 37, 14, 37, 15, 37, 14, 6, 14, 10, 14, 37, 14, 5], [37, 37, 37, 15, 37, 15, 37, 15, 2, 3, 5, 15, 8, 15, 13, 15, 15, 15, 10, 15, 14, 15, 37, 15, 3], [3, 15, 7, 15, 15], [5, 13, 15], [5, 14, 9, 14, 14], [3, 10, 14], [14, 14, 14, 14, 14, 14, 37, 3, 5, 14, 9, 14, 13, 37, 14, 37, 15, 3, 14, 10, 15, 15, 14, 37, 15, 37], [37, 37, 15, 37, 15, 5, 15, 3, 5, 15, 13, 15, 14, 15, 15, 15, 15, 15, 15, 7, 15, 10, 15, 37, 15, 37], [14, 14, 15, 14, 14, 15, 14, 13, 15, 3, 15, 13, 15, 14, 15, 15, 15, 15, 15, 15, 10, 15, 15, 15, 37, 15, 12, 15, 15, 15, 12, 37, 12], [14, 14, 15, 14, 14, 14, 15, 3, 14, 15, 13, 14, 15, 15, 15, 15, 15, 15, 15, 10, 15, 10, 10, 10, 15, 15, 15, 12, 12, 37, 12, 15, 15, 15], [14, 14, 15, 14, 14, 14, 15, 5, 14, 14, 37, 15, 13, 14, 15, 15, 15, 15, 15, 15, 10, 15, 10, 15, 15, 15, 12, 14, 14, 14, 12, 37, 12], [37, 37, 9, 37, 14, 5, 37, 37, 9, 14, 14, 37, 7, 37, 15, 3, 37, 7, 15, 15, 12], [14, 14, 14, 15, 14, 14, 15, 14, 13, 15, 5, 15, 14, 15, 13, 13, 13, 15, 15, 15, 15, 15, 15, 10, 15, 15, 15, 12, 12, 37, 12, 14, 14, 14], [0, 0, 15, 0, 40, 3, 3, 3, 15, 13, 41, 15, 3, 15, 15, 15, 15, 7, 15, 15, 31, 15, 37], [14, 14, 14, 14, 3, 3, 3, 14, 9, 14, 2, 3, 2, 14, 2, 56, 14, 10, 57, 14, 31, 14, 48], [14, 14, 15, 14, 14, 15, 14, 13, 15, 13, 15, 12, 15, 14, 15, 15, 15, 15, 15, 10, 15, 17, 12, 15, 15, 12, 12, 5, 12, 14, 14, 14], [14, 15, 14, 14, 14, 15, 13, 14, 17, 15, 12, 14, 15, 15, 15, 15, 15, 15, 10, 15, 10, 12, 15, 15, 15, 12, 12, 5, 12, 15, 15, 15], [14, 14, 15, 14, 14, 14, 5, 15, 13, 14, 15, 5, 5, 5, 12, 14, 14, 5, 5, 15, 15, 15, 15, 15, 15, 10, 15, 10, 15, 15, 15, 15, 12, 14, 14, 14, 12, 5, 12], [14, 14, 15, 14, 14, 15, 14, 13, 15, 13, 15, 14, 15, 15, 5, 5, 5, 14, 15, 15, 15, 15, 15, 10, 15, 5, 12, 15, 15, 5, 5, 15, 12, 15, 15, 15, 12, 5, 12], [37, 9, 31, 14, 3, 5, 9, 14, 14, 37, 5, 5, 37, 7, 37, 15, 3, 5, 7, 15, 15, 37, 12], [9, 9, 9, 12, 15, 9, 13, 15, 15, 5, 5, 12, 12, 12, 37, 5, 5, 5, 12, 15, 13, 15, 15, 15, 15, 17, 15, 5, 15, 12, 15, 37], [9, 9, 9, 12, 15, 9, 13, 3, 3, 3, 12, 15, 13, 15, 15, 3, 3, 12, 12, 12, 37, 15, 15, 15, 15, 3, 15, 15, 31, 12, 15, 37], [9, 12, 13, 9, 12, 17, 5, 5, 12, 5, 5, 15, 15, 15, 15, 7, 37, 5, 15, 15, 12, 15, 37], [9, 12, 13, 9, 3, 3, 12, 3, 3, 12, 31, 15, 15, 15, 15, 7, 3, 15, 15, 37, 12, 15, 37], [0, 0, 37, 15, 0, 3, 3, 3, 37, 7, 15, 37, 15, 37, 2, 2, 2, 15, 2, 7, 7, 37, 15, 15, 37, 7, 37, 15, 37], [0, 0, 0, 37, 0, 15, 0, 3, 3, 3, 3, 37, 3, 12, 3, 15, 31, 37, 37, 15, 37, 2, 2, 12, 2, 15, 2, 3, 3, 12, 12, 37, 15, 15, 12, 37, 15, 37, 12, 12, 31], [0, 0, 37, 0, 3, 3, 3, 37, 13, 15, 15, 37, 2, 15, 2, 37, 13, 15, 15, 37, 37, 15, 37], [1, 1, 37, 1, 5, 37, 5, 5, 37, 13, 15, 15, 4, 15, 4, 15, 37, 37, 13, 15, 37, 15, 37], [1, 1, 37, 15, 1, 37, 15, 37, 5, 5, 5, 37, 7, 15, 4, 4, 4, 15, 4, 37, 7, 7, 7, 37, 15, 15, 37, 15, 37], [1, 1, 1, 37, 1, 15, 1, 17, 37, 37, 15, 37, 5, 5, 5, 5, 37, 5, 12, 5, 15, 4, 4, 12, 4, 15, 4, 12, 37, 15, 37, 5, 5, 12, 12, 37, 15, 15, 12, 12, 17], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 9, 12, 12, 12, 37, 9, 7, 7, 3, 3, 3, 3, 3, 3, 12, 12, 3, 12, 12, 3, 12, 7, 7, 3, 3, 12, 12, 12, 12, 12, 37, 7, 7, 7, 7, 12, 12, 37, 7, 3, 12, 3, 12, 12, 12, 37], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 9, 12, 12, 12, 37, 9, 7, 7, 5, 5, 12, 12, 12, 12, 12, 37, 7, 7, 5, 5, 5, 5, 5, 5, 12, 12, 5, 12, 12, 5, 12, 7, 7, 7, 7, 12, 12, 37, 7, 12, 12, 37, 5, 12, 5, 12], [0, 0, 0, 14, 0, 3, 3, 9, 9, 37, 14, 14, 2, 3, 9, 37, 2, 14, 2, 37, 9, 14, 37, 14, 31, 37, 37, 14, 37], [0, 14, 0, 3, 3, 37, 10, 14, 14, 31, 2, 2, 2, 3, 37, 10, 14, 14, 37, 37, 37, 14, 37], [14, 14, 14, 14, 14, 3, 3, 3, 3, 14, 14, 3, 14, 48, 7, 7, 7, 12, 14, 7, 10, 3, 12, 14, 10, 37, 12, 12, 12, 12, 14, 37], [0, 12, 0, 0, 14, 0, 3, 3, 3, 12, 12, 37, 3, 14, 14, 12, 37, 14, 37, 2, 2, 2, 2, 37, 14, 2, 3, 12, 3, 3, 37, 3, 14, 37, 37, 37, 14, 37, 12, 37, 12], [14, 14, 14, 14, 9, 3, 3, 14, 3, 14, 37, 7, 12, 10, 7, 12, 3, 3, 12, 48, 12, 14, 37], [0, 3, 0, 2, 2, 3, 3, 0, 0, 12, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 12, 37, 37, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 37], [1, 1, 1, 14, 1, 4, 5, 9, 37, 5, 5, 9, 9, 37, 14, 14, 4, 14, 4, 37, 14, 17, 37, 9, 14, 37, 37, 14, 37], [1, 14, 1, 14, 17, 5, 5, 37, 10, 14, 4, 4, 4, 5, 37, 37, 10, 14, 14, 37, 37, 14, 37], [14, 14, 14, 14, 9, 37, 5, 5, 14, 5, 14, 7, 12, 10, 7, 12, 44, 12, 5, 5, 12, 14, 37], [14, 14, 14, 14, 14, 14, 44, 5, 5, 5, 5, 14, 14, 5, 7, 7, 7, 12, 14, 7, 10, 37, 12, 12, 12, 5, 12, 14, 10, 12, 14, 37], [1, 12, 1, 1, 14, 1, 12, 37, 14, 37, 5, 5, 5, 12, 12, 37, 5, 14, 14, 4, 4, 4, 4, 37, 14, 4, 37, 37, 37, 14, 37, 5, 12, 5, 5, 37, 5, 14, 12, 37, 12], [1, 1, 5, 4, 4, 1, 1, 5, 5, 12, 1, 1, 1, 1, 5, 4, 4, 5, 5, 12, 37, 37, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 5, 4, 4, 4, 5, 37, 5, 5, 5, 5, 5], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 37, 9, 7, 7, 3, 3, 3, 3, 3, 3, 3, 12, 3, 12, 7, 7, 3, 3, 12, 12, 37, 7, 7, 7, 12, 12, 7, 12, 12, 12, 37, 7, 12, 12, 3, 12, 12, 3, 12, 12, 12, 12, 12, 12, 37], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 37, 9, 7, 7, 5, 5, 12, 12, 37, 7, 7, 5, 5, 5, 5, 5, 5, 5, 12, 5, 12, 7, 7, 7, 12, 12, 7, 12, 12, 12, 37, 7, 12, 12, 12, 12, 12, 37, 12, 12, 5, 12, 12, 5, 12], [0, 3, 0, 2, 2, 3, 3, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 3, 3, 31, 2, 3, 2, 12, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 12, 31, 31], [1, 1, 5, 4, 4, 1, 1, 5, 5, 1, 1, 1, 5, 4, 4, 5, 5, 17, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 5, 12, 4, 4, 4, 4, 5, 12, 17, 17, 5, 5, 5, 5, 5], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 9, 12, 15, 12, 9, 37, 9, 7, 7, 3, 3, 3, 37, 12, 12, 12, 14, 3, 15, 12, 7, 7, 3, 37, 12, 12, 12, 15, 12, 9, 37, 7, 7, 7, 12, 12, 7, 12, 15, 12, 7, 37, 7, 12, 12, 12, 15, 3, 15, 12, 12, 12, 12, 15, 12, 7, 37], [9, 9, 9, 9, 9, 9, 9, 9, 12, 9, 12, 15, 12, 9, 36, 9, 7, 7, 3, 3, 5, 12, 12, 14, 3, 15, 12, 7, 7, 5, 5, 5, 12, 12, 15, 12, 9, 37, 7, 7, 12, 7, 12, 15, 12, 7, 35, 7, 12, 12, 15, 12, 7, 37, 12, 12, 15, 5, 15, 12], [9, 9, 12, 9, 14, 9, 9, 37, 12, 9, 14, 14, 7, 7, 15, 7, 3, 17, 15, 15], [9, 9, 12, 9, 14, 9, 9, 12, 9, 14, 14, 7, 7, 7, 15, 7, 37, 15, 15], [9, 9, 9, 9, 9, 9, 9, 9, 12, 9, 12, 15, 12, 9, 32, 9, 7, 7, 3, 3, 5, 12, 12, 15, 12, 9, 37, 7, 7, 5, 5, 5, 12, 12, 14, 5, 15, 12, 7, 7, 12, 7, 12, 15, 12, 7, 30, 7, 12, 12, 15, 3, 15, 12, 12, 12, 15, 12, 7, 37], [9, 9, 14, 9, 37, 3, 17, 14, 14, 7, 7, 12, 7, 15, 7, 7, 12, 7, 15, 15], [9, 9, 9, 14, 9, 37, 14, 14, 7, 7, 12, 7, 15, 7, 7, 12, 7, 15, 15], [9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 14, 9, 9, 17, 9, 7, 7, 3, 3, 3, 12, 12, 7, 7, 3, 17, 17, 12, 12, 14, 17, 14, 9, 7, 7, 12, 12, 15, 7, 7, 17, 7, 12, 12, 12, 12, 15, 17, 15, 7], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 9, 12, 15, 12, 9, 37, 9, 7, 7, 5, 37, 12, 12, 12, 15, 12, 9, 37, 7, 7, 5, 37, 5, 5, 12, 12, 12, 14, 5, 15, 12, 7, 7, 7, 12, 12, 7, 12, 15, 12, 7, 37, 7, 12, 12, 12, 15, 12, 7, 37, 12, 12, 12, 15, 5, 15, 12], [9, 9, 9, 14, 9, 37, 14, 14, 7, 7, 12, 7, 15, 7, 7, 12, 7, 15, 15], [9, 9, 14, 9, 31, 14, 14, 37, 5, 7, 7, 12, 7, 15, 7, 7, 12, 7, 15, 15], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 14, 9, 9, 37, 9, 7, 7, 37, 37, 12, 12, 7, 7, 37, 12, 12, 14, 37, 14, 9, 7, 7, 7, 12, 12, 15, 7, 7, 37, 7, 12, 12, 15, 37, 15, 7, 12, 12], [9, 9, 12, 9, 14, 9, 9, 12, 9, 14, 14, 7, 7, 7, 15, 7, 37, 15, 15], [9, 9, 12, 9, 14, 9, 9, 12, 9, 14, 14, 37, 7, 7, 15, 7, 31, 15, 15, 5], [9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 14, 9, 9, 37, 9, 7, 7, 37, 12, 12, 14, 37, 14, 9, 7, 7, 37, 37, 12, 12, 7, 7, 7, 12, 12, 15, 7, 7, 37, 7, 12, 12, 12, 12, 15, 37, 15, 7], [9, 9, 9, 9, 9, 9, 9, 9, 12, 12, 14, 9, 9, 31, 9, 7, 7, 31, 31, 5, 12, 12, 14, 31, 14, 9, 7, 7, 5, 5, 5, 12, 12, 7, 7, 12, 12, 15, 7, 7, 31, 7, 12, 12, 15, 31, 15, 7, 12, 12], [0, 3, 0, 9, 2, 9, 3, 9, 0, 12, 9, 7, 3, 3, 3, 3, 3, 3, 3, 3, 7, 2, 3, 3, 12, 2, 3, 2, 12, 7, 3, 12], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 9, 14, 14, 9, 13, 13, 15, 15, 3, 3, 3, 3, 15, 15, 3, 14, 14, 15, 15, 15, 15, 15, 7, 15, 7, 10, 10, 3, 15, 15, 3], [14, 14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 9, 14, 14, 9, 13, 13, 13, 13, 15, 15, 14, 14, 15, 15, 14, 14, 15, 15, 15, 7, 15, 7, 10, 15, 15, 15, 15, 14], [14, 14, 15, 15, 14, 14, 14, 14, 14, 9, 14, 9, 13, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 7, 15, 15, 7, 10, 10, 10, 10, 15, 15, 15, 15, 15, 15, 15, 15, 15], [1, 1, 5, 9, 4, 9, 1, 9, 5, 12, 9, 7, 4, 5, 5, 12, 7, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 5, 12, 7, 12, 5], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 9, 14, 9, 13, 13, 15, 15, 5, 14, 14, 15, 15, 5, 5, 5, 5, 15, 15, 15, 15, 7, 15, 15, 7, 10, 10, 15, 15, 5, 5], [6, 6, 6, 10, 3, 15, 10, 10, 10, 3, 15, 15, 5, 10, 7, 10, 10, 7, 7, 15, 10, 15, 10, 7, 10, 7, 10, 7], [14, 14, 15, 14, 15], [15, 15, 15, 15, 15], [14, 14, 14, 14, 14], [15, 15, 15, 57, 15, 15], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 5, 14, 14, 13, 15, 15, 15, 3, 3, 15, 15, 5, 5, 13, 14, 15, 15, 15, 5, 5, 15, 15, 5, 5, 13, 14, 15, 15, 15, 15, 5, 15, 15, 3, 10, 5, 10, 15, 15, 15, 15, 15, 13, 12, 12], [14, 14, 15, 15, 14, 14, 14, 37, 14, 14, 14, 14, 9, 13, 15, 15, 5, 13, 14, 12, 37, 15, 15, 15, 5, 14, 12, 12, 14, 14, 5, 37, 15, 15, 15, 37, 15, 15, 15, 15, 7, 5, 10, 10, 15, 12, 15, 15, 12, 37, 14, 14, 14, 14, 37], [14, 14, 14, 14, 14, 14, 14, 14, 0, 14, 14, 9, 9, 10, 7, 3, 3, 3, 3, 14, 12, 3, 37, 10, 7, 3, 3, 14, 37, 12, 48, 7, 7, 2, 12, 7, 12, 12, 12, 7, 3, 14, 12, 3, 12, 12, 12, 10, 14, 12, 37, 14, 37], [14, 14, 14, 14, 14, 14, 14, 14, 1, 14, 14, 9, 9, 10, 7, 53, 14, 37, 12, 5, 37, 10, 7, 5, 5, 5, 14, 14, 5, 12, 5, 5, 5, 7, 4, 12, 7, 12, 12, 12, 7, 7, 37, 12, 12, 12, 12, 10, 14, 12, 37, 17, 12], [6, 6, 6, 10, 10, 15, 15, 3, 5, 10, 7, 10, 15, 5, 10, 10, 10, 7, 15, 15, 10, 10, 7, 10, 7, 7, 10, 7], [14, 15, 14, 14, 15], [15, 15, 15, 15, 15], [14, 14, 14, 14, 14], [15, 15, 15, 15, 15, 53], [14, 14, 14, 15, 15, 14, 14, 3, 14, 14, 14, 14, 14, 14, 13, 15, 15, 15, 15, 15, 3, 3, 13, 5, 3, 14, 15, 15, 15, 15, 15, 3, 5, 13, 5, 5, 14, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 15, 13, 5, 10, 12, 5, 10, 12, 15], [14, 14, 15, 15, 14, 37, 14, 14, 14, 14, 14, 14, 9, 13, 15, 15, 15, 3, 14, 12, 12, 14, 14, 3, 37, 15, 15, 3, 13, 14, 12, 37, 15, 15, 37, 15, 15, 15, 15, 15, 7, 3, 10, 10, 12, 37, 14, 14, 14, 14, 37, 15, 12, 15, 15], [37, 37, 15, 37, 15, 50, 3, 5, 37, 57, 15, 13, 15, 15, 15, 15, 15, 37, 15, 7, 37, 15], [14, 14, 14, 14, 14, 14, 14, 14, 0, 14, 14, 9, 9, 10, 7, 3, 3, 3, 14, 14, 3, 12, 3, 3, 3, 10, 7, 57, 14, 37, 12, 3, 37, 7, 2, 12, 7, 12, 12, 12, 7, 7, 37, 12, 12, 12, 12, 10, 14, 12, 37, 31, 12], [14, 14, 14, 14, 14, 14, 14, 14, 1, 14, 14, 9, 9, 10, 7, 5, 5, 14, 37, 12, 44, 10, 7, 5, 5, 5, 5, 14, 12, 5, 37, 7, 7, 4, 12, 7, 12, 12, 12, 7, 5, 14, 12, 5, 12, 12, 12, 10, 14, 12, 37, 14, 37], [6, 6, 15, 2, 11, 6, 11, 6, 11, 11, 6, 10, 10, 11, 7, 8, 3, 15, 3, 3, 5, 3, 5, 5, 10, 10, 3, 10, 10, 10, 7, 15, 5, 5, 5, 5, 5, 10, 10, 5, 10, 10, 10, 7, 3, 5, 15, 2, 2, 15, 35, 10, 3, 10, 15, 7, 5, 10, 15, 7], [3, 5, 15, 2, 11, 3, 11, 5, 11, 37, 8, 3, 15, 3, 3, 5, 3, 5, 5, 10, 15, 5, 5, 5, 5, 5, 10, 3, 5, 15, 15, 10, 15, 15], [6, 6, 15, 4, 11, 6, 11, 6, 11, 11, 6, 10, 10, 11, 7, 8, 15, 4, 3, 3, 5, 5, 10, 10, 3, 10, 10, 10, 7, 5, 15, 5, 5, 3, 5, 5, 5, 10, 10, 5, 10, 10, 10, 7, 5, 15, 5, 4, 4, 15, 30, 10, 3, 10, 15, 7, 5, 10, 15, 7], [3, 5, 15, 4, 11, 3, 11, 5, 11, 37, 8, 15, 4, 3, 3, 5, 5, 10, 5, 15, 5, 5, 3, 5, 5, 5, 10, 5, 15, 5, 15, 10, 15, 15], [14, 14, 14, 14, 14, 14, 14, 14, 0, 14, 14, 9, 9, 3, 3, 3, 3, 3, 3, 14, 12, 10, 7, 3, 3, 56, 14, 37, 12, 10, 7, 10, 3, 14, 12, 3, 12, 12, 12, 7, 7, 37, 12, 12, 12, 12, 7, 14, 12, 37, 14, 37], [14, 14, 14, 14, 14, 14, 14, 14, 1, 14, 14, 9, 9, 52, 5, 5, 14, 37, 12, 10, 7, 5, 5, 5, 5, 5, 5, 14, 12, 10, 7, 10, 37, 12, 12, 12, 12, 7, 5, 14, 12, 5, 12, 12, 12, 7, 7, 14, 12, 37, 14, 37], [13, 13, 13, 9, 3, 3, 9, 8, 15, 15, 5, 15, 15, 13, 15, 9, 13, 8, 8, 13, 13, 13, 9, 13, 9, 13, 9, 13], [14, 14, 14, 14, 14], [15, 15, 15, 15, 15], [41, 14, 14, 14, 15, 15], [15, 15, 15, 15, 15], [14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 5, 14, 14, 15, 15, 3, 3, 3, 13, 5, 5, 5, 13, 14, 15, 15, 15, 15, 15, 15, 15, 5, 15, 15, 10, 15, 15, 5, 5, 10, 15, 15, 5, 15, 5, 10, 15, 15, 15, 15, 10, 12, 15, 12], [14, 14, 14, 14, 14, 15, 3, 3, 5, 14, 15, 15, 15, 15, 5, 15, 15, 14, 15, 15, 14, 15, 14, 15], [14, 14, 14, 14, 14, 37, 24, 22, 3, 5, 37, 14, 37, 14, 10, 37, 14, 9, 14, 37, 14, 37], [14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 37, 14, 14, 14, 14, 9, 15, 15, 5, 5, 13, 13, 14, 12, 14, 14, 15, 15, 15, 37, 15, 15, 15, 15, 7, 10, 5, 10, 15, 12, 37, 15, 12, 12, 15, 15, 5, 37, 12, 37, 15, 15, 15, 15, 37], [9, 9, 15, 15, 13, 9, 13, 9, 13, 9, 12, 12, 13, 9, 0, 15, 15, 3, 3, 3, 3, 3, 12, 3, 12, 12, 12, 13, 3, 15, 15, 15, 15, 15, 15, 7, 15, 2, 7, 12, 3, 37, 3, 15, 12, 31, 15, 37, 15, 12, 37, 15, 37], [9, 15, 15, 13, 9, 13, 9, 13, 9, 12, 12, 13, 9, 9, 1, 15, 15, 24, 5, 5, 12, 12, 12, 12, 13, 37, 15, 15, 15, 15, 15, 7, 15, 4, 7, 12, 5, 37, 15, 37, 5, 12, 5, 5, 5, 5, 15, 15, 15, 12, 37, 24, 12], [1, 15, 15, 13, 1, 13, 5, 13, 9, 1, 15, 15, 5, 13, 12, 15, 15, 5, 15, 15, 4, 5, 7, 15, 12, 5, 5, 5, 15], [14, 14, 14, 14, 14, 14, 5, 14, 1, 14, 10, 4, 5, 9, 14, 4, 10, 5, 4, 12, 7, 5, 10, 12, 5, 5, 12, 5, 14], [14, 14, 14, 14, 15, 3, 3, 5, 14, 15, 15, 15, 15, 15, 5, 5, 5, 15, 5, 15, 14, 15, 14, 15, 14, 14, 15], [6, 15, 2, 11, 6, 11, 6, 11, 6, 10, 10, 11, 6, 15, 3, 15, 3, 3, 5, 3, 5, 5, 10, 3, 10, 10, 10, 8, 15, 3, 5, 15, 2, 15, 37, 15, 2, 10, 10, 5, 15, 15, 5, 10, 5, 5, 15, 15, 15, 15, 10, 15, 15, 15, 7], [6, 15, 4, 11, 6, 11, 6, 11, 6, 10, 10, 11, 6, 15, 15, 4, 3, 3, 5, 5, 10, 3, 10, 10, 10, 8, 15, 5, 15, 5, 4, 5, 10, 15, 4, 10, 10, 5, 3, 15, 15, 15, 5, 10, 5, 5, 15, 15, 15, 15, 10, 15, 15, 15, 7], [3, 15, 4, 11, 0, 11, 5, 11, 6, 15, 15, 4, 3, 8, 5, 5, 10, 3, 15, 5, 4, 5, 4, 15, 4, 5, 10, 10, 15, 5, 15, 15, 15, 15, 15, 15], [13, 13, 13, 9, 8, 15, 3, 15, 15, 13, 15, 15, 9, 13, 5, 5, 9, 8, 8, 13, 9, 13, 13, 9, 13, 13, 9, 13], [14, 14, 14, 14, 14], [15, 15, 15, 15, 15], [24, 14, 15, 14, 14, 15], [15, 15, 15, 15, 15], [14, 15, 15, 14, 14, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 15, 15, 5, 3, 5, 13, 5, 5, 5, 13, 14, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 10, 15, 15, 3, 3, 10, 15, 15, 3, 15, 5, 10, 15, 15, 15, 15, 10, 12, 15, 12], [14, 15, 15, 14, 14, 14, 14, 14, 37, 14, 14, 14, 14, 14, 14, 9, 15, 15, 3, 3, 13, 13, 14, 12, 14, 14, 15, 15, 37, 15, 15, 15, 15, 15, 7, 10, 15, 12, 12, 15, 15, 3, 37, 3, 10, 12, 37, 15, 15, 15, 15, 37, 15, 12, 37], [14, 14, 14, 14, 15, 5, 3, 5, 14, 15, 15, 15, 15, 3, 14, 15, 15, 5, 5, 5, 14, 15, 14, 15, 15, 14, 15], [14, 14, 14, 14, 14, 37, 28, 5, 3, 41, 37, 14, 37, 37, 14, 10, 14, 9, 14, 37, 14, 37], [9, 15, 15, 13, 9, 13, 9, 13, 9, 12, 12, 13, 9, 9, 0, 15, 15, 3, 3, 41, 12, 12, 12, 12, 13, 37, 15, 15, 15, 15, 15, 7, 15, 2, 7, 3, 12, 3, 3, 3, 3, 15, 15, 12, 3, 37, 15, 37, 15, 12, 37, 33, 12], [9, 9, 15, 15, 13, 9, 13, 9, 13, 9, 12, 12, 13, 9, 1, 15, 15, 5, 5, 5, 5, 5, 12, 5, 12, 12, 12, 13, 5, 15, 15, 15, 15, 15, 15, 7, 15, 4, 7, 12, 17, 15, 37, 12, 5, 37, 5, 15, 15, 12, 37, 15, 37], [14, 14, 14, 14, 14, 15, 5, 5, 5, 14, 15, 15, 15, 15, 15, 5, 15, 14, 15, 15, 14, 15, 14, 15], [0, 15, 15, 13, 3, 13, 0, 13, 9, 0, 15, 15, 3, 13, 12, 15, 3, 15, 15, 15, 2, 3, 7, 12, 3, 3, 3, 15, 15], [14, 14, 14, 14, 3, 14, 14, 14, 0, 14, 10, 2, 3, 9, 14, 10, 3, 2, 2, 12, 7, 3, 10, 3, 3, 12, 3, 12, 14], [6, 15, 2, 11, 6, 11, 6, 11, 6, 10, 10, 11, 6, 15, 15, 5, 5, 5, 5, 5, 10, 5, 10, 10, 10, 8, 15, 3, 5, 15, 2, 3, 10, 15, 2, 10, 3, 10, 3, 3, 15, 15, 15, 10, 5, 5, 15, 15, 15, 15, 10, 15, 15, 15, 7], [5, 15, 2, 11, 3, 11, 1, 11, 6, 15, 15, 5, 5, 5, 5, 8, 10, 5, 15, 3, 3, 2, 2, 15, 2, 3, 10, 3, 15, 15, 15, 10, 15, 15, 15, 15], [6, 15, 4, 11, 6, 11, 6, 11, 6, 10, 10, 11, 6, 15, 5, 15, 5, 5, 3, 5, 5, 5, 10, 5, 10, 10, 10, 8, 15, 5, 15, 5, 4, 15, 37, 15, 4, 10, 3, 10, 3, 3, 15, 15, 15, 10, 5, 15, 15, 15, 10, 15, 15, 15, 7], [5, 14, 5, 14, 2, 14, 3, 5, 14, 1, 1, 14, 36, 13, 11, 8, 3, 3, 5, 3, 5, 5, 3, 13, 14, 9, 11, 8, 5, 5, 5, 5, 5, 13, 14, 9, 8, 8, 13, 13, 8, 13, 13, 13, 9, 6, 13, 13, 3, 13, 13, 13, 9, 13, 13, 5, 13, 13, 13, 9], [5, 14, 5, 14, 2, 14, 3, 5, 14, 14, 13, 11, 3, 3, 3, 5, 3, 5, 5, 14, 11, 5, 5, 5, 5, 5, 14, 3, 5, 13, 37, 6, 13, 13], [5, 14, 5, 14, 2, 14, 3, 14, 1, 1, 5, 13, 13, 11, 8, 3, 3, 14, 14, 14, 13, 5, 3, 11, 8, 5, 5, 14, 14, 14, 5, 13, 5, 5, 8, 14, 13, 8, 13, 13, 13, 8, 14, 13, 3, 13, 13, 13, 6, 14, 14, 13, 14, 14, 9], [5, 14, 5, 14, 2, 5, 14, 14, 1, 1, 14, 18, 13, 11, 8, 5, 3, 5, 5, 14, 14, 14, 3, 13, 3, 3, 11, 8, 5, 5, 14, 14, 13, 5, 8, 14, 13, 8, 13, 13, 13, 8, 14, 13, 5, 13, 13, 13, 6, 14, 14, 13, 14, 14, 9], [5, 14, 5, 14, 3, 5, 14, 14, 1, 1, 14, 37, 13, 3, 3, 5, 3, 5, 14, 14, 13, 11, 8, 5, 5, 5, 5, 14, 14, 13, 11, 8, 6, 14, 13, 3, 13, 13, 13, 8, 14, 13, 5, 13, 13, 13, 8, 14, 14, 13, 14, 14, 9], [5, 14, 2, 14, 3, 5, 1, 14, 1, 1, 11, 5, 5, 5, 5, 13, 14, 14, 14, 5, 3, 11, 2, 14, 13, 8, 3, 6, 14, 13, 3, 14, 13, 14, 14, 14], [3, 13, 11, 8, 3, 3, 5, 5, 3, 13, 14, 9, 5, 14, 14, 4, 3, 14, 14, 5, 0, 0, 14, 32, 11, 8, 5, 5, 3, 5, 5, 5, 5, 13, 14, 9, 8, 8, 13, 13, 8, 13, 13, 13, 9, 6, 13, 13, 3, 13, 13, 13, 9, 13, 13, 5, 13, 13, 13, 9], [3, 13, 11, 4, 3, 3, 5, 5, 14, 5, 14, 14, 4, 3, 14, 14, 5, 14, 11, 5, 5, 5, 3, 5, 5, 5, 14, 4, 5, 13, 37, 6, 13, 13], [3, 13, 11, 8, 3, 3, 14, 14, 13, 5, 5, 14, 14, 4, 3, 14, 14, 0, 0, 14, 34, 11, 8, 5, 5, 3, 5, 14, 14, 14, 5, 13, 5, 5, 8, 14, 13, 8, 13, 13, 13, 8, 14, 13, 3, 13, 13, 13, 6, 14, 14, 13, 14, 14, 9], [3, 13, 11, 8, 5, 5, 14, 14, 14, 3, 13, 3, 3, 5, 14, 14, 4, 14, 5, 14, 0, 0, 3, 13, 11, 8, 5, 5, 14, 14, 14, 13, 5, 5, 8, 14, 13, 8, 13, 13, 13, 8, 14, 13, 5, 13, 13, 13, 6, 14, 14, 13, 14, 14, 9], [3, 13, 3, 3, 5, 5, 14, 14, 13, 11, 8, 5, 14, 3, 14, 14, 5, 14, 0, 0, 14, 37, 5, 5, 5, 5, 5, 14, 14, 13, 11, 8, 6, 14, 13, 3, 13, 13, 13, 8, 14, 13, 5, 13, 13, 13, 8, 14, 14, 13, 14, 14, 9], [3, 11, 4, 3, 13, 5, 5, 14, 14, 14, 3, 14, 4, 3, 0, 14, 5, 14, 0, 0, 11, 4, 5, 14, 13, 8, 5, 6, 14, 13, 14, 13, 5, 14, 14, 14], [13, 15, 15, 3, 3, 3, 3, 3, 12, 3, 12, 12, 12, 9, 9, 3, 15, 15, 15, 3, 3, 40, 12, 12, 12, 12, 9, 37, 15, 15, 15, 15, 15, 9, 15, 2, 7, 12, 13, 9, 3, 15, 12, 13, 9, 15, 37, 15, 12, 37, 15, 37], [13, 15, 15, 19, 5, 5, 12, 12, 12, 12, 9, 37, 15, 15, 5, 5, 5, 5, 5, 12, 5, 12, 12, 12, 9, 9, 5, 15, 15, 15, 15, 15, 15, 9, 15, 4, 7, 12, 13, 9, 15, 37, 12, 13, 9, 5, 15, 15, 12, 37, 15, 37], [8, 3, 15, 3, 3, 5, 5, 5, 10, 3, 10, 10, 10, 6, 15, 15, 5, 5, 5, 5, 5, 10, 5, 10, 10, 10, 6, 15, 3, 5, 15, 2, 15, 37, 15, 2, 10, 10, 11, 6, 15, 15, 10, 11, 6, 15, 15, 15, 10, 15, 15, 15, 7], [8, 15, 4, 3, 3, 5, 5, 10, 3, 10, 10, 10, 6, 15, 5, 15, 5, 3, 5, 5, 5, 10, 5, 10, 10, 10, 6, 15, 5, 15, 5, 4, 15, 37, 15, 4, 10, 10, 11, 6, 15, 15, 10, 11, 6, 15, 15, 15, 10, 15, 15, 15, 7]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem rootCheck8 : root8.inspect (nodeTest targets flags 7 root7
    (fun i => hints8[i]?.getD []) (fun tag ws => cutMain tag 7 ws))=true := by decide +kernel
theorem rootSafe8 : knownSafe targets 8 root8 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 7 _ _ rootSafe7 _ _ (fun t w => cutMain_ok t _ w) rootCheck8
def root9 : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 17508, 34952, 61440] 22 (.node [15, 240, 1264, 3840, 4369, 8738, 17476, 34952, 61440] 11 (.node [15, 64, 3840, 4369, 8738, 17652, 34952, 61440] 5 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 63624] 2 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 20292, 34952, 61440] 1 (.node [15, 32, 240, 1024, 3840, 4369, 8738, 17476, 34952, 61440] 0 .leaf .leaf) .leaf) (.node [15, 64, 240, 3840, 4369, 8738, 17476, 63624] 4 (.node [15, 32, 3840, 4369, 8946, 17476, 34952, 61440] 3 .leaf .leaf) .leaf)) (.node [15, 240, 1024, 3840, 4369, 8738, 8946, 17476, 34952, 61440] 8 (.node [15, 240, 512, 4369, 12066, 17476, 34952, 61440] 7 (.node [15, 240, 512, 3840, 4369, 8738, 17476, 63624] 6 .leaf .leaf) .leaf) (.node [15, 240, 1024, 4369, 8738, 20292, 34952, 61440] 10 (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 63624] 9 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4369, 8738, 12066, 16179, 17476, 34952, 61440] 17 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 63624] 14 (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 20292, 34952, 61440] 13 (.node [15, 240, 3840, 3872, 4369, 8738, 17476, 34952, 61440] 12 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 12066, 12079, 17476, 34952, 61440] 16 (.node [15, 240, 3840, 4369, 8738, 9762, 17476, 34952, 61440] 15 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 34952, 61440, 65314] 20 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 34952, 44970, 61440] 19 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 17652, 34952, 61440] 18 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 63624] 21 .leaf .leaf)))) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64170] 34 (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 63624] 28 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 34952, 52476, 61440] 25 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 22005, 34952, 61440] 24 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 17663, 34952, 61440] 23 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 63624] 27 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 34952, 61440, 62708] 26 .leaf .leaf) .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 34984, 61440] 31 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 62464] 30 (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 61472] 29 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 63736] 33 (.node [15, 240, 3840, 4369, 8738, 17476, 35976, 61440] 32 .leaf .leaf) .leaf))) (.node [15, 240, 3840, 4881, 8738, 17476, 34952, 61440] 40 (.node [15, 240, 3840, 4369, 8738, 17652, 20292, 34952, 61440] 37 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 65416] 36 (.node [15, 240, 3840, 4369, 8738, 17476, 63624, 64716] 35 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4433, 8738, 17476, 34952, 61440] 39 (.node [15, 240, 3840, 4369, 8946, 12066, 17476, 34952, 61440] 38 .leaf .leaf) .leaf)) (.node [79, 240, 3840, 4369, 8738, 17476, 34952, 61440] 43 (.node [15, 3840, 4369, 8738, 8946, 17476, 17652, 34952, 61440] 42 (.node [15, 240, 4369, 8738, 12066, 17476, 20292, 34952, 61440] 41 .leaf .leaf) .leaf) (.node [240, 527, 3840, 4369, 8738, 17476, 34952, 61440] 44 .leaf .leaf)))))
set_option maxRecDepth 2400 in
def hints9 : Array (List Nat) := #[[14, 14, 14, 14, 14, 3, 5, 5, 15, 5, 3, 14, 3, 15, 3, 3, 3, 14, 15, 3, 5, 14, 5, 15, 5, 5, 14, 15, 15, 15, 15, 15, 14, 15], [14, 14, 14, 15, 14, 14, 3, 5, 15, 3, 5, 37, 3, 5, 3, 14, 3, 15, 3, 3, 3, 15, 13, 14, 15, 3, 5, 5, 14, 15, 15, 15, 15, 15, 15, 10, 15, 14, 15, 15, 14, 15, 15, 14, 15], [14, 3, 14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 3, 15, 3, 3, 3, 13, 15, 15, 3, 3, 3, 3, 3, 14, 15, 15, 3, 3, 14, 15, 15, 15, 15, 15, 10, 15, 15], [3, 14, 15, 15, 14, 3, 14, 14, 14, 14, 15, 3, 3, 3, 3, 14, 3, 3, 15, 3, 15, 15, 3, 13, 14, 14, 15, 15, 3, 15, 15, 15, 15, 3, 10, 14, 3, 15, 3, 14, 15, 15, 15, 14, 15, 15], [14, 5, 5, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 5, 5, 5, 15, 5, 3, 5, 13, 15, 15, 3, 3, 3, 5, 5, 14, 15, 15, 5, 5, 5, 5, 14, 15, 15, 15, 15, 10, 15, 15], [14, 5, 5, 14, 15, 15, 14, 14, 14, 1, 14, 14, 15, 5, 5, 15, 5, 5, 5, 5, 15, 15, 5, 5, 5, 13, 14, 14, 14, 15, 15, 15, 2, 15, 15, 15, 3, 10, 14, 15, 15, 15, 14, 15, 15, 14, 15, 15], [14, 14, 5, 5, 14, 15, 15, 14, 14, 14, 14, 14, 14, 3, 5, 13, 15, 15, 3, 3, 5, 5, 14, 5, 15, 5, 5, 5, 15, 15, 5, 3, 5, 5, 5, 14, 15, 15, 15, 15, 10, 15, 15], [14, 14, 5, 5, 15, 15, 14, 0, 14, 14, 14, 14, 15, 5, 15, 15, 3, 13, 5, 5, 14, 14, 14, 15, 5, 15, 5, 5, 5, 5, 15, 4, 15, 15, 15, 15, 5, 10, 14, 15, 14, 15, 15, 15, 15, 14, 15, 15], [14, 14, 14, 15, 14, 14, 3, 5, 15, 3, 3, 5, 14, 15, 15, 5, 3, 37, 5, 3, 5, 14, 5, 15, 5, 15, 13, 5, 5, 14, 15, 15, 15, 15, 14, 15, 15, 10, 15, 14, 15, 15, 15, 14, 15], [14, 14, 5, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 5, 13, 15, 15, 5, 5, 14, 15, 5, 5, 5, 15, 15, 5, 5, 5, 5, 5, 14, 15, 15, 15, 15, 15, 10, 15, 15], [14, 5, 15, 15, 14, 14, 14, 5, 14, 14, 15, 5, 15, 15, 5, 13, 14, 14, 15, 5, 5, 5, 14, 5, 5, 15, 5, 15, 15, 5, 15, 15, 15, 5, 10, 14, 15, 15, 14, 5, 15, 5, 15, 14, 15, 15], [13, 13, 13, 1, 13, 13, 13, 13, 13, 13, 13, 13, 13, 9, 13, 13, 13, 8, 8, 8, 3, 3, 5, 5, 5, 9, 9, 9, 13, 13, 15, 5, 15, 13, 15, 8, 8, 4, 15, 3, 37, 37, 13, 13, 15, 5, 15, 9, 9, 37, 13, 37, 8, 8, 5, 5, 5, 5, 5, 9, 9, 9, 13, 8, 8, 8, 9, 13, 13, 13, 5, 9, 13, 13, 13, 9, 13, 13, 13, 13, 9, 13, 13], [13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 9, 13, 13, 13, 15, 3, 15, 13, 8, 8, 3, 3, 3, 5, 3, 9, 9, 9, 13, 8, 8, 8, 3, 5, 3, 5, 5, 9, 9, 9, 13, 13, 15, 8, 8, 2, 13, 13, 15, 3, 15, 5, 37, 37, 15, 9, 9, 37, 13, 37, 8, 8, 8, 9, 13, 13, 13, 3, 9, 13, 13, 13, 9, 13, 13, 13, 13, 9, 13, 13], [14, 15, 14, 14, 15, 14, 14, 15, 3, 3, 3, 5, 15, 13, 14, 15, 15, 5, 3, 15, 13, 5, 5, 14, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 10, 5, 5, 5, 13, 13, 13, 15, 14, 15, 15, 14, 15, 15, 14, 15, 15, 14, 15], [14, 14, 15, 15, 14, 14, 14, 15, 14, 14, 3, 14, 14, 14, 14, 13, 15, 15, 15, 3, 3, 3, 3, 3, 14, 15, 15, 3, 3, 15, 3, 13, 13, 14, 15, 15, 15, 15, 3, 15, 15, 15, 10, 15, 15, 3, 10, 10, 15, 12, 15], [6, 6, 6, 10, 10, 6, 6, 6, 15, 6, 6, 1, 6, 6, 10, 10, 10, 7, 5, 10, 10, 3, 3, 15, 3, 37, 37, 5, 5, 10, 10, 10, 7, 10, 10, 5, 5, 5, 10, 10, 15, 5, 5, 5, 5, 10, 10, 10, 7, 10, 10, 10, 4, 10, 10, 10, 10, 7, 10, 10, 10, 10, 7, 7, 7, 15, 5, 15, 10, 10, 37, 15, 7, 7, 37, 10, 7, 7, 7, 10, 10, 7, 10], [14, 37, 14, 14, 14, 14, 13, 15, 15, 14, 37, 0, 5, 3, 14, 37, 14, 37, 15, 37, 37, 37, 14, 6, 14, 14, 14, 37, 14, 10, 14, 14, 15, 3, 37, 14, 37], [37, 37, 37, 15, 37, 15, 37, 37, 15, 8, 15, 13, 37, 15, 4, 5, 4, 37, 15, 15, 15, 15, 15, 10, 15, 37, 15, 15, 15, 14, 15, 5, 15, 15, 15, 37, 15], [14, 14, 14, 15, 14, 14, 15, 14, 14, 15, 3, 3, 15, 13, 5, 5, 5, 14, 15, 5, 5, 5, 5, 5, 15, 13, 14, 15, 15, 15, 15, 15, 15, 15, 15, 10, 15, 15, 10, 13, 13, 13, 15, 14, 15, 15, 15, 15, 14, 15, 15, 14, 15], [14, 14, 14, 14, 14, 14, 14, 14, 9, 14, 14, 13, 37, 5, 3, 14, 37, 14, 37, 15, 5, 37, 37, 14, 10, 14, 14, 37, 15, 15, 37, 14, 37, 15, 37], [37, 37, 15, 37, 37, 15, 3, 15, 13, 37, 15, 14, 15, 5, 3, 37, 15, 15, 15, 15, 15, 15, 15, 15, 7, 15, 37, 15, 15, 15, 10, 37, 15, 15, 37], [14, 14, 14, 15, 15, 14, 14, 14, 15, 14, 14, 14, 14, 14, 14, 13, 15, 15, 3, 3, 15, 3, 13, 13, 5, 14, 15, 15, 15, 5, 3, 5, 5, 5, 14, 15, 15, 15, 15, 15, 15, 15, 15, 10, 15, 15, 5, 10, 10, 15, 12, 15], [6, 6, 6, 10, 10, 6, 6, 6, 6, 6, 15, 6, 6, 0, 10, 10, 10, 7, 3, 10, 10, 3, 3, 3, 3, 5, 3, 10, 10, 15, 3, 10, 10, 10, 7, 10, 10, 5, 3, 5, 5, 15, 5, 37, 37, 10, 10, 10, 7, 10, 10, 10, 10, 10, 2, 10, 10, 7, 10, 10, 15, 3, 15, 10, 10, 7, 7, 7, 10, 10, 7, 7, 7, 10, 37, 15, 7, 7, 37, 10, 10, 7, 10], [14, 37, 14, 14, 14, 37, 1, 3, 5, 14, 14, 13, 15, 15, 14, 37, 14, 37, 15, 37, 37, 14, 6, 14, 10, 37, 37, 14, 14, 14, 37, 14, 14, 15, 5, 14, 37], [37, 37, 37, 15, 37, 15, 37, 37, 15, 2, 3, 5, 37, 15, 8, 15, 13, 37, 15, 15, 15, 15, 10, 15, 14, 15, 15, 15, 37, 15, 15, 15, 3, 15, 15, 37, 15], [14, 14, 14, 14, 14, 14, 14, 37, 3, 5, 14, 14, 9, 14, 14, 13, 37, 14, 37, 15, 3, 37, 14, 10, 15, 15, 37, 37, 14, 14, 37, 14, 37, 15, 37], [37, 37, 15, 37, 37, 15, 5, 15, 3, 5, 37, 15, 13, 37, 15, 14, 15, 15, 15, 15, 15, 15, 15, 7, 15, 15, 10, 15, 15, 37, 15, 37, 15, 15, 37], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 15, 14, 14, 14, 14, 13, 15, 15, 15, 3, 3, 3, 5, 5, 14, 15, 15, 5, 5, 5, 15, 5, 13, 13, 14, 15, 15, 15, 15, 15, 15, 15, 15, 10, 15, 3, 10, 10, 15, 15, 15, 12], [14, 14, 15, 15, 14, 14, 14, 14, 14, 15, 14, 14, 5, 14, 14, 13, 15, 15, 5, 5, 15, 5, 13, 13, 14, 15, 15, 15, 5, 5, 5, 5, 5, 14, 15, 15, 15, 15, 15, 5, 15, 15, 10, 15, 5, 10, 10, 15, 15, 15, 12], [0, 3, 0, 15, 15, 13, 3, 13, 0, 13, 9, 0, 13, 15, 15, 3, 3, 3, 3, 3, 3, 12, 3, 3, 15, 15, 15, 3, 3, 12, 15, 15, 15, 15, 15, 2, 7, 3, 3, 15, 15, 15, 15], [1, 1, 5, 15, 15, 13, 1, 13, 5, 13, 9, 1, 13, 15, 15, 5, 5, 12, 15, 15, 5, 5, 5, 5, 5, 5, 12, 5, 5, 15, 15, 15, 15, 15, 15, 4, 7, 15, 5, 5, 15, 15, 15], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 0, 14, 9, 10, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 3, 10, 2, 3, 3, 14, 2, 3, 2, 2, 12, 7, 10, 3, 14, 12, 3, 12, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 1, 14, 9, 10, 4, 5, 5, 14, 10, 5, 5, 5, 5, 5, 5, 5, 5, 14, 14, 5, 4, 4, 5, 4, 12, 7, 10, 12, 5, 14, 12, 5, 14], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 14, 14, 9, 13, 13, 15, 15, 14, 15, 15, 14, 12, 15, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 7, 10, 15, 12, 15, 15, 12, 15], [14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 9, 13, 15, 15, 14, 12, 14, 15, 15, 14, 12, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 7, 10, 10, 15, 15, 12, 15, 15, 15, 15], [14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 9, 13, 15, 15, 14, 12, 14, 15, 15, 14, 12, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 7, 10, 10, 15, 12, 15, 15, 15, 15, 15], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 14, 14, 9, 13, 13, 15, 15, 14, 12, 15, 14, 14, 14, 15, 15, 14, 15, 15, 15, 15, 15, 15, 15, 7, 10, 15, 12, 15, 15, 12, 15], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 5, 14, 14, 14, 15, 13, 15, 15, 15, 3, 3, 15, 15, 5, 5, 13, 14, 14, 14, 15, 15, 15, 15, 5, 5, 15, 15, 5, 5, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 5, 15, 15, 15, 15, 3, 10, 5, 10, 14, 15, 15, 15, 15, 15, 15, 15, 13, 14, 14, 15, 15, 14, 5, 15, 15, 5, 15, 14, 15, 15], [14, 14, 14, 15, 15, 14, 14, 3, 14, 14, 14, 14, 14, 14, 14, 15, 13, 15, 15, 15, 15, 15, 3, 3, 13, 5, 3, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 3, 5, 13, 5, 5, 14, 14, 14, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 13, 5, 10, 14, 3, 15, 15, 3, 5, 10, 14, 14, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15], [3, 5, 15, 2, 11, 3, 11, 5, 11, 6, 15, 8, 3, 15, 3, 3, 5, 3, 5, 5, 10, 3, 15, 15, 5, 5, 5, 5, 5, 10, 5, 15, 3, 5, 15, 2, 15, 15, 2, 10, 3, 15, 15, 15, 5, 15, 15, 15, 15, 15, 15], [3, 5, 15, 4, 11, 3, 11, 5, 11, 6, 15, 8, 15, 4, 3, 3, 5, 5, 10, 3, 15, 5, 15, 5, 5, 3, 5, 5, 5, 10, 5, 15, 5, 15, 5, 4, 15, 15, 4, 10, 3, 15, 15, 15, 5, 15, 15, 15, 15, 15, 15], [14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 5, 14, 14, 14, 15, 15, 15, 3, 3, 3, 13, 5, 5, 5, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 5, 15, 15, 15, 15, 10, 15, 15, 5, 5, 10, 14, 15, 15, 15, 15, 5, 15, 5, 10, 15, 15, 15, 15, 10, 14, 14, 15, 15, 14, 14, 15, 15, 15, 14, 14, 5, 15, 5, 15, 14, 15, 15], [14, 15, 15, 14, 14, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 5, 3, 5, 13, 5, 5, 5, 13, 14, 14, 14, 15, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 15, 10, 15, 15, 3, 3, 10, 14, 14, 15, 15, 15, 15, 3, 15, 5, 10, 15, 15, 15, 15, 10, 14, 14, 3, 15, 3, 14, 15, 15, 15, 14, 14, 15, 15, 15, 14, 15, 15], [5, 14, 5, 14, 2, 14, 3, 5, 14, 14, 14, 1, 1, 13, 11, 3, 3, 3, 5, 3, 5, 5, 14, 14, 14, 3, 11, 5, 5, 5, 5, 5, 14, 14, 14, 5, 3, 5, 14, 13, 8, 6, 14, 13, 3, 14, 13, 5, 14, 14, 14], [3, 13, 11, 4, 3, 3, 5, 5, 14, 14, 14, 3, 5, 14, 14, 4, 3, 14, 14, 5, 14, 14, 0, 0, 11, 5, 5, 5, 3, 5, 5, 5, 14, 14, 14, 5, 4, 5, 14, 13, 8, 6, 14, 13, 3, 14, 13, 5, 14, 14, 14]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem rootCheck9 : root9.inspect (nodeTest targets flags 8 root8
    (fun i => hints9[i]?.getD []) (fun tag ws => cutMain tag 8 ws))=true := by decide +kernel
theorem rootSafe9 : knownSafe targets 9 root9 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 8 _ _ rootSafe8 _ _ (fun t w => cutMain_ok t _ w) rootCheck9
def root10 : Cache := (.node [15, 240, 3840, 4369, 8738, 8946, 17476, 34952, 61440] 4 (.node [15, 240, 512, 3840, 4369, 8738, 17476, 34952, 61440] 2 (.node [15, 64, 240, 3840, 4369, 8738, 17476, 34952, 61440] 1 (.node [15, 32, 240, 3840, 4369, 8738, 17476, 34952, 61440] 0 .leaf .leaf) .leaf) (.node [15, 240, 1024, 3840, 4369, 8738, 17476, 34952, 61440] 3 .leaf .leaf)) (.node [15, 240, 3840, 4369, 8738, 17476, 20292, 34952, 61440] 7 (.node [15, 240, 3840, 4369, 8738, 17476, 17652, 34952, 61440] 6 (.node [15, 240, 3840, 4369, 8738, 12066, 17476, 34952, 61440] 5 .leaf .leaf) .leaf) (.node [15, 240, 3840, 4369, 8738, 17476, 63624] 8 .leaf .leaf)))
set_option maxRecDepth 2400 in
def hints10 : Array (List Nat) := #[[14, 3, 14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 3, 15, 3, 3, 3, 14, 3, 3, 15, 3, 13, 15, 15, 3, 3, 3, 3, 3, 14, 14, 14, 15, 15, 15, 3, 3, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15], [14, 5, 5, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 5, 5, 5, 15, 5, 3, 5, 14, 5, 15, 5, 13, 15, 15, 3, 3, 3, 5, 5, 14, 14, 14, 15, 15, 15, 5, 5, 5, 5, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15], [14, 14, 5, 5, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 3, 5, 13, 15, 15, 3, 3, 5, 5, 14, 14, 14, 15, 5, 15, 5, 5, 5, 14, 5, 15, 5, 15, 15, 5, 3, 5, 5, 5, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15], [14, 14, 5, 14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 5, 13, 15, 15, 5, 5, 14, 14, 14, 15, 15, 5, 5, 5, 14, 5, 5, 15, 5, 15, 15, 5, 5, 5, 5, 5, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15], [14, 14, 15, 15, 14, 14, 14, 15, 14, 14, 3, 14, 14, 14, 14, 14, 15, 13, 15, 15, 15, 3, 3, 3, 3, 3, 14, 14, 14, 15, 15, 15, 15, 3, 3, 15, 3, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 15, 10, 14, 14, 15, 15, 15, 15, 3, 10, 10, 15, 14, 14, 3, 15, 15, 15, 3, 14, 15, 15, 15, 15, 14, 15, 15], [14, 14, 14, 15, 15, 14, 14, 14, 15, 14, 14, 14, 14, 14, 14, 14, 15, 13, 15, 15, 3, 3, 15, 3, 13, 13, 5, 14, 14, 14, 15, 15, 15, 15, 5, 3, 5, 5, 5, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 15, 15, 5, 10, 10, 15, 14, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15], [14, 14, 14, 15, 15, 14, 14, 14, 14, 14, 15, 14, 14, 14, 14, 14, 15, 13, 15, 15, 15, 3, 3, 3, 5, 5, 14, 14, 14, 15, 15, 15, 5, 5, 5, 15, 5, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 10, 15, 3, 10, 10, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 14, 15, 15, 15, 15, 14, 15, 15], [14, 14, 15, 15, 14, 14, 14, 14, 14, 15, 14, 14, 5, 14, 14, 14, 15, 13, 15, 15, 5, 5, 15, 5, 13, 13, 14, 14, 14, 15, 15, 15, 15, 5, 5, 5, 5, 5, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 5, 15, 15, 15, 15, 10, 15, 5, 10, 10, 14, 15, 15, 15, 14, 14, 15, 15, 15, 15, 14, 14, 5, 15, 15, 15, 5, 15, 14, 15, 15], [14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 13, 15, 15, 14, 15, 15, 14, 15, 15, 15, 15, 10, 15, 15]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem rootCheck10 : root10.inspect (nodeTest targets flags 9 root9
    (fun i => hints10[i]?.getD []) (fun tag ws => cutMain tag 9 ws))=true := by decide +kernel
theorem rootSafe10 : knownSafe targets 10 root10 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 9 _ _ rootSafe9 _ _ (fun t w => cutMain_ok t _ w) rootCheck10
def root11 : Cache := (.node [15, 240, 3840, 4369, 8738, 17476, 34952, 61440] 0 .leaf .leaf)
set_option maxRecDepth 2400 in
def hints11 : Array (List Nat) := #[[14, 14, 15, 15, 14, 14, 14, 14, 14, 14, 14, 15, 13, 15, 15, 14, 14, 14, 15, 15, 15, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 10, 14, 15, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem rootCheck11 : root11.inspect (nodeTest targets flags 10 root10
    (fun i => hints11[i]?.getD []) (fun tag ws => cutMain tag 10 ws))=true := by decide +kernel
theorem rootSafe11 : knownSafe targets 11 root11 :=
  certifiedNode targets flags valid_flags (nonconstantList _ (by decide +kernel)) 10 _ _ rootSafe10 _ _ (fun t w => cutMain_ok t _ w) rootCheck11
theorem rootReject {C : Circuit} {j : Nat} (hm : Monotone2 C) (hs : C.size ≤ 11)
    (hf : PEqualNP.Represents.Represents A C) (hc : PEqualNP.Represents.Represents (fun u v => !(A u v)) {C with output:=j}) : False := by
  obtain ⟨S,sub,liveC⟩ := joint_live C j hm hf hc
  let ws := inputs.filter (fun w => decide (w∈S))
  have he : ws.toFinset=S := by
    ext v; simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hv => ⟨List.mem_toFinset.mp (sub hv),hv⟩⟩
  have hnd : ws.Nodup := (by decide : inputs.Nodup).filter _
  have alive : live basicOps targets.toFinset 11 ws.toFinset := by
    rw [he]; simpa [targets,goals] using lift_live_budget liveC hs
  have tag := candidate_live targets flags valid_flags (nonconstantList _ (by decide +kernel)) 11 root11 rootSafe11 hnd alive
  have yes : inputs.sublists.any (candidate targets flags 11 root11)=true :=
    List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr List.filter_sublist,tag⟩
  have no : inputs.sublists.any (candidate targets flags 11 root11)=false := by decide +kernel
  exact Bool.noConfusion (yes.symm.trans no)
end PEqualNP.Outside.L_clb_162

theorem PEqualNP.Outside.L_clb_162 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (855 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((855 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  rintro ⟨C, hm, hs, _, j, _, hf, hc⟩
  exact PEqualNP.Outside.L_clb_162.rootReject hm hs hf hc
