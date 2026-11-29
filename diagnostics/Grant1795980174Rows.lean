import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_7870.Rows
abbrev V := Fin 13
abbrev W := Fin 26
abbrev pt (p : V) : W := Fin.castAdd 13 p
abbrev ln (l : V) : W := Fin.natAdd 13 l
def offs : Finset V := {0,1,3,9}
def Inc (p l : V) : Prop := ∃ a ∈ offs, p = l+a
instance (p l : V) : Decidable (Inc p l) := by unfold Inc; infer_instance
def Avoid (S : Finset V) (l : V) := ∀ p ∈ S, ¬ Inc p l
instance (S : Finset V) (l : V) : Decidable (Avoid S l) := by unfold Avoid; infer_instance
def Closed (S : Finset V) := ∀ p ∉ S, ∃ l, Avoid S l ∧ Inc p l
def frame (S : Finset V) (i : W) : Bool :=
  decide ((∃ p ∈ S, i=pt p) ∨ ∃ l, i=ln l ∧ Avoid S l)
def pos (p l : V) (i : W) : Bool := decide (i=pt p ∨ i=ln l)
theorem parts : ∀ i : W, (∃ p, i=pt p) ∨ ∃ l, i=ln l := by decide
theorem disj : ∀ p l : V, pt p ≠ ln l := by decide
theorem pp : ∀ p q : V, pt p=pt q → p=q := by decide
theorem ll : ∀ p q : V, ln p=ln q → p=q := by decide

theorem frame_pt (S : Finset V) (p : V) : frame S (pt p)=true ↔ p∈S := by
  simp only [frame,decide_eq_true_eq]
  constructor
  · rintro (⟨q,hq,e⟩|⟨l,e,_⟩)
    · exact (pp _ _ e) ▸ hq
    · exact (disj _ _ e).elim
  · exact fun h => Or.inl ⟨p,h,rfl⟩
theorem frame_ln (S : Finset V) (l : V) : frame S (ln l)=true ↔ Avoid S l := by
  simp only [frame,decide_eq_true_eq]
  constructor
  · rintro (⟨p,_,e⟩|⟨k,e,h⟩)
    · exact (disj _ _ e.symm).elim
    · exact (ll _ _ e) ▸ h
  · exact fun h => Or.inr ⟨l,rfl,h⟩

def Kind (u : Finset V) := Closed u ∧ ((∃ l, ∀ x∈u, Inc x l) ∨ ∃ p, ∀ l, Avoid u l → Inc p l)
instance (u : Finset V) : Decidable (Kind u) := by unfold Kind Closed; infer_instance
def points (q : ℕ) : Finset V := Finset.univ.filter fun p => q.testBit p.val
def pack (A : Finset V) : ℕ := ∑ p∈A, 2^p.val
def pool : Finset ℕ := ([0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 16, 17, 18, 20, 22, 24, 32, 33, 34, 36, 40, 44, 48, 49, 64, 65, 66, 68, 72, 80, 88, 96, 98, 128, 129, 130, 132, 136, 144, 145, 160, 161, 176, 192, 196, 207, 256, 257, 258, 260, 261, 264, 272, 288, 290, 320, 322, 349, 352, 384, 392, 414, 467, 512, 513, 514, 515, 516, 520, 521, 522, 528, 544, 576, 580, 629, 640, 644, 698, 704, 768, 784, 828, 873, 934, 1024, 1025, 1026, 1028, 1030, 1032, 1040, 1042, 1044, 1056, 1088, 1089, 1133, 1152, 1160, 1191, 1258, 1280, 1288, 1337, 1396, 1408, 1536, 1565, 1568, 1656, 1746, 1829, 1868, 1873, 1917, 1923, 2048, 2049, 2050, 2052, 2056, 2060, 2064, 2080, 2084, 2088, 2112, 2113, 2135, 2176, 2178, 2205, 2266, 2304, 2320, 2331, 2382, 2439, 2505, 2516, 2527, 2560, 2576, 2599, 2674, 2792, 2816, 2977, 3072, 3073, 3130, 3136, 3312, 3363, 3492, 3658, 3717, 3736, 3746, 3834, 3846, 4007, 4096, 4097, 4098, 4100, 4101, 4104, 4112, 4120, 4128, 4160, 4168, 4176, 4199, 4224, 4226, 4270, 4329, 4352, 4353, 4356, 4410, 4532, 4608, 4640, 4662, 4691, 4764, 4878, 5010, 5032, 5054, 5057, 5120, 5152, 5163, 5198, 5261, 5315, 5348, 5359, 5395, 5584, 5632, 5777, 5954, 6099, 6144, 6146, 6195, 6260, 6272, 6441, 6624, 6677, 6726, 6753, 6775, 6793, 6984, 7145, 7193, 7316, 7434, 7472, 7483, 7492, 7668, 7692, 7837, 8014, 8191] : List ℕ).toFinset

set_option maxRecDepth 16000 in
theorem card_pool : pool.card=236 := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem encode_pool : ∀ q ∈ pool, pack (points q)=q := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal0 : ∀ q ∈ ([0, 1, 2, 3, 4, 5, 6, 8] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal1 : ∀ q ∈ ([9, 10, 11, 12, 16, 17, 18, 20] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal2 : ∀ q ∈ ([22, 24, 32, 33, 34, 36, 40, 44] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal3 : ∀ q ∈ ([48, 49, 64, 65, 66, 68, 72, 80] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal4 : ∀ q ∈ ([88, 96, 98, 128, 129, 130, 132, 136] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal5 : ∀ q ∈ ([144, 145, 160, 161, 176, 192, 196, 207] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal6 : ∀ q ∈ ([256, 257, 258, 260, 261, 264, 272, 288] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal7 : ∀ q ∈ ([290, 320, 322, 349, 352, 384, 392, 414] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal8 : ∀ q ∈ ([467, 512, 513, 514, 515, 516, 520, 521] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal9 : ∀ q ∈ ([522, 528, 544, 576, 580, 629, 640, 644] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal10 : ∀ q ∈ ([698, 704, 768, 784, 828, 873, 934, 1024] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal11 : ∀ q ∈ ([1025, 1026, 1028, 1030, 1032, 1040, 1042, 1044] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal12 : ∀ q ∈ ([1056, 1088, 1089, 1133, 1152, 1160, 1191, 1258] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal13 : ∀ q ∈ ([1280, 1288, 1337, 1396, 1408, 1536, 1565, 1568] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal14 : ∀ q ∈ ([1656, 1746, 1829, 1868, 1873, 1917, 1923, 2048] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal15 : ∀ q ∈ ([2049, 2050, 2052, 2056, 2060, 2064, 2080, 2084] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal16 : ∀ q ∈ ([2088, 2112, 2113, 2135, 2176, 2178, 2205, 2266] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal17 : ∀ q ∈ ([2304, 2320, 2331, 2382, 2439, 2505, 2516, 2527] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal18 : ∀ q ∈ ([2560, 2576, 2599, 2674, 2792, 2816, 2977, 3072] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal19 : ∀ q ∈ ([3073, 3130, 3136, 3312, 3363, 3492, 3658, 3717] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal20 : ∀ q ∈ ([3736, 3746, 3834, 3846, 4007, 4096, 4097, 4098] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal21 : ∀ q ∈ ([4100, 4101, 4104, 4112, 4120, 4128, 4160, 4168] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal22 : ∀ q ∈ ([4176, 4199, 4224, 4226, 4270, 4329, 4352, 4353] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal23 : ∀ q ∈ ([4356, 4410, 4532, 4608, 4640, 4662, 4691, 4764] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal24 : ∀ q ∈ ([4878, 5010, 5032, 5054, 5057, 5120, 5152, 5163] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal25 : ∀ q ∈ ([5198, 5261, 5315, 5348, 5359, 5395, 5584, 5632] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal26 : ∀ q ∈ ([5777, 5954, 6099, 6144, 6146, 6195, 6260, 6272] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal27 : ∀ q ∈ ([6441, 6624, 6677, 6726, 6753, 6775, 6793, 6984] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal28 : ∀ q ∈ ([7145, 7193, 7316, 7434, 7472, 7483, 7492, 7668] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal29 : ∀ q ∈ ([7692, 7837, 8014, 8191] : List ℕ).toFinset, Kind (points q) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem legal_pool : ∀ q ∈ pool, Kind (points q) := by
  intro q h
  have tab : pool = ([0, 1, 2, 3, 4, 5, 6, 8] : List ℕ).toFinset ∪ ([9, 10, 11, 12, 16, 17, 18, 20] : List ℕ).toFinset ∪ ([22, 24, 32, 33, 34, 36, 40, 44] : List ℕ).toFinset ∪ ([48, 49, 64, 65, 66, 68, 72, 80] : List ℕ).toFinset ∪ ([88, 96, 98, 128, 129, 130, 132, 136] : List ℕ).toFinset ∪ ([144, 145, 160, 161, 176, 192, 196, 207] : List ℕ).toFinset ∪ ([256, 257, 258, 260, 261, 264, 272, 288] : List ℕ).toFinset ∪ ([290, 320, 322, 349, 352, 384, 392, 414] : List ℕ).toFinset ∪ ([467, 512, 513, 514, 515, 516, 520, 521] : List ℕ).toFinset ∪ ([522, 528, 544, 576, 580, 629, 640, 644] : List ℕ).toFinset ∪ ([698, 704, 768, 784, 828, 873, 934, 1024] : List ℕ).toFinset ∪ ([1025, 1026, 1028, 1030, 1032, 1040, 1042, 1044] : List ℕ).toFinset ∪ ([1056, 1088, 1089, 1133, 1152, 1160, 1191, 1258] : List ℕ).toFinset ∪ ([1280, 1288, 1337, 1396, 1408, 1536, 1565, 1568] : List ℕ).toFinset ∪ ([1656, 1746, 1829, 1868, 1873, 1917, 1923, 2048] : List ℕ).toFinset ∪ ([2049, 2050, 2052, 2056, 2060, 2064, 2080, 2084] : List ℕ).toFinset ∪ ([2088, 2112, 2113, 2135, 2176, 2178, 2205, 2266] : List ℕ).toFinset ∪ ([2304, 2320, 2331, 2382, 2439, 2505, 2516, 2527] : List ℕ).toFinset ∪ ([2560, 2576, 2599, 2674, 2792, 2816, 2977, 3072] : List ℕ).toFinset ∪ ([3073, 3130, 3136, 3312, 3363, 3492, 3658, 3717] : List ℕ).toFinset ∪ ([3736, 3746, 3834, 3846, 4007, 4096, 4097, 4098] : List ℕ).toFinset ∪ ([4100, 4101, 4104, 4112, 4120, 4128, 4160, 4168] : List ℕ).toFinset ∪ ([4176, 4199, 4224, 4226, 4270, 4329, 4352, 4353] : List ℕ).toFinset ∪ ([4356, 4410, 4532, 4608, 4640, 4662, 4691, 4764] : List ℕ).toFinset ∪ ([4878, 5010, 5032, 5054, 5057, 5120, 5152, 5163] : List ℕ).toFinset ∪ ([5198, 5261, 5315, 5348, 5359, 5395, 5584, 5632] : List ℕ).toFinset ∪ ([5777, 5954, 6099, 6144, 6146, 6195, 6260, 6272] : List ℕ).toFinset ∪ ([6441, 6624, 6677, 6726, 6753, 6775, 6793, 6984] : List ℕ).toFinset ∪ ([7145, 7193, 7316, 7434, 7472, 7483, 7492, 7668] : List ℕ).toFinset ∪ ([7692, 7837, 8014, 8191] : List ℕ).toFinset := by decide +kernel
  rw [tab] at h
  simp only [Finset.mem_union] at h
  rcases h with h|hfinal
  case inr => exact legal29 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal28 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal27 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal26 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal25 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal24 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal23 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal22 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal21 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal20 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal19 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal18 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal17 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal16 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal15 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal14 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal13 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal12 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal11 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal10 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal9 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal8 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal7 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal6 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal5 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal4 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal3 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal2 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal1 _ hfinal
  exact legal0 _ h

theorem cross (A B : Finset V) (h : A ≠ B) (ca : Closed A) (cb : Closed B) :
    ∃ p l, Inc p l ∧ ∀ i : W, pos p l i=true → (frame A i || frame B i)=true := by
  have step (S T : Finset V) (hs : ¬ S ⊆ T) (ct : Closed T) :
      ∃ p l, Inc p l ∧ ∀ i : W, pos p l i=true → (frame S i || frame T i)=true := by
    obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hs
    obtain ⟨l,hl,inc⟩ := ct p hp'
    refine ⟨p,l,inc,?_⟩
    intro i hi
    rcases (of_decide_eq_true hi : i=pt p ∨ i=ln l) with rfl|rfl
    · simp [(frame_pt S p).mpr hp]
    · simp [(frame_ln T l).mpr hl]
  by_cases sub : A ⊆ B
  · obtain ⟨p,l,inc,hh⟩ := step B A (fun ba => h (Finset.Subset.antisymm sub ba)) ca
    exact ⟨p,l,inc,fun i hi => by simpa [Bool.or_comm] using hh i hi⟩
  · exact step A B sub cb

end PEqualNP.Outside.L_meta_7870.Rows
