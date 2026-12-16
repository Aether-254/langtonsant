import ActiveMirror

/-!
# Why all 22 ray classes of the standard strip occur

Use the archived list of first-visit phases and its kernel-checked
interpretation. Two such phases in the same longitudinal class
would give two first visits to the same site in sufficiently late
blocks. Injection between equal finite sizes gives surjectivity.
-/
namespace LangtonsAnt.Bilateral.Active.Corridor
open Trim Debit Focus Compact Sparse Exception Onset Onset.Cost Mirror

variable {s r u : State} {p q v w : Point} {d : Direction}
  {a b i j n k t m R N K P Q : Nat}

def residue (p : Point) := (2*(trailCross p+2)+p.1%2).toNat

theorem inside (hp : TrailStrip p) : residue p<22 := by
  unfold residue
  unfold TrailStrip at hp
  omega

theorem parts (hp : TrailStrip p) (hq : TrailStrip q) (he : residue p=residue q) :
    trailCross p=trailCross q ∧ p.1%2=q.1%2 := by
  unfold residue at he
  unfold TrailStrip at hp hq
  omega

theorem valid (hi : i ∈ freshPhases) : i<104 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show freshPhases.all (fun j => decide (j<104))=true by decide) i hi)

theorem strip (hi : i<104) : TrailStrip (cyclePos i) := by
  rw [← seed_cycle_pos i hi]
  exact trail_seed_run_strip i

theorem different (hi : i ∈ freshPhases) (hj : j ∈ freshPhases)
    (he : residue (cyclePos i)=residue (cyclePos j)) : i=j := by
  have hi' := valid hi
  have hj' := valid hj
  obtain ⟨ha,hb⟩ := parts (strip hi') (strip hj') he
  let b := ((cyclePos i).1-(cyclePos j).1).toNat/2+2
  let c := ((cyclePos j).1-(cyclePos i).1).toNat/2+2
  have hp : (run highwaySeed.toState (104*b+i)).pos =
      (run highwaySeed.toState (104*c+j)).pos := by
    rw [seed_pos_decomp b i hi',seed_pos_decomp c j hj']
    unfold trailCross at ha
    unfold b c
    apply Prod.ext <;> simp only <;> omega
  have h₀ := (seed_firstVisit_iff (show 2≤b by unfold b;omega) hi').mpr hi
  have h₁ := (seed_firstVisit_iff (show 2≤c by unfold c;omega) hj').mpr hj
  have h₂ : ¬104*b+i<104*c+j := fun h => h₁ _ h hp
  have h₃ : ¬104*c+j<104*b+i := fun h => h₀ _ h hp.symm
  omega

theorem fills (hp : TrailStrip p) : ∃ i, i ∈ freshPhases ∧ residue (cyclePos i)=residue p := by
  let l := freshPhases.map (fun j => residue (cyclePos j))
  have hd : l.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show freshPhases.Nodup by decide)
    intro i j hi hj hn he
    exact hn (different hi hj he)
  have hm : residue p ∈ l := by
    apply Classical.byContradiction
    intro he
    have hs : residue p::l ⊆ List.range 22 := by
      intro m h
      apply List.mem_range.mpr
      rcases List.mem_cons.mp h with rfl|hg
      · exact inside hp
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
        exact inside (strip (valid hj))
    have h := (List.nodup_cons.mpr ⟨he,hd⟩).length_le_of_subset hs
    rw [List.length_cons,List.length_range] at h
    have hl : l.length=22 := by unfold l;rw [List.length_map,freshPhases_length]
    omega
  exact List.mem_map.mp hm

end LangtonsAnt.Bilateral.Active.Corridor

/-!
# Exact eventual footprint above the protected cut

The existing archived prefix check also checked its packing box
at every queried site. Extract this fact symbolically, without
executing any new trajectory or adding a new finite catalogue.
-/
namespace LangtonsAnt.Bilateral.Active.Corridor
open Trim Debit Focus Compact Sparse Exception Onset Onset.Cost Mirror

variable {s r u : State} {p q v w : Point} {d : Direction}
  {a b i j n k t m R N K P Q : Nat}

def Lane (p : Point) := 68≤trailCross p ∧ trailCross p≤78

def Clean (u : State) := ∀ p, 0<weight p → Lane p → u.board p=false

theorem boxed {guard : Point → Bool} {cut : Int} {target : FiniteState}
    {n : Nat} {s : PackedState} (h : checkTrailPrefix guard cut target n s=true) :
    ∀ j, j<n → InBox (run s.toState j).pos := by
  induction n generalizing s with
  | zero => intro j hj;omega
  | succ n ih =>
    simp only [checkTrailPrefix,Bool.and_eq_true,decide_eq_true_eq] at h
    have hh := ih h.2
    rw [PackedState.toState_step _ h.1.1] at hh
    intro j hj
    cases j with
    | zero => exact h.1.1
    | succ j =>
      have he : run (step s.toState) j=run s.toState (j+1) := by
        change run (run s.toState 1) j=_
        rw [← run_add,Nat.add_comm 1 j]
      rw [← he]
      exact hh _ (by omega)

theorem prefix_weight (hj : j<trailDelay) : weight (run trailStart j).pos≤104 := by
  have hb := boxed trail_prefix_check
  rw [trailPackedInput_toState] at hb
  have hh : InBox (run (trailFrame trailStart) j).pos := hb j hj
  rw [trailFrame_run] at hh
  have he := trailUnframe_pos (run trailStart j)
  rw [← he]
  simp only [InBox,weight,trailUnframePoint,subPoint,rotatePoint] at hh ⊢
  omega

theorem safe (hk : 26≤k) (hj : j<trailDelay+104*(k-2)) :
    weight (run (ref k) j).pos≤0 := by
  by_cases he : j<trailDelay
  · have hh := prefix_weight he
    rw [location,weight_addPoint,southwest_offset]
    simp only [weight] at hh ⊢
    omega
  · obtain ⟨b,i,hi,rfl⟩ : ∃ b i, i<104 ∧ j=trailDelay+(104*b+i) :=
      ⟨(j-trailDelay)/104,(j-trailDelay)%104,by omega,by omega⟩
    apply early_tail _ _ _ hi
    omega

theorem deep_clear : Clear 26 :=
  fun _ hk _ hj => safe hk (by omega)

theorem lower (hk : 26≤k) (hc : FirstContact (old u) (ref k) t) :
    trailDelay+104*(k-2)≤t := by
  have hp := ((old_iff _ _).mp hc.1).1
  exact Nat.le_of_not_gt (fun ht => (Int.not_lt.mpr (safe hk ht)) hp)

theorem reaches (hk : 2≤k) (hp : 0<weight p) (hl : Lane p) :
    ∃ j, (run (ref k) (trailDelay+j)).pos=p := by
  let q : Point := (39-p.1,-37-p.2)
  have hs : TrailStrip q := by
    simp only [Lane,TrailStrip,q,trailCross] at hl ⊢
    omega
  obtain ⟨i,hi,he⟩ := fills hs
  have hi' := valid hi
  obtain ⟨hd,hb⟩ := parts (strip hi') hs he
  have hw := cycle_weight_check ⟨i,hi'⟩
  let l := ((k : Int)+((cyclePos i).1-q.1)/2).toNat
  refine ⟨104*l+i,?_⟩
  rw [location,trail_tail_pos,seed_pos_decomp l i hi',southwest_offset]
  simp only [l,q,weight,trailCross,addPoint] at hd hb hw hp ⊢
  apply Prod.ext <;> simp only <;> omega

theorem full (hk : 26≤k) (hp : 0<weight p) :
    Scanned (ref k) p ↔ Lane p := by
  constructor
  · rintro ⟨j,rfl⟩
    have he : trailDelay≤j := Nat.le_of_not_gt (fun hj =>
      (Int.not_lt.mpr (safe hk (by omega : j<trailDelay+104*(k-2)))) hp)
    obtain ⟨i,rfl⟩ : ∃ i, j=trailDelay+i := ⟨j-trailDelay,by omega⟩
    exact Mirror.returns k i
  · intro hl
    obtain ⟨j,he⟩ := reaches (by omega : 2≤k) hp hl
    exact ⟨_,he⟩

end LangtonsAnt.Bilateral.Active.Corridor

/-!
# Periodicity cannot begin too early before a known first mismatch

These arguments apply to arbitrary tapes of two states. The two
full suffix periods are essential. Agreement with a finite stretch
alone is not used as a periodicity premise.
-/
namespace LangtonsAnt.Bilateral.Active.Corridor
open Trim Debit Focus Compact Sparse Exception Onset Onset.Cost Mirror

variable {s r u : State} {p q v w : Point} {d : Direction}
  {a b i j n k t m R N K P Q : Nat}
open Oblique.Clock

theorem four (h : Break s u t) (hs : Reads s a Q) (hu : Reads u b P)
    (hq : 0<Q) (hp : 0<P) : t<max a b+P+Q := by
  apply Nat.lt_of_not_ge
  intro he
  let j := t-(P+Q)
  have h₀ : max a b≤j := by unfold j;omega
  have ht : j+P+Q=t := by unfold j;omega
  have hh : readColor s t=readColor u t := calc
    _ = readColor s (j+P) := by rw [← ht,hs (j+P) (by omega)]
    _ = readColor u (j+P) := h.reads _ (by omega)
    _ = readColor u j := hu j (by omega)
    _ = readColor s j := (h.reads j (by omega)).symm
    _ = readColor s (j+Q) := (hs j (by omega)).symm
    _ = readColor u (j+Q) := h.reads _ (by omega)
    _ = readColor u t := by
      have ht' : j+Q+P=t := by omega
      rw [← ht',hu (j+Q) (by omega)]
  rw [h.white,h.black] at hh
  contradiction

theorem same (h : Break s u t) (hs : Reads s a P) (hu : Reads u b P)
    (hp : 0<P) : t<max a b+P := by
  apply Nat.lt_of_not_ge
  intro he
  have hs' := hs (t-P) (by omega)
  have hu' := hu (t-P) (by omega)
  have hj : t-P+P=t := by omega
  rw [hj,h.white,h.reads _ (show t-P<t by omega)] at hs'
  rw [hj,h.black,← hs'] at hu'
  contradiction

theorem missed (hk : 26≤k) (h : Clean u) (j : Nat) :
    old u (run (ref k) j).pos=false := by
  by_cases hp : 0<weight (run (ref k) j).pos
  · rw [old,ite_eq_left hp]
    exact h _ hp ((full hk hp).mp ⟨j,rfl⟩)
  · exact cold _ (by omega)

theorem seen (hk : 26≤k) (h : ¬Clean u) : ∃ t, FirstContact (old u) (ref k) t := by
  rcases firstContact_or_never (old u) (ref k) with he|he
  · exact he
  apply False.elim
  apply h
  intro p hp hl
  obtain ⟨j,hj⟩ := (full hk hp).mpr hl
  have hh := he j
  rwa [hj,old,ite_eq_left hp] at hh

theorem delay (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k)
    (h : ¬Clean u) (hp : 0<P) (hh : HighwayFrom (flip49 u k) b P v) :
    trailDelay+104*(k-2)<max trailDelay b+P+104 := by
  obtain ⟨t,ht⟩ := seen hk h
  have hr : Reads (ref k) trailDelay 104 := reads_iff.mpr ⟨_,(Mirror.standard k).1⟩
  have hu : Reads (flip49 u k) b P := reads_iff.mpr ⟨v,hh⟩
  exact Nat.lt_of_le_of_lt (lower hk ht) (four (capture ha ht) hr hu (by decide) hp)

theorem delay104 (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k)
    (h : ¬Clean u) (hh : HighwayFrom (flip49 u k) b 104 v) :
    trailDelay+104*(k-3)<b := by
  obtain ⟨t,ht⟩ := seen hk h
  have hr : Reads (ref k) trailDelay 104 := reads_iff.mpr ⟨_,(Mirror.standard k).1⟩
  have hu : Reads (flip49 u k) b 104 := reads_iff.mpr ⟨v,hh⟩
  have he := same (capture ha ht) hr hu (by decide)
  have hl := lower hk ht
  omega

end LangtonsAnt.Bilateral.Active.Corridor

/-!
# The precise bounded-recovery criterion
-/
namespace LangtonsAnt.Bilateral.Active.Corridor
open Trim Debit Focus Compact Sparse Exception Onset Onset.Cost Mirror

variable {s r u : State} {p q v w : Point} {d : Direction}
  {a b i j n k t m R N K P Q : Nat}

theorem exact_path (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k) :
    Path (ref k) (flip49 u k) ↔ Clean u := by
  constructor
  · intro hp
    apply Classical.byContradiction
    intro he
    obtain ⟨t,ht⟩ := seen hk he
    have hc := capture ha ht
    have hh := hp.read t
    rw [hc.white,hc.black] at hh
    contradiction
  · intro he
    rw [loaded ha k]
    intro n
    have hh := perturb_avoids_forever (missed hk he) n
    exact ⟨hh.1.symm,hh.2.1.symm⟩

theorem exact_recovery (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k) :
    StandardHighwayFrom (flip49 u k) trailDelay (2,2) ↔ Clean u := by
  constructor
  · intro hh
    apply Classical.byContradiction
    intro he
    have := delay104 ha hk he hh.1
    omega
  · intro he
    exact (((exact_path ha hk).mpr he).standard _ _).mp (Mirror.standard k)

theorem clock (ha : AgreesBelow 0 u highwaySeed.toState) (hk : 26≤k) :
    (∃ v, HighwayFrom (flip49 u k) trailDelay 104 v) ↔ Clean u := by
  constructor
  · rintro ⟨v,hh⟩
    apply Classical.byContradiction
    intro he
    have := delay104 ha hk he hh
    omega
  · intro he
    exact ⟨_,((exact_recovery ha hk).mpr he).1⟩

def Bounded (u : State) := ∃ L, ∀ B, ∃ k b P v, B≤k ∧ 0<P ∧ b+P≤L ∧
  HighwayFrom (flip49 u k) b P v

theorem uniform (ha : AgreesBelow 0 u highwaySeed.toState) :
    Bounded u ↔ Clean u := by
  constructor
  · rintro ⟨L,hL⟩
    apply Classical.byContradiction
    intro he
    obtain ⟨k,b,P,v,hk,hp,hb,hh⟩ := hL (L+26)
    have hd := delay ha (by omega : 26≤k) he hp hh
    omega
  · intro he
    refine ⟨trailDelay+104,?_⟩
    intro B
    obtain ⟨v,hv⟩ := (clock ha (k:=B+26) (by omega)).mpr he
    exact ⟨B+26,trailDelay,104,v,by omega,by decide,Nat.le_refl _,hv⟩

end LangtonsAnt.Bilateral.Active.Corridor
