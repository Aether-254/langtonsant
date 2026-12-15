import DelayedHighway

/-!
# Least pose onset versus least canonical phase

The word "physical" permits every positive period and arbitrary
drift. If a later tail also has a different translation period,
it holds already at the first physical onset by cancellation.
No hypothesis about the initial board is needed here.
-/
namespace LangtonsAnt.Onset

def Physical (s : State) (T : Nat) : Prop :=
  (∃ Q v, 0<Q ∧ HighwayFrom s T Q v) ∧
  ∀ t q, 0<q → ∀ v, HighwayFrom s t q v → T≤t

def Canonical (s : State) (U : Nat) : Prop :=
  (∃ v, StandardHighwayFrom s U v) ∧
  ∀ u v, StandardHighwayFrom s u v → U≤u

def Attained (T U : Nat) : Prop :=
  ∃ s : State, FiniteSupport s.board ∧ Physical s T ∧ Canonical s U

def Last (s : State) (i : Nat) : Prop :=
  ∀ k, i<k → (run s k).pos ≠ (run s i).pos

variable {s : State} {T U Q P : Nat} {v w : Point}

theorem copies (h : HighwayFrom s T Q v) (j : Nat) (hj : T≤j) (k : Nat) :
    (run s (j+k*Q)).pos=addPoint (run s j).pos (offset v k) ∧
    (run s (j+k*Q)).dir=(run s j).dir := by
  induction k with
  | zero => simp [offset]
  | succ k ih =>
    have hp := h (j+k*Q) (by omega)
    rw [Nat.succ_mul,← Nat.add_assoc,hp.1,hp.2,ih.1,ih.2,offset,← addPoint_assoc]
    exact ⟨rfl,rfl⟩

theorem cancel_field (p q v w : Point)
    (h : addPoint p v=addPoint (addPoint q v) w) : p=addPoint q w := by
  apply Prod.ext <;> simp only [addPoint,Prod.mk.injEq] at h ⊢ <;> omega

theorem cancel_tail (hq : 0<Q) (h : HighwayFrom s T Q v)
    (h' : HighwayFrom s U P w) : HighwayFrom s T P w := by
  intro j hj
  have hu : U≤U*Q := by simpa using Nat.mul_le_mul_left U (show 1≤Q by omega)
  obtain ⟨h₁,h₂⟩ := copies h j hj U
  obtain ⟨h₃,h₄⟩ := copies h (j+P) (by omega) U
  obtain ⟨hx,hd⟩ := h' (j+U*Q) (by omega)
  change (run s (j+U*Q+P)).pos=addPoint (run s (j+U*Q)).pos w at hx
  rw [Nat.add_right_comm,h₃,h₁] at hx
  rw [Nat.add_right_comm,h₄,h₂] at hd
  exact ⟨cancel_field _ _ _ _ hx,hd⟩

theorem canonical_here (hp : Physical s T) (h : StandardHighwayFrom s U v) :
    HighwayFrom s T 104 v := by
  obtain ⟨q,w,hq,hw⟩ := hp.1
  exact cancel_tail hq hw h.1

theorem gap (hp : Physical s T) (hc : Canonical s U) : T≤U ∧ U<T+104 := by
  obtain ⟨v,h⟩ := hc.1
  have h₁ := hp.2 U 104 (by decide) v h.1
  refine ⟨h₁,Nat.lt_of_not_ge ?_⟩
  intro he
  have hh := canonical_here hp h
  have h' : StandardHighwayFrom s (U-104) v := by
    refine ⟨fun j hj => hh j (by omega),?_⟩
    intro k
    rw [← hh.reads_periodic (n:=U-104+k) (by omega),show U-104+k+104=U+k by omega,h.2]
  have := hc.2 (U-104) v h'
  omega

theorem physical_earliest {t : Nat} (h : HighwayFrom s (t+1) P v) (hP : 0<P)
    (mismatch : (run s (t+P)).dir ≠ (run s t).dir) : Physical s (t+1) := by
  refine ⟨⟨P,v,hP,h⟩,?_⟩
  intro m q hq w hw
  apply Nat.le_of_not_gt
  intro hm
  exact mismatch ((cancel_tail hq hw h) t (by omega)).2

theorem canonical_earliest (hp : Physical s T) (h : StandardHighwayFrom s U v)
    (hu : U<T+104) : Canonical s U := by
  refine ⟨⟨v,h⟩,?_⟩
  intro u w hh
  apply Nat.le_of_not_gt
  intro he
  have ht := hp.2 u 104 (by decide) w hh.1
  let q := U-u
  have hq : 0<q := by unfold q;omega
  have hs : q<104 := by unfold q;omega
  apply highwaySeed_minimal_read_period q hq hs
  intro j
  rw [highwaySeed_exact_reads,highwaySeed_exact_reads,← standardColor_eq_certifiedColor,
    ← standardColor_eq_certifiedColor,← hh.2 (j+q),← h.2 j,
    show u+(j+q)=U+j by unfold q;omega]

end LangtonsAnt.Onset

/-!
# The last-visit obstruction at a first physical onset

The incoming edge already forces the old position to translate one
step before the tail begins, though not the old direction. If that
position is ever queried again, the two shifted boards have the same
bit there and that equality propagates backward under simultaneous
flips. This would recover the old direction too.
-/
namespace LangtonsAnt.Onset

variable {s : State} {t P : Nat} {v : Point}

theorem unmove (p q v : Point) (d : Direction)
    (h : move p d=addPoint (move q d) v) : p=addPoint q v := by
  cases d <;> apply Prod.ext <;> simp only [move,addPoint,Prod.mk.injEq] at h ⊢ <;> omega

theorem image (h : HighwayFrom s (t+1) P v) (j : Nat) (hj : t≤j) :
    (run s (j+P)).pos=addPoint (run s j).pos v := by
  by_cases h₀ : t+1≤j
  · exact (h j h₀).1
  · rw [show j=t by omega]
    obtain ⟨hp,hd⟩ := h (t+1) (Nat.le_refl _)
    rw [show t+1+P=t+P+1 by omega] at hp hd
    change move (run s (t+P)).pos (run s (t+P+1)).dir =
      addPoint (move (run s t).pos (run s (t+1)).dir) v at hp
    rw [hd] at hp
    exact unmove _ _ _ _ hp

theorem unflip (A B : Board) (p q v : Point)
    (he : flip A (addPoint q v) (addPoint p v)=flip B q p) :
    A (addPoint p v)=B p := by
  by_cases hp : p=q
  · subst q
    simpa only [flip_same,Bool.not_inj_iff] using he
  · have hn : addPoint p v ≠ addPoint q v := by
      intro h
      apply hp
      apply Prod.ext <;> simp only [addPoint,Prod.mk.injEq] at h ⊢ <;> omega
    rwa [flip_other _ hn,flip_other _ hp] at he

theorem prior_agreement (h : HighwayFrom s (t+1) P v) (p : Point)
    (k : Nat) (hk : t≤k)
    (he : (run s (k+P)).board (addPoint p v)=(run s k).board p) :
    (run s (t+P)).board (addPoint p v)=(run s t).board p := by
  induction k with
  | zero =>
    rw [show t=0 by omega]
    exact he
  | succ k ih =>
    by_cases h₀ : k+1=t
    · subst t;exact he
    · apply ih (by omega)
      rw [show k+1+P=k+P+1 by omega] at he
      change flip (run s (k+P)).board (run s (k+P)).pos (addPoint p v) =
        flip (run s k).board (run s k).pos p at he
      rw [image h k (by omega)] at he
      exact unflip _ _ _ _ _ he

theorem unturn (b : Bool) (d e : Direction) (h : turn b d=turn b e) : d=e := by
  cases b <;> cases d <;> cases e <;> simp [turn,Direction.left,Direction.right] at h ⊢

theorem prior_heading (h : HighwayFrom s (t+1) P v)
    (he : readColor s (t+P)=readColor s t) : HighwayFrom s t P v := by
  intro j hj
  refine ⟨image h j hj,?_⟩
  by_cases h₀ : t+1≤j
  · exact (h j h₀).2
  · rw [show j=t by omega]
    have hd := (h (t+1) (Nat.le_refl _)).2
    rw [show t+1+P=t+P+1 by omega] at hd
    change turn (readColor s (t+P)) (run s (t+P)).dir =
      turn (readColor s t) (run s t).dir at hd
    rw [he] at hd
    exact unturn _ _ _ hd

theorem last_actual (hp : Physical s (t+1)) (h : HighwayFrom s (t+1) P v)
    (hP : 0<P) : Last s t := by
  intro k hk he
  have hc := h.reads_periodic (n:=k) (by omega)
  unfold readColor at hc
  rw [image h k (by omega),he] at hc
  have ha := prior_agreement h _ k (by omega) hc
  have hr : readColor s (t+P)=readColor s t := by
    unfold readColor
    rw [image h t (Nat.le_refl _)]
    exact ha
  have := hp.2 t P hP v (prior_heading h hr)
  omega

theorem last_copy (hp : Physical s (t+1)) (h : HighwayFrom s (t+1) P v)
    (hP : 0<P) : Last s (t+P) := by
  intro k hk he
  let j := k-P
  have hj : t<j := by unfold j;omega
  apply last_actual hp h hP j hj
  rw [show k=j+P by unfold j;omega,image h j (by omega),image h t (Nat.le_refl _)] at he
  apply Prod.ext <;> simp only [addPoint,Prod.mk.injEq] at he ⊢ <;> omega

end LangtonsAnt.Onset

/-! # Transferring the last-visit obstruction to a standard phase -/
namespace LangtonsAnt.Onset

def guide : State := highwaySeed.toState

theorem guide_highway : HighwayFrom guide 0 104 (-2,-2) := highwaySeed_highway

theorem guide_reads (j : Nat) : readColor guide j = standardColor j := by
  simpa only [Nat.zero_add,guide] using highwaySeed_standard.2 j

theorem read_after (s : State) (t j : Nat) :
    readColor (run s t) j=readColor s (t+j) := by
  unfold readColor
  rw [run_add]

variable {s : State} {t U : Nat} {v : Point}

theorem path (hc : StandardHighwayFrom s U v) (j : Nat) :
    (run s (U+j)).pos=addPoint (run s U).pos
      (rotatePoint (run s U).dir (run guide j).pos) := by
  let p := (run s U).pos
  let d := (run s U).dir
  have hp : (run s U).pos=(pose d p guide).pos := by
    change p=addPoint p (rotatePoint d (0,0))
    rw [rotatePoint_zero,addPoint_zero]
  have hd : (run s U).dir=(pose d p guide).dir := (rotateDir_north d).symm
  have hr : ∀ k, readColor (run s U) k=readColor (pose d p guide) k := by
    intro k
    rw [read_after,hc.2,pose,translate_readColor,rotate_readColor,guide_reads]
  have he := (run_coupling hp hd hr j).1
  rw [← run_add,pose_run] at he
  exact he

theorem necessary (hp : Physical s (t+1)) (hc : Canonical s U) :
    Last guide (t+104-U) := by
  obtain ⟨v,h⟩ := hc.1
  have hw := canonical_here hp h
  have ht := gap hp hc
  have hm := last_copy hp hw (by decide)
  intro k hk he
  apply hm (U+k) (by omega)
  rw [path h k,he,← path h (t+104-U),show U+(t+104-U)=t+104 by omega]

end LangtonsAnt.Onset

/-! # A finite precursor at arbitrary distance from a one-bit splice -/
namespace LangtonsAnt.Onset

def opposite (d : Direction) := d.right.right

theorem opposite_ne (d : Direction) : d ≠ opposite d := by
  cases d <;> decide

theorem reverse_move (p : Point) (d : Direction) : move (move p (opposite d)) d=p := by
  cases d <;> apply Prod.ext <;> simp [move,opposite,Direction.right] <;> omega

theorem reverse_turn (b : Bool) (d : Direction) : turn (!b) (turn b d)=d := by
  cases d <;> cases b <;> rfl

def before (s : State) : State :=
  let p := move s.pos (opposite s.dir)
  ⟨flip s.board p,p,turn (s.board p) s.dir⟩

theorem undo (s : State) : step (before s)=s := by
  simp only [step,before,flip_twice,flip_same,reverse_turn,reverse_move]

theorem rewind (s : State) (hs : FiniteSupport s.board) (n : Nat) :
    ∃ r, FiniteSupport r.board ∧ run r n=s := by
  induction n with
  | zero => exact ⟨s,hs,rfl⟩
  | succ n ih =>
    obtain ⟨r,hr,he⟩ := ih
    refine ⟨before r,finiteSupport_flip hr _,?_⟩
    rw [show n+1=1+n by omega,run_add]
    change run (step (before r)) n=s
    rw [undo,he]

def kink (s : State) : State :=
  ⟨flip s.board s.pos,s.pos,opposite s.dir⟩

theorem same_turn (b : Bool) (d : Direction) : turn (!b) (opposite d)=turn b d := by
  cases d <;> cases b <;> rfl

theorem kink_step (s : State) : AgreesExcept s.pos (step (kink s)) (step s) := by
  refine ⟨?_,?_,?_⟩
  · simp only [step,kink,flip_same,same_turn]
  · simp only [step,kink,flip_same,same_turn]
  · intro q hq
    change flip (flip s.board s.pos) s.pos q=flip s.board s.pos q
    rw [flip_twice,flip_other _ hq]

variable {s : State} {i t : Nat}

theorem alignment (h : run s t=kink (run guide i)) (hl : Last guide i) (k : Nat) :
    AgreesExcept (run guide i).pos (run s (t+1+k)) (run guide (i+1+k)) := by
  rw [run_add s (t+1),run_add guide (i+1),run_succ,run_succ,h]
  apply (kink_step _).run
  intro j _
  change (run (run guide (i+1)) j).pos ≠ _
  rw [← run_add]
  exact hl _ (by omega)

theorem alignment_read (h : run s t=kink (run guide i)) (hl : Last guide i) (k : Nat) :
    readColor s (t+1+k)=readColor guide (i+1+k) := by
  have hh := alignment h hl k
  unfold readColor
  rw [hh.pos]
  exact hh.board _ (hl _ (by omega))

theorem join_pose (h : run s t=kink (run guide i)) (hl : Last guide i) :
    HighwayFrom s (t+1) 104 (-2,-2) := by
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  have a := alignment h hl k
  have b := alignment h hl (k+104)
  rw [Nat.add_assoc (t+1) k 104,b.pos,b.dir,a.pos,a.dir,← Nat.add_assoc (i+1) k 104]
  exact guide_highway _ (Nat.zero_le _)

theorem join_physical (h : run s t=kink (run guide i)) (hl : Last guide i) :
    Physical s (t+1) := by
  apply physical_earliest (join_pose h hl) (by decide)
  rw [show t+104=t+1+103 by omega,(alignment h hl 103).dir,
    show i+1+103=i+104 by omega,(guide_highway i (Nat.zero_le _)).2,h]
  exact opposite_ne _

end LangtonsAnt.Onset

/-!
# Exact symbolic classification of the two onset times

When T=0 any of the 104 initial phases works. When T>0,
the phase just before T must be a last visit of the standard guide.
Every such pair occurs for a finite board, via a one-bit kink and
rewinding; the necessary restriction works without finite support.
-/
namespace LangtonsAnt.Onset

theorem guide_next (j : Nat) : readColor guide (104+j)=standardColor j := by
  rw [Nat.add_comm,guide_highway.reads_periodic (Nat.zero_le _),guide_reads]

theorem realize_zero (U : Nat) (hu : U<104) : Attained 0 U := by
  let d := 104-U
  let s := run guide d
  have h : HighwayFrom s 0 104 (-2,-2) := by
    intro j _
    simpa only [s,← run_add,← Nat.add_assoc] using guide_highway (d+j) (Nat.zero_le _)
  have hp : Physical s 0 := ⟨⟨104,(-2,-2),by decide,h⟩,fun _ _ _ _ _ => Nat.zero_le _⟩
  refine ⟨s,finiteSupport_run _ highwaySeed_finite d,hp,
    canonical_earliest hp (v:=(-2,-2)) ⟨fun j _ => h j (Nat.zero_le _),?_⟩ (by omega)⟩
  intro j
  change readColor (run guide d) (U+j)=_
  rw [read_after,show d+(U+j)=104+j by unfold d;omega,guide_next]

theorem realize_positive (t U : Nat) (ht : t+1≤U) (hu : U<t+1+104)
    (hl : Last guide (t+104-U)) : Attained (t+1) U := by
  let i := t+104-U
  have hf : FiniteSupport (kink (run guide i)).board :=
    finiteSupport_flip (finiteSupport_run guide highwaySeed_finite i) _
  obtain ⟨s,hs,h⟩ := rewind _ hf t
  have hp := join_physical h hl
  refine ⟨s,hs,hp,canonical_earliest hp (v:=(-2,-2))
    ⟨fun j hj => join_pose h hl j (by omega),?_⟩ hu⟩
  intro j
  let k := U+j-(t+1)
  rw [show U+j=t+1+k by unfold k;omega,alignment_read h hl,
    show i+1+k=104+j by unfold k i;omega,guide_next]

def Permitted (T U : Nat) : Prop :=
  T≤U ∧ U<T+104 ∧ (T=0 ∨ Last guide (T+103-U))

theorem permitted {s : State} {T U : Nat} (hp : Physical s T) (hc : Canonical s U) :
    Permitted T U := by
  have hh := gap hp hc
  refine ⟨hh.1,hh.2,?_⟩
  cases T with
  | zero => exact Or.inl rfl
  | succ t =>
    right
    rw [show t+1+103=t+104 by omega]
    exact necessary hp hc

theorem attainable_iff (T U : Nat) : Attained T U ↔ Permitted T U := by
  constructor
  · rintro ⟨s,_,hp,hc⟩
    exact permitted hp hc
  · rintro ⟨ht,hu,hl⟩
    cases T with
    | zero => exact realize_zero U (by omega)
    | succ t =>
      apply realize_positive t U ht hu
      have hh := hl.resolve_left (by omega)
      rwa [show t+1+103=t+104 by omega] at hh

end LangtonsAnt.Onset
