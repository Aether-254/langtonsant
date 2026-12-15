import ChordReady

/-!
# All transverse ranges from one replay

The history to time t is recorded backwards and read only once. The
last entry of a track applies from t forever: every complete period
has exactly the same projections. The stored intervals include both
their extrema, with no extra width for the number of levels.
-/
namespace LangtonsAnt.Oblique.Chord

structure Band where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def Band.add (r : Band) (x : Int) : Band := ⟨min r.lo x,max r.hi x⟩

def Band.within (r : Band) (B : Int) (W : Nat) : Prop := B≤r.lo ∧ r.hi≤B+W

def Band.span (r : Band) : Nat := (r.hi-r.lo).toNat

theorem Band.add_iff {r : Band} {x B : Int} {W : Nat} :
    (r.add x).within B W ↔ (B≤x ∧ x≤B+W) ∧ r.within B W := by
  unfold add within
  simp only
  omega

theorem Band.span_iff {r : Band} {W : Nat} :
    r.span≤W ↔ ∃ B, r.within B W := by
  unfold span within
  constructor
  · intro h;exact ⟨r.lo,by omega⟩
  · rintro ⟨B,h⟩;omega

theorem Band.tight (r : Band) : r.within r.lo r.span := by
  unfold span within
  omega

inductive Track where
  | final (r : Band)
  | earlier (r : Band) (rest : Track)
  deriving Repr

def Track.get : Track → Nat → Band
  | .final r, _ => r
  | .earlier r _, 0 => r
  | .earlier _ c, i+1 => c.get i

def Track.push (c : Track) (x : Int) : Track :=
  .earlier ((c.get 0).add x) c

def record (a b : Nat) : Nat → FiniteState → List Int → FiniteState × List Int
  | 0,f,acc => (f,acc)
  | t+1,f,acc => record a b t f.step (linear a b f.pos :: acc)

def phase (a b : Nat) : Nat → FiniteState → Band
  | 0,f => ⟨linear a b f.pos,linear a b f.pos⟩
  | k+1,f => (phase a b k f.step).add (linear a b f.pos)

/-- Preperiod positions are retained only as scalar projections. -/
def trace (f : FiniteState) (a b t P : Nat) : Track :=
  let u := record a b t f []
  u.2.foldl Track.push (.final (phase a b (P-1) u.1))

variable {s : State} {f : FiniteState} {a b T t P k W : Nat} {m n B : Int}

private theorem shift (s : State) (i : Nat) : run (step s) i=run s (1+i) := by
  rw [run_add];rfl

private theorem phase_iff : (phase a b k f).within B W ↔
    ∀ i, i≤k → Inside a b W B (run f.toState i).pos := by
  induction k generalizing f with
  | zero =>
    simp only [phase,Nat.le_zero,forall_eq,run_zero]
    rfl
  | succ k ih =>
    rw [phase,Band.add_iff,ih,FiniteState.toState_step]
    constructor
    · rintro ⟨h,g⟩ (_|i) hi
      · exact h
      · rw [Nat.add_comm,←shift];exact g i (by omega)
    · intro h
      refine ⟨h 0 (by omega),fun i hi => ?_⟩
      rw [shift]
      exact h (1+i) (by omega)

private theorem trace_aux (a b t P : Nat) (f : FiniteState) (acc : List Int) :
    let u := record a b t f acc
    u.2.foldl Track.push (.final (phase a b (P-1) u.1)) =
      acc.foldl Track.push (trace f a b t P) := by
  induction t generalizing f acc with
  | zero => rfl
  | succ t ih =>
    have h := ih f.step (linear a b f.pos :: acc)
    have e := ih f.step [linear a b f.pos]
    simp only [List.foldl_cons,List.foldl_nil] at h e
    change _ = acc.foldl Track.push (trace f a b (t+1) P)
    dsimp only [record,trace] at h e ⊢
    rw [h,e]

theorem trace_succ (a b t P : Nat) (f : FiniteState) :
    trace f a b (t+1) P=(trace f.step a b t P).push (linear a b f.pos) := by
  exact trace_aux a b t P f.step [linear a b f.pos]

private theorem back_to_zero (hp : 0<P) (hh : HighwayFrom s 0 P (m,n))
    (hz : linear a b (m,n)=0) :
    Tube s T a b B W ↔ ∀ i, i≤P-1 → Inside a b W B (run s i).pos := by
  constructor
  · intro h i _
    have hh' : HighwayFrom s i P (m,n) := fun j _ => hh j (Nat.zero_le _)
    have h₀ := Nat.le_mul_of_pos_left T hp
    have e := h (i+P*T) (by omega)
    rw [linear_blocks hh',hz,Int.mul_zero,Int.add_zero] at e
    exact e
  · intro h i _
    obtain ⟨j,hj,he⟩ := projected hp hh hz (Nat.zero_le i)
    rw [he,Nat.zero_add]
    exact h j (by omega)

private theorem pull (hh : HighwayFrom f.toState (t+1) P (m,n)) :
    HighwayFrom f.step.toState t P (m,n) := by
  rw [FiniteState.toState_step]
  intro i hi
  rw [shift,shift,←Nat.add_assoc]
  exact hh (1+i) (by omega)

private theorem pull_succ :
    Tube f.toState (T+1) a b B W ↔ Tube f.step.toState T a b B W := by
  rw [FiniteState.toState_step]
  constructor
  · intro h i hi;rw [shift];exact h (1+i) (by omega)
  · intro h i hi
    have e := h (i-1) (by omega)
    rw [shift,show 1+(i-1)=i by omega] at e
    exact e

private theorem pull_zero :
    Tube f.toState 0 a b B W ↔
      Inside a b W B f.pos ∧ Tube f.step.toState 0 a b B W := by
  rw [FiniteState.toState_step]
  constructor
  · intro h
    refine ⟨h 0 (by omega),fun i _ => ?_⟩
    rw [shift]
    exact h (1+i) (by omega)
  · rintro ⟨h,g⟩ (_|i) _
    · exact h
    · rw [Nat.add_comm,←shift]
      exact g i (by omega)

/-- For every starting time, every intercept and every integer width. -/
theorem trace_iff (hp : 0<P) (hh : HighwayFrom f.toState t P (m,n))
    (hz : linear a b (m,n)=0) :
    Tube f.toState T a b B W ↔ ((trace f a b t P).get T).within B W := by
  induction t generalizing T f with
  | zero =>
    rw [back_to_zero hp hh hz,←phase_iff]
    rfl
  | succ t ih =>
    rw [trace_succ]
    cases T with
    | zero =>
      rw [pull_zero,ih (pull hh)]
      exact Band.add_iff.symm
    | succ T =>
      rw [pull_succ,ih (pull hh)]
      rfl

theorem trace_span (hp : 0<P) (hh : HighwayFrom f.toState t P (m,n))
    (hz : linear a b (m,n)=0) :
    (∃ B, Tube f.toState T a b B W) ↔ ((trace f a b t P).get T).span≤W := by
  rw [Band.span_iff]
  exact exists_congr fun _ => trace_iff hp hh hz

theorem trace_stable (h : t≤T) (f : FiniteState) (a b P : Nat) :
    (trace f a b t P).get T = (trace f a b t P).get t := by
  induction t generalizing T f with
  | zero => rfl
  | succ t ih =>
    obtain _|T := T
    · omega
    rw [trace_succ]
    exact ih (by omega) _

#print axioms trace_iff
#print axioms trace_span
#print axioms trace_stable
end LangtonsAnt.Oblique.Chord
