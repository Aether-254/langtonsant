import SnowTerminal

/-!
# The observed prefix in a self-avoiding extension

Strengthen the physical paint-and-push construction to remember
every preceding query position and read color, as required for a
reversed traversal. All times in a prefix are strict at the right end.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin
open Ink Survey

def site (s : Trace) (i : Nat) := (run s.seed.toState i).pos
def dir (s : Trace) (i : Nat) := (run s.seed.toState i).dir
def bit (s : Trace) (i : Nat) := readColor s.seed.toState i
def atSite (s : Trace) (i : Nat) (p : Point) (c : Bool) := site s i=p ∧ bit s i=c
def Preserves (s t : Trace) (n : Nat) := ∀ i, i<n → atSite t i (site s i) (bit s i)

variable {s t w : Trace} {i j n m : Nat} {p : Point} {c : Bool}

theorem Preserves.copy (h : Preserves s t n) (hi : i<n) (ha : atSite s i p c) :
    atSite t i p c :=
  ⟨(h _ hi).1.trans ha.1,(h _ hi).2.trans ha.2⟩

theorem Preserves.trans (h : Preserves s t n) (g : Preserves t w m) (hg : n≤m) :
    Preserves s w n :=
  fun _ hi => g.copy (Nat.lt_of_lt_of_le hi hg) (h _ hi)

theorem record (h : ¬s.hit s.head.pos) (c : Bool) :
    ∃ t : Trace, t.n=s.n+1 ∧ t.cost=s.cost+coin c ∧
      t.head.dir=turn c s.head.dir ∧ t.head.pos=move s.head.pos (turn c s.head.dir) ∧
      Preserves s t s.n ∧ atSite t s.n s.head.pos c ∧
      ∀ p, t.hit p → s.hit p ∨ p=s.head.pos := by
  let f := s.paint c
  have old (i : Nat) (hi : i≤s.n) :
      Footprint.Match (run s.seed.toState i) (run f.toState i) :=
    Trace.back h c hi
  have h₀ : ¬s.head.pos∈s.seed.black := fun hp => h (s.used _ hp)
  have ho : First s.seed.toState s.n := fun i hi he => h ⟨i,hi,he⟩
  have hc : f.black.Nodup := by
    cases c <;> simp [f,Trace.paint,h₀,s.clean]
  have hf (i : Nat) (hi : i<s.n+1) : First f.toState i := by
    intro j hj he
    rw [←(old i (by omega)).1,←(old j (by omega)).1] at he
    by_cases hj' : i<s.n
    · exact s.fresh i hj' j hj he
    · rw [show i=s.n by omega] at he
      exact ho j (by omega) he
  have hn : (run f.toState s.n).pos=s.head.pos := (old _ (Nat.le_refl _)).1.symm
  have hd : (run f.toState s.n).dir=s.head.dir := (old _ (Nat.le_refl _)).2.symm
  have hu (p : Point) (hp : p∈f.black) : Seen f.toState (s.n+1) p := by
    by_cases he : p=s.head.pos
    · exact ⟨s.n,by omega,hn.trans he.symm⟩
    have hb : p∈s.seed.black := by
      cases c <;> simpa [f,Trace.paint,he] using hp
    obtain ⟨i,hi,hip⟩ := s.used p hb
    exact ⟨i,by omega,(old _ (by omega : i≤s.n)).1.symm.trans hip⟩
  have hr : readColor f.toState s.n=c := by
    rw [(hf _ (by omega : s.n<s.n+1)).ink,hn]
    cases c <;> simp [f,Trace.paint,FiniteState.toState,h₀]
  refine ⟨⟨f,s.n+1,hc,hu,hf⟩,rfl,?_,?_,?_,?_,⟨hn,hr⟩,?_⟩
  · change f.black.length=s.seed.black.length+coin c
    cases c <;> simp [f,Trace.paint,coin]
  · change turn (readColor f.toState s.n) (run f.toState s.n).dir=_
    rw [hr,hd]
  · change move (run f.toState s.n).pos (turn (readColor f.toState s.n) (run f.toState s.n).dir)=_
    rw [hr,hd,hn]
  · intro j hj
    have ho := (old _ (Nat.le_of_lt hj)).1
    have he : (run s.seed.toState j).pos≠s.head.pos := fun eq => h ⟨j,hj,eq⟩
    refine ⟨ho.symm,?_⟩
    change readColor f.toState j=readColor s.seed.toState j
    rw [(hf _ (by omega : j<s.n+1)).ink,(s.fresh _ hj).ink,←ho]
    unfold FiniteState.toState at he
    cases c <;> simp [f,Trace.paint,FiniteState.toState,he]
  · rintro p ⟨i,hi,he⟩
    change i<s.n+1 at hi
    by_cases ha : i<s.n
    · exact .inl ⟨i,ha,(old _ (by omega : i≤s.n)).1.trans he⟩
    · change (run f.toState i).pos=p at he
      rw [show i=s.n by omega,hn] at he
      exact .inr he.symm

def mass (s : Trace) (i : Nat) := i-white s.seed.toState i

theorem last (s : Trace) : mass s s.n=s.cost := by
  have := s.counts.2
  unfold mass
  omega

theorem succ (h : i<s.n) : mass s (i+1)=mass s i+coin (bit s i) := by
  have hr := (gap s.seed.toState 0 i).2
  rw [Nat.zero_add,show reach s.seed.toState 0=0 from rfl] at hr
  have hw := early s.seed.toState i
  unfold mass bit
  rw [white_step,tick,fresh_iff.mpr (s.fresh _ h)]
  cases readColor s.seed.toState i <;> simp [coin] <;> omega

#print axioms record
#print axioms last
#print axioms succ
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin
