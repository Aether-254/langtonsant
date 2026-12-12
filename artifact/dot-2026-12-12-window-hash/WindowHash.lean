import WindowOnline
import Std.Data.HashSet.Lemmas

namespace LangtonsAnt.WideWindow.Online.Hashed

structure Head where
  black : Std.HashSet Point
  pos : Point
  dir : Direction

def Head.toState (s : Head) : State := ⟨s.black.contains,s.pos,s.dir⟩

def Head.init (s : FiniteState) : Head := ⟨Std.HashSet.ofList s.black,s.pos,s.dir⟩

theorem Head.init_exact (s : FiniteState) : (Head.init s).toState = s.toState := by
  have h : (Std.HashSet.ofList s.black).contains = fun p => decide (p ∈ s.black) := by
    funext p
    rw [Std.HashSet.contains_ofList]
    simp
  exact congrArg (fun b => State.mk b s.pos s.dir) h

def Head.step (s : Head) : Head :=
  let c := s.black.contains s.pos
  let d := turn c s.dir
  ⟨if c then s.black.erase s.pos else s.black.insert s.pos, move s.pos d,d⟩

theorem Head.step_exact (s : Head) : s.step.toState = LangtonsAnt.step s.toState := by
  have h : (if s.black.contains s.pos then s.black.erase s.pos else s.black.insert s.pos).contains =
      flip s.black.contains s.pos := by
    funext p
    by_cases hp : p=s.pos
    · subst p
      cases hc : s.black.contains s.pos <;> simp [hc,flip,Std.HashSet.contains_erase]
    · have hp' : s.pos ≠ p := Ne.symm hp
      cases hc : s.black.contains s.pos <;> simp [flip,hp,hp',Std.HashSet.contains_erase,Std.HashSet.contains_insert]
  exact congrArg (fun b => State.mk b (move s.pos (turn (s.black.contains s.pos) s.dir))
    (turn (s.black.contains s.pos) s.dir)) h

structure Scan where
  head : Head
  seen : FourColumns

def Scan.init (s : FiniteState) : Scan := ⟨Head.init s,(Observer.init s).seen⟩

def Scan.next (o : Scan) : Scan :=
  let u := o.head.step
  ⟨u,FourColumns.build (fun r => push (o.seen.get r) (rotatePoint r u.pos))⟩

def Matches (a : Scan) (b : Observer) : Prop :=
  a.head.toState = b.head.toState ∧ a.seen = b.seen

theorem matches_init (s : FiniteState) : Matches (Scan.init s) (Observer.init s) :=
  ⟨Head.init_exact s,rfl⟩

theorem matches_next {a b} (h : Matches a b) : Matches a.next b.next := by
  have hh : a.head.step.toState = b.head.step.toState := by
    rw [Head.step_exact,FiniteState.toState_step,h.1]
  have hp : a.head.step.pos = b.head.step.pos := congrArg State.pos hh
  constructor
  · exact hh
  · change FourColumns.build (fun r => push (a.seen.get r) (rotatePoint r a.head.step.pos)) = _
    simp only [Observer.next,Observer.columns,h.2,hp]

def maxColumn (r : Direction) (x : Int) : List Point → Int
  | [] => x
  | p::ps => max (rotatePoint r p).1 (maxColumn r x ps)

theorem maxColumn_lt (r : Direction) (x L : Int) (ps : List Point) :
    maxColumn r x ps < L ↔ x<L ∧ ∀ p∈ps, (rotatePoint r p).1<L := by
  induction ps with
  | nil => simp [maxColumn]
  | cons p ps ih =>
    simp only [maxColumn,Int.max_lt,ih,List.mem_cons]
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨b,fun q h => ?_⟩
      rcases h with h|h
      · simpa [h] using a
      · exact c _ h
    · rintro ⟨a,b⟩
      exact ⟨b _ (Or.inl rfl),a,fun q h => b _ (Or.inr h)⟩

structure Extent where
  north : Int
  east : Int
  south : Int
  west : Int

def Extent.get (e : Extent) : Direction → Int
  | .north => e.north
  | .east => e.east
  | .south => e.south
  | .west => e.west

def Extent.ofSeed (s : FiniteState) : Extent :=
  let m := fun r => maxColumn r (rotatePoint r s.pos).1 s.black
  ⟨m .north,m .east,m .south,m .west⟩

theorem seed_extent (s : FiniteState) (r : Direction) (L : Int) :
    decide ((Extent.ofSeed s).get r < L) =
      (decide ((rotatePoint r s.pos).1 < L) &&
        s.black.all (fun q => decide ((rotatePoint r q).1 < L))) := by
  have hg : (Extent.ofSeed s).get r = maxColumn r (rotatePoint r s.pos).1 s.black := by
    cases r <;> rfl
  apply Bool.eq_iff_iff.mpr
  simp only [hg,decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true,maxColumn_lt]

def view (e : Extent) (o : Scan) (r : Direction) (W M k : Nat) : Bool :=
  let L := (rotatePoint r o.head.pos).1 - k - M
  decide (e.get r < L) &&
    (match summary (o.seen.get r) L (k+M+1) with
     | none => false
     | some (lo,hi) => decide (hi≤lo+W))

theorem view_eq {a b} (h : Matches a b) (s : FiniteState) (r : Direction) (W M k : Nat) :
    view (Extent.ofSeed s) a r W M k = Online.view s b r W M k := by
  have hp : a.head.pos = b.head.pos := congrArg State.pos h.1
  simp only [view,Online.view,Observer.columns,hp,h.2,seed_extent] <;> rfl

def query (e : Extent) (o : Scan) (W M k : Nat) : Bool :=
  [Direction.north,.east,.south,.west].any (fun r => view e o r W M k)

theorem query_eq {a b} (h : Matches a b) (s : FiniteState) (W M k : Nat) :
    query (Extent.ofSeed s) a W M k = Online.query s b W M k := by
  simp only [query,Online.query,view_eq h]

def scanFrom (e : Extent) (W M k : Nat) (o : Scan) (n : Nat) : Nat → Option Nat
  | 0 => if query e o W M k then some n else none
  | fuel+1 => if query e o W M k then some n else scanFrom e W M k o.next (n+1) fuel

def seek (s : FiniteState) (W M k fuel : Nat) : Option Nat :=
  scanFrom (Extent.ofSeed s) W M k (Scan.init s) 0 fuel

theorem from_eq (s : FiniteState) (W M k fuel : Nat) (a b n) (h : Matches a b) :
    scanFrom (Extent.ofSeed s) W M k a n fuel = seekFrom s W M k b n fuel := by
  induction fuel generalizing a b n with
  | zero => simp only [scanFrom,seekFrom,query_eq h]
  | succ fuel ih => simp only [scanFrom,seekFrom,query_eq h,ih _ _ _ (matches_next h)]

theorem seek_eq (s : FiniteState) (W M k fuel : Nat) :
    seek s W M k fuel = Online.seek s W M k fuel :=
  from_eq s W M k fuel _ _ _ (matches_init s)

#print axioms Head.step_exact
#print axioms seek_eq

end LangtonsAnt.WideWindow.Online.Hashed
