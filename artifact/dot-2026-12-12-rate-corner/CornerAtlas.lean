import CornerScan

/-!
# An abstract two-step certificate with arbitrary finite catalogues
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner

/-- The key of a declared catalogue row. Indices are local to each side and lag. -/
structure Index where
  side : Bool
  lag : Nat
  idx : Nat

structure Atlas where
  count : Bool → Nat → Nat
  target : Index → Nat
  note : Index → Note
  rank : Index → Nat
  pairRank : Index → Index → Nat

def Atlas.Valid (D : Atlas) (m : Nat) (a : Index) : Prop :=
  allowed m a.side a.lag ∧ a.idx < D.count a.side a.lag

/-- The marker entering a fresh wall has the recorded lag. -/
def Atlas.Full (D : Atlas) (m : Nat) : Prop :=
  ∀ b d, allowed m b d → ∃ claim, inspect m b d claim=true ∧
    ∀ k e t, claim k e t=true → ∃ i, i < D.count b d ∧
      D.target ⟨b,d,i⟩=e ∧ D.note ⟨b,d,i⟩=t

def Atlas.Next (D : Atlas) (a b : Index) : Prop :=
  b.side=(!a.side) ∧ b.lag=D.target a ∧
  compatible (carry a.side (D.note a).post) (D.note b).pre=true

def Atlas.Pass (D : Atlas) (a b c : Index) : Prop :=
  compatible (carry b.side (overlay (D.note b).post (carry a.side (D.note a).post)))
    (D.note c).pre=true

/-- Single ranks are positive on rows cut in finitely many rounds of
sink deletion, zero on the remaining core. Pair ranks are needed *only*
inside that core; no acyclicity of the first graph is assumed. -/
structure Atlas.Bounds (D : Atlas) (m r t : Nat) : Prop where
  bound : ∀ a, D.Valid m a → D.rank a≤r
  drop : ∀ a b, D.Valid m a → D.Valid m b → D.Next a b →
    0<D.rank a → 0<D.rank b ∧ D.rank b<D.rank a
  limit : ∀ a b, D.Valid m a → D.Valid m b → D.Next a b →
    D.rank a=0 → D.rank b=0 → 0<D.pairRank a b ∧ D.pairRank a b≤t
  fall : ∀ a b c, D.Valid m a → D.Valid m b → D.Valid m c →
    D.Next a b → D.Next b c → D.Pass a b c →
    D.rank a=0 → D.rank b=0 → D.rank c=0 → D.pairRank b c<D.pairRank a b

/-- Physical content of one accepted row. -/
structure Seen (D : Atlas) (m : Nat) (s : State) (X Y : Int) (a : Index) : Prop where
  valid : D.Valid m a
  place : s.pos=launchPoint a.side X Y a.lag
  holds : Holds X Y s.board (run s (delay m)).board (D.note a)

/-- A physically simultaneous realization, with n further rows after a. -/
inductive Path (D : Atlas) (m : Nat) : State → Int → Int → Index → Nat → Prop
  | last {s X Y a} (h : Seen D m s X Y a) : Path D m s X Y a 0
  | add {s X Y a b n} (h : Seen D m s X Y a)
      (hs : b.side=(!a.side)) (he : b.lag=D.target a)
      (r : Path D m (run s (delay m)) (nextX a.side X) (nextY a.side Y) b n) :
      Path D m s X Y a (n+1)

variable {m n : Nat} {D : Atlas} {s : State} {X Y : Int} {a b c : Index}

theorem Path.head (p : Path D m s X Y a n) : Seen D m s X Y a := by
  cases p with
  | last h => exact h
  | add h _ _ _ => exact h

theorem Path.tail (p : Path D m s X Y a (n+1)) :
    ∃ b, D.Next a b ∧
      Path D m (run s (delay m)) (nextX a.side X) (nextY a.side Y) b n := by
  cases p with
  | add h hs he q => exact ⟨_,⟨hs,he,(h.holds.post.carry _).compatible q.head.holds.pre⟩,q⟩

theorem Seen.pass (ha : Seen D m s X Y a) (hn : D.Next a b)
    (hb : Seen D m (run s (delay m)) (nextX a.side X) (nextY a.side Y) b)
    (hc : Seen D m (run (run s (delay m)) (delay m))
      (nextX b.side (nextX a.side X)) (nextY b.side (nextY a.side Y)) c) :
    D.Pass a b c := by
  unfold Atlas.Pass
  rw [hn.1] at hc ⊢
  exact (ha.holds.cascade (b:=a.side) hb.holds).compatible hc.holds.pre

end LangtonsAnt.FinitePassage.Pulse.Corner

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Path.head
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Path.tail
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Seen.pass
