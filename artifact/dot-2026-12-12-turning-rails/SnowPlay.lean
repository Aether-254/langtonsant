import SnowCheck

/-!
# Replaying a turn on an already visited corner

Each state of the construction records a *finite initial* board.
A new query may be assigned either color without changing any
earlier query. A certified return instead preserves the board and
the distinct-site count. No write to the ant's current board
other than its own flip occurs.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet
open Ink Survey

variable {s t : State} {i n : Nat} {c : Bool} {xs : List Bool}

private theorem pay (h : Survey.fresh s n=c) :
    reach s (n+1)=reach s n+(if c then 1 else 0) := by
  unfold reach
  rw [advance,h,Bool.and_true]

private theorem same_poses (hm : Footprint.Match s t) (h : Same s t n) (hi : i≤n) :
    Footprint.Match (run s i) (run t i) := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    have hp := ih (by omega)
    have he := h i (by omega)
    unfold readColor at he
    rw [←hp.1] at he
    exact Footprint.advance hp he

private theorem same_count (hm : Footprint.Match s t) (h : Same s t n) :
    reach s n=reach t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : Survey.fresh s n=Survey.fresh t n := by
      apply Bool.eq_iff_iff.mpr
      rw [fresh_iff,fresh_iff]
      have hn := (same_poses hm h (by omega : n≤n+1)).1
      constructor
      · intro hf i hi he
        apply hf i hi
        rw [(same_poses hm h (by omega : i≤n+1)).1,hn]
        exact he
      · intro hf i hi he
        apply hf i hi
        rw [←(same_poses hm h (by omega : i≤n+1)).1,←hn]
        exact he
    rw [pay he,pay (show Survey.fresh t n=Survey.fresh t n from rfl),ih (h.shorten (by omega))]

private theorem carry (h : Same s t n) (hx : Tail s n xs) : Tail t n xs := by
  obtain ⟨j,hj,hs⟩ := hx
  refine ⟨j,hj,?_⟩
  intro i hi
  rw [read_add,←h _ (by omega),←read_add]
  exact hs i hi

structure Play where
  seed : FiniteState
  n : Nat
  clean : seed.black.Nodup
  used : ∀ p∈seed.black, Seen seed.toState n p

def Play.head (r : Play) := run r.seed.toState r.n
def Play.hit (r : Play) (p : Point) := Seen r.seed.toState r.n p
def Play.cost (r : Play) := r.seed.black.length
def Play.size (r : Play) := reach r.seed.toState r.n
def Play.ends (r : Play) (xs : List Bool) := Tail r.seed.toState r.n xs
def Play.paint (r : Play) (c : Bool) : FiniteState :=
  { r.seed with black:=if c then r.head.pos::r.seed.black else r.seed.black }
def coin (b : Bool) : Nat := if b then 1 else 0

structure Next (r u : Play) (c : Bool) (a b : Nat) : Prop where
  time : u.n=r.n+1
  bill : u.cost=r.cost+a
  gain : u.size=r.size+b
  turn_dir : u.head.dir=turn c r.head.dir
  turn_pos : u.head.pos=move r.head.pos (turn c r.head.dir)
  recorded : ∀ xs, r.ends xs → u.ends (xs++[c])
  seen : ∀ p, u.hit p → r.hit p ∨ p=r.head.pos

variable {r u : Play}

theorem Play.push (h : ¬r.hit r.head.pos) (c : Bool) :
    ∃ u, Next r u c (coin c) 1 := by
  let f := r.paint c
  have hm : Footprint.Match r.seed.toState f.toState := ⟨rfl,rfl⟩
  have hs : Same r.seed.toState f.toState r.n := by
    apply (Clock.same_iff hm).mpr
    intro j hj
    have he : (run r.seed.toState j).pos≠r.head.pos := fun eq => h ⟨j,hj,eq⟩
    unfold FiniteState.toState at he
    cases c <;> simp [f,paint,FiniteState.toState,he]
  have old (i : Nat) (hi : i≤r.n) :
      Footprint.Match (run r.seed.toState i) (run f.toState i) :=
    same_poses hm hs hi
  have h₀ : ¬r.head.pos∈r.seed.black := fun hp => h (r.used _ hp)
  have hc : f.black.Nodup := by
    cases c <;> simp [f,paint,h₀,r.clean]
  have hn : (run f.toState r.n).pos=r.head.pos := (old _ (Nat.le_refl _)).1.symm
  have hd : (run f.toState r.n).dir=r.head.dir := (old _ (Nat.le_refl _)).2.symm
  have hf : First f.toState r.n := by
    intro j hj he
    rw [hn,←(old j (by omega)).1] at he
    exact h ⟨j,hj,he⟩
  have hu (p : Point) (hp : p∈f.black) : Seen f.toState (r.n+1) p := by
    by_cases he : p=r.head.pos
    · exact ⟨r.n,by omega,hn.trans he.symm⟩
    have hb : p∈r.seed.black := by
      cases c <;> simpa [f,paint,he] using hp
    obtain ⟨i,hi,hip⟩ := r.used p hb
    exact ⟨i,by omega,(old _ (by omega : i≤r.n)).1.symm.trans hip⟩
  have hr : readColor f.toState r.n=c := by
    rw [hf.ink,hn]
    cases c <;> simp [f,paint,FiniteState.toState,h₀]
  refine ⟨⟨f,r.n+1,hc,hu⟩,rfl,?_,?_,?_,?_,?_,?_⟩
  · change f.black.length=r.seed.black.length+coin c
    cases c <;> simp [f,paint,coin]
  · change reach f.toState (r.n+1)=reach r.seed.toState r.n+1
    rw [pay (fresh_iff.mpr hf),same_count hm hs]
    rfl
  · change turn (readColor f.toState r.n) (run f.toState r.n).dir=_
    rw [hr,hd]
  · change move (run f.toState r.n).pos (turn (readColor f.toState r.n) (run f.toState r.n).dir)=_
    rw [hr,hd,hn]
  · intro xs hx
    have he := (carry hs hx).extend
    rw [hr] at he
    exact he
  · rintro p ⟨i,hi,he⟩
    change i<r.n+1 at hi
    by_cases ha : i<r.n
    · exact .inl ⟨i,ha,(old _ (by omega : i≤r.n)).1.trans he⟩
    · change (run f.toState i).pos=p at he
      rw [show i=r.n by omega,hn] at he
      exact .inr he.symm

theorem Play.forced (hx : r.ends xs) (hc : closes xs=true) :
    ∃ u, Next r u (!bits xs 0) 0 0 := by
  obtain ⟨hf,he⟩ := Tail.forced hx hc
  have hu (p : Point) (hp : p∈r.seed.black) : Seen r.seed.toState (r.n+1) p := by
    obtain ⟨i,hi,hip⟩ := r.used p hp
    exact ⟨i,by omega,hip⟩
  refine ⟨⟨r.seed,r.n+1,r.clean,hu⟩,rfl,rfl,pay hf,?_,?_,?_,?_⟩
  · change turn (readColor r.seed.toState r.n) r.head.dir=_
    rw [he]
  · change move r.head.pos (turn (readColor r.seed.toState r.n) r.head.dir)=_
    rw [he]
  · intro ys hy
    have ht := Tail.extend hy
    rw [he] at ht
    exact ht
  · rintro p ⟨i,hi,hip⟩
    change i<r.n+1 at hi
    by_cases ha : i<r.n
    · exact .inl ⟨i,ha,hip⟩
    · rw [show i=r.n by omega] at hip
      exact .inr hip.symm

#print axioms Play.push
#print axioms Play.forced
end LangtonsAnt.Oblique.Clock.Snow.Ratchet
