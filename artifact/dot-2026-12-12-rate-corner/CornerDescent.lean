import CornerAtlas
import CornerBarrier

/-!
# Two independent descent clocks force a finite obstruction
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner

variable {m n r t : Nat} {D : Atlas} {s : State} {X Y : Int} {a b : Index} {v : Bool}

private theorem Trail.first (p : Trail m v s X Y (n+1)) : Interval m v s X Y := by
  cases p with | add h _ => exact h

private theorem Atlas.Full.observe (h : D.Full m) (hm : 0<m) (hk : m≤12)
    (hi : Interval m v s X Y) {e : Nat} (hl : allowed m (!v) e)
    (he : (run s (delay m)).pos=launchPoint (!v) (nextX v X) (nextY v Y) e) :
    ∃ a, a.side=v ∧ D.target a=e ∧ Seen D m s X Y a := by
  obtain ⟨d,hd,hp⟩ := hi.lag hm
  obtain ⟨claim,hc,ht⟩ := h v d hd
  obtain ⟨key,note,hu,hf⟩ := inspect_sound hk hi hl he hd hp hc
  obtain ⟨i,hj,heq,hn⟩ := ht key e note hu
  exact ⟨⟨v,d,i⟩,rfl,heq,⟨⟨hd,hj⟩,hp,hn.symm ▸ hf⟩⟩

/-- n+2 full gaps give n+1 annotated rows, the last gap being retained
as a witness to its predecessor's endpoint lag. -/
theorem Trail.path (p : Trail m v s X Y (n+2)) (hm : 0<m) (hk : m≤12)
    (h : D.Full m) : ∃ a, a.side=v ∧ Path D m s X Y a n := by
  induction n generalizing v s X Y with
  | zero =>
    cases p with
    | add hi q =>
      obtain ⟨e,hl,he⟩ := q.first.lag hm
      obtain ⟨a,hs,_,ha⟩ := h.observe hm hk hi hl he
      exact ⟨a,hs,.last ha⟩
  | succ n ih =>
    cases p with
    | add hi q =>
      obtain ⟨b,hb,hq⟩ := ih q
      have hl := hq.head.valid.1
      have he := hq.head.place
      rw [hb] at hl he
      obtain ⟨a,hs,ht,ha⟩ := h.observe hm hk hi hl he
      refine ⟨a,hs,.add (b:=b) ha (by rw [hb,hs]) ht.symm ?_⟩
      rw [hs]
      exact hq

theorem Path.short (p : Path D m s X Y a n) (h : D.Bounds m r t) (hp : 0<D.rank a) :
    n<D.rank a := by
  induction n generalizing s X Y a with
  | zero => exact hp
  | succ n ih =>
    obtain ⟨b,hn,q⟩ := p.tail
    obtain ⟨hb,he⟩ := h.drop _ _ p.head.valid q.head.valid hn hp
    have := ih q hb
    omega

theorem Path.stable (p : Path D m s X Y a n) (h : D.Bounds m r t) (hn : r≤n) :
    D.rank a=0 := by
  by_cases hp : 0<D.rank a
  · have := p.short h hp
    have := h.bound _ p.head.valid
    omega
  omega

theorem Path.paired (p : Path D m s X Y a (n+1)) (h : D.Bounds m r t) (hn : r≤n)
    (he : D.Next a b)
    (q : Path D m (run s (delay m)) (nextX a.side X) (nextY a.side Y) b n) :
    n < r+D.pairRank a b := by
  induction n generalizing s X Y a b with
  | zero =>
    exact Nat.lt_of_lt_of_le
      (h.limit _ _ p.head.valid q.head.valid he (p.stable h (by omega)) (q.stable h hn)).1
      (Nat.le_add_left ..)
  | succ n ih =>
    have ha := p.stable h (by omega)
    have hb := q.stable h hn
    by_cases hle : r≤n
    · obtain ⟨c,hc,w⟩ := q.tail
      have hf := h.fall _ _ _ p.head.valid q.head.valid w.head.valid he hc
        (p.head.pass he q.head w.head) ha hb (w.stable h hle)
      have := ih q hle hc w
      omega
    have := (h.limit _ _ p.head.valid q.head.valid he ha hb).1
    omega

theorem Atlas.Bounds.barrier (h : D.Bounds m r t) (hf : D.Full m)
    (hm : 0<m) (hk : m≤12) : Barrier m (r+t+3) := by
  intro s X Y hq
  obtain ⟨a,_,p⟩ := hq.path hm hk hf
  obtain ⟨b,he,q⟩ := p.tail
  have hp := p.paired h (by omega) he q
  have hl := (h.limit _ _ p.head.valid q.head.valid he
    (p.stable h (by omega)) (q.stable h (by omega))).2
  omega

end LangtonsAnt.FinitePassage.Pulse.Corner

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Trail.path
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Path.short
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Path.stable
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Path.paired
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Atlas.Bounds.barrier
