import BasinChannelPlan

/-!
# The launch invariant and the two mask interpretations

Only actual poses can supply a collision. Neither a spurious bit
outside the rectangle nor a comparison key can produce an
accepted geometric contradiction.
-/
namespace LangtonsAnt.Basin.Cape.Channel
open Grid
open Cone (base)

def Keep (s : State) (X Y : Int) (root : Plan) : Family :=
  fun B h b => ∃ m u, root.find m u b h=true ∧ Plane (view B X Y) m ∧ Proven s X Y u

structure Walked (s : State) (X : Int) (i t : Nat) : Prop where
  start : Enter s X i
  earlier : i≤t
  east : ∀ r, i≤r → r<t → X≤(run s r).pos.1

variable {s : State} {X Y y : Int} {q : Bool} {mode : Mode} {root : Plan}
  {p : Point} {m u i t j N : Nat} {d : Direction} {B : Board}

theorem Keep.stable (s : State) (X Y : Int) (root : Plan) : Stable X (Keep s X Y root) := by
  rintro a b h h' d ⟨m,u,hm,hb,hu⟩
  refine ⟨m,u,hm,?_,hu⟩
  intro p hp
  have hx : X≤(vec X Y p).1 := by dsimp [vec];omega
  rw [view,←h _ hx]
  exact hb p hp

theorem Keep.init (e : Single s q X y) (ht : Tight s) (a : Active s q X y mode)
    (h : starts q mode root=true) (z : Int) (hz : z∈initial q) :
    Keep s X (base 9 q y) root s.board z false := by
  rw [starts,List.all_eq_true] at h
  refine ⟨_,_,h _ hz,?_,initial_seen e ht a⟩
  intro p hp
  have hx : X≤(vec X (base 9 q y) p).1 := by dsimp [vec];omega
  simp [view,e.edge.blank _ hx]

theorem collision.reject (h : Tight s) (hu : Proven s X Y u)
    (hp : Seen s (X+p.1) (Y+p.2)) (hc : collision j u p=true) : False := by
  let z := pixel j
  have hi : (sheet z ∧ ((z.1=p.1 ∧ 10≤(p.2-z.2).natAbs) ∨
      (z.2=p.2 ∧ 10≤(p.1-z.1).natAbs))) ∧ u.testBit (slot z)=true := by
    simpa only [collision,Bool.and_eq_true,decide_eq_true_eq,z] using hc
  obtain ⟨r,hr⟩ := hu z hi.1.1 hi.2
  obtain ⟨t,ht⟩ := hp
  have hn := h r t
  rw [hr,ht] at hn
  rcases hi.1.2 with ⟨he,hd⟩|⟨he,hd⟩
  · exact hn (.inl ⟨congrArg (fun a => X+a) he, show 10≤(Y+p.2-(Y+z.2)).natAbs by omega⟩)
  exact hn (.inr ⟨congrArg (fun a => Y+a) he, show 10≤(X+p.1-(X+z.1)).natAbs by omega⟩)

theorem Walked.after (hw : Walked s X i t) (h : Log s N X Y t p d B) (hp : room p) :
    Walked s X i (t+1) := by
  refine ⟨hw.start,Nat.le.step hw.earlier,?_⟩
  intro j hj he
  by_cases ha : j=t
  · rw [ha,h.here]
    dsimp [vec]
    have := hp.1
    omega
  exact hw.east _ hj (by omega)

theorem Walked.end_at (hw : Walked s X i t) (h : Log s N X Y t p d B)
    (hp : p.1= -1) (hd : d=.west) : Leg s X i t := by
  have ht : (run s t).pos.1=X-1 := by rw [h.here];dsimp [vec];omega
  have hi : i<t := by
    have := hw.earlier
    by_cases he : i=t
    · have hx := hw.start.here;rw [he] at hx;omega
    omega
  exact ⟨hi,⟨by omega,ht,h.face.trans hd⟩,hw.east⟩

end LangtonsAnt.Basin.Cape.Channel
