import BasinStraitPlan

/-!
# Physical meaning of the evidence and ink

Keep carries both masks, with different interpretations. The ink
is the current board throughout the eastern half-plane, while
every cited evidence Cape.Channel.slot must be justified on the actual orbit.
The static extras are separately justified even outside the sheet.
-/
namespace LangtonsAnt.Basin.Strait
open Grid Cone Reed
open Cape.Channel (Plan Family Stable Plane Proven sheet room pixel rank shifted)

def Keep (s : State) (X Y : Int) (root : Plan) : Family :=
  fun B h b => ∃ m u, lookup root m u b h=true ∧ Plane (view B X Y) m ∧ Proven s X Y u

variable {s : State} {X Y y : Int} {q : Bool} {mode : Shape} {root : Plan}
  {p z : Point} {m u t j N : Nat} {d : Direction} {B : Board}

theorem Keep.stable (s : State) (X Y : Int) (root : Plan) : Stable X (Keep s X Y root) := by
  rintro a b h h' d ⟨m,u,hm,hb,hu⟩
  refine ⟨m,u,hm,?_,hu⟩
  intro p hp
  have hx : X≤(vec X Y p).1 := by dsimp [vec];omega
  rw [view,←h _ hx]
  exact hb p hp

theorem Keep.init (e : Frame s q X y mode) (h : starts q mode root=true)
    (z : Int) (hz : z∈initial q mode) : Keep s X (base 9 q y) root s.board z false := by
  rw [starts,List.all_eq_true] at h
  refine ⟨_,_,h _ hz,?_,e.seed⟩
  intro p hp
  have hx : X≤(vec X (base 9 q y) p).1 := by dsimp [vec];omega
  simp [view,e.trigger.edge.blank _ hx]

theorem far_reject (h : Cap s 10) (hz : Seen s (X+z.1) (Y+z.2))
    (hp : Seen s (X+p.1) (Y+p.2)) (hc : far z p=true) : False := by
  rw [far,decide_eq_true_eq] at hc
  obtain ⟨r,hr⟩ := hz
  obtain ⟨t,ht⟩ := hp
  have hn := h r t
  rw [hr,ht] at hn
  rcases hc with ⟨he,hd⟩|⟨he,hd⟩
  · exact hn (.inl ⟨congrArg (fun a => X+a) he, show 11≤(Y+p.2-(Y+z.2)).natAbs by omega⟩)
  exact hn (.inr ⟨congrArg (fun a => Y+a) he, show 11≤(X+p.1-(X+z.1)).natAbs by omega⟩)

theorem collision.reject (h : Cap s 10) (hu : Proven s X Y u)
    (hp : Seen s (X+p.1) (Y+p.2)) (hc : collision j u p=true) : False := by
  simp only [collision,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact far_reject h (hu _ hc.1.1 hc.1.2) hp hc.2

theorem Frame.ink (e : Frame s q X y mode) (h : Log s N X (base 9 q y) t p d B)
    (hb : Plane B m) (hp : p=(0,rank q 0)) (hw : m.testBit (Cape.Channel.slot p)=true) : False := by
  subst p
  have hr : room (0,rank q 0) := by cases q <;> simp [room,rank]
  have he : (run s t).pos=(X,sign q y) := by
    rw [h.here,vec]
    simp only [shifted,Int.add_zero]
  have hf := e.corner he
  rw [readColor,h.here,h.ink _,hb _ hr.1,ite_eq_left hr,hw] at hf
  contradiction

theorem Frame.outside (e : Frame s q X y mode)
    (hp : Seen s (X+p.1) (base 9 q y+p.2))
    (hk : p.1=0 ∧ (rank q p.2<0 ∨ 10<rank q p.2)) : False := by
  rw [hk.1,Int.add_zero] at hp
  have := e.trigger.edge.here _ hp
  cases q <;> simp [base,rank] at this hk <;> omega

end LangtonsAnt.Basin.Strait
