import PulseCorner

/-!
# Consecutive odd record gaps force a clockwise corner up to a quarter-turn.
-/
namespace LangtonsAnt.FinitePassage.Pulse.View

open Span

variable {v : View} {t u q n : Nat}

/-- Both historical spans dominate the target spacing. -/
def Broad (v : View) (t q : Nat) : Prop := q≤v.spanX t ∧ q≤v.yaw.spanX t

theorem yaw_broad {t : Nat} (v : View) (h : v.Broad t q) : v.yaw.Broad t q :=
  ⟨h.2,by rw [half_spanX];exact h.1⟩

theorem broad_mono {t u : Nat} (v : View) (h : v.Broad t q) (ht : t≤u) : v.Broad u q :=
  ⟨Nat.le_trans h.1 (width_mono _ _ _ ht),Nat.le_trans h.2 (width_mono _ _ _ ht)⟩

theorem odd_shift (v : View) (t : Nat) (ho : q%2=1) :
    (v.facing (t+q)).horizontal= !(v.facing t).horizontal := by
  have hm := (paired_travel v.s (t+1) (q/2)).1
  have flip (s : State) : (step s).dir.horizontal= !s.dir.horizontal := by
    cases hd : s.dir <;> cases hb : s.board s.pos <;>
      simp [step,hd,hb,turn,Direction.left,Direction.right,Direction.horizontal]
  unfold facing
  rw [show t+q=t+1+2*(q/2) by omega,run_succ,flip,hm]

theorem same_east (v : View) (hw : v.Broad t q) (h : v.front t) (h' : v.front (t+2*q))
    (hd : v.facing t=.east) : v.facing (t+2*q)=.east := by
  have hh := (paired_travel v.s (t+1) q).1
  rw [Nat.add_right_comm t 1] at hh
  change (v.facing (t+2*q)).horizontal=(v.facing t).horizontal at hh
  rw [hd] at hh
  have hx := v.travel_x (show t+1≤t+2*q+1 by omega)
  have hl := v.nested (show t≤t+2*q by omega)
  have he := (v.east_at h hd).1
  have hne := v.head_in t
  have hm := hw.1
  rw [span_eq] at hm
  have aux (d : Direction) (ha : d.horizontal=true) : d=.east ∨ d=.west := by
    cases d <;> simp [Direction.horizontal] at ha ⊢
  rcases aux _ hh with hc|hc
  · exact hc
  have hb := (v.west_at h' hc).1
  omega

/-- n consecutive gaps, each of exact length q. -/
def Gaps (v : View) (t q n : Nat) : Prop :=
  (∀ i≤n, v.front (t+q*i)) ∧
  (∀ i<n, ∀ j, j+1<q → ¬v.front (t+q*i+1+j))

theorem Gaps.first (p : v.Gaps t q n) : v.front t := p.1 0 (Nat.zero_le _)

theorem Gaps.yaw (p : v.Gaps t q n) : v.yaw.Gaps t q n :=
  ⟨fun i hi => (v.yaw_front _).mpr (p.1 i hi),
    fun i hi j hj h => p.2 i hi j hj ((v.yaw_front _).mp h)⟩

theorem Gaps.short (p : v.Gaps t q (n+1)) : v.Gaps t q n :=
  ⟨fun i hi => p.1 i (by omega),fun i hi => p.2 i (by omega)⟩

theorem Gaps.tail (p : v.Gaps t q (n+1)) : v.Gaps (t+q) q n := by
  constructor
  · intro i hi
    rw [show t+q+q*i=t+q*(i+1) by rw [Nat.mul_succ];omega]
    exact p.1 (i+1) (by omega)
  · intro i hi
    rw [show t+q+q*i=t+q*(i+1) by rw [Nat.mul_succ];omega]
    exact p.2 (i+1) (by omega)

private theorem gap_orient (p : v.Gaps t q n) (hl : v.Legit) (hw : v.Broad t q) :
    ∃ w : View, w.Gaps t q n ∧ w.Legit ∧ w.Broad t q ∧ w.facing t=.east := by
  cases hd : v.facing t with
  | east => exact ⟨v,p,hl,hw,hd⟩
  | north =>
    exact ⟨v.yaw,p.yaw,v.yaw_legit hl,v.yaw_broad hw,by rw [yaw_facing,hd];rfl⟩
  | west =>
    exact ⟨v.yaw.yaw,p.yaw.yaw,v.yaw.yaw_legit (v.yaw_legit hl),
      v.yaw.yaw_broad (v.yaw_broad hw),by rw [yaw_facing,yaw_facing,hd];rfl⟩
  | south =>
    exact ⟨v.yaw.yaw.yaw,p.yaw.yaw.yaw,v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl)),
      v.yaw.yaw.yaw_broad (v.yaw.yaw_broad (v.yaw_broad hw)),by rw [yaw_facing,yaw_facing,yaw_facing,hd];rfl⟩

theorem Gaps.corner (ho : q%2=1) (p : v.Gaps t q 6) (hl : v.Legit) (hw : v.Broad t q) :
    ∃ (w : View) (u : Nat), w.Gaps u q 5 ∧ w.Legit ∧ w.Broad u q ∧
      w.facing u=.east ∧ w.facing (u+q)=.south := by
  obtain ⟨w,hp,hq,hr,hd⟩ := gap_orient p hl hw
  have h1 := w.odd_shift t ho
  rw [hd] at h1
  have aux (d : Direction) (h : d.horizontal=false) : d=.south ∨ d=.north := by
    cases d <;> simp [Direction.horizontal] at h ⊢
  rcases aux _ h1 with h2|h2
  · exact ⟨w,t,hp.short,hq,hr,hd,h2⟩
  have h3 := w.same_east hr hp.first (by rw [Nat.mul_comm 2 q];exact hp.1 2 (by decide)) hd
  exact ⟨w.yaw,t+q,hp.tail.yaw,w.yaw_legit hq,w.yaw_broad (w.broad_mono hr (by omega)),
    by rw [yaw_facing,h2];rfl,by rw [yaw_facing,show t+q+q=t+2*q by omega,h3];rfl⟩

end LangtonsAnt.FinitePassage.Pulse.View

#print axioms LangtonsAnt.FinitePassage.Pulse.View.same_east
#print axioms LangtonsAnt.FinitePassage.Pulse.View.Gaps.corner
