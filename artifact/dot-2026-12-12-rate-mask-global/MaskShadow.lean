import MaskBox

/-!
# A smaller enclosed physical copy preserves every original mark, not necessarily its zeros
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks

variable {v z : View} {U P : Nat} {f : FiniteState} {w : Point}

theorem axis_shadow (hx : ∀ n, v.x (U+n)=v.x U+z.x n)
    (hl : v.lo U≤z.a+v.x U) (hh : z.b+v.x U≤v.hi U) (n : Nat) :
    v.lo (U+n)≤z.lo n+v.x U ∧ z.hi n+v.x U≤v.hi (U+n) := by
  induction n with
  | zero =>
    have h1 : z.lo 0=min z.a (z.x 0) := by
      unfold View.lo View.x Span.westEnd
      rw [Span.edge]
      omega
    have h2 : z.hi 0=max z.b (z.x 0) := rfl
    have hx0 : v.x U=v.x U+z.x 0 := hx 0
    have hh0 := v.head_in U
    rw [Nat.add_zero,h1,h2]
    omega
  | succ n ih =>
    have hh := hx (n+1)
    rw [←Nat.add_assoc] at hh ⊢
    rw [(v.edge_step (U+n)).1,(v.edge_step (U+n)).2,(z.edge_step n).1,(z.edge_step n).2]
    omega

theorem shadow_cross (hx : ∀ n, v.x (U+n)=v.x U+z.x n)
    (hl : v.lo U≤z.a+v.x U) (hh : z.b+v.x U≤v.hi U) (n : Nat) :
    v.crosses (U+n) → z.crosses n := by
  have := axis_shadow hx hl hh n
  have he := hx (n+1)
  rw [←Nat.add_assoc] at he
  unfold View.crosses
  omega

theorem Copy.positive (hc : Copy (run v.s U) f.toState) (hl : v.Legit) (n : Nat) :
    v.front (U+n) → (boxed f).front n := by
  obtain ⟨ha,hb,hc',hd⟩ := hc.box hl
  have hx (i : Nat) : v.x (U+i)=v.x U+(boxed f).x i := by
    unfold View.x
    rw [run_add]
    exact congrArg Prod.fst (hc.pos i)
  have hy (i : Nat) : v.yaw.x (U+i)=v.yaw.x U+(boxed f).yaw.x i := by
    rw [View.yaw_x,View.yaw_x,View.yaw_x,run_add]
    exact congrArg Prod.snd (hc.pos i)
  rw [View.front_iff,View.front_iff]
  exact Or.imp (shadow_cross hx ha hb n) (shadow_cross hy hc' hd n)

theorem Copy.highway (hc : Copy (run v.s U) f.toState) (h : HighwayFrom v.s U P w) :
    HighwayFrom f.toState 0 P w := by
  intro n _
  obtain ⟨hp,hd⟩ := h (U+n) (by omega)
  rw [Nat.add_assoc,run_add v.s U,run_add v.s U,hc.pos,hc.pos] at hp
  rw [Nat.add_assoc,run_add v.s U,run_add v.s U,hc.dir,hc.dir] at hd
  refine ⟨?_,hd⟩
  simp only [addPoint,Prod.mk.injEq] at hp
  exact Prod.ext (by omega) (by omega)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.axis_shadow
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.shadow_cross
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Copy.positive
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Copy.highway
