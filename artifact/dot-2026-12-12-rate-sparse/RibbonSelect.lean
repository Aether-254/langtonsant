import RibbonGrammar

/-!
# Bracketing any extra record on one parity

Between two required endpoints at gap two modulo four, an extra
record requires at least two extra records. We retain the first
one, the last one and the gap immediately before the last one.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe
variable {l r i j k : Nat} {f : Nat → Prop}

private theorem earliest {p : Nat → Prop} (h : p i) :
    ∃ m≤i, p m ∧ ∀ j<m, ¬ p j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases he : ∃ j<i, p j
    · obtain ⟨j,hj,hp⟩ := he
      obtain ⟨m,hm,hv⟩ := ih j hj hp
      exact ⟨m,by omega,hv⟩
    exact ⟨i,Nat.le_refl _,h,fun j hj hp => he ⟨j,hj,hp⟩⟩

theorem first_after (hl : f l) (hi : f i) (he : l%2=i%2) (ht : l<i) (hw : i-l≤94) :
    ∃ m≤i, Hop f l m := by
  obtain ⟨m,hm,⟨ht',he',hp⟩,hc⟩ :=
    earliest (p:=fun j => l<j ∧ l%2=j%2 ∧ f j) (i:=i) ⟨ht,he,hi⟩
  exact ⟨m,hm,ht',by omega,he',hl,hp,
    fun q hq hq' eq h => hc q hq' ⟨hq,eq.symm,h⟩⟩

theorem last_before (hi : f i) (hr : f r) (he : i%2=r%2) (ht : i<r) (hw : r-i≤94) :
    ∃ m≥i, Hop f m r := by
  obtain ⟨m,hm,⟨ht',he',hp⟩,hc⟩ :=
    earliest (p:=fun j => 0<j ∧ (r-j)%2=r%2 ∧ f (r-j)) (i:=r-i)
      ⟨by omega,by omega,by rw [show r-(r-i)=i by omega];exact hi⟩
  refine ⟨r-m,by omega,by omega,by omega,he',hp,hr,?_⟩
  intro q hq hq' eq h
  exact hc (r-q) (by omega) ⟨by omega,by omega,by rw [show r-(r-q)=q by omega];exact h⟩

theorem packet (g : Grammar f) (hl : f l) (hr : f r) (ht : l<r)
    (hw : r-l≤94) (hp : (r-l)%4=2) (hi : f i) (h₁ : l<i) (h₂ : i<r)
    (he : i%2=l%2) :
    ∃ x y z, Hop f l x ∧ Hop f y z ∧ Hop f z r ∧ x≤y := by
  obtain ⟨x,hx,ha⟩ := first_after hl hi he.symm h₁ (by omega)
  have hm := ha.lt
  have hx' := g.shape ha
  obtain ⟨z,hz,hb⟩ := last_before ha.right hr (by omega) (by omega) (by omega)
  have hz' := g.shape hb
  have hh := hb.lt
  obtain ⟨y,hy,hc⟩ := last_before ha.right hb.left (by omega) (by omega) (by omega)
  exact ⟨x,y,z,ha,hc,hb,hy⟩

theorem little (g : Grammar f) (hl : f l) (hr : f r) (ht : l<r)
    (hw : r-l≤14) (hp : (r-l)%4=2) : Hop f l r := by
  refine ⟨ht,by omega,by omega,hl,hr,?_⟩
  intro i h₁ h₂ he hi
  obtain ⟨x,y,z,ha,hb,hc,hh⟩ := packet g hl hr ht (by omega) hp hi h₁ h₂ he
  have h₃ := g.shape ha
  have h₄ := g.shape hb
  have h₅ := g.shape hc
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.first_after
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.last_before
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.packet
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.little
