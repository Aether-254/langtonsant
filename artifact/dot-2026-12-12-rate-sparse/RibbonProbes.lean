import RibbonSelect

/-!
# Elimination of hidden records with a few probes per gap

In an A gap only eight potential first extra offsets need checking.
In a B gap check ten possible first offsets plus two possible last
ones. The last two tests avoid any dependence on what occurs after
the right-hand record.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe
variable {u v l r i : Nat} {f : Nat → Prop}

def cand (l i limit : Nat) : Prop :=
  (i-l=10 ∨ 30≤i-l) ∧ (i-l)%4=2 ∧ i-l≤limit

theorem longA (g : Grammar f) (ha : Hop f u l) (hb : Hop f r v)
    (he : l-u=14) (hh : r-l=90) (hm : v-r=14)
    (hn : ∀ i, cand l i 54 → ¬ f i) : Hop f l r := by
  refine ⟨by omega,by omega,by omega,ha.right,hb.left,?_⟩
  intro i h₁ h₂ hp hi
  obtain ⟨x,y,z,hx,hy,hz,hxy⟩ :=
    packet g ha.right hb.left (by omega) (by omega) (by omega) hi h₁ h₂ hp
  have hs := g.shape hx
  have ht := g.next ha hx (by omega)
  have hl : 58≤x-l := by
    by_cases h : x-l≤54
    · exact (hn x ⟨ht,hs.2,h⟩ hx.right).elim
    omega
  have hz' : 18≤r-z := by
    have h := g.shape hz
    by_cases hw : r-z≤14
    · have := g.next hz hb hw
      omega
    omega
  have hy' := g.shape hy
  have hu := g.next hy hz (by omega)
  omega

theorem longB (g : Grammar f) (ha : Hop f u l) (hr : f r)
    (he : l-u=10) (hh : r-l=94)
    (hn : ∀ i, cand l i 62 → ¬ f i)
    (h₆ : ¬ f (r-6)) (h₁₀ : ¬ f (r-10)) : Hop f l r := by
  refine ⟨by omega,by omega,by omega,ha.right,hr,?_⟩
  intro i h₁ h₂ hp hi
  obtain ⟨x,y,z,hx,hy,hz,hxy⟩ :=
    packet g ha.right hr (by omega) (by omega) (by omega) hi h₁ h₂ hp
  have hs := g.shape hx
  have ht := g.next ha hx (by omega)
  have hl : 66≤x-l := by
    by_cases h : x-l≤62
    · exact (hn x ⟨ht,hs.2,h⟩ hx.right).elim
    omega
  have hz' : 14≤r-z := by
    have h := g.shape hz
    have hw : z≠r-6 := fun h => h₆ (h ▸ hz.left)
    have hu : z≠r-10 := fun h => h₁₀ (h ▸ hz.left)
    omega
  have hy' := g.shape hy
  have hu := g.next hy hz (by omega)
  omega

theorem firstB (g : Grammar f) (h : f 47) (hn : ∀ i, i≤41 → i%4=1 → ¬ f i)
    (hi : i<47) (hp : i%2=1) : ¬f i := by
  intro hh
  obtain ⟨j,hj,hb⟩ := last_before hh h (by omega) hi (by omega)
  have := g.shape hb
  exact hn j (by omega) (by omega) hb.left

theorem lastA (g : Grammar f) (h : Hop f 416 430) (hn : ¬ f 440 ∧ ¬ f 460)
    (hl : 430<i) (hi : i<464) (hp : i%2=0) : ¬ f i := by
  intro hh
  obtain ⟨j,hj,ha⟩ := first_after h.right hh (by omega) hl (by omega)
  have h₁ := g.shape ha
  have h₂ := g.next h ha (by decide)
  have hm : j≠440 := fun he => hn.1 (he ▸ ha.right)
  have hk : j≠460 := fun he => hn.2 (he ▸ ha.right)
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.longA
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.longB
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.firstB
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.lastA
