import RibbonTemplate

/-!
# Unclocked outputs at a common anonymous survey
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

namespace Survey

/-- Bounded observation since acceptance is NOT assumed. For a given
test type the decoder sees the current rectangle and a single k-valued
symbol. In particular it does not see N, t, the phase, or recent marks. -/
def Anonymous {α : Type} (out : State → Nat → α) (small : Bool) (K k : Nat) : Prop :=
  ∃ g : Survey → Fin k → α, ∀ (s : State) (a b c d : Int) (t N : Nat),
    K≤t → InkRectangle s a b c d → accepts small s a b c d t → portal small t+35≤N →
    ∃ i, g (survey s a b c d N) i=out s N

def colors (s : State) (N j : Nat) : Bool := readColor s (N+j)

theorem cycle_at (T : Nat) (r : Fin 104) :
    cycle T (T+(104+r.val))=r := by
  apply Fin.ext
  dsimp only [cycle]
  omega

/-- All profiles occur against a single rectangle. The test origin is
common, but the current time is T+104+r and must not be supplied to the
decoder together with that origin. -/
theorem exemplars (proof : Plans) (small : Bool) (K : Nat) :
    ∃ t≥K, ∃ f, ∀ (r : Fin 104) (q : Direction),
      ∃ (s : State) (a b c d : Int) (N : Nat),
        InkRectangle s a b c d ∧ accepts small s a b c d t ∧
        portal small t+35≤N ∧ survey s a b c d N=f ∧
        firstReads (colors s N)=template r ∧ profile (poses s N)=(q,template r) := by
  obtain ⟨t,ht,f,hf⟩ := cases_at small K 207
  refine ⟨t,ht,f,?_⟩
  intro r q
  let T := portal small t
  let N := T+(104+r.val)
  obtain ⟨s,a,b,c,d,hs,hh,hz,hd⟩ := hf (104+r.val) (by omega) q
  have hn : T+35≤N := by unfold N;omega
  have hx : firstReads (colors s N)=template r := by
    funext i
    have h := (present proof hs hh hn i.val).2
    rw [cycle_at T r] at h
    exact h
  refine ⟨s,a,b,c,d,N,hs,hh,hn,hz,hx,?_⟩
  rw [profile_poses,hd]
  exact congrArg (q,·) hx

theorem read_count (proof : Plans) (small : Bool) (K k : Nat) :
    Anonymous colors small K k ↔ 104≤k := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨t,ht,f,hf⟩ := exemplars proof small K
    refine surject_cost (fun i => firstReads (g f i)) template template_inj ?_
    intro r
    obtain ⟨s,a,b,c,d,N,hs,hh,hn,hz,hx,_⟩ := hf r .north
    obtain ⟨i,hi⟩ := hg s a b c d t N ht hs hh hn
    rw [hz] at hi
    exact ⟨i,(congrArg firstReads hi).trans hx⟩
  intro hk
  refine ⟨fun _ i j => certifiedColor (95+(i.val+j)),?_⟩
  intro s a b c d t N _ hs hh hn
  refine ⟨(cycle (portal small t) N).castLE hk,?_⟩
  funext j
  exact (present proof hs hh hn j).2.symm

end Survey

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.cycle_at
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.exemplars
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.read_count
