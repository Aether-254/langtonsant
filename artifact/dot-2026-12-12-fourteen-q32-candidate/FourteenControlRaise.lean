import FourteenControl

/-! A route may choose an internal budget below the available one. -/
namespace LangtonsAnt.Fourteen

theorem Control.raise {q q' : Nat} (data : Control q) (le : q≤q') : Control q' := by
  obtain ⟨G,act,L,R,lo,hi,first⟩ := data
  let H : Good := fun b a l r limit => ∃ k, k≤limit ∧ G b a l r k
  refine ⟨H,?_,L,R,lo,hi,?_⟩
  · intro b a l r limit ha h1 h14
    obtain ⟨k,hk,hg⟩ := ha
    obtain ⟨t,fuel,ht,hb,hr,hc⟩ := act _ _ _ _ _ hg h1 h14
    refine ⟨t,fuel,ht,Nat.le_trans hb hk,hr,?_⟩
    intro z h hz hh he
    obtain ⟨d,hd,P,Q,p,qv,next⟩ := hc z h hz hh he
    refine ⟨d,hd,P,Q,p,qv,?_⟩
    intro f u v f1 f14 ok hp hq
    exact ⟨t-d,Nat.le_refl _,next f u v f1 f14 ok hp hq⟩
  · intro f u v f1 f14 even hp hq
    exact ⟨q,le,first f u v f1 f14 even hp hq⟩

#print axioms Control.raise

end LangtonsAnt.Fourteen
