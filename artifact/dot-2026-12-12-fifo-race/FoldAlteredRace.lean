import FoldAlteredData

/-!
# A transient on the bit-mask graph

At horizon 102 the initial list is productive but lies one edge
outside the period-two circuit. At 101 even the initial vertex is
dead. The first race comparison is inconclusive; the second suffices
to recover the primitive law. The preperiod here is measured in
list edges, not physical trajectory steps.
-/

namespace LangtonsAnt.FreshPieces.Fold.Sample

private theorem sample_edge {l r : List Int} {q : Nat}
    (h : test (2,2) 104 l=true ∧ advance 104 l=r ∧ rise 104 l=1 ∧ delay 104 l=q)
    (hh : horizon (2,2) 104 l=102) :
    Code.observe 102 l=⟨r,1,q,true⟩ := by
  have hf : Fits 102 104 l :=
    (horizon_iff h.1).mp (Nat.le_of_eq hh) 0 (by decide)
  obtain ⟨hg,hd,hr,ha⟩ := test_fits h.1 hf
  rw [Code.observe_eq,hg,hd,hr,ha,h.2.1,h.2.2.1,h.2.2.2]

private theorem work {B : Nat} {l a b : List Int}
    (hl : Code.observe B l=⟨a,1,2,true⟩) (ha : Code.observe B a=⟨b,1,2,true⟩)
    (hb : Code.observe B b=⟨a,1,102,true⟩) (hne : a≠b) (hne' : l≠b) :
    Code.chase B l 1=.pending ∧ Code.chase B l 2=.met 2 ∧
      Code.forecast B l 2=some ⟨1,a,1,2,(2,2),104⟩ := by
  have h₁ : Code.chase B l 1=.pending := by
    simp only [Code.chase,Code.race,hl,ha,hne,ite_false,ite_true]
  have h₂ : Code.chase B l 2=.met 2 := by
    simp only [Code.chase,Code.race,hl,ha,hb,hne,ite_false,ite_true]
  refine ⟨h₁,h₂,?_⟩
  rw [Code.forecast,h₂]
  have he : Code.lead B l 2=1 := by
    simp only [Code.lead,Code.march,Code.align,Code.moveLeft,hl,ha,hb,hne',ite_false,
      ite_true,Bool.false_eq_true]
  have hp : Code.lap B a 2=2 := by
    rw [Code.lap,show 2-1=1 by rfl]
    simp only [Code.align,ha,hne,ite_false]
  simp only [Code.decode,he,Code.travel,Code.trace,hl,ha,hb,hp]
  rfl

def plan : Code.Plan := ⟨1,early,1,2,(2,2),104⟩

theorem altered_forecast :
    Code.chase 102 altered 1=.pending ∧ Code.chase 102 altered 2=.met 2 ∧
      Code.forecast 102 altered 2=some plan :=
  work altered_edge (sample_edge first sharp.1) (sample_edge second sharp.2)
    (by decide) (by decide)

theorem altered_productive {B : Nat} : Productive B altered ↔ 102≤B := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro hg
    have he : live 101 altered=true := h.mono (show B≤101 by omega) 0
    rw [altered_dead] at he;contradiction
  intro hb
  exact (Code.chase_met altered_forecast.2.1).1.mono hb

theorem altered_never (v : Point) (P : Nat) : test v P altered=false := by
  have hh := (Code.forecast_sound altered_forecast.2.2).first 0
  have he : ¬∃ w Q, test w Q altered=true := fun h => Nat.not_succ_le_zero 0 (hh.mpr h)
  exact Bool.eq_false_iff.mpr (fun h => he ⟨v,P,h⟩)

#print axioms altered_forecast
#print axioms altered_productive
#print axioms altered_never

end LangtonsAnt.FreshPieces.Fold.Sample
