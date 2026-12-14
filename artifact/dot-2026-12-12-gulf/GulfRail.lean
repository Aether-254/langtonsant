import GulfTrio

/-! # The two possible normalized facing shapes on an unaligned row -/
namespace LangtonsAnt.RankPorts.Gulf
open TwoCellDiagonal OddTransit
open Ray (Roster)
open Triad (Rail rail rail_eq)
variable {t : Int} {s : Bool}
variable (w : Vault.Word)

private theorem same_rail {i j : Nat} (h : predecessor w.P w.read i j) :
    rail w.anchor (wordPos w.read j) = rail w.anchor (wordPos w.read i) := by
  have he := Light.lane_prior_eq h
  simp only [Light.lane,w.drift,Triad.vector] at he
  apply (rail_eq _ _ _).mpr
  have hi := (rail_eq w.anchor (wordPos w.read i) _).mp rfl
  omega

private theorem offset (q : Roster w.P w.read t) (ha : q.align=false) :
    (rail w.anchor (wordPos w.read q.up)).val ≠
      ((rail w.anchor (wordPos w.read q.down)).val+1)%3 := by
  have hu := (rail_eq w.anchor (wordPos w.read q.up) _).mp rfl
  have hd := (rail_eq w.anchor (wordPos w.read q.down) _).mp rfl
  simp only [Roster.align,Light.lane,Light.right,w.drift,Triad.vector,
    decide_eq_false_iff_not] at ha
  omega

private theorem palette (q : Roster w.P w.read t) (ha : q.align=false)
    (hr : rail w.anchor (wordPos w.read (into q s false))=.red) :
    (rail w.anchor (wordPos w.read q.up)=.red ∧ rail w.anchor (wordPos w.read q.down)=.red) ∨
    (s=true ∧ rail w.anchor (wordPos w.read q.up)=.red ∧
      rail w.anchor (wordPos w.read q.down)=.blue) ∨
    (s=false ∧ rail w.anchor (wordPos w.read q.up)=.gold ∧
      rail w.anchor (wordPos w.read q.down)=.red) := by
  have he := offset w q ha
  cases s
  · change rail w.anchor (wordPos w.read q.down)=.red at hr
    rw [hr] at he
    cases e : rail w.anchor (wordPos w.read q.up) <;> simp [e,hr,Rail.val] at he ⊢
  · change rail w.anchor (wordPos w.read q.up)=.red at hr
    rw [hr] at he
    cases e : rail w.anchor (wordPos w.read q.down) <;> simp [e,hr,Rail.val] at he ⊢

theorem incident (q : Roster w.P w.read t) (he : (q.extra s).length=0)
    (hm : q.matched s=2) (ha : q.align=false)
    (hr : rail w.anchor (wordPos w.read (into q s false))=.red) :
    face w s t=coupled ∨ face w s t=separate s := by
  have hu := same_rail w q.wu_pre
  have hd := same_rail w q.wd_pre
  have hc := palette w q ha hr
  simp only [face,Triad.shape,fun a l => tally w q a l he hm,List.countP_cons,List.countP_nil,
    hu,hd]
  rcases hc with ⟨h₁,h₂⟩|⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩
  · left
    cases s <;> simp [into,h₁,h₂] <;> rfl
  · right
    simp [into,h₁,h₂]
    rfl
  · right
    simp [into,h₁,h₂]
    rfl

end LangtonsAnt.RankPorts.Gulf
