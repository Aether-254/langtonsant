import BasinGulfLedge
import BasinGulfVirgin

/-!
# The bounded branch has opposite signed records simultaneously

L is the least recurring rank; H is the greatest. In the transverse
frame the least recurring rank is −H. The two families of exact
fourteen-gap witnesses can be chosen arbitrarily far out, without
claiming they occur at the same time. Either sign's exclusion of
fixed-rank records would rule out this bounded branch.
-/
namespace LangtonsAnt.Basin.Gulf
open Reed Grid Cone

structure Paired (s : State) (w : Nat) (q : Bool) (L H : Int) : Prop where
  bounded : Band s q
  lower : Floor s q L
  upper : Floor (rotateState (Grid.roll q) s) (!q) (-H)
  gap : L+14≤H
  direct : Ledge s w q L
  transverse : Ledge (rotateState (Grid.roll q) s) w (!q) (-H)

variable {s : State} {w : Nat} {q : Bool} {L H : Int}

theorem Band.turn (b : Band s q) : Band (rotateState (Grid.roll q) s) (!q) := by
  obtain ⟨B,C,h⟩ := b
  refine ⟨-C,-B,?_⟩
  intro n
  rw [rank_turned]
  have := h n
  omega

theorem pair (h : Cap s w) (hw : w≤11) (hf : FiniteSupport s.board)
    (g : Gone s q) (hn : ¬EventuallyStandard s) (b : Band s q) :
    ∃ L H, Paired s w q L H := by
  obtain ⟨L,hl⟩ := b.floor
  obtain ⟨K,hk⟩ := b.turn.floor
  obtain ⟨T,ht⟩ := hk.1
  obtain ⟨n,hn',he⟩ := hl.high hf hn T
  have hu := ht n hn'
  rw [rank_turned] at hu
  refine ⟨L,-K,b,hl,by rwa [Int.neg_neg],by omega,ledge h hw hf g hn hl,?_⟩
  rw [Int.neg_neg]
  exact ledge (h.rotate _) hw (finiteSupport_rotate hf _) g.turn (fun hs => hn (restore hs)) hk

theorem Paired.band (p : Paired s w q L H) :
    ∃ T, ∀ n, T≤n → L≤rank s q n ∧ rank s q n≤H := by
  obtain ⟨A,ha⟩ := p.lower.1
  obtain ⟨B,hb⟩ := p.upper.1
  refine ⟨max A B,?_⟩
  intro n hn
  have h := hb n (by omega)
  rw [rank_turned] at h
  exact ⟨ha n (by omega),by omega⟩

theorem Paired.recur (p : Paired s w q L H) (T : Nat) :
    ∃ i j, T≤i ∧ i<j ∧ rank s q i=L ∧ rank s q j=H := by
  obtain ⟨i,hi,hi'⟩ := p.lower.2 T
  obtain ⟨j,hj,hj'⟩ := p.upper.2 (i+1)
  rw [rank_turned] at hj'
  exact ⟨i,j,hi,hj,hi',by omega⟩

theorem Paired.even (p : Paired s w q L H) : (H-L)%2=0 := by
  obtain ⟨_,_,X,y,_,a,ha⟩ := p.direct 0 0
  obtain ⟨_,_,U,b,_,c,hc⟩ := p.transverse 0 0
  have h₁ := a.first.origin
  have h₂ := c.first.origin
  cases q <;> cases hd : s.dir <;>
    simp [Mark,axisParity,weight,rotateState,Grid.roll,rotateDir,hd,rotatePoint,
      Direction.horizontal,Direction.left,Direction.right,sign] at h₁ h₂ <;> omega

theorem Paired.nonstandard (p : Paired s w q L H) : ¬EventuallyStandard s :=
  Samples.records p.direct |>.nonstandard

end LangtonsAnt.Basin.Gulf
