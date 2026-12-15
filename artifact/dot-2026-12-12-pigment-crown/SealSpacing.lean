import SealCrown

/-!
# Recovering orientation and elapsed time from two placements

A shifted repeated copy of the literal stencil on the same orbit
must use exactly the same rotation. Its displacement fixes the time
difference. The conclusion does not require waiting for either
the orbit or a detector to settle.
-/
namespace LangtonsAnt.Pigment.Seal
set_option maxHeartbeats 0
variable {s : State} {ps : List Point} {n m : Nat} {r r' : Direction} {v w : Point}

private theorem spin {d a b : Direction} (x : rotateDir a d=.east) (y : rotateDir b d=.east) :
    a=b := by
  cases d <;> cases a <;> cases b <;> first | rfl | contradiction

theorem Chart.spacing (c : Chart ps) (a : Mounted ps s n r v) (b : Mounted ps s m r' w)
    (le : n≤m) : ∃ k : Nat, m=n+104*k ∧ r'=r ∧ w=(v.1-2*(k:Int),v.2+2*(k:Int)) := by
  have slot := c.slot ⟨r,v,a⟩ ⟨r',w,b⟩
  let k := (m-n)/104
  have eq : m=n+104*k := by unfold k;omega
  obtain ⟨p,t⟩ := c.locks a
  obtain ⟨q,u⟩ := c.locks b
  obtain ⟨late,pos⟩ := t.blocks k
  rw [←run_add,←eq] at late pos
  rw [p,translate_run,rotate_run] at pos
  rw [translate_run,rotate_run] at q u late
  have same : r'=r := spin (d:=(run s m).dir) u.heading late.heading
  refine ⟨k,eq,same,?_⟩
  rw [same] at q
  simp only [translate,addPoint,Prod.mk.injEq] at pos q
  apply Prod.ext <;> simp only <;> omega

theorem crown_spacing (a : Mounted crown s n r v) (b : Mounted crown s m r' w) (le : n≤m) :
    ∃ k : Nat, m=n+104*k ∧ r'=r ∧ w=(v.1-2*(k:Int),v.2+2*(k:Int)) :=
  crown_chart.spacing a b le

theorem crown_unique (a : Mounted crown s n r v) (b : Mounted crown s n r' w) :
    r'=r ∧ w=v := by
  obtain ⟨k,e,same,z⟩ := crown_spacing a b (Nat.le_refl _)
  rw [show k=0 by omega] at z
  exact ⟨same,by simpa using z⟩

theorem crown_times (a : Mounted crown s n r v) (b : Mounted crown s m r' w)
    (le : n≤m) : (m:Int)-n=52*(v.1-w.1) ∧ (m:Int)-n=52*(w.2-v.2) := by
  obtain ⟨k,e,_,z⟩ := crown_spacing a b le
  rw [z]
  simp only
  omega

#print axioms Chart.spacing
#print axioms crown_spacing
#print axioms crown_unique
#print axioms crown_times
end LangtonsAnt.Pigment.Seal
