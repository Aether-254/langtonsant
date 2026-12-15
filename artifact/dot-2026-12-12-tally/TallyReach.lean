import TallyMap

/-!
# First contacts with slack

When at least one extra initial mark is allowed, every live query
inside the box must be covered. The overlap table costs at most
131 reads. In the two small cases where only 115 are available the
start phases are restricted enough to shorten the overlap bound.
-/
namespace LangtonsAnt.Pigment.Tally
open Dial Seal Fuse SpanRay Pocket Fourteen
set_option maxHeartbeats 0
variable {R C : Nat} {i : Fin 104} {p : Point}

def NearOK : Prop := ∀ (w : Fin 11) (x : Fin 8),
  let u := relay w.val x.val
  (u.1.val=0 ∧ u.2.val=0) ∨ (12≤u.1.val ∧ u.2.val≤94)

structure Chart : Prop where
  cardinal : CountOK
  cost : PriceOK
  few : SmallOK
  inner : NearOK

theorem inner_price (z : Chart) (a : 3≤R) (b : 12≤C) (e : capacity i≤R) (u : count i<C)
    {w : Fin 11} {x : Fin 8} (h : Handoff p (relay w.val x.val)) :
    ∃ k<toll R C, (run (face i) k).pos=p := by
  by_cases l : 131≤toll R C
  · obtain ⟨k,n,hit⟩ := soon (i:=i) h
    exact ⟨k,by omega,hit⟩
  have r : R=3 := by
    by_cases s : 4≤R
    · have t := roomy s b;omega
    omega
  subst R
  have cap : C≤13 := by
    by_cases c : 14≤C
    · have t := three c;omega
    omega
  have f := z.few i e (by omega)
  have t := baseline a b
  let q := relay w.val x.val
  obtain ⟨m,n,_⟩ := h
  change point q.1=p at m
  change shift 1 (point q.2)=p at n
  have d : (q.1.val=0 ∧ q.2.val=0) ∨ (12≤q.1.val ∧ q.2.val≤94) := z.inner w x
  rcases d with q0|bounds
  · have same : q.1=q.2 := Fin.ext (by omega)
    rw [same,←n] at m
    have h₁ := congrArg Prod.fst m
    simp only [shift] at h₁
    omega
  by_cases a₁ : i.val≤q.1.val
  · refine ⟨q.1.val-i.val,by omega,?_⟩
    rw [face,←run_add,show i.val+(q.1.val-i.val)=q.1.val by omega]
    exact (face_pose _).1.trans m
  refine ⟨104+q.2.val-i.val,by omega,?_⟩
  rw [face,←run_add,show i.val+(104+q.2.val-i.val)=104*1+q.2.val by omega,at_time,n]

theorem overlap (z : Chart) (a : 3≤R) (b : 12≤C) (e : capacity i≤R) (u : count i<C)
    (w : Fin 11) (d : Fin 2) (hw : weight p+2=w.val) (he : p.1%2=d.val)
    (l : SeedLive 2 (-2) p) (right : p.1≤(point (ray w d)).1) :
    ∃ k<toll R C, (run (face i) k).pos=p := by
  have maxX := (limits (ray w d)).2.1
  obtain ⟨x,_,_,st⟩ := l
  let q : Fin 8 := ⟨p.1.toNat,by omega⟩
  have r : 2+seedStart w.val≤q.val := by
    rw [show (weight p-(-2)).toNat=w.val by omega] at st
    simp only [q];omega
  have h := relays w d q (by simp only [q];omega) (by simp only [q];omega) r
  have eq : ((q.val:Int),(w.val:Int)-2-q.val)=p := by
    unfold weight at hw
    apply Prod.ext <;> simp only [q] <;> omega
  rw [eq] at h
  exact inner_price z a b e u (w:=w) (x:=q) h

#print axioms inner_price
#print axioms overlap
end LangtonsAnt.Pigment.Tally
