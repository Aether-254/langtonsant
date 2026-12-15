import RibbonDoor

/-!
# Earliest admissible reentry bounds

The renewed budget is allowed to be larger than the genuine
remaining time. Only its upper-bound direction is used.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

variable {s : State} {f : Chart} {b : Batch} {i x y m u v n j k r : Nat}
  {next : Visit} {out : Finish}

theorem Flight.xjump (h : Flight s f b n)
    (hu : f.u s.pos=(u:Int)) (hv : f.v s.pos=(v:Int)) (hr : n≤r)
    (hit : backX b next (r/2) ((r+1)/2) u v x y m=true)
    (hj : j+k=n) (hl : Lane (run s j) f b i x y) (hm : m.testBit i=true)
    (hx : f.u (run s j).pos=(b.W:Int)-1)
    (hy : (b.H:Int)≤f.v (run s j).pos) (hd : face f (run s j).dir=0) :
    Progress (run s j) f b i k next out := by
  have hh := h.drop hj
  have he := hh.even_axis _ hd
  obtain ⟨hW,hwp,hhp⟩ := h.wide
  obtain ⟨hvb,hp⟩ := hh.budget
  obtain ⟨hu',hv'⟩ := h.reach hj
  obtain ⟨q,hq⟩ : ∃ q : Nat, f.v (run s j).pos=q :=
    ⟨(f.v (run s j).pos).toNat,by omega⟩
  have hkn : k≤n := by omega
  let A := r/2
  let B := (r+1)/2
  let dx := u+1-b.W
  have hdA : dx+k/2≤A := by
    clear h hv hit hj hl hm hy hd hh he hW hwp hhp hvb hp hv' hq
    unfold dx A;unfold Reach at hu';omega
  have hdB : dist v q + k/2 ≤ B-1 := by
    clear h hu hit hj hl hm hx hy hd hh hW hwp hhp hvb hp hu' hdA
    unfold B;unfold Reach at hv'
    change (v-q)+(q-v)+k/2≤(r+1)/2-1
    omega
  have hlq : b.H+(bif b.a then 1 else 0)≤q ∧
      (b.H+(bif b.a then 1 else 0))%2=q%2 := by
    clear h hu hv hr hit hj hl hm hd hh hW hvb hu' hv' hkn hdA hdB
    cases hz : b.a <;> simp only [hz,Bool.cond_true,Bool.cond_false,ite_true,
      Bool.false_eq_true,ite_false] at hp ⊢ <;> omega
  have htq : q≤min (A-dx) ((B-1+v)/2) := by
    clear h hu hv hr hit hj hl hm hx hy hd hh hW hwp hhp hp hu' hv' hkn hlq
    change (v-q)+(q-v)+k/2≤B-1 at hdB
    omega
  have hk' : k ≤ 2*min (A-dx) (B-1-dist v q)+1 := by
    clear h hu hv hr hit hj hl hm hx hy hd hh he hW hwp hhp hvb hp hu' hv' hq hkn hlq htq
    omega
  change (!(Nat.ble dx A) || byTwo (b.H+(bif b.a then 1 else 0)) (min (A-dx) ((B-1+v)/2))
    (fun q => next (2*min (A-dx) (B-1-dist v q)+1) (b.W-1) q 0 x y m))=true at hit
  rw [Nat.ble_eq.mpr (show dx≤A by omega)] at hit
  have ht := byTwo_mem (Bool.or_eq_true_iff.mp hit |>.resolve_left (by decide)) hlq.1 htq hlq.2
  rw [Progress,ite_eq_right (show ¬ k=0 by omega)]
  refine ⟨2*min (A-dx) (B-1-dist v q)+1,b.W-1,q,_,_,_,by omega,hq,hl,hm,hk',?_⟩
  rw [hd];exact ht

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Flight.xjump
