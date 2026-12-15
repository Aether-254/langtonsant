import TallyReach

/-!
# Cover the entire affordable live zone

The count bound is used only to select a phase-specific price.
Actual agreement still follows from the trace cylinder, not from
an assumed uniqueness of the geometric template.
-/
namespace LangtonsAnt.Pigment.Tally
open Dial Fuse Seal Meter SpanRay Pocket
set_option maxHeartbeats 0
variable {s : State} {i : Fin 104} {p : Point} {b : Board} {n R C : Nat}

theorem contact (h : Chart) (a : 3≤R) (b : 12≤C) (size : capacity i≤R) (spare : count i<C)
    (z : Zone i.val p) (inside : Near (point i) R p) :
    ∃ k<toll R C, (run (face i) k).pos=p := by
  have pos := baseline a b
  rcases z with ⟨u,l,q⟩|live
  · refine ⟨u.val-i.val,by omega,?_⟩
    rw [face,←run_add,show i.val+(u.val-i.val)=u.val by omega]
    exact (face_pose _).1.trans q
  have band := (zone_band (i:=i) (p:=p) (Or.inr live)).2
  let w : Fin 11 := ⟨(weight p+2).toNat,by omega⟩
  let e : Fin 2 := ⟨(p.1%2).toNat,by omega⟩
  let j := ray w e
  have hw : weight p+2=w.val := by simp only [w];omega
  have he : p.1%2=e.val := by simp only [e];omega
  by_cases right : p.1≤(point j).1
  · exact overlap h a b size spare w e hw he live right
  obtain ⟨x,m,_⟩ := rays w e
  change weight (point j)+2=w.val at x
  change (point j).1%2=e.val at m
  let k := ((p.1-(point j).1)/2).toNat
  have gt : 0<k := by unfold k;omega
  have weight_eq : weight (point j)=weight p := by omega
  unfold weight at weight_eq
  have q : shift k (point j)=p := by
    apply Prod.ext <;> simp only [shift,k] <;> omega
  have lim := ray_deadline (j:=j) (k:=k) a b size spare (h.cost i w e) (by rw [q];exact inside)
  refine ⟨104*k+j.val-i.val,by omega,?_⟩
  rw [face,←run_add,show i.val+(104*k+j.val-i.val)=104*k+j.val by omega,at_time,q]

theorem lock_spare (h : Chart) (a : 3≤R) (c : 12≤C) (size : capacity i≤R)
    (spare : count i<C) (long : toll R C≤n)
    (old : Bounded (Dial.candidate i b) R) (w : Window (Dial.candidate i b) i n) :
    Reads i b := by
  have equal := (phase_prefix (b:=b) (i:=i) (n:=n)).mp w
  apply reads_iff.mpr
  apply copies_iff.mpr
  intro p z
  by_cases inside : Near (point i) R p
  · obtain ⟨k,l,e⟩ := contact h a c size spare z inside
    rw [←e]
    exact equal k (by omega)
  have blank : b p=false := Bool.eq_false_iff.mpr (fun c => inside (old _ c))
  have fit := (Pocket.fits_iff capacities).mpr size
  have miss : (face i).board p=false := Bool.eq_false_iff.mpr (fun c =>
    inside (fit p (mem_mask.mpr ⟨z,c⟩)))
  rw [blank,miss]

theorem force_spare (h : Chart) (a : 3≤R) (c : 12≤C) (size : capacity i≤R)
    (spare : count i<C) (long : toll R C≤n)
    (old : Bounded s R) (w : Window s i n) : Signal s i := by
  obtain ⟨r,v,u,e⟩ := SpanRay.normalize s i
  have old2 := old.change r v
  have m := w.change r v
  rw [e] at old2 m
  have g : Signal (Dial.candidate i u) i := lock_spare h a c size spare long old2 m
  rw [←e] at g
  intro k
  have x := g k
  rw [translate_readColor,rotate_readColor] at x
  exact x

#print axioms contact
#print axioms lock_spare
#print axioms force_spare
end LangtonsAnt.Pigment.Tally
