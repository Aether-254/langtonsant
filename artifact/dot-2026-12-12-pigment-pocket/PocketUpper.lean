import PocketFront

/-!
# A color classifier valid at all radii

Retain an offset only if its minimum realization fits the supplied
radius. For these offsets the finite prefix sees every possibly
ambiguous cell. The rest of the live set is known white.
-/
namespace LangtonsAnt.Pigment.Pocket
open Dial Fuse Seal Meter SpanRay
set_option maxHeartbeats 0
variable {s : State} {i : Fin 104} {p : Point} {b : Board} {n R : Nat}

structure Plan : Prop where
  size : CapacityOK
  corners : CornerOK
  rates : RateOK
  overlap : RelayOK

theorem short_contact (h : Plan) (r : R∈radii) (size : capacity i≤R)
    (z : Zone i.val p) (inside : Near (point i) R p) :
    ∃ k<budget R, (run (face i) k).pos=p := by
  have pos := positive r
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
  · obtain ⟨k,l,q⟩ := nearby (i:=i) h.overlap w e hw he live right
    exact ⟨k,by omega,q⟩
  obtain ⟨b,m,_⟩ := rays w e
  change weight (point j)+2=w.val at b
  change (point j).1%2=e.val at m
  let k := ((p.1-(point j).1)/2).toNat
  have gt : 0<k := by unfold k;omega
  have weight_eq : weight (point j)=weight p := by omega
  unfold weight at weight_eq
  have q : shift k (point j)=p := by
    apply Prod.ext <;> simp only [shift,k] <;> omega
  obtain ⟨a,t,u⟩ := h.corners R r i size
  have lim := price (j:=j) (k:=k) u (h.rates R r w e a t) (by rw [q];exact inside)
  refine ⟨104*k+j.val-i.val,by omega,?_⟩
  rw [face,←run_add,show i.val+(104*k+j.val-i.val)=104*k+j.val by omega,at_time,q]

theorem contact (h : Plan) (size : capacity i≤R)
    (z : Zone i.val p) (inside : Near (point i) R p) :
    ∃ k<budget R, (run (face i) k).pos=p := by
  have low := (h.size i).1
  by_cases e : 7≤R
  · rw [large e]
    exact in_time SpanRay.corners rays e z inside
  exact short_contact h (small.mpr (by omega)) size z inside

theorem lock (h : Plan) (size : capacity i≤R) (long : budget R≤n)
    (old : Bounded (Dial.candidate i b) R) (w : Window (Dial.candidate i b) i n) :
    Reads i b := by
  have equal := (phase_prefix (b:=b) (i:=i) (n:=n)).mp w
  apply reads_iff.mpr
  apply copies_iff.mpr
  intro p a
  by_cases inside : Near (point i) R p
  · obtain ⟨k,l,e⟩ := contact h size a inside
    rw [←e]
    exact equal k (by omega)
  have blank : b p=false := Bool.eq_false_iff.mpr (fun c => inside (old _ c))
  have fit := (fits_iff h.size).mpr size
  have miss : (face i).board p=false := Bool.eq_false_iff.mpr (fun c =>
    inside (fit p (mem_mask.mpr ⟨a,c⟩)))
  rw [blank,miss]

theorem force (h : Plan) (size : capacity i≤R) (long : budget R≤n)
    (old : Bounded s R) (w : Window s i n) : Signal s i := by
  obtain ⟨r,v,c,e⟩ := SpanRay.normalize s i
  have a := old.change r v
  have m := w.change r v
  rw [e] at a m
  have g : Signal (Dial.candidate i c) i := lock h size long a m
  rw [←e] at g
  intro k
  have x := g k
  rw [translate_readColor,rotate_readColor] at x
  exact x

def screen (R : Nat) (xs : List Bool) : Bool :=
  (List.finRange 104).any fun i => decide (capacity i≤R) && xs == motif i xs.length

theorem possible (h : Plan) (long : budget R≤n) (old : Bounded s R) :
    screen R (sample s n)=true ↔ Immediate s := by
  have size : (sample s n).length=n := by simp [sample]
  simp only [screen,size,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,motif_iff]
  constructor
  · rintro ⟨j,l,w⟩
    exact ⟨j,force h l long old w⟩
  rintro ⟨j,g⟩
  exact ⟨j,(fits_iff h.size).mp (necessary old g),fun k _ => g k⟩

#print axioms short_contact
#print axioms contact
#print axioms lock
#print axioms force
#print axioms possible
end LangtonsAnt.Pigment.Pocket
