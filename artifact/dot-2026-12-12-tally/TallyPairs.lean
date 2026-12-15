import TallyStrike

/-!
# Delayed disagreements with equal initial counts and poses

When there is one spare site, add it either outside the live
region or at the first contact from the selected shot. For the
eleven-site cap the two minimum phases require a different pair:
keep just the ten earlier mandatory marks and one harmless site.
-/
namespace LangtonsAnt.Pigment.Tally
open Dial Seal Fuse Meter SpanRay
set_option maxHeartbeats 0
variable {R C n : Nat} {i : Fin 104}

def Pair (R C n : Nat) :=
  ∃ c f g, c≤C ∧ Twins n c f g ∧ Bounded f.toState R ∧ Bounded g.toState R

theorem spare_pair (z : Chart) (base : BaseOK) (a : 3≤R) (b : 12≤C) :
    Pair R C (toll R C-1) := by
  obtain ⟨⟨i,j,k⟩,w⟩ := winner base a b
  change Wins R C ⟨i,j,k⟩ at w
  obtain ⟨r,c,h,m,t⟩ := w
  have u := baseline a b
  obtain ⟨hit,early,off⟩ := arrival (k:=k) (i:=i) (j:=j) (t:=toll R C) h (by omega) t
  have fit := (Pocket.fits_iff Pocket.capacities).mpr r
  let p := shift k (point j)
  obtain ⟨q,inside,unused,good⟩ := Pocket.harmless a i
  have window : Window (shape i (p::mask i)).toState i (toll R C-1) :=
    avoid (fun k _ => bare_signal i k) early
  have v : Zone i.val p := zone_iff.mpr ⟨_,hit⟩
  refine ⟨(mask i).length+1,shape i (q::mask i),shape i (p::mask i),
    by rw [←z.cardinal i];exact c,
    ⟨List.nodup_cons.mpr ⟨unused,rewind_nodup _⟩,
      List.nodup_cons.mpr ⟨off,rewind_nodup _⟩,rfl,rfl,rfl,rfl,?_,⟨i,good⟩,?_⟩,
    Pocket.extra_bound fit inside,Pocket.extra_bound fit m⟩
  · exact fun k h => (good k).trans (window k h).symm
  rintro ⟨j,h⟩
  obtain ⟨k,_,ne⟩ := from_one_more v off
  exact ne (pinned h.periodic window (by omega) k)

def TightOK : Prop :=
  cost 12 79=10 ∧ point 12=(2,0) ∧ point 83=(3,0) ∧
    Pocket.capacity 12≤3 ∧ Pocket.capacity 83≤4

theorem short_pair (i : Fin 104) (which : i.val=12 ∨ i.val=83)
    (fit : Pocket.Fits i R) (near : Near (point i) R Meter.spare)
    (time : 5<n) (bound : n≤116) (bill : cost i n=10) : Pair R 11 n := by
  have low : (mask i).length=11 := (cardinal i).2.2.1.mpr which
  have fee10 : (fee i n).length=10 := bill
  have blank : Meter.spare∉fee i n := fun x => spare_not i (sub_mask bound x)
  let g := shape i (Meter.spare::fee i n)
  have early : Window g.toState i n := by
    apply avoid (ps:=fee i n) (incurs bound)
    intro k _ eq
    exact unused i (zone_iff.mpr ⟨k,eq⟩)
  have count : g.black.length=11 := by
    change (Meter.spare::fee i n).length=11
    rw [List.length_cons,fee10]
  have left : Bounded (bare i).toState R := fun p m => fit p (of_decide_eq_true m)
  have right : Bounded g.toState R := by
    intro p m
    have z : p∈Meter.spare::fee i n := of_decide_eq_true m
    rcases List.mem_cons.mp z with rfl|e
    · exact near
    exact fit p (sub_mask bound e)
  refine ⟨11,bare i,g,by decide,⟨rewind_nodup _,List.nodup_cons.mpr ⟨blank,fee_nodup i n⟩,
    low,count,rfl,rfl,?_,⟨i,bare_signal i⟩,?_⟩,left,right⟩
  · exact fun k u => (bare_signal i k).trans (early k u).symm
  rintro ⟨j,h⟩
  have same : j=i := by
    have e := (h 5).symm.trans (early 5 time)
    rcases h.rigid (Nat.le_of_eq count) with ⟨a,_⟩|⟨a,_⟩ <;> rcases which with x|x
    · exact Fin.ext (a.trans x.symm)
    · rw [a,x] at e; exact (known_fees.2.2.2 e).elim
    · rw [a,x] at e; exact (known_fees.2.2.2 e.symm).elim
    exact Fin.ext (a.trans x.symm)
  rw [same] at h
  have all := (match_list (i:=i) (ps:=Meter.spare::fee i n)).mp h
  have sub : mask i ⊆ fee i n := by
    intro p m
    rcases List.mem_cons.mp (all.1 m) with rfl|u
    · exact (spare_not i m).elim
    exact u
  have nd : (mask i).Nodup := rewind_nodup _
  have lim := nd.length_le_of_subset sub
  omega

#print axioms spare_pair
#print axioms short_pair
end LangtonsAnt.Pigment.Tally
