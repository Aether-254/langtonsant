import FoldSnapshot

/-!
# Finite one-cut trigger

A prepared list survives precisely when the current physical
arrival is the last one. A successful FIFO test supplies both
preparation and survival. Therefore a match *already observed*
at any east crossing forces the whole translation starting there,
not just after a further unknown burn-in.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {s u : State} {X Y : Int} {F t P : Nat} {l : List Int} {v : Point}

theorem mirror_reference (h : Mirrors 0 v u (run s t))
    (hs : ∀ i, 0≤(run u i).pos.1) : Reference s t v u := by
  intro i
  have hm := mirror_prefix (n:=i) h (fun j _ => hs j)
  rw [←run_add] at hm
  refine ⟨hm,?_⟩
  rw [readColor,readColor,hm.1]
  exact hm.2.2 _ (hs i)

theorem Snapshot.reference (h : Snapshot s X Y l t) (hr : Settled F l)
    (hs : Survives F l) : Reference s t (X,Y) (seed F l) :=
  mirror_reference (h.restore hr (Int.le_refl 0)).1 hs

theorem Snapshot.last_iff (h : Snapshot s X Y l t) (hr : Settled F l) :
    LastEastCrossing s X (t-1) ↔ Survives F l := by
  have := h.positive
  constructor
  · intro hl j
    have hm := (h.restore hr (Int.le_refl 0)).1
    have hu := mirror_from_source hm (show t≤t+j by omega)
      (fun i hi _ => hl.2 i (by omega))
    have hx := congrArg Prod.fst hu.1
    rw [show t+j-t=j by omega] at hx
    have he := hl.2 (t+j) (by omega)
    simp only [East,addPoint] at he hx
    omega
  intro hs
  refine ⟨h.enter,?_⟩
  intro j hj
  have hx := congrArg Prod.fst (h.reference hr hs (j-t)).1.1
  rw [show t+(j-t)=j by omega] at hx
  simp only [East,addPoint] at hx ⊢
  have := hs (j-t)
  omega

theorem Snapshot.of_last (h : Snapshot s X Y l t) (hl : LastEastCrossing s X (t-1)) :
    Complete s X Y l t := by
  refine ⟨h.before,h.white,h.positive,hl,t,?_⟩
  intro n hn
  have := h.positive
  rw [entries_flat hn (fun i hi _ hc => hc.1 (hl.2 i (by omega)))]
  exact h.list

theorem Snapshot.complete (h : Snapshot s X Y l t) (hr : Settled F l)
    (hs : Survives F l) : Complete s X Y l t :=
  h.of_last ((h.last_iff hr).mpr hs)

theorem Complete.survives (h : Complete s X Y l t) (hr : Settled F l) : Survives F l :=
  (h.snapshot.last_iff hr).mp h.last

theorem test_survives (ht : test v P l=true) : Survives P l := by
  obtain ⟨hm,hp⟩ := test_positive ht
  exact fun i => ((test_tile ht).lift hp (Int.le_of_lt hm) i).1

theorem Snapshot.trigger (h : Snapshot s X Y l t) (ht : test v P l=true) :
    Complete s X Y l t ∧ HighwayFrom s t P v := by
  have hc := h.complete (test_settled ht (by omega)) (test_survives ht)
  exact ⟨hc,hc.test_highway ht⟩

#print axioms mirror_reference
#print axioms Snapshot.reference
#print axioms Snapshot.last_iff
#print axioms Snapshot.complete
#print axioms Complete.survives
#print axioms test_survives
#print axioms Snapshot.trigger

end LangtonsAnt.FreshPieces.Fold
