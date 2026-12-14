import FoldMaxGap

/-!
# Exact reset clocks and sharpness of the four-step correction

The early and late phase lists have the same terminal horizon 102,
but require respectively 98 and 54 reset steps. These are genuine
physical return durations. In particular the four-step subtraction
cannot be increased, even on primitive circuits.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s : State} {X Y : Int} {l : List Int} {t B : Nat}

theorem Snapshot.longest (h : Snapshot s X Y l t) (hb : 0<B)
    (hr : Settled B l) (hf : ¬Settled (B-1) l) :
    (∀ a r, Flight s X a r → r≤t → r-(a+1)≤B) ∧
      ∃ a r, Flight s X a r ∧ r≤t ∧ r-(a+1)=B := by
  have hh := h.settled_iff.mp hr
  refine ⟨hh,?_⟩
  apply Classical.byContradiction
  intro hn
  apply hf
  apply h.settled_iff.mpr
  intro a r he ht
  have hv := hh a r he ht
  have hu : r-(a+1)≠B := fun h' => hn ⟨a,r,he,ht,h'⟩
  omega

namespace Sample

private theorem ok_iff (B : Nat) (l : List Int) :
    (Code.plant B l).ok=true ↔ Settled B l := by
  rw [(Code.plant_spec B l).2.2,settled_iff]

private theorem previous_early : ¬Settled 97 early := by
  rw [←ok_iff]
  exact (by decide +kernel : (Code.plant 97 early).ok=false).symm ▸ Bool.false_ne_true

private theorem previous_late : ¬Settled 53 late := by
  rw [←ok_iff]
  exact (by decide +kernel : (Code.plant 53 late).ok=false).symm ▸ Bool.false_ne_true

theorem reset_early :
    preparation 104 (launch (fun _ => false) 0) early=98 := by
  have hs := test_settled first.1 (F:=104) (by omega)
  have hb := horizon_preterminal first.1 0
  rw [sharp.1,climb] at hb
  have hl : ¬preparation 104 (launch (fun _ => false) 0) early≤97 :=
    fun h => previous_early ((Ready.preparation_iff hs).mpr h)
  omega

theorem reset_late :
    preparation 104 (launch (fun _ => false) 0) late=54 := by
  have hs := test_settled second.1 (F:=104) (by omega)
  have hb := (Ready.preparation_iff hs).mp
    ((ok_iff 54 late).mp (by decide +kernel))
  have hl : ¬preparation 104 (launch (fun _ => false) 0) late≤53 :=
    fun h => previous_late ((Ready.preparation_iff hs).mpr h)
  omega

theorem early_return (h : Snapshot s X Y early t) :
    (∀ a r, Flight s X a r → r≤t → r-(a+1)≤98) ∧
      ∃ a r, Flight s X a r ∧ r≤t ∧ r-(a+1)=98 := by
  have hs := test_settled first.1 (F:=104) (by omega)
  exact h.longest (by decide) ((Ready.preparation_iff hs).mpr (Nat.le_of_eq reset_early))
    previous_early

theorem late_return (h : Snapshot s X Y late t) :
    (∀ a r, Flight s X a r → r≤t → r-(a+1)≤54) ∧
      ∃ a r, Flight s X a r ∧ r≤t ∧ r-(a+1)=54 := by
  have hs := test_settled second.1 (F:=104) (by omega)
  exact h.longest (by decide) ((Ready.preparation_iff hs).mpr (Nat.le_of_eq reset_late))
    previous_late

theorem sharp_slack :
    ∃ (s : State) (X Y : Int) (t a r : Nat), FiniteSupport s.board ∧
      Snapshot s X Y early t ∧ NoShorter s 104 ∧
      Flight s X a r ∧ r≤t ∧ r-(a+1)+4=horizon (2,2) 104 early := by
  have h := (test_complete first.1 (k:=52) (by decide)).snapshot
  obtain ⟨a,r,hf,ht,hr⟩ := (early_return h).2
  exact ⟨_,_,_,_,a,r,seed_finite _ _,h,(forced h (.inl rfl)).2,hf,ht,
    by rw [hr,sharp.1]⟩

#print axioms reset_early
#print axioms reset_late
#print axioms early_return
#print axioms late_return
#print axioms sharp_slack

end Sample
end LangtonsAnt.FreshPieces.Fold
