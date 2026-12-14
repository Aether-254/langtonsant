import PassagePaired

/-!
# The paired estimate for physical runs

A cut family on each side is evaluated at the same final time N.  Its
attainment may be earlier; i and j in the conclusion are independent.
-/
namespace LangtonsAnt.FinitePassage

theorem Witnessed.pullback {s : State} {r : Direction} {N : Nat}
    (h : Witnessed (rotateState r s) N) : Witnessed s N := by
  obtain ⟨u,P,v,hp,ht,_,hh,hc⟩ := h
  have hh' := hh.rotate (inverseRotation r)
  rw [rotateState_inverse] at hh'
  exact ⟨u,P,_,hp,ht,hh'.drift_ne_zero hp,hh',fun j => by
    simpa only [rotate_readColor] using hc j⟩

/-- A one-sided fresh region, without choosing a centered box. -/
structure FreshSide (s : State) (A : Int) : Prop where
  west : s.pos.1<A
  white : ∀ p : Point, A≤p.1 → s.board p=false

theorem FreshSide.distinct {s : State} {A : Int} {N : Nat}
    (h : FreshSide s A) (hn : ¬Witnessed s N) : DistinctThrough s A N := by
  intro n hN X Y hx hxy hy H J he
  obtain ⟨u,P,hp,hum,hh,hr⟩ := finite_passage_shift (s := s) (N := n)
    (Int.lt_of_lt_of_le h.west hx) hxy (fun p ht => h.white p (Int.le_trans hx ht)) hy he
  exact hn ⟨u,P,_,hp,by omega,hh.drift_ne_zero hp,hh,hr⟩

private theorem FreshSide.ledger {s : State} {A : Int} {N i : Nat}
    (h : FreshSide s A) (hn : ¬Witnessed s N) (hi : i≤N) :
    ∃ xs : List Int, xs.Nodup ∧ (∀ X ∈ xs, A≤X) ∧
      Span.Family N (max (reach s A i) (reach s A N)) (total s N xs) := by
  let W := max (reach s A i) (reach s A N)
  let xs := (List.range W).map fun j : Nat => A+j
  have hx : xs.Nodup :=
    List.nodup_iff_pairwise_ne.mpr ((List.nodup_iff_pairwise_ne.mp List.nodup_range).map
      (fun j : Nat => A+j) (fun _ _ h => by omega))
  have hc : ∀ X∈xs, A≤X ∧ ∃ t≤N, X≤(run s t).pos.1 := by
    intro X he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have ht := List.mem_range.mp hj
    unfold W reach at ht
    refine ⟨by omega,?_⟩
    by_cases h' : A+j≤(run s i).pos.1
    · exact ⟨i,hi,h'⟩
    exact ⟨N,Nat.le_refl _,by omega⟩
  refine ⟨xs,hx,fun X hX => (hc X hX).1,?_⟩
  have hh := Span.family h.west h.white (h.distinct hn) hx hc
  simpa only [xs,W,List.length_map,List.length_range] using hh

/-- Both penetration depths are charged together; the two observations
may occur in either order and need not be maximal. -/
theorem opposite_records {s : State} {A B : Int} {N i j : Nat}
    (he : FreshSide s A) (hw : FreshSide (rotateState .south s) B)
    (hn : ¬Witnessed s N) (hi : i≤N) (hj : j≤N) :
    recordCharge N*(reach s A i+reach (rotateState .south s) B j)≤N := by
  obtain ⟨xs,hx,ha,hh⟩ := he.ledger hn hi
  obtain ⟨ys,hy,hb,hg⟩ := hw.ledger (fun h => hn h.pullback) hj
  have hsep : 2≤A+B := by
    have h1 := he.west
    have h2 : -s.pos.1<B := hw.west
    omega
  have ht := opposite_flux s hsep N hx hy ha hb
  have hm := Span.paired hh hg (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hm

/-- An arbitrary initial x interval [a,b] covering the head and all
initial ink; there is no restriction on y. -/
theorem interval_records {s : State} {a b : Int} {N i j : Nat}
    (h₀ : a≤s.pos.1 ∧ s.pos.1≤b)
    (hb : ∀ p : Point, s.board p=true → a≤p.1 ∧ p.1≤b)
    (hn : ¬Witnessed s N) (hi : i≤N) (hj : j≤N) :
    recordCharge N*(((run s i).pos.1-b).toNat+(a-(run s j).pos.1).toNat)≤N := by
  have he : FreshSide s (b+1) := by
    refine ⟨by omega,fun p hp => Bool.eq_false_iff.mpr ?_⟩
    intro h
    have := hb p h;omega
  have hw : FreshSide (rotateState .south s) (1-a) := by
    refine ⟨show -s.pos.1<1-a by omega,fun p hp => Bool.eq_false_iff.mpr ?_⟩
    intro h
    have hh := hb (rotatePoint (inverseRotation .south) p) h
    change a≤ -p.1 ∧ -p.1≤b at hh
    omega
  have h := opposite_records he hw hn hi hj
  unfold reach at h
  rw [rotate_run] at h
  change recordCharge N*(((run s i).pos.1+1-(b+1)).toNat+
    (-(run s j).pos.1+1-(1-a)).toNat)≤N at h
  rw [show (run s i).pos.1+1-(b+1)=(run s i).pos.1-b by omega,
      show -(run s j).pos.1+1-(1-a)=a-(run s j).pos.1 by omega] at h
  exact h

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.Witnessed.pullback
#print axioms LangtonsAnt.FinitePassage.FreshSide.distinct
#print axioms LangtonsAnt.FinitePassage.opposite_records
#print axioms LangtonsAnt.FinitePassage.interval_records
