import FourteenWindowRims

/-!
# Matching near-rim and rim windows

Cut the prefix at its first far hit. An odd-site white read gives
two distinct heights on the same neighboring even level. At least one
of those visits is strictly before the first far hit, so that level
cannot be the far endpoint. This removes the extra right-hand column.
-/
namespace LangtonsAnt.Fourteen.Window
set_option maxHeartbeats 0

variable {s : State} {B X : Int} {q N n : Nat}

def Prior (s : State) (N : Nat) (u v : Int) : Prop :=
  ∃ i<N, lambda (run s i).pos=u ∧ weight (run s i).pos=v

private theorem occurrence {c v target : Int}
    (firstHit : lambda (run s n).pos=target)
    (hn : n≤N) (hv : Within s n c v) (hc : c<target) :
    Prior s N c v := by
  obtain ⟨i,hi,he,hh⟩ := hv
  have lt : i<n := by
    by_cases h : i=n
    · rw [h,firstHit] at he;omega
    · omega
  exact ⟨i,by omega,he,hh⟩

private theorem beam_of_rail {u : Int}
    (hw : lambda s.pos < 2*X-B-7)
    (fresh : ∀ p, 2*X-B-7 ≤ lambda p → B≤weight p → weight p≤B+16 → s.board p=false)
    (ha : (B+1)%2=axisParity s)
    (hn : n≤N) (far : lambda (run s n).pos=2*(X+(q:Int))-B)
    (before : ∀ i<n, lambda (run s i).pos < 2*(X+(q:Int))-B)
    (hu : u=B+1 ∨ u=B+15)
    (rail : ∃ j<q+4, Within s n (Rail X B j) u) :
    ∃ j<q+4, Prior s N (Beam X B j) (u-1) ∧ Prior s N (Beam X B j) (u+1) := by
  obtain ⟨j,hj,hv⟩ := rail
  have h0 : lambda s.pos<Rail X B j := by unfold Rail;omega
  have h1 : Rail X B j<lambda (run s n).pos := by unfold Rail;omega
  have h2 : ∀ p, lambda p=Rail X B j → weight p=u → s.board p=false := by
    intro p hp he
    unfold Rail at hp
    exact fresh _ (by omega) (by omega) (by omega)
  obtain ⟨c,hc,lo,hi⟩ := adjacent_pair hv h0 h1 h2 (by omega)
  have prior : c<2*(X+(q:Int))-B := by
    obtain ⟨a,a1,a2,a3⟩ := lo
    obtain ⟨b,b1,b2,b3⟩ := hi
    by_cases lt : a<n
    · rw [←a2];exact before a lt
    have lt' : b<n := by
      by_cases eq : a=b
      · rw [eq] at a3;omega
      · omega
    rw [←b2];exact before b lt'
  obtain ⟨k,hk,eq⟩ : ∃ k<q+4, Beam X B k=c := by
    unfold Rail at hc
    rcases hc with e|e
    · exact ⟨j,hj,by unfold Beam;omega⟩
    · exact ⟨j+1,by omega,by unfold Beam;omega⟩
  rw [←eq] at lo hi prior
  exact ⟨k,hk,occurrence far hn lo prior,occurrence far hn hi prior⟩

/-- In the same q+4 even levels, the low rim and its next interior even
height occur together, and so do the analogous two high levels. No
condition is imposed outside the q+4 odd guard levels. -/
theorem paired_rims (data : Control q) (ns : ¬EventuallyStandard s)
    (hw : lambda s.pos < 2*X-B-7)
    (fresh : ∀ p, 2*X-B-7 ≤ lambda p → B≤weight p → weight p≤B+16 → s.board p=false)
    (ha : (B+1)%2=axisParity s)
    (hg : ∀ i≤N, ∀ j : Nat, j<q+4 → lambda (run s i).pos=Rail X B j →
      B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16)
    (far : 2*(X+(q:Int))-B ≤ lambda (run s N).pos) :
    (∃ j<q+4, Prior s N (Beam X B j) B ∧ Prior s N (Beam X B j) (B+2)) ∧
    (∃ j<q+4, Prior s N (Beam X B j) (B+14) ∧ Prior s N (Beam X B j) (B+16)) := by
  obtain ⟨n,_,hn,hit,early⟩ := first (X:=X+q) (B:=B) (by omega) far
  obtain ⟨l,r⟩ := both_rails (X:=X) (B:=B) (N:=n) data ns (by omega)
    (fun p hp hb ht => fresh p (by omega) hb ht) ha
    (fun i hi => hg i (by omega)) (by omega)
  have a := beam_of_rail hw fresh ha hn hit early (Or.inl rfl) l
  have b := beam_of_rail hw fresh ha hn hit early (Or.inr rfl) r
  rw [show B+1-1=B by omega,show B+1+1=B+2 by omega] at a
  rw [show B+15-1=B+14 by omega,show B+15+1=B+16 by omega] at b
  exact ⟨a,b⟩

theorem paired_rims32 (data : Control 32) (ns : ¬EventuallyStandard s)
    (hw : lambda s.pos < 2*X-B-7)
    (fresh : ∀ p, 2*X-B-7 ≤ lambda p → B≤weight p → weight p≤B+16 → s.board p=false)
    (ha : (B+1)%2=axisParity s)
    (hg : ∀ i≤N, ∀ j : Nat, j<36 → lambda (run s i).pos=Rail X B j →
      B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16)
    (far : 2*(X+32)-B ≤ lambda (run s N).pos) :
    (∃ j<36, Prior s N (Beam X B j) B ∧ Prior s N (Beam X B j) (B+2)) ∧
    (∃ j<36, Prior s N (Beam X B j) (B+14) ∧ Prior s N (Beam X B j) (B+16)) :=
  paired_rims data ns hw fresh ha hg (by omega)

#print axioms paired_rims
#print axioms paired_rims32

end LangtonsAnt.Fourteen.Window
