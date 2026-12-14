import FourteenWindowPulse

/-!
# Irreversible rim marks within the observed prefix

A mark here records a genuine singleton visit and a color persisting
from the next time through the endpoint. No freshness hypothesis is
needed for the particular rim cell: every interior rim visit has to
read white by the two neighboring odd-level tests.
-/
namespace LangtonsAnt.Fourteen.Window
set_option maxHeartbeats 0

variable {s : State} {B X : Int} {q N j : Nat}

private theorem stays {p : Point}
    (reads : ∀ i<N, (run s i).pos=p → readColor s i=false)
    (touch : ∃ i<N, (run s i).pos=p) :
    (run s N).board p=true := by
  induction N with
  | zero => obtain ⟨i,h,_⟩ := touch;omega
  | succ n ih =>
    change flip (run s n).board (run s n).pos p=true
    by_cases e : (run s n).pos=p
    · have w := reads n (by omega) e
      change (run s n).board (run s n).pos=false at w
      rw [e] at w ⊢
      simp [flip,w]
    · rw [flip_other _ (Ne.symm e)]
      obtain ⟨i,hi,he⟩ := touch
      exact ih (fun a h => reads a (by omega))
        ⟨i,by by_cases h : i=n; · subst i;contradiction
              omega,he⟩

private theorem no_repeat {p : Point} {i k : Nat}
    (reads : ∀ a<N, (run s a).pos=p → readColor s a=false)
    (hi : (run s i).pos=p) (hk : (run s k).pos=p) (lt : i<k) (h : k<N) :
    False := by
  have black := stays (N:=k) (fun a ha => reads a (by omega)) ⟨i,lt,hi⟩
  have white := reads k h hk
  change (run s k).board (run s k).pos=false at white
  rw [hk,black] at white
  contradiction

def Lamp (s : State) (N : Nat) (c v : Int) : Prop :=
  ∃ p, lambda p=c ∧ weight p=v ∧ (run s N).board p=true ∧
    ∃ t<N, (run s t).pos=p ∧
      (∀ k<N, (run s k).pos=p → k=t) ∧
      ∀ k, t<k → k≤N → (run s k).board p=true

theorem mark {v : Int} (G : OuterGuard q X B s N) (ha : (B+1)%2=axisParity s)
    (hw : lambda s.pos<2*X-B-8)
    (hj : j<q+4) (atRim : v=B ∨ v=B+16)
    (touch : Prior s N (Beam X B j) v) :
    Lamp s N (Beam X B j) v := by
  obtain ⟨i,hi,hc,hv⟩ := touch
  have reads : ∀ a<N, (run s a).pos=(run s i).pos → readColor s a=false := by
    intro a h e
    cases a with
    | zero =>
      rw [run_zero] at e
      rw [←e] at hc
      unfold Beam at hc
      omega
    | succ k =>
      exact (pulse G ha hj h (by rw [e,hc]) (by rw [e,hv];exact atRim)).1
  refine ⟨_,hc,hv,stays reads ⟨i,hi,rfl⟩,i,hi,rfl,?_,?_⟩
  · intro k hk he
    by_cases lt : i<k
    · exact (no_repeat reads rfl he lt hk).elim
    by_cases gt : k<i
    · exact (no_repeat reads he rfl gt hi).elim
    omega
  · intro k lt le
    exact stays (fun a h => reads a (by omega)) ⟨i,lt,rfl⟩

theorem lit_rims (data : Control q) (ns : ¬EventuallyStandard s)
    (hw : lambda s.pos < 2*X-B-8)
    (fresh : ∀ p, 2*X-B-7 ≤ lambda p → B≤weight p → weight p≤B+16 → s.board p=false)
    (ha : (B+1)%2=axisParity s) (G : OuterGuard q X B s N)
    (far : 2*(X+(q:Int))-B ≤ lambda (run s N).pos) :
    (∃ j<q+4, Lamp s N (Beam X B j) B ∧ Prior s N (Beam X B j) (B+2)) ∧
    (∃ j<q+4, Prior s N (Beam X B j) (B+14) ∧ Lamp s N (Beam X B j) (B+16)) := by
  obtain ⟨⟨i,hi,l,r⟩,⟨k,hk,t,u⟩⟩ :=
    paired_rims data ns (by omega) fresh ha G.shrink far
  exact ⟨⟨i,hi,mark G ha hw hi (Or.inl rfl) l,r⟩,
    ⟨k,hk,t,mark G ha hw hk (Or.inr rfl) u⟩⟩

theorem lit_rims32 (data : Control 32) (ns : ¬EventuallyStandard s)
    (hw : lambda s.pos < 2*X-B-8)
    (fresh : ∀ p, 2*X-B-7 ≤ lambda p → B≤weight p → weight p≤B+16 → s.board p=false)
    (ha : (B+1)%2=axisParity s) (G : OuterGuard 32 X B s N)
    (far : 2*(X+32)-B ≤ lambda (run s N).pos) :
    (∃ j<36, Lamp s N (Beam X B j) B ∧ Prior s N (Beam X B j) (B+2)) ∧
    (∃ j<36, Prior s N (Beam X B j) (B+14) ∧ Lamp s N (Beam X B j) (B+16)) :=
  lit_rims data ns hw fresh ha G (by omega)

#print axioms mark
#print axioms lit_rims
#print axioms lit_rims32

end LangtonsAnt.Fourteen.Window
