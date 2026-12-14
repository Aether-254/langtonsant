import FourteenWindowCount

/-!
# A rim-ink tariff for the eastern high-water mark

No escape direction or periodicity is assumed. Once the orbit has
entered a fixed aligned band, at any later observation enough black
rim cells must remain to pay for *every* earlier eastern record made
since entering the band. This is conditional on the finite detector.
-/
namespace LangtonsAnt.Fourteen.Window
set_option maxHeartbeats 0

variable {s : State} {B A : Int} {q T : Nat}

private theorem empty_after {s : State} (hf : FiniteSupport s.board) :
    ∃ A : Int, s.pos.1<A ∧ ∀ p : Point, A≤p.1 → s.board p=false := by
  obtain ⟨ps,hp⟩ := hf
  let l := (s.pos::ps).map Prod.fst
  have hl : l≠[] := by simp [l]
  refine ⟨l.max hl + 1,?_,?_⟩
  · have hm : s.pos.1≤l.max hl := List.le_max_of_mem (by simp [l])
    omega
  intro p h
  cases e : s.board p
  · rfl
  · have he : p.1 ∈ l := List.mem_map.mpr ⟨p,List.mem_cons_of_mem _ (hp p e),rfl⟩
    have hm : p.1≤l.max hl := List.le_max_of_mem he
    omega

/-- A high-water mark to x≥L+M(q+4)+8 charges M cells at each rim.
The strips of x coordinates used are [L,L+M(q+4)) at the low rim and
[L+8,L+M(q+4)+8) at the high rim. -/
def Tariff (q : Nat) (s : State) (B : Int) (T : Nat) (A : Int) : Prop :=
  ∀ L : Int, A≤L → ∀ n N : Nat, T≤n → n≤N → ∀ M : Nat,
    L+(M*(q+4) : Nat)+8 ≤ (run s n).pos.1 →
      Marks (run s N).board M (2*L-B) (2*(L+(M*(q+4) : Nat))-B) B ∧
      Marks (run s N).board M (2*L-B) (2*(L+(M*(q+4) : Nat))-B) (B+16)

theorem tariff (data : Control q) (ns : ¬EventuallyStandard s)
    (hf : FiniteSupport s.board) (ha : (B+1)%2=axisParity s)
    (band : ∀ i≥T, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16) :
    ∃ A, Tariff q s B T A := by
  obtain ⟨A,start,fresh⟩ := empty_after (s:=run s T) (finiteSupport_run s hf T)
  refine ⟨A,?_⟩
  intro L hl n N hn hN M far
  let u := run s T
  have hns : ¬EventuallyStandard u := fun h => ns (EventuallyStandard.of_run h)
  have hax : (B+1)%2=axisParity u := ha.trans (axisParity_run s T).symm
  have hpos : lambda u.pos<2*(L+4)-B-8 := by
    have h := (band T (by omega)).1
    unfold u lambda
    unfold weight at h
    omega
  have white : ∀ p : Point, 2*(L+4)-B-7 ≤ lambda p → B≤weight p →
      weight p≤B+16 → u.board p=false := by
    intro p hp hb _
    exact fresh p (by unfold lambda at hp;unfold weight at hb;omega)
  have step (i : Nat) (h : T≤i) : run u (i-T)=run s i := by
    unfold u
    rw [←run_add,show T+(i-T)=i by omega]
  have g : Blocks q M (L+4) B u (N-T) := by
    intro i _ _ _ _
    unfold u
    rw [←run_add]
    exact band _ (by omega)
  have bound : Beam (L+4) B (M*(q+4))≤lambda (run u (n-T)).pos := by
    rw [step n hn]
    have h := (band n hn).2
    unfold Beam lambda
    unfold weight at h
    omega
  have hr := many_rims data hns hpos white hax g (by omega) bound
  rw [step N (by omega),show Beam (L+4) B 0=2*L-B by unfold Beam;omega,
    show Beam (L+4) B (M*(q+4))=2*(L+(M*(q+4) : Nat))-B by unfold Beam;omega] at hr
  exact hr

/-- Only black cells strictly behind the old high-water mark count.
In particular unrelated black cells outside the band or in the
interior need not appear in the supplied cover. -/
theorem Tariff.cover (h : Tariff q s B T A)
    {L : Int} (hl : A≤L) {n N : Nat} (hn : T≤n) (hN : n≤N)
    {ps : List Point}
    (cover : ∀ p : Point, L≤p.1 → p.1<(run s n).pos.1 →
      (weight p=B ∨ weight p=B+16) → (run s N).board p=true → p ∈ ps) :
    (run s n).pos.1 < L+((ps.length/2+1)*(q+4) : Nat)+8 := by
  by_cases e : L+((ps.length/2+1)*(q+4) : Nat)+8 ≤ (run s n).pos.1
  case neg => omega
  have bad : 2*(ps.length/2+1) ≤ ps.length := by
    apply combined (h L hl n N hn hN (ps.length/2+1) e)
    intro p l r b
    refine cover p ?_ ?_ b
    · unfold lambda at l
      unfold weight at b
      omega
    · unfold lambda at r
      unfold weight at b
      omega
  omega

theorem tariff32 (data : Control 32) (ns : ¬EventuallyStandard s)
    (hf : FiniteSupport s.board) (ha : (B+1)%2=axisParity s)
    (band : ∀ i≥T, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+16) :
    ∃ A : Int, ∀ L : Int, A≤L → ∀ n N : Nat, T≤n → n≤N → ∀ ps : List Point,
      (∀ p : Point, L≤p.1 → p.1<(run s n).pos.1 →
        (weight p=B ∨ weight p=B+16) → (run s N).board p=true → p ∈ ps) →
      (run s n).pos.1 < L+44+18*(ps.length:Int) := by
  obtain ⟨A,h⟩ := tariff data ns hf ha band
  refine ⟨A,?_⟩
  intro L hl n N hn hN ps hp
  have b := Tariff.cover h hl hn hN hp
  omega

#print axioms tariff
#print axioms Tariff.cover
#print axioms tariff32

end LangtonsAnt.Fourteen.Window
