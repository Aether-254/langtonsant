import BasinGulfDrop

/-!
# Bounded ranks have a least recurring level

This case explicitly assumes a bounded interval for the signed
diagonal ranks, not just a bound on axial pair distances. On a
nonstandard finite-start orbit the least recurring level L has
arbitrarily late companions at L+14: otherwise eventual width
thirteen would suffice for the already certified classifier.
-/
namespace LangtonsAnt.Basin.Gulf
open Reed Grid Cone

def Floor (s : State) (q : Bool) (L : Int) :=
  (∃ T : Nat, ∀ n, T≤n → L≤rank s q n) ∧ (∀ T : Nat, ∃ n, T≤n ∧ rank s q n=L)

def Ledge (s : State) (w : Nat) (q : Bool) (L : Int) :=
  Samples s w q (fun _ r => r=L)

variable {s : State} {w : Nat} {q : Bool} {L : Int}

theorem Band.floor (b : Band s q) : ∃ L, Floor s q L := by
  obtain ⟨B,H,hb⟩ := b
  let P := fun k : Nat => ∀ T : Nat, ∃ n, T≤n ∧ rank s q n≤B+k
  have hh : P (H-B).toNat := by
    intro T
    have := hb T
    exact ⟨T,by omega,by omega⟩
  obtain ⟨k,hk,hm⟩ := exists_first_nat P ⟨_,hh⟩
  have hs : ∃ T : Nat, ∀ n, T≤n → B+k≤rank s q n := by
    by_cases he : k=0
    · subst k;exact ⟨0,fun n _ => by have := hb n;omega⟩
    have h := hm (k-1) (by omega)
    simp only [P,Classical.not_forall,not_exists] at h
    obtain ⟨T,ht⟩ := h
    refine ⟨T,?_⟩
    intro n hn
    exact Int.le_of_not_gt fun hh => ht n ⟨hn,by omega⟩
  refine ⟨B+k,hs,?_⟩
  obtain ⟨T,ht⟩ := hs
  intro R
  obtain ⟨n,hn,hu⟩ := hk (max T R)
  have := ht n (by omega)
  exact ⟨n,by omega,by omega⟩

theorem Floor.high (f : Floor s q L) (hf : FiniteSupport s.board)
    (hn : ¬EventuallyStandard s) (R : Nat) : ∃ n, R≤n ∧ L+14≤rank s q n := by
  apply Classical.byContradiction
  intro hh
  obtain ⟨T,ht⟩ := f.1
  let r : Direction := if q then .west else .north
  have eq (p : Point) : weight (rotatePoint r p)=height q p := by
    unfold r
    cases q <;> simp [weight,rotatePoint,height,sign] <;> omega
  apply hn
  apply restore (r:=r)
  apply Twelve.Certified.span_thirteen_standard (finiteSupport_rotate hf r) L (max T R)
  intro n h
  rw [rotate_run]
  simp only [rotateState,eq]
  change L≤rank s q n ∧ rank s q n≤L+13
  exact ⟨ht _ (by omega),Int.le_of_not_gt fun hu => hh ⟨n,by omega,by omega⟩⟩

theorem Floor.anchor (f : Floor s q L) (hf : FiniteSupport s.board)
    (hn : ¬EventuallyStandard s) (R : Nat) : ∃ n, R≤n ∧ rank s q n=L+14 := by
  obtain ⟨i,hi,hu⟩ := f.high hf hn R
  obtain ⟨j,hj,hj'⟩ := f.2 i
  obtain ⟨n,hn',_,he⟩ := interpolate hj hu (by omega)
  exact ⟨n,by omega,he⟩

theorem ledge (h : Cap s w) (hw : w≤11) (hf : FiniteSupport s.board)
    (g : Gone s q) (hn : ¬EventuallyStandard s) (f : Floor s q L) : Ledge s w q L := by
  intro B _
  obtain ⟨C,hC,hc⟩ := DiagonalStrip.fresh_east_cut hf
  obtain ⟨R,hR⟩ := f.1
  let A := max (max B C) (s.pos.1+R)
  have ha : B≤A ∧ C≤A ∧ s.pos.1+R≤A := by unfold A;omega
  obtain ⟨T,hT⟩ := g A
  obtain ⟨i,hi,hr⟩ := f.anchor hf hn T
  obtain ⟨x,a,hx,he,hp⟩ := at_time s q i
  have := (hT i hi).1
  obtain ⟨U,hU⟩ := g x
  obtain ⟨j,hj,hj'⟩ := f.2 U
  obtain ⟨t,z,ht,hz,hu⟩ := at_time s q j
  obtain ⟨X,y,d,hl⟩ := first_drop h (A:=x) (k:=L)
    ⟨t,z,by have := (hU j hj).1;omega,hu,by omega⟩
  have := d.side
  obtain ⟨n,hn',hr'⟩ := at_rank d.low
  have := prefix_bound s n
  have := hR n (by omega)
  exact ⟨x,a,X,y,by omega,d.sharp h hw (by omega)
    (fun p hh => hc _ (by omega)) (Int.le_refl _) d.side hp (by omega),by omega⟩

end LangtonsAnt.Basin.Gulf
