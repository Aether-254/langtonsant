import SevenMachine
import FreshStash

namespace LangtonsAnt.FreshPieces.Seven

private def lowTest : Bool :=
  (List.range 3).all fun j =>
    (library (j+1)).all fun g =>
      (List.range 8).all fun x =>
        (List.range 2).all fun e =>
          (List.range 10).all fun i =>
            !g.testBit (8*(2*i+e)+x) || (rows (j+1) x e).contains i

private theorem low_verified : lowTest = true := by decide +kernel

theorem rows_cover {g j i : Nat} {x y : Int}
    (hg : g ∈ library (j+1)) (hx : 0 ≤ x) (hx' : x < 8) (hi : i < 10)
    (hbit : g.testBit (8*(2*(i:Int)+y%2).toNat+x.toNat) = true) :
    i ∈ rows (j+1) x (y%2) := by
  by_cases hj : j<3
  · have h₁ := List.all_eq_true.mp low_verified j (List.mem_range.mpr hj)
    have h₂ := List.all_eq_true.mp h₁ g hg
    have h₃ := List.all_eq_true.mp h₂ x.toNat (List.mem_range.mpr (by omega))
    have h₄ := List.all_eq_true.mp h₃ (y%2).toNat (List.mem_range.mpr (by omega))
    have h₅ := List.all_eq_true.mp h₄ i (List.mem_range.mpr hi)
    have hei : (2*(i:Int)+y%2).toNat = 2*i+(y%2).toNat := by omega
    rw [hei] at hbit
    simp only [hbit,Bool.not_true,Bool.false_or,List.contains_iff_mem,
      Int.toNat_of_nonneg hx,Int.toNat_of_nonneg (show 0≤y%2 by omega)] at h₅
    exact h₅
  · simp [rows,show j≠0 by omega,show j+1≠2 by omega,show j+1≠3 by omega,hi]

variable {X Y parity : Int} {s : State} {n c b : Nat} {P : Ink}

theorem choose (a : Linked library X Y parity n s b P)
    (hy : (X+Y+1)%2=parity) (hc : c+n ≤ 7) (hf : Frame (rel X Y s.pos))
    (hl : -12 ≤ s.pos.2-Y) :
    ∃ (k m x : Nat) (Q : Ink), c ≤ k ∧ k+m = c+n ∧
      Linked library X Y parity m s x Q ∧ ¬ Q s.pos ∧
      ∀ next, attach c b (rel X Y s.pos) next = true → next k x = true := by
  by_cases h : P s.pos
  · obtain ⟨j,m,g,Z,Q,hj,hm,hg,hz,hp,hq,hd,ht⟩ := a.stash.take h
    have hh := hp
    simp only [ink,rel] at hh
    obtain ⟨_,_,hlo,hhi,hbit⟩ := hh
    obtain ⟨hdis,hlinked⟩ := a.merge (by omega) hq hd ht
    refine ⟨c+j,m,place g (Z-Y) ||| b,Q,by omega,by omega,hlinked,hd _ hp,?_⟩
    intro next ha
    have hn : b.testBit (cell (rel X Y s.pos)) = false := by
      exact Bool.eq_false_iff.mpr (fun hb => a.disj _ ⟨hf,hb⟩ h)
    simp only [attach,Bool.and_eq_true,Bool.or_eq_true,hn,Bool.false_eq_true,false_or] at ha
    have h₁ := List.all_eq_true.mp ha.1 (j-1) (List.mem_range.mpr (by omega))
    rw [show j-1+1=j by omega] at h₁
    have h₂ := List.all_eq_true.mp h₁ g hg
    let i := ((s.pos.2-Z+10)/2).toNat
    have hi : i<10 := by dsimp [i]; omega
    have hy' : 2*(i:Int)+(s.pos.2-Y)%2-10=s.pos.2-Z := by dsimp [i]; omega
    have hi' : i ∈ rows j (s.pos.1-X) ((s.pos.2-Y)%2) := by
      have h' : j-1+1=j := by omega
      have hu : g ∈ library (j-1+1) := h'.symm ▸ hg
      rw [←h']
      refine rows_cover hu hf.1 hf.2.1 hi ?_
      rw [show 2*(i:Int)+(s.pos.2-Y)%2=s.pos.2-Z+10 by omega]
      exact hbit
    have h₃ := List.all_eq_true.mp h₂ i hi'
    simp only [rel,hy',show s.pos.2-Y-(s.pos.2-Z) = Z-Y by omega,hbit,hdis] at h₃
    exact h₃
  · exact ⟨c,n,b,P,Nat.le_refl _,rfl,a,h,fun _ ha => (Bool.and_eq_true_iff.mp ha).2⟩

theorem close (a : Linked library X Y parity n s b P)
    (hy : (X+Y+1)%2=parity) (hc : 0<c) (ha : accept c b=true) :
    ∃ Q, Stash library X parity (c+n) Q ∧
      ∀ r, X ≤ r.1 → (s.board r=true ↔ Q r) := by
  have hd : -22 ≤ shiftOf b ∧ shiftOf b%2=0 := by
    unfold shiftOf
    repeat' first | exact (by decide) | split
  simp only [accept,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at ha
  let Z := Y+shiftOf b
  have hz : Z-Y=shiftOf b := by dsimp [Z]; omega
  let g := b >>> (8*(22+shiftOf b).toNat)
  have hv (r : Point) : live X Y b r ↔ ink X Z g r := by
    have h := live_place X Y Z g r (by omega)
    rw [hz] at h
    rw [ha.1]
    exact h
  exact ⟨_,.cons hc ha.2 (show (X+Z+1)%2=parity by omega)
    (fun r hr => a.disj r ((hv r).mpr hr)) a.stash,
    fun r hr => (a.board r hr).trans (or_congr (hv r) Iff.rfl)⟩

#print axioms choose
#print axioms close
end LangtonsAnt.FreshPieces.Seven
