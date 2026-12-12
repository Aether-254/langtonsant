import EightStore

namespace LangtonsAnt.FreshPieces.Eight

private def lowTest : Bool :=
  (List.range 3).all fun j =>
    (library (j+1)).all fun g =>
      (List.range 16).all fun x =>
        (List.range 2).all fun e =>
          (List.range 10).all fun i =>
            !g.testBit (16*(2*i+e)+x) || (rows (j+1) x e).contains i

private theorem low_verified : lowTest = true := by decide +kernel

theorem rows_cover {g j i : Nat} {x y : Int}
    (hg : g ∈ library (j+1)) (hx : 0 ≤ x) (hx' : x < 16) (hi : i < 10)
    (hbit : g.testBit (16*(2*(i:Int)+y%2).toNat+x.toNat) = true) :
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

variable {X Y parity : Int} {s : State} {n c b u : Nat} {P : Ink}

theorem choose (a : Linked library X Y parity n s b P)
    (hclear : Clear X Y u P) (hy : (X+Y+1)%2=parity)
    (hc : c+n ≤ 8) (hf : Frame (rel X Y s.pos)) (hl : -24 ≤ s.pos.2-Y) :
    ∃ (k m x z : Nat) (Q : Ink), c ≤ k ∧ k+m=c+n ∧ z<31 ∧
      Linked library X Y parity m s x Q ∧ ¬ Q s.pos ∧ Clear X Y u Q ∧
      ∀ i next, (c<5 → 5≤k → i=z) →
        attach i c b u (rel X Y s.pos) next = true → next k x = true := by
  by_cases h : P s.pos
  · obtain ⟨j,m,g,Z,Q,hj,hm,hg,hz,hp,hq,hd,ht⟩ := a.stash.take h
    have hh := hp
    simp only [ink,rel] at hh
    obtain ⟨_,_,hlo,hhi,hbit⟩ := hh
    have hz' : -54 ≤ Z-Y := by omega
    have hlinked := a.merge hz' hq hd ht
    obtain ⟨hdis,hcl⟩ := hclear.split a hz' hq
    have htag : tag b g < 31 := Nat.mod_lt _ (by decide)
    refine ⟨c+j,m,place g (Z-Y) ||| b,tag b g,Q,by omega,by omega,htag,hlinked,
      hd _ hp,hcl,?_⟩
    intro shard next hkeep ha
    have hn : (b ||| u).testBit (cell (rel X Y s.pos)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hv
      have hbad := (live_or X Y b u s.pos).mp ⟨hf,hv⟩
      exact hbad.elim (fun hb => a.disj _ hb h) (fun hu => hclear _ hu h)
    simp only [attach,Bool.and_eq_true,Bool.or_eq_true,hn,Bool.false_eq_true,false_or] at ha
    have h₁ := List.all_eq_true.mp ha.1 (j-1) (List.mem_range.mpr (by omega))
    rw [show j-1+1=j by omega] at h₁
    have h₂ := List.all_eq_true.mp h₁ g hg
    have hnsh : ¬(c < 5 ∧ 5 ≤ c+j ∧ tag b g ≠ shard) :=
      fun r => r.2.2 (hkeep r.1 r.2.1).symm
    rw [ite_eq_right hnsh] at h₂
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
  · exact ⟨c,n,b,0,P,Nat.le_refl _,rfl,by decide,a,h,hclear,
      fun _ _ _ ha => (Bool.and_eq_true_iff.mp ha).2⟩

theorem close (a : Linked library X Y parity n s b P)
    (hy : (X+Y+1)%2=parity) (hc : 0<c) (ha : accept c b=true) :
    ∃ Q, Stash library X parity (c+n) Q ∧
      ∀ r, X ≤ r.1 → (s.board r=true ↔ Q r) := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,decide_eq_true_eq] at ha
  have hd : -54 ≤ shiftOf b ∧ shiftOf b%2=0 := by
    refine ⟨ha.1.1,?_⟩
    unfold shiftOf
    omega
  let Z := Y+shiftOf b
  have hz : Z-Y=shiftOf b := by dsimp [Z]; omega
  let g := b >>> (16*(54+shiftOf b).toNat)
  have hv (r : Point) : live X Y b r ↔ ink X Z g r := by
    have h := live_place X Y Z g r (by omega)
    rw [hz] at h
    rw [ha.1.2]
    exact h
  exact ⟨_,.cons hc ha.2 (show (X+Z+1)%2=parity by omega)
    (fun r hr => a.disj r ((hv r).mpr hr)) a.stash,
    fun r hr => (a.board r hr).trans (or_congr (hv r) Iff.rfl)⟩

#print axioms choose
#print axioms close

end LangtonsAnt.FreshPieces.Eight
