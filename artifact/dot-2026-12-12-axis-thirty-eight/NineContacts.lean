import NineStore

namespace LangtonsAnt.FreshPieces.Nine

private def lowTest : Bool :=
  (List.range 3).all fun j =>
    (plain (j+1)).all fun g =>
      (List.range 16).all fun x =>
        (List.range 2).all fun e =>
          (List.range 10).all fun i =>
            !(bits g).testBit (16*(2*i+e)+x) || (Eight.rows (j+1) x e).contains i

private theorem low_verified : lowTest = true := by decide +kernel

theorem rows_cover {g j i : Nat} {x y : Int}
    (hg : Stored (j+1) g) (hx : 0 ≤ x) (hx' : x < 16) (hi : i < 10)
    (hbit : (bits g).testBit (16*(2*(i:Int)+y%2).toNat+x.toNat) = true) :
    i ∈ Eight.rows (j+1) x (y%2) := by
  by_cases hj : j<3
  · have h₁ := List.all_eq_true.mp low_verified j (List.mem_range.mpr hj)
    have h₂ := List.all_eq_true.mp h₁ g (hg.2 (by omega))
    have h₃ := List.all_eq_true.mp h₂ x.toNat (List.mem_range.mpr (by omega))
    have h₄ := List.all_eq_true.mp h₃ (y%2).toNat (List.mem_range.mpr (by omega))
    have h₅ := List.all_eq_true.mp h₄ i (List.mem_range.mpr hi)
    have hei : (2*(i:Int)+y%2).toNat = 2*i+(y%2).toNat := by omega
    rw [hei] at hbit
    simp only [hbit,Bool.not_true,Bool.false_or,List.contains_iff_mem,
      Int.toNat_of_nonneg hx,Int.toNat_of_nonneg (show 0≤y%2 by omega)] at h₅
    exact h₅
  · simp [Eight.rows,show j≠0 by omega,show j+1≠2 by omega,show j+1≠3 by omega,hi]

variable {X Y parity : Int} {s : State} {n c b u w v : Nat} {P : Ink}

private theorem chosen {g j i : Nat} (hg : Stored j g) (hc : c+j≤9)
    (hz : c<5 → 5≤c+j → i=tag b g) : g ∈ options i c j b := by
  rw [options]
  split
  · rename_i h
    rw [hz h.1 h.2]
    have he : (tag b g+67-(10*b)%67)%67=bits g%67 := by
      unfold tag
      omega
    rw [he]
    exact hg.1
  · exact hg.2 (by omega)

theorem choose (a : Linked X Y parity n w s b P)
    (hclear : Eight.Clear X Y u P) (hy : (X+Y+1)%2=parity)
    (hc : c+n ≤ 9) (hf : Eight.Frame (rel X Y s.pos)) (hl : -24 ≤ s.pos.2-Y) :
    ∃ (k m x z f t : Nat) (Q : Ink), c ≤ k ∧ k+m=c+n ∧ z<67 ∧ f+t=v+w ∧
      Linked X Y parity m f s x Q ∧ ¬ Q s.pos ∧ Eight.Clear X Y u Q ∧
      ∀ i next, (c<5 → 5≤k → i=z) →
        attach i c b u v (rel X Y s.pos) next = true → next k x t = true := by
  by_cases h : P s.pos
  · obtain ⟨j,m,f,g,Z,Q,hj,hm,hf₀,hg,hz,hp,hq,hd,ht⟩ := a.stash.take h
    have hh := hp
    simp only [Eight.ink,rel] at hh
    obtain ⟨_,_,hlo,hhi,hbit⟩ := hh
    have hz' : -54 ≤ Z-Y := by omega
    have hlinked := a.merge hz' hq hd ht
    obtain ⟨hdis,hcl⟩ := split_piece hclear a hz' hq
    have htag : tag b g < 67 := Nat.mod_lt _ (by decide)
    refine ⟨c+j,m,Eight.place (bits g) (Z-Y) ||| b,tag b g,f,v+fee g,Q,by omega,by omega,htag,
      by omega,hlinked,
      hd _ hp,hcl,?_⟩
    intro shard next hkeep ha
    have hn : (b ||| u).testBit (Eight.cell (rel X Y s.pos)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hv
      have hbad := (Eight.live_or X Y b u s.pos).mp ⟨hf,hv⟩
      exact hbad.elim (fun hb => a.disj _ hb h) (fun hu => hclear _ hu h)
    simp only [attach,Bool.and_eq_true,Bool.or_eq_true,hn,Bool.false_eq_true,false_or] at ha
    have h₁ := List.all_eq_true.mp ha.1 (j-1) (List.mem_range.mpr (by omega))
    rw [show j-1+1=j by omega] at h₁
    have h₂ := List.all_eq_true.mp h₁ g (chosen hg (by omega) hkeep)
    let i := ((s.pos.2-Z+10)/2).toNat
    have hi : i<10 := by dsimp [i]; omega
    have hy' : 2*(i:Int)+(s.pos.2-Y)%2-10=s.pos.2-Z := by dsimp [i]; omega
    have hi' : i ∈ Eight.rows j (s.pos.1-X) ((s.pos.2-Y)%2) := by
      have h' : j-1+1=j := by omega
      have hu : Stored (j-1+1) g := h'.symm ▸ hg
      rw [←h']
      refine rows_cover hu hf.1 hf.2.1 hi ?_
      rw [show 2*(i:Int)+(s.pos.2-Y)%2=s.pos.2-Z+10 by omega]
      exact hbit
    have h₃ := List.all_eq_true.mp h₂ i hi'
    simp only [rel,hy',show s.pos.2-Y-(s.pos.2-Z) = Z-Y by omega,hbit,hdis] at h₃
    exact h₃
  · exact ⟨c,n,b,0,w,v,P,Nat.le_refl _,rfl,by decide,by omega,a,h,hclear,
      fun _ _ _ ha => (Bool.and_eq_true_iff.mp ha).2⟩

theorem close (a : Linked X Y parity n w s b P)
    (hy : (X+Y+1)%2=parity) (hc : 0<c) (ha : accept c b v=true) :
    ∃ f Q, f ≤ v+w ∧ Stash X parity (c+n) f Q ∧
      ∀ r, X ≤ r.1 → (s.board r=true ↔ Q r) := by
  simp only [accept,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,
    List.contains_iff_mem,decide_eq_true_eq] at ha
  have hd : -54 ≤ Eight.shiftOf b ∧ Eight.shiftOf b%2=0 := by
    refine ⟨ha.1.1,?_⟩
    unfold Eight.shiftOf
    omega
  let Z := Y+Eight.shiftOf b
  have hz : Z-Y=Eight.shiftOf b := by dsimp [Z]; omega
  obtain ⟨g,hg,⟨he,hf⟩,hp⟩ := ha.2
  have hs : Stored c g := by
    constructor
    · rw [he]; exact hg
    · intro h; exact hp.resolve_left (by omega)
  have hv (r : Point) : Eight.live X Y b r ↔ Eight.ink X Z (bits g) r := by
    have h := Eight.live_place X Y Z (bits g) r (by omega)
    rw [hz] at h
    rw [ha.1.2,←he]
    exact h
  exact ⟨fee g+w,_,by omega,.cons hc hs (show (X+Z+1)%2=parity by omega)
    (fun r hr => a.disj r ((hv r).mpr hr)) a.stash,
    fun r hr => (a.board r hr).trans (or_congr (hv r) Iff.rfl)⟩

#print axioms choose
#print axioms close

end LangtonsAnt.FreshPieces.Nine
