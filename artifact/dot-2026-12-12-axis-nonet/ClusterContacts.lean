import ClusterStore

namespace LangtonsAnt.FreshPieces.Cluster

variable {R : Plan}

private theorem untwist (a g B : Nat) (hp : 0<B) :
    ((a+g)%B+B-a%B)%B=g%B := by
  have hm := Nat.mod_lt a hp
  have ha := Nat.mod_add_div a B
  rw [show (a+g)%B+B-a%B=(a+g)%B+(B-a%B) by omega,Nat.mod_add_mod]
  rw [show a+g+(B-a%B)=g+B*(a/B)+B by omega,Nat.add_mod_right]
  simp [Nat.add_mod]

theorem rows_cover (hr : Valid R) {g j i : Nat} {x y : Int}
    (hg : Stored R (j+1) g) (hx : 0 ≤ x) (hx' : x < 32) (hi : i < 17)
    (hbit : g.testBit (32*(2*(i:Int)+y%2).toNat+x.toNat) = true) :
    i ∈ rows (j+1) x (y%2) := by
  by_cases hj : j<5
  · have h₁ := List.all_eq_true.mp hr.low j (List.mem_range.mpr hj)
    have h₂ := List.all_eq_true.mp h₁ g (hg.2 (by omega))
    have h₃ := List.all_eq_true.mp h₂ x.toNat (List.mem_range.mpr (by omega))
    have h₄ := List.all_eq_true.mp h₃ (y%2).toNat (List.mem_range.mpr (by omega))
    have h₅ := List.all_eq_true.mp h₄ i (List.mem_range.mpr hi)
    have hei : (2*(i:Int)+y%2).toNat = 2*i+(y%2).toNat := by omega
    rw [hei] at hbit
    simp only [hbit,Bool.not_true,Bool.false_or,List.contains_iff_mem,
      Int.toNat_of_nonneg hx,Int.toNat_of_nonneg (show 0≤y%2 by omega)] at h₅
    exact h₅
  · simp [rows,show j≠0 by omega,show j+1≠2 by omega,show j+1≠3 by omega,
      show j+1≠4 by omega,show j+1≠5 by omega,hi]

variable {X Y parity : Int} {s : State} {n c b u : Nat} {P : Ink}

/-- Any passive ink that cost at most three entries is in the first three columns. -/
theorem Stash.first_three (hr : Valid R) {p : Point} (h : Stash R X parity n P) (hn : n ≤ 3)
    (hp : P p) : p.1<X+3 := by
  obtain ⟨j,m,g,Z,Q,hj,hm,hg,_,hink,_⟩ := h.take hp
  simp only [ink,rel] at hink
  obtain ⟨hlo,hhi,h₁,h₂,hbit⟩ := hink
  let i := ((p.2-Z+16)/2).toNat
  have hi : i<17 := by dsimp [i]; omega
  have hw : i ∈ rows j (p.1-X) ((p.2-Z)%2) := by
    have he : j-1+1=j := by omega
    have hv : Stored R (j-1+1) g := he.symm ▸ hg
    rw [←he]
    refine rows_cover hr hv hlo hhi hi ?_
    rw [show 2*(i:Int)+(p.2-Z)%2=p.2-Z+16 by dsimp [i]; omega]
    exact hbit
  apply Int.lt_of_not_ge
  intro hn'
  have hj' : j=1 ∨ j=2 ∨ j=3 := by omega
  rcases hj' with rfl|rfl|rfl <;>
    simp [rows,show p.1-X≠0 by omega,show p.1-X≠1 by omega,show p.1-X≠2 by omega] at hw

private theorem chosen (hr : Valid R) {g j i : Nat} {p : Point} (hg : Stored R j g) (hc : c+j≤R.budget) (hpos : 0<c)
    (hz : c<5 → 5≤c+j → i=tag R b g p) : g ∈ options R i c j b p := by
  rw [options]
  split
  · rename_i h
    rw [hz h.1 h.2]
    rw [tag,untwist _ _ _ hr.pos]
    exact hg.1
  · have := hr.small; exact hg.2 (by omega)

theorem choose (hr : Valid R) (a : Linked R X Y parity n s b P)
    (hclear : Octet.Clear X Y u P) (hy : (X+Y+1)%2=parity)
    (hc : c+n ≤ R.budget) (hpos : 0<c) (hf : Octet.Frame (rel X Y s.pos)) (hl : -7 ≤ s.pos.2-Y) :
    ∃ (k m x z : Nat) (Q : Ink), c ≤ k ∧ k+m=c+n ∧ z<R.buckets ∧
      Linked R X Y parity m s x Q ∧ ¬ Q s.pos ∧ Octet.Clear X Y u Q ∧
      ∀ i next, (c<5 → 5≤k → i=z) →
        attach R i c b u (rel X Y s.pos) next = true → next k x = true := by
  by_cases h : P s.pos
  · obtain ⟨j,m,g,Z,Q,hj,hm,hg,hz,hp,hq,hd,ht⟩ := a.stash.take h
    have hh := hp
    simp only [ink,rel] at hh
    obtain ⟨_,_,hlo,hhi,hbit⟩ := hh
    have hz' : -24 ≤ Z-Y := by omega
    have hlinked := a.merge hz' hq hd ht
    obtain ⟨hdis,hcl⟩ := split_guard hclear a hz' hq
    have htag : tag R b g (rel X Y s.pos) < R.buckets := Nat.mod_lt _ hr.pos
    refine ⟨c+j,m,place g (Z-Y) ||| b,tag R b g (rel X Y s.pos),Q,by omega,by omega,htag,hlinked,
      hd _ hp,hcl,?_⟩
    intro shard next hkeep ha
    have hn : (b ||| u).testBit (Octet.cell (rel X Y s.pos)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hv
      have hbad := (Octet.live_or X Y b u s.pos).mp ⟨hf,hv⟩
      exact hbad.elim (fun hb => a.disj _ hb h) (fun hu => hclear _ hu h)
    have hfar : ¬(3≤(rel X Y s.pos).1 ∧ R.budget≤c+3) := by
      intro hfast
      have := a.stash.first_three hr (by omega) h
      simp only [rel] at hfast
      omega
    simp only [attach,decide_eq_false hfar,Bool.and_eq_true,Bool.or_eq_true,hn,Bool.false_eq_true,false_or] at ha
    have h₁ := List.all_eq_true.mp ha.1 (j-1) (List.mem_range.mpr (by omega))
    rw [show j-1+1=j by omega] at h₁
    have h₂ := List.all_eq_true.mp h₁ g (chosen hr hg (by omega) hpos hkeep)
    let i := ((s.pos.2-Z+16)/2).toNat
    have hi : i<17 := by dsimp [i]; omega
    have hy' : 2*(i:Int)+(s.pos.2-Y)%2-16=s.pos.2-Z := by dsimp [i]; omega
    have hi' : i ∈ rows j (s.pos.1-X) ((s.pos.2-Y)%2) := by
      have h' : j-1+1=j := by omega
      have hu : Stored R (j-1+1) g := h'.symm ▸ hg
      rw [←h']
      refine rows_cover hr hu hf.1 hf.2.1 hi ?_
      rw [show 2*(i:Int)+(s.pos.2-Y)%2=s.pos.2-Z+16 by omega]
      exact hbit
    have h₃ := List.all_eq_true.mp h₂ i hi'
    simp only [rel,hy',show s.pos.2-Y-(s.pos.2-Z) = Z-Y by omega,hbit,hdis] at h₃
    exact h₃
  · exact ⟨c,n,b,0,P,Nat.le_refl _,rfl,hr.pos,a,h,hclear,
      fun _ _ _ ha => (Bool.and_eq_true_iff.mp ha).2⟩

theorem close (a : Linked R X Y parity n s b P)
    (hy : (X+Y+1)%2=parity) (hc : 0<c) (ha : accept R c b=true) :
    ∃ Q, Stash R X parity (c+n) Q ∧
      ∀ r, X ≤ r.1 → (s.board r=true ↔ Q r) := by
  simp only [accept,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.contains_iff_mem,decide_eq_true_eq] at ha
  have hd : -24 ≤ shiftOf b ∧ shiftOf b%2=0 := by
    refine ⟨ha.1.1.1,?_⟩
    unfold shiftOf
    omega
  let Z := Y+shiftOf b
  have hz : Z-Y=shiftOf b := by dsimp [Z]; omega
  let g := b >>> (32*(24+shiftOf b).toNat)
  have hs : Stored R c g := ⟨ha.1.2,fun h => ha.2.resolve_left (by omega)⟩
  have hv (r : Point) : Octet.live X Y b r ↔ ink X Z g r := by
    have h := live_place X Y Z g r (by omega)
    rw [hz] at h
    rw [ha.1.1.2]
    exact h
  exact ⟨_,.cons hc hs (show (X+Z+1)%2=parity by omega)
    (fun r hr => a.disj r ((hv r).mpr hr)) a.stash,
    fun r hr => (a.board r hr).trans (or_congr (hv r) Iff.rfl)⟩

#print axioms choose
#print axioms close
#print axioms Stash.first_three

end LangtonsAnt.FreshPieces.Cluster
