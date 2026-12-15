import HaloStore
import HaloCredits

namespace LangtonsAnt.FreshPieces.Halo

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

private theorem site_count_pos (c : Nat) : 0 < siteCount c := by
  unfold siteCount
  split <;> decide

private theorem card_count_pos (k : Nat) : 0 < cardCount k := by
  unfold cardCount
  split <;> decide

theorem Complete.delayed_ok {a : Site} {k g : Nat} (h : Complete)
    (ha : enrolled a=true) (hg : Stored k g)
    (hc : 1≤a.c) (hc' : a.c≤6) (hl : 7≤a.c+k) (hu : a.c+k≤12) :
    delayed a k g=true := by
  have h₁ : a.idx < siteCount a.c := Nat.mod_lt _ (site_count_pos _)
  have h₂ := Nat.mod_lt (bits g) (card_count_pos k)
  let i := bits g % cardCount k + a.idx * cardCount k
  have hi : i < siteCount a.c * cardCount k := by
    have hx := Nat.mul_le_mul_right (cardCount k) h₁
    rw [Nat.succ_mul] at hx
    dsimp [i]
    omega
  have hcheck := h a.c k hc hc' hl hu i (Nat.zero_le i) (by omega)
  simp only [i,task,Nat.add_mul_div_right _ _ (card_count_pos k),Nat.div_eq_of_lt h₂,
    Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_mod] at hcheck
  exact List.all_eq_true.mp (List.all_eq_true.mp hcheck a
    (List.contains_iff_mem.mp ha)) g hg.1

private theorem small_columns {j i : Nat} {x y : Int}
    (h : i ∈ Eight.rows j x y) (hj : 0<j) (hj' : j≤3) : x<(j:Int) := by
  apply Classical.byContradiction
  intro hn
  rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl
  · simp [Eight.rows,show x≠0 by omega] at h
  · simp [Eight.rows,show x≠0 by omega,show x≠1 by omega] at h
  · simp [Eight.rows,show x≠0 by omega,show x≠1 by omega,show x≠2 by omega] at h

private theorem chosen {f c b u a z j d k g i : Nat} (h : Complete)
    (hg : Stored k g) (hk : 0<k) (hc : 0<c) (hcost : c+k≤12)
    (hrow : i ∈ Eight.rows k (↑(j%16-1)) (↑(j/16%2)))
    (hfree : (b ||| u).testBit (j-1)=false)
    (hcheck : attach f c b u a z j d (after f u j d)=true) :
    blend c b u a z j k g (after f u j d)=true := by
  have hsafe : ¬(9≤c ∧ 13≤c+j%16) := by
    rintro ⟨h₁,h₂⟩
    have := small_columns hrow hk (by omega)
    omega
  simp only [attach,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,hfree,Bool.false_eq_true,
    or_false,hsafe,false_or] at hcheck
  by_cases hbig : c<7 ∧ 7≤c+k
  · exact h.delayed_ok (a:=⟨f,c,b,u,a,z,j,d⟩)
      (hcheck.1.1.resolve_left (by omega)) hg hc (show c≤6 by omega) hbig.2 hcost
  have hi : k-1 ∈ List.range (if c < 7 then 6-c else 12-c) := by
    apply List.mem_range.mpr; split <;> omega
  have hr := List.all_eq_true.mp hcheck.1.2 (k-1) hi
  rw [show k-1+1=k by omega] at hr
  exact List.all_eq_true.mp hr g (hg.2 (by omega))

variable {X Y parity : Int} {s s₀ : State} {n c b u w v a₀ q r₁ r₂ r₃ : Nat} {P : Ink}

theorem choose {f d : Nat} (hready : Complete) (a : Linked X Y parity n r₁ r₂ r₃ s b P)
    (hinit : Initial X Y s₀ a₀ P) (hclear : Eight.Clear X Y u P) (hy : (X+Y+1)%2=parity)
    (hc : c+n ≤ 12) (hpos : 0<c) (hf : Eight.Frame (rel X Y s.pos)) (hl : -24 ≤ s.pos.2-Y) (hcol : s.pos.1-X < 13)
    (hcheck : attach f c b u a₀ (pack c q v w) (Eight.slot (rel X Y s.pos)) d
      (after f u (Eight.slot (rel X Y s.pos)) d)=true) :
    ∃ (k m x a' f₁ f₂ f₃ t₁ t₂ t₃ : Nat) (Q : Ink), c ≤ k ∧ k+m=c+n ∧ f₁+t₁=q+r₁ ∧ f₂+t₂=v+r₂ ∧ f₃+t₃=w+r₃ ∧
      Linked X Y parity m f₁ f₂ f₃ s x Q ∧ Initial X Y s₀ a' Q ∧ ¬ Q s.pos ∧ Eight.Clear X Y u Q ∧
      after f u (Eight.slot (rel X Y s.pos)) d k x a' (pack k t₁ t₂ t₃)=true := by
  by_cases h : P s.pos
  · obtain ⟨j,m,f₁,f₂,f₃,g,Z,Q,hj,hm,hf₁,hf₂,hf₃,hg,hz,hp,hq,hd,ht⟩ := a.stash.take h
    have hh := hp
    simp only [Eight.ink,rel] at hh
    obtain ⟨_,_,hlo,hhi,hbit⟩ := hh
    have hz' : -54 ≤ Z-Y := by omega
    have hlinked := a.merge hz' hq hd ht
    obtain ⟨hdis,hcl⟩ := split_piece hclear a hz' hq
    refine ⟨c+j,m,Eight.place (bits g) (Z-Y) ||| b,Eight.place (bits g) (Z-Y) ||| a₀,
      f₁,f₂,f₃,q+first g,v+second g,w+third g,Q,
      by omega,by omega,by omega,by omega,by omega,hlinked,hinit.merge hz' hq,
      hd _ hp,hcl,?_⟩
    have hn : (b ||| u).testBit (Eight.cell (rel X Y s.pos)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hv
      have hbad := (Eight.live_or X Y b u s.pos).mp ⟨hf,hv⟩
      exact hbad.elim (fun hb => a.disj _ hb h) (fun hu => hclear _ hu h)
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
    let J := Eight.slot (rel X Y s.pos)
    have hx : (J%16-1 : Nat) = (s.pos.1-X).toNat := by
      simp only [J,Eight.slot,rel];simp only [Eight.Frame,rel] at hf;omega
    have hx' : ((J%16-1 : Nat):Int) = s.pos.1-X := by
      rw [hx];simp only [Eight.Frame,rel] at hf;omega
    have hr : J/16 = (s.pos.2-Y+64).toNat := by
      simp only [J,Eight.slot,rel];simp only [Eight.Frame,rel] at hf;omega
    have hr' : ((J/16%2 : Nat):Int) = (s.pos.2-Y)%2 := by rw [hr];omega
    have hcell : J-1=Eight.cell (rel X Y s.pos) := by
      simp only [J,Eight.cell,Eight.slot,rel];simp only [Eight.Frame,rel] at hf;omega
    have hi'' : i ∈ Eight.rows j (↑(J%16-1)) (↑(J/16%2)) := by rw [hx',hr']; exact hi'
    have hn' : (b ||| u).testBit (J-1)=false := by rw [hcell];exact hn
    have h₂ := chosen hready hg hj hpos (by omega) hi'' hn' hcheck
    have h₃ := List.all_eq_true.mp h₂ i hi''
    have hval : 2*i+J/16%2=(s.pos.2-Z+10).toNat := by omega
    have hshift : J/16-(2*i+J/16%2)=(54+(Z-Y)).toNat := by omega
    have hxg : (bits g % 2^320) <<< (16*(J/16-(2*i+J/16%2))) =
        Eight.place (bits g) (Z-Y) := by rw [hshift];rfl
    simp only [hxg] at h₃
    simp only [hval,hx,hbit,hdis,beq_self_eq_true,Bool.and_self,ite_true,pack_advance] at h₃
    exact h₃
  · exact ⟨c,n,b,a₀,r₁,r₂,r₃,q,v,w,P,Nat.le_refl _,rfl,by omega,by omega,by omega,
      a,hinit,h,hclear,(Bool.and_eq_true_iff.mp hcheck).2⟩

theorem close (a : Linked X Y parity n r₁ r₂ r₃ s b P)
    (hy : (X+Y+1)%2=parity) (hc : 0<c) (ha : accept c b q v w=true) :
    ∃ f₁ f₂ f₃ Q, f₁ ≤ q+r₁ ∧ f₂ ≤ v+r₂ ∧ f₃ ≤ w+r₃ ∧ Stash X parity (c+n) f₁ f₂ f₃ Q ∧
      ∀ r, X ≤ r.1 → (s.board r=true ↔ Q r) := by
  simp only [accept,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,
    List.contains_iff_mem,decide_eq_true_eq] at ha
  have hd : -54 ≤ Eight.shiftOf b ∧ Eight.shiftOf b%2=0 := by
    refine ⟨ha.1.1,?_⟩
    unfold Eight.shiftOf
    omega
  let Z := Y+Eight.shiftOf b
  have hz : Z-Y=Eight.shiftOf b := by dsimp [Z]; omega
  obtain ⟨g,hg,⟨he,hf₁,hf₂,hf₃⟩,hp⟩ := ha.2
  have hs : Stored c g := by
    constructor
    · rw [he]; exact hg
    · intro h; exact hp.resolve_left (by omega)
  have hv (r : Point) : Eight.live X Y b r ↔ Eight.ink X Z (bits g) r := by
    have h := Eight.live_place X Y Z (bits g) r (by omega)
    rw [hz] at h
    rw [ha.1.2,←he]
    exact h
  exact ⟨first g+r₁,second g+r₂,third g+r₃,_,by omega,by omega,by omega,.cons hc hs (show (X+Z+1)%2=parity by omega)
    (fun r hr => a.disj r ((hv r).mpr hr)) a.stash,
    fun r hr => (a.board r hr).trans (or_congr (hv r) Iff.rfl)⟩

#print axioms choose
#print axioms close

end LangtonsAnt.FreshPieces.Halo
