import FoldPhysical

/-!
# The intrinsic partial one-column map

An edge is witnessed by two completed adjacent cuts on any physical
trajectory. Its labels are the change in first height and the delay
between final arrivals. No period, drift or globally escaping orbit
appears in this definition. Both the edge and its labels are unique:
all sufficiently large simulation fuels return the same values.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def Link (l r : List Int) (d : Int) (q : Nat) : Prop :=
  ∃ (s : State) (X Y : Int) (t : Nat),
    Complete s X Y l t ∧ Complete s (X+1) (Y+d) r (t+q)

variable {s : State} {X Y W d d' : Int} {t u F q q' : Nat} {l r r' : List Int}

theorem Complete.column_law (h : Complete s X Y l t)
    (g : Complete s (X+1) W r u) (hF : u≤F) :
    output F l=heights (W-Y,r) := by
  have ht := h.order g (by omega)
  obtain ⟨_,hm,hp⟩ := h.prepare (show t≤F by omega)
  have hh := mirror_visits hm (show t≤t+(F+1) by omega) (fun _ hj _ => h.after hj) 1
  have hs := g.before
  rw [hp,Int.add_comm 1 X,←Nat.add_assoc,visits_entries,stamp_off hs,
    List.nil_append,g.heights_at (by omega),show t+F+1-t=F+1 by omega,←List.map_append] at hh
  apply (List.map_inj_right (f:=fun y : Int => y+Y) (fun _ _ hu => by omega)).mp
  rw [output,←hh]
  simp only [heights,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro y _
  omega

theorem Complete.labels (h : Complete s X Y l t)
    (g : Complete s (X+1) W r u) (hF : u≤F) :
    rise F l=W-Y ∧ advance F l=r := by
  rw [advance,rise,h.column_law g hF]
  simp only [heights,List.map_cons,Int.zero_add,List.headD_cons,List.tail_cons,
    List.map_map,Function.comp_def,Int.add_sub_cancel,List.map_id']
  simp

theorem Complete.delay_law (h : Complete s X Y l t)
    (g : Complete s (X+1) W r u) (hF : u≤F) : delay F l=u-t := by
  have ht := h.order g (by omega)
  have hh := h.reference (show t≤F by omega)
  have hx (i : Nat) : (run s (t+i)).pos.1=(run (seed F l) i).pos.1+X :=
    congrArg Prod.fst (hh i).1.1
  let a := u-t-1
  have he : t+a=u-1 := by dsimp [a];omega
  have ha : a<F := by omega
  have hl : LastEastCrossing (seed F l) 1 a := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · have hw := g.last.1.1
      unfold East at hw ⊢
      have := hx a
      rw [he] at this
      omega
    · have hw := g.last.1.2
      unfold East at hw ⊢
      have := hx (a+1)
      rw [show t+(a+1)=u-1+1 by omega] at this
      omega
    · intro i hi
      have := hx i
      have := g.after (show u≤t+i by omega)
      unfold East
      omega
  rw [delay_eq ha hl]
  omega

theorem Complete.link (h : Complete s X Y l t) (g : Complete s (X+1) W r u) :
    Link l r (W-Y) (u-t) := by
  have := h.order g (by omega)
  exact ⟨s,X,Y,t,h,by rw [show Y+(W-Y)=W by omega,show t+(u-t)=u by omega];exact g⟩

theorem Link.positive (h : Link l r d q) : 0<q := by
  obtain ⟨_,_,_,_,h,g⟩ := h
  have := h.order g (by omega)
  omega

theorem Link.stable (h : Link l r d q) :
    ∃ N, ∀ F, N≤F → Settled F l ∧ Settled F r ∧
      advance F l=r ∧ rise F l=d ∧ delay F l=q ∧
      Reference (seed F l) q (1,d) (seed F r) := by
  obtain ⟨s,X,Y,t,h,g⟩ := h
  refine ⟨t+q,?_⟩
  intro F hF
  have ht : t≤F := by omega
  obtain ⟨hy,ha⟩ := h.labels g hF
  have hd := h.delay_law g hF
  have hr := g.reference hF
  have he : (X+1,Y+d)=addPoint (1,d) (X,Y) := by
    apply Prod.ext <;> simp only [addPoint] <;> omega
  rw [he] at hr
  exact ⟨(h.prepare ht).1,(g.prepare hF).1,ha,by omega,by omega,
    (h.reference ht).cancel hr (show (0:Int)≤1 by decide)⟩

theorem Link.unique (h : Link l r d q) (g : Link l r' d' q') :
    r=r' ∧ d=d' ∧ q=q' := by
  obtain ⟨N,hN⟩ := h.stable
  obtain ⟨M,hM⟩ := g.stable
  obtain ⟨_,_,ha,hy,ht,_⟩ := hN (N+M) (by omega)
  obtain ⟨_,_,ha',hy',ht',_⟩ := hM (N+M) (by omega)
  exact ⟨ha.symm.trans ha',hy.symm.trans hy',ht.symm.trans ht'⟩

#print axioms Complete.column_law
#print axioms Complete.delay_law
#print axioms Link.stable
#print axioms Link.unique

end LangtonsAnt.FreshPieces.Fold
