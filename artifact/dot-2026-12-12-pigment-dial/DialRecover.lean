import DialRead

/-!
# Six aligned blocks determine every active color

On the strip the retrospective formula is independent of the old
state. Off the strip only the queried lines matter, and there they
remain white. Six blocks are used, not a global transient bound.
-/
namespace LangtonsAnt.Pigment.Dial
open Fourteen Seal
set_option maxHeartbeats 0
variable {s t : State} {p : Point} {k : Nat} {i : Fin 104}

theorem aligned (h : Track s) (e : (run s (104*(k+6))).pos=(0,0)) :
    weight s.pos=0 := by
  have z := (h.blocks (k+6)).2.symm.trans e
  simp only [Prod.mk.injEq] at z
  unfold weight;omega

theorem blank (h : Track s) (start : weight s.pos=0) (white : s.board p=false)
    (off : ¬(-2≤weight p ∧ weight p≤8)) (n : Nat) : (run s n).board p=false := by
  have skip : ∀ j<n, (run s j).pos≠p := by
    intro j _ e
    have u := seed_stays h.heading h.matches j
    rw [start,e] at u
    obtain ⟨_,lo,hi,_⟩ := u
    omega
  exact (TraceHull.untouched s n p skip).trans white

theorem dye (h : Track s) (e : (run s (104*(k+6))).pos=(0,0)) (r : Region p) :
    (run s (104*(k+6))).board p=tint 104 p.1 (weight p+2).toNat 6 := by
  obtain ⟨x,l,u⟩ := r
  rw [Nat.mul_add,run_add] at e ⊢
  have z := (h.blocks k).1.shade (d:=p.1) (j:=(weight p+2).toNat) (by omega) 6 (by omega)
  have q : rel p.1 (weight p+2).toNat=p := by
    apply Prod.ext <;> simp only [rel,weight] at * <;> omega
  rw [e,zero_addPoint,q] at z
  exact z

theorem same (h : Track s) (g : Track t) (a : s.pos=(0,0)) (b : t.pos=(0,0))
    (m : s.board p=t.board p) (i : Nat) :
    (run s i).board p=(run t i).board p := by
  have l := h.previous p i
  have r := g.previous p i
  rw [a,zero_addPoint,m] at l
  rw [b,zero_addPoint] at r
  exact l.trans r.symm

theorem recover (h : Track s) (old : Fresh i s) (e : (run s (104*(k+6))).pos=(0,0)) :
    Seen i (run s (104*(k+6)+i.val)).board := by
  apply seen_iff.mpr
  intro p a
  rcases in_scope a with reg|⟨str,other⟩
  · rw [run_add]
    apply same (h.blocks _).1 root_track e root_start
    have ref := dye (k:=0) model_track root_start reg
    exact (dye h e reg).trans ref.symm
  rw [blank h (aligned h e) (old.white _ str) other,face_eq]
  exact (blank model_track (aligned (k:=0) model_track root_start)
    ((model_fresh i).white _ str) other _).symm

theorem stencil_bounds (m : p∈stencil i) : Region p ∧ p.1≤7 := by
  obtain ⟨ink,a⟩ := mem_stencil.mp m
  have r : Region p := by
    rcases in_scope a with reg|⟨str,other⟩
    · exact reg
    rw [face_eq,blank model_track (aligned (k:=0) model_track root_start)
      ((model_fresh i).white _ str) other] at ink
    contradiction
  refine ⟨r,?_⟩
  by_cases hit : ∃ j<i.val, (run root j).pos=p
  · obtain ⟨j,l,e⟩ := hit
    have b := Eight.box Eight.Verified.footprint root_track (i:=j) (by omega)
    rw [root_start,e] at b
    simp only at b
    omega
  rw [face,TraceHull.untouched root i.val p (fun j hj u => hit ⟨j,hj,u⟩)] at ink
  have mask := root_track.matches
  rw [root_start] at mask
  obtain ⟨_,lo,hi⟩ := r
  have b := reach (X:=0) (Y:=0) mask (p:=p) (by omega) (by omega) ink
  omega

#print axioms aligned
#print axioms blank
#print axioms dye
#print axioms same
#print axioms recover
#print axioms stencil_bounds
end LangtonsAnt.Pigment.Dial
