import CompressedChart136
import Paired136CutBudget

/-! A physically compressed implementation of the 27-charge atlas. It
uses the same numerical Chart136 roots for any physical period. -/
namespace LangtonsAnt.RankPorts.SharedChart
open Packed Wide136Sight
set_option maxHeartbeats 12000000

theorem projectCover {t : Atlas} {s : Bool}
    (hroot : marked t s 0 0 0 (shape empty)=true)
    (hcheck : Paired136Chart.verify t s 11 start=true)
    (u : TwinWall.Word) (hH : u.horizon=horizon) (hSide : s=u.side)
    (f : Bool) (hd : 0<u.depth) (hsmall : u.depth≤10)
    (hmass : u.mass s u.depth≤Paired136Chart.bound) :
    marked t s u.depth (u.cost s u.depth false) (u.cost s u.depth true)
      (shape (u.face f s u.depth))=true := by
  have hcap : u.mass u.side u.depth≤27 := by
    simpa only [Paired136Chart.bound,←hSide] using hmass
  have hProj := projection u hH hd hcap
  let q := Paired136Chart.query s
  have walk (k : Nat) (hk : k≤u.depth) :
      ∃ c, c.depth=k ∧ c.even=u.cost s k false ∧ c.oddCost=u.cost s k true ∧
        Paired136Chart.verify t s (11-k) c=true ∧
        marked t s k (u.cost s k false) (u.cost s k true) (shape (u.face f s k))=true ∧
        (k<u.depth → Models c.front (u.face f s k)) := by
    induction k with
    | zero =>
      refine ⟨start,rfl,(u.cost_zero s false).symm,(u.cost_zero s true).symm,hcheck,?_,?_⟩
      · simpa [u.cost_zero,u.face_zero,shape,empty] using hroot
      · intro _
        rw [u.face_zero]
        exact empty_models
    | succ k ih =>
      obtain ⟨c,hdepth,he,ho,hprev,_,hmodel⟩ := ih (by omega)
      have hlt : k<u.depth := by omega
      have hf : Models c.front (ports true (u.view f s k)) := by
        rw [←u.face_eq]
        exact hmodel hlt
      have hmass' : u.mass s (k+1)≤Paired136Chart.bound := by
        have ht := u.mass_gap s (d:=k+1) (n:=u.depth) (by omega) u.depth_le
        omega
      have hbudget : u.cross s k≤Paired136Chart.cap c := by
        rw [u.mass_step,TwinWall.Word.mass] at hmass'
        unfold Paired136Chart.cap
        omega
      obtain ⟨a,ha,b,hb,ts,hm⟩ := proposals hf
        (show Legal (odd c.depth) (u.view f s k) by
          rw [hdepth]; exact u.project_view_legal hProj f s k hSide hlt)
        (u.project_view_small hProj f s k)
        (cap:=Paired136Chart.cap c) (fun z => by rw [u.view_flow]; exact hbudget)
      let j := c.charge a.length b.length
      have hj : j=u.cross s k := by
        have hz := hm.size_flow hf
        rw [u.view_flow] at hz
        change a.length+b.length=flow c.front true+u.cross s k at hz
        unfold j Cursor.charge
        omega
      have hu : Paired136Chart.allow c a.length b.length=true := by
        have hj' : 0<j := hj.symm ▸ u.cross_pos s (by have := u.depth_le; omega : k<u.span)
        have hc' : j≤Paired136Chart.cap c := hj.symm ▸ hbudget
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hj',decide_eq_true hc'⟩
      have hmem := Paired136Chart.mem_options ha hb hu
      rw [show 11-k=(11-(k+1))+1 by omega,Paired136Chart.verify,List.all_eq_true] at hprev
      have ht := hprev _ hmem
      rw [Paired136Chart.check,Bulk.guardedClose_eq_on_model hm.raw_ok] at ht
      let cp := q.advance c (a,b) (Bulk.close (raw (two a b)))
      have hnext : Paired136Chart.verify t s (11-(k+1)) cp=true :=
        (Bool.and_eq_true_iff.mp ht).2
      have hmark : marked t s cp.depth cp.even cp.oddCost (shape cp.front)=true :=
        (Bool.and_eq_true_iff.mp ht).1
      have hd' : cp.depth=k+1 := congrArg (·+1) hdepth
      have he' : cp.even=u.cost s (k+1) false := by
        change c.e j=_
        rw [Cursor.e,he,hj,hdepth,u.cost_step]
        cases odd k <;> rfl
      have ho' : cp.oddCost=u.cost s (k+1) true := by
        change c.o j=_
        rw [Cursor.o,ho,hj,hdepth,u.cost_step] <;> cases odd k <;> rfl
      have hM := horizon.push_ok hm (Bulk.close_ok hm.raw_ok) s (odd c.depth)
      have hM' : Models cp.front (u.horizon.send s (odd k) (ports false (u.view f s k))) := by
        have hkd : odd c.depth=odd k := congrArg odd hdepth
        rw [hH,←hkd]
        exact hM
      have hShape : shape cp.front=shape (u.face f s (k+1)) := by
        rw [u.face_shape]; exact hM'.shape_eq
      refine ⟨cp,hd',he',ho',hnext,?_,?_⟩
      · rw [hd',he',ho',hShape] at hmark
        exact hmark
      · intro hk'
        rw [u.face_step f s k hSide hk']
        exact hM'
  obtain ⟨_,_,_,_,_,h,_⟩ := walk u.depth (by omega)
  exact h

theorem universal_cover {t : Atlas} {s : Bool}
    (hroot : marked t s 0 0 0 (shape empty)=true)
    (hcheck : Paired136Chart.verify t s 11 start=true)
    (w : WideWord) (f : Bool) (d : Nat) (hn : d≤w.span)
    (hm : w.mass s d≤27) :
    d≤8 ∧ marked t s d (w.cost s d false) (w.cost s d true) (shape (w.face f s d))=true := by
  have hn₀ : d≤8 := by
    by_cases ht : d≤8
    · exact ht
    · have hf := Paired136CutBudget.nineFloor_sound w s (by omega)
      have hg := w.mass_gap s (d:=9) (n:=d) (by omega) hn
      cases s <;> simp [Paired136CutBudget.nineFloor] at hf <;> omega
  refine ⟨hn₀,?_⟩
  by_cases h0 : d=0
  · subst d
    simpa [w.cost_zero,w.face_zero,shape,empty] using hroot
  have hSpan : (w.span:Int)=layerWidth w.P w.read := w.span_cast
  obtain ⟨u,hp,hr,hs,hu,_⟩ := TwinWall.choose w.ok w.drift s d (by omega)
  let z : TwinWall.Word := {u with horizon := horizon}
  have hc₀ := same_cost w z hp hr s false d
  have hc₁ := same_cost w z hp hr s true d
  have hM : z.mass s z.depth≤Paired136Chart.bound := by
    change z.mass s u.depth≤27
    rw [hu,TwinWall.Word.mass,hc₀,hc₁]
    exact hm
  have hZ := projectCover hroot hcheck z rfl hs.symm f (by change 0<u.depth;omega)
    (by change u.depth≤10;omega) hM
  change marked t s u.depth (z.cost s u.depth false) (z.cost s u.depth true)
    (shape (z.face f s u.depth))=true at hZ
  rwa [hu,hc₀,hc₁,same_face w z hp hr] at hZ

#print axioms projectCover
#print axioms universal_cover
end LangtonsAnt.RankPorts.SharedChart
