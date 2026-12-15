import RibbonView

/-!
# Every current physical lane survives the next-prefix guard

Only the chart’s change of axes, endpoint range and the next entry
word are used here. In particular no future period is assumed.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

variable {s : State} {f : Chart} {b : Batch} {i x y m e j : Nat} {out : Finish}

theorem Lane.point_ok (h : Lane s f b i x y) (hm : m.testBit i=true)
    (hf : f.perp) (hs : f.positive=b.pos) (he : s.dir=f.e)
    (hu : f.u s.pos=e) (hv : f.v s.pos= -1) (heb : e≤17)
    {n : Nat} {z c : Bool} (hw : Entry.reads s n=prefixWord z c)
    {u v : Nat} (hU : u≤3) (hV : v≤2) {t : Bool} (hp : patch z c u v=some t) :
    (point b x m e u v t).testBit i=true := by
  let q : Point := (-1-(v:Int),-(u:Int))
  have hc := first_color (q:=q) hw hp
  obtain ⟨ha,hb⟩ := cell_axes hf he q
  dsimp only [q] at ha hb hc
  rw [hs,hu] at ha
  rw [hv] at hb
  rw [point]
  cases hz : b.pos
  · rw [hz,ite_eq_right (by decide)] at ha
    rw [Bool.cond_false,Nat.add_eq]
    exact h.keeps (by omega) (by omega) (by omega) (by omega) hm hc
  rw [hz,ite_eq_left (by decide)] at ha
  rw [Bool.cond_true]
  by_cases hle : u≤e
  · rw [Nat.ble_eq.mpr hle,Bool.cond_true,Nat.sub_eq]
    exact h.keeps (by omega) (by omega) (by omega) (by omega) hm hc
  rw [show Nat.ble u e=false from Bool.eq_false_iff.mpr (fun h' => hle (Nat.ble_eq.mp h'))]
  exact hm

theorem Lane.passes_ok (h : Lane s f b i x y) (hm : m.testBit i=true)
    (hf : f.perp) (hs : f.positive=b.pos) (he : s.dir=f.e)
    (hu : f.u s.pos=e) (hv : f.v s.pos= -1) (heb : InRange (!b.a) (f.u s.pos))
    {n : Nat} {c : Bool} (hw : Entry.reads s n=prefixWord (!b.a) c) :
    (passes b x m e).testBit i=true := by
  have hq : e≤17 := by
    have ht := heb.2.1;split at ht <;> omega
  have mark := @Lane.point_ok s f b i x y m e h hm hf hs he hu hv hq n (!b.a) c hw
  cases hz : b.a
  · simp only [hz,Bool.not_false,InRange,ite_true] at heb mark
    rw [passes,hz,Bool.cond_false,Nat.ble_eq.mpr (show e≤17 by omega),
      Nat.beq_eq.mpr (show Nat.mod e 2=1 by change e%2=1;omega),Bool.and_self,Bool.cond_true]
    change ((usual b x m e) ||| (rival b x m e)).testBit i=true
    rw [Nat.testBit_or,Bool.or_eq_true]
    cases c
    · left
      obtain ⟨ha,hb,hc,hd,he',hf'⟩ := usual_patch
      simp only [usual,Nat.land_eq,Nat.testBit_and,Bool.and_eq_true]
      exact ⟨⟨mark (by decide) (by decide) ha,mark (by decide) (by decide) hb⟩,
        ⟨⟨mark (by decide) (by decide) hc,mark (by decide) (by decide) hd⟩,
         ⟨mark (by decide) (by decide) he',mark (by decide) (by decide) hf'⟩⟩⟩
    right
    obtain ⟨ha,hb,hc,hd⟩ := rival_patch
    simp only [rival,Nat.land_eq,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨mark (by decide) (by decide) ha,mark (by decide) (by decide) hb⟩,
     ⟨mark (by decide) (by decide) hc,mark (by decide) (by decide) hd⟩⟩
  simp only [hz,Bool.not_true,InRange,Bool.false_eq_true,ite_false] at heb mark
  rw [passes,hz,Bool.cond_true,Nat.ble_eq.mpr (show e≤16 by omega),
    Nat.beq_eq.mpr (show Nat.mod e 2=0 by change e%2=0;omega),Bool.and_self,Bool.cond_true]
  obtain ⟨ha,hb,hc,hd⟩ := ten_patch c
  simp only [ten,Nat.land_eq,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨mark (by decide) (by decide) ha,mark (by decide) (by decide) hb⟩,
    ⟨mark (by decide) (by decide) hc,mark (by decide) (by decide) hd⟩⟩

theorem guarded (h : Arc s j b.a) (hs : (chart s j b.a).positive=b.pos)
    (hw : 2≤b.W ∧ b.W%2=0 ∧ b.H%2=0) {D : Nat} (hd : depth s j b.a=D)
    (hl : Lane (run s j) (chart s j b.a) b i 0 0) (hm : m.testBit i=true)
    (hit : launch b (filterOut b out) D m=true) :
    Done (run s (j+duration b.a)) (chart s j b.a) b i out := by
  obtain ⟨e,x,y,M,hu,hl',hm',hto⟩ := follows h hs hw hd hl hm hit
  obtain ⟨c,hc⟩ := h.right.word
  have hh := hl'.passes_ok hm' (perpendicular _ _ _) hs rfl hu (end_v _ _ _) h.stop hc
  rw [filterOut,live hh,Bool.false_or] at hto
  exact ⟨e,x,y,_,hu,hl',hh,hto⟩

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Lane.point_ok
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Lane.passes_ok
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.guarded
