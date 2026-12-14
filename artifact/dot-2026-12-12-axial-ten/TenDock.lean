import TenPhase

/-!
# Sound progress from a projected seam

The west case is unrestricted, even transversely. At a seam, parity
predicts which five horizontal arrivals need checking; the next
landing belongs to the corresponding simultaneous bitset update.
-/

namespace LangtonsAnt.AxialTen
open AxialNine (horizontal vertical)

def Table.Progress (T : Table) (X B : Int) (s : State) : Prop :=
  (step s).pos.1<X+T.width ∧
    (Phase T X B (step s) ∨ (T.Band X B (step s) → Phase T X B (step (step s))))

variable {T : Table} {X B : Int} {s : State} {R : Row} {i c : Nat}

theorem west_step (h : T.Checked) (hi : i<T.count) (hr : T.row i=R)
    (hc : c<1024) (hcol : Column X B R.seam c s.board)
    (hright : T.Right X B R.seam R.right s.board)
    (hx : s.pos.1<X+R.seam) (hw : R.west.testBit c) : T.Progress X B s := by
  have hv : Phase T X B (step s) := by
    apply Phase.dock hi hr hc (hcol.away (p:=s.pos) (by omega)) (hright.left (by omega))
    rcases from_west hx with hl|⟨hx',hd⟩
    · exact Or.inl ⟨hl,hw⟩
    · exact Or.inr ⟨hx',true,hd,hw⟩
  exact ⟨hv.bound h,Or.inl hv⟩

theorem seam_step {e : Bool} (h : T.Checked) (hi : i<T.count) (hr : T.row i=R)
    (hc : c<1024) (hcol : Column X B R.seam c s.board)
    (hright : T.Right X B R.seam R.right s.board)
    (hx : s.pos.1=X+R.seam) (hd : s.dir=horizontal e)
    (hv : (R.source (s.pos.2-B).toNat e).testBit c)
    (hp : (X+B+1)%2=axisParity s) (hb : T.Band X B s) :
    T.Progress X B s := by
  have ht := h.seam_lt hi
  rw [hr] at ht
  have hyb := hb (by omega) (by omega)
  let y := (s.pos.2-B).toNat
  have hy : s.pos.2=B+y := by unfold y;omega
  have hyt : y<10 := by omega
  have hpos : s.pos=(X+R.seam,B+y) := Prod.ext hx hy
  have hcolor : s.board s.pos=c.testBit y := by rw [hpos];exact hcol y hyt
  let u := c.testBit y == e
  obtain ⟨hx',hy',hd'⟩ := first (u:=u) hd (by rw [hcolor])
  refine ⟨by omega,Or.inr ?_⟩
  intro hb'
  have hmb := hb' (by omega) (by omega)
  let m := ((step s).pos.2-B).toNat
  have hm : (step s).pos.2=B+m := by unfold m;omega
  have hmt : m<10 := by omega
  have hmove : (m:Int)=y+if u then 1 else -1 := by omega
  have hpar := aligned hp hd hx hy
  have hpar' : m%2≠(T.row i).seam%2 := by
    rw [hr]
    split at hmove <;> omega
  have hport := h.port hi hmt hpar'
  rw [hr] at hport
  simp only [Table.port,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hport
  have hx'' : (step s).pos.1=X+R.seam := by omega
  have hpos' : (step s).pos=(X+R.seam,B+m) := Prod.ext hx'' hm
  have hc1 := hcol.toggle hpos
  have hc2 := hc1.toggle hpos'
  have hr1 := hright.left (p:=s.pos) (by omega)
  have hr2 := hr1.left (p:=(step s).pos) (by omega)
  have hcolor' : (step s).board (step s).pos=(c ^^^ 2^y).testBit m := by
    rw [hpos'];exact hc1 m hmt
  let r := (c ^^^ 2^y).testBit m != u
  obtain ⟨hxe,hye,hde⟩ := second (e:=r) hd' (by rw [hcolor'])
  have he := flow_mem (R:=R) (e:=e) (u:=u) (r:=r) hc hyt hmt hv rfl rfl hmove
  have he' := toggle_lt (toggle_lt hc hyt) hmt
  cases er : r with
  | false =>
    rw [er] at he hxe
    have hv' := inside_mem hport.1 he
    apply Phase.dock hi hr he' hc2 hr2
    exact Or.inl ⟨by simp only [Bool.false_eq_true, ↓reduceIte] at hxe;omega,hv'⟩
  | true =>
    rw [er] at he hxe hde
    rcases hport.2 with hz|hgo
    · simp [hz] at he
    · apply activate h he' hc2 hr2 he _ _ hmt hde hgo
      · simp only [↓reduceIte] at hxe
        omega
      · omega

end LangtonsAnt.AxialTen
