import TenTraversal

/-!
# The height cost of distinct queried rows

For an arbitrary start use two families of twenty-row blocks, strictly
above and strictly below its row. The two initial alignment offsets are
one and two, in some order, so their sum is three. Each later block
has the same alignment as the first one.
-/

namespace LangtonsAnt.Mouth.Pocket.Ten
open AxialTen (AlignedBarrier)

variable {X Y : Int} {s : State} {n W : Nat} {rows : List Int}

private theorem toll {f : Nat → Int} {g : Nat → Prop} (n : Nat)
    {A P : Int} (h : ∀ z, f 0<z → z+20≤f n → (z+A)%2=P →
      ∃ t, t<n ∧ z≤f t ∧ f t<z+20 ∧ g t)
    {B : Int} (hb : f 0<B) (hp : (B+A)%2=P) (q : List Int)
    (hc : ∀ t, t<n → B≤f t → f t<f n → g t → f t∈q) :
    f n < B+20*(q.length:Int)+20 := by
  suffices ∀ m : Nat, q.length≤m → f n < B+20*(m:Int)+20 from this _ (Nat.le_refl _)
  intro m hm
  induction m generalizing B q with
  | zero =>
    by_cases he : B+20≤f n
    · obtain ⟨t,ht,hl,hr,hg⟩ := h B hb he hp
      have := hc t ht hl (by omega) hg
      rw [List.length_eq_zero_iff.mp (by omega : q.length=0)] at this
      contradiction
    omega
  | succ m ih =>
    by_cases he : B+20≤f n
    · obtain ⟨t,ht,hl,hr,hg⟩ := h B hb he hp
      have hi := hc t ht hl (by omega) hg
      have hm' : (q.erase (f t)).length≤m := by rw [List.length_erase_of_mem hi]; omega
      have := ih (B:=B+20) (by omega) (by omega) (q.erase (f t)) (by
        intro j hj hx hy hh
        apply (List.mem_erase_of_ne (by omega : f j≠f t)).mpr
        exact hc j hj (by omega) hy hh) hm'
      omega
    omega

private theorem offsets (s : State) (X Y : Int) :
    ∃ a : Int, 1≤a ∧ a≤2 ∧ (Y+a-X)%2=parity s ∧ (3-a-Y+X+1)%2=parity s := by
  have ht : 0≤parity s ∧ parity s<2 := by unfold parity axisParity;omega
  by_cases he : (Y+1-X)%2=parity s
  · exact ⟨1,by omega⟩
  · exact ⟨2,by omega⟩

theorem height (h : AlignedBarrier) (hw : W≤10) (hc : Cover X Y W s n rows)
    (hb : s.pos.2<Y) :
    ∀ i, i≤n → (run s i).pos.2<Y+↑(20*rows.length+21) := by
  obtain ⟨a,ha,ha',hp,_⟩ := offsets s X (Y-1)
  intro i hi
  have := toll (f:=fun t => (run s t).pos.2) (g:=paid X W s) i
    (A:=-X) (P:=parity s) (fun _ hl hr hpar => north h hw hl hr (by omega))
    (B:=Y-1+a) (by simp;omega) (by omega) rows (by
      intro j hj hl _ hg
      exact hc j (by omega) (by omega) (by omega) hg)
  omega

theorem spread (h : AlignedBarrier) (hw : W≤10) (hc : Cover X Y W s n rows) :
    ∃ B : Int, Y≤B ∧ ∀ i, i≤n → Y≤(run s i).pos.2 →
      B≤(run s i).pos.2 ∧ (run s i).pos.2<B+↑(20*rows.length+42) := by
  by_cases hb : s.pos.2<Y
  · refine ⟨Y,Int.le_refl _,?_⟩
    intro i hi hy
    have := height h hw hc hb i hi
    omega
  obtain ⟨a,ha,ha',hp,hp'⟩ := offsets s X s.pos.2
  let up := rows.filter fun z => decide (s.pos.2+1≤z)
  let down := (rows.map Neg.neg).filter fun z => decide (1-s.pos.2≤z)
  have hn : up.length+down.length≤rows.length :=
    StripFive.Support.count_split s.pos.2 rows
  let B := max Y (s.pos.2-20*↑down.length+a-22)
  refine ⟨B,by unfold B; omega,?_⟩
  intro i hi hy
  have hu := toll (f:=fun t => (run s t).pos.2) (g:=paid X W s) i
    (A:=-X) (P:=parity s) (fun _ hl hr hpar => north h hw hl hr (by omega))
    (B:=s.pos.2+a) (by simp;omega) (by omega) up (by
      intro j hj hl _ hg
      exact List.mem_filter.mpr ⟨hc j (by omega) (by omega) (by omega) hg,
        decide_eq_true (by omega)⟩)
  have hd := toll (f:=fun t => -(run s t).pos.2) (g:=paid X W s) i
    (A:=X+1) (P:=parity s) (fun _ hl hr hpar => south h hw hl hr (by omega))
    (B:=3-a-s.pos.2) (by simp;omega) (by omega) down (by
      intro j hj hl hr hg
      have hm := hc j (by omega) (by omega) (by omega) hg
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true (by omega)⟩)
  unfold B
  omega

end LangtonsAnt.Mouth.Pocket.Ten
