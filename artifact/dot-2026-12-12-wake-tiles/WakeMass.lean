import WakeTransport
import BlackMoment

namespace LangtonsAnt.Wake

variable {a b : Int}

def west (a b X : Int) (xs : List Point) : List Point :=
  xs.filter (fun p => decide (linearForm a b p < X))
def east (a b X : Int) (xs : List Point) : List Point :=
  xs.filter (fun p => decide (X ≤ linearForm a b p))
def tile (a b X m : Int) (xs : List Point) : List Point :=
  xs.filter (fun p => decide (X ≤ linearForm a b p ∧ linearForm a b p < X+m))

private theorem length_split (a b X : Int) (xs : List Point) :
    (west a b X xs).length + (east a b X xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : linearForm a b p < X
    · simp only [west,east,List.filter_cons,h,decide_true,ite_true,Int.not_le.mpr h,
        decide_false,Bool.false_eq_true,ite_false,List.length_cons] at ih ⊢
      omega
    · have h' : X≤linearForm a b p := by omega
      simp only [west,east,List.filter_cons,h,decide_false,Bool.false_eq_true,ite_false,h',
        decide_true,ite_true,List.length_cons] at ih ⊢
      omega

private theorem length_split_east (a b X m : Int) (xs : List Point) (hm : 0<m) :
    (tile a b X m xs).length + (east a b (X+m) xs).length =
      (east a b X xs).length := by
  have h₁ : west a b (X+m) (east a b X xs) = tile a b X m xs := by
    unfold west east tile
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact and_comm
  have h₂ : east a b (X+m) (east a b X xs) = east a b (X+m) xs := by
    unfold east
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  rw [← h₁,← h₂,length_split]

private theorem sub_shift (p v : Point) : addPoint (addPoint p (negPoint v)) v=p := by
  apply Prod.ext <;> simp [addPoint,negPoint] <;> omega

private theorem f_run_add (s : FiniteState) (n p : Nat) :
    (s.run n).run p=s.run (n+p) := by
  induction p with
  | zero => simp [FiniteState.run]
  | succ p ih =>
    change ((s.run n).run p).step=(s.run (n+p)).step
    rw [ih]

private theorem mem_black (s : FiniteState) (n : Nat) (p : Point) :
    p∈(s.run n).black ↔ (run s.toState n).board p=true := by
  rw [←FiniteState.toState_run]
  simp [FiniteState.toState]

private theorem nodup_translate (v : Point) {xs : List Point} (hx : xs.Nodup) :
    (xs.map (fun p => addPoint p v)).Nodup := by
  change List.Pairwise (fun p q => p≠q) _
  rw [List.pairwise_map]
  exact hx.imp (fun hq => (not_congr add_right_inj).2 hq)

-- Coordinate-generic without rotation of the actual dynamics.
theorem card_of_settled_tile {s : FiniteState} (hn : s.black.Nodup)
    {T P : Nat} {v : Point} {w : Board}
    (hh : HighwayFrom s.toState T P v) (hp : 0<P) (hm : 0<linearForm a b v)
    (hw : Settles s.toState w) :
    ∃ X : Int,
      (∀ p, X≤linearForm a b p → w (addPoint p v)=w p) ∧
      ∀ Y≥X, ∃ cells : List Point, cells.Nodup ∧
        (∀ p, p∈cells ↔ Y≤linearForm a b p ∧
          linearForm a b p<Y+linearForm a b v ∧ w p=true) ∧
        cells.length=wordGrowth P (fun i => readColor s.toState (T+i)) := by
  obtain ⟨X,hX⟩ := support_gives_forward_agreement (T:=T) (P:=P) (v:=v) a b s.finiteSupport
  have shift := history_agrees_in_forward_region hh hX
  refine ⟨X,?_,?_⟩
  · intro p hx
    obtain ⟨t,ht⟩ := hw p
    obtain ⟨u,hu⟩ := hw (addPoint p v)
    have he := shift (T+t+u) (by omega) p hx
    rw [ht _ (by omega),hu _ (by omega)] at he
    exact he
  · intro Y hy
    let m := linearForm a b v
    obtain ⟨n,hnT,he⟩ := forward_escape hh hp hm (Y+m)
    let xs := (s.run n).black
    let ys := (s.run (n+P)).black
    have hx : xs.Nodup := s.nodup_run hn n
    have hys : ys.Nodup := s.nodup_run hn (n+P)
    have freeze := frozen_range he
    have fixed (p : Point) (h : linearForm a b p ≤ Y+m) :
        (run s.toState n).board p=w p := by
      obtain ⟨k,hk⟩ := hw p
      exact (freeze (n+k) (by omega) p h).symm.trans (hk _ (by omega))
    have flen : (west a b Y xs).length = (west a b Y ys).length := by
      apply List.Perm.length_eq
      apply (List.perm_ext_iff_of_nodup (hx.filter _) (hys.filter _)).2
      intro p
      simp only [List.mem_filter,decide_eq_true_eq,xs,ys,mem_black]
      by_cases hq : linearForm a b p<Y
      · have hr := freeze (n+P) (by omega) p (by omega)
        rw [hr]
      · simp only [hq,and_false]
    have elen : (east a b Y xs).length = (east a b (Y+m) ys).length := by
      rw [← List.length_map (f:=fun p => addPoint p v)]
      apply List.Perm.length_eq
      apply (List.perm_ext_iff_of_nodup (nodup_translate v (hx.filter _)) (hys.filter _)).2
      intro p
      simp only [List.mem_map,List.mem_filter,decide_eq_true_eq,xs,ys,mem_black]
      constructor
      · rintro ⟨q,⟨hq,hqn⟩,rfl⟩
        have hr := shift n hnT q (by omega)
        refine ⟨hr.trans hq,?_⟩
        have hsum : linearForm a b (addPoint q v) = linearForm a b q+m :=
          linearForm_add _ _ _ _
        omega
      · rintro ⟨hb,hpb⟩
        let q := addPoint p (negPoint v)
        have hr : addPoint q v=p := sub_shift p v
        have hsum : linearForm a b (addPoint q v) = linearForm a b q+m :=
          linearForm_add _ _ _ _
        rw [hr] at hsum
        refine ⟨q,⟨?_,by omega⟩,hr⟩
        have hb' := shift n hnT q (by omega)
        rw [hr] at hb'
        exact hb'.symm.trans hb
    have tlen : (tile a b Y m xs).length = (tile a b Y m ys).length := by
      apply List.Perm.length_eq
      apply (List.perm_ext_iff_of_nodup (hx.filter _) (hys.filter _)).2
      intro p
      simp only [List.mem_filter,decide_eq_true_eq,xs,ys,mem_black]
      by_cases hq : Y≤linearForm a b p ∧ linearForm a b p<Y+m
      · have hr := freeze (n+P) (by omega) p (by omega)
        rw [hr]
      · simp only [hq,and_false]
    have hn₀ := length_split a b Y xs
    have hn₁ := length_split a b Y ys
    have hn₂ := length_split_east a b Y m ys hm
    have hxs : ((ys.length : Nat):Int) - xs.length = (tile a b Y m xs).length := by
      omega
    have ng : (ys.length:Int) - xs.length =
        wordGrowth P (fun i => readColor s.toState (T+i)) := by
      have hstart := (periodic_tail_consistent_at_start s.finiteSupport hp hh).growth_eq_turn_balance
      have hshift := BlackMoment.growth_from_tail_start hh hnT
      have hg := (s.run n).black_length_run hx P
      have hr : (s.run n).toState=run s.toState n :=
        FiniteState.toState_run s n
      rw [f_run_add,hr] at hg
      have hreads : readColor (run s.toState n) = fun i => readColor s.toState (n+i) := by
        funext i
        rw [readColor,← run_add,← readColor]
      rw [hreads,hshift,hstart] at hg
      exact hg
    refine ⟨tile a b Y m xs,hx.filter _,?_,by omega⟩
    intro p
    simp only [tile,List.mem_filter,decide_eq_true_eq,xs,mem_black]
    by_cases hq : linearForm a b p≤Y+m
    · rw [fixed p hq]
      change (w p=true ∧ Y≤linearForm a b p ∧ linearForm a b p<Y+m) ↔
        (Y≤linearForm a b p ∧ linearForm a b p<Y+m ∧ w p=true)
      exact ⟨fun ⟨hw,hl,hh⟩ => ⟨hl,hh,hw⟩,fun ⟨hl,hh,hw⟩ => ⟨hw,hl,hh⟩⟩
    · omega

private def unique {a : Type} [DecidableEq a] : List a -> List a
  | [] => []
  | x :: xs => if x ∈ xs then unique xs else x :: unique xs

@[simp] private theorem mem_unique {a : Type} [DecidableEq a] (x : a) (xs : List a) :
    x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
      by_cases hy : y ∈ ys
      · simp only [unique, ite_eq_left hy, ih, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hy) id⟩
      · simp [unique, hy, ih]

private theorem nodup_unique {a : Type} [DecidableEq a] (xs : List a) :
    (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
      by_cases hx : x ∈ xs
      · simpa [unique, hx] using ih
      · simp [unique, hx, ih]

private theorem exact_rep (s : State) (hs : FiniteSupport s.board) :
    ∃ fs : FiniteState, fs.black.Nodup ∧ fs.toState=s := by
  obtain ⟨xs, cover⟩ := hs
  let bs := (unique xs).filter s.board
  have hb : (fun p => decide (p∈bs))=s.board := by
    funext p
    cases he : s.board p
    · simp [bs,he]
    · simp [bs,he,cover p he]
  refine ⟨⟨bs,s.pos,s.dir⟩,(nodup_unique xs).filter _,?_⟩
  change ({board := _, pos := s.pos, dir := s.dir} : State)=s
  rw [hb]

/-- A finite-support translating trajectory has a unique settled wake.
In any forward rank, it is eventually invariant under drift, and every
slab of one drift-width contains exactly one period's black growth. -/
theorem finite_wake {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hs : FiniteSupport s.board) (hp : 0<P)
    (hm : 0<linearForm a b v) :
    ∃ w : Board, Settles s w ∧
      ∃ X : Int,
        (∀ p, X≤linearForm a b p → w (addPoint p v)=w p) ∧
        ∀ Y≥X, ∃ cells : List Point, cells.Nodup ∧
          (∀ p, p∈cells ↔ Y≤linearForm a b p ∧
            linearForm a b p<Y+linearForm a b v ∧ w p=true) ∧
          cells.length=wordGrowth P (fun i => readColor s (T+i)) := by
  obtain ⟨f,hf,rfl⟩ := exact_rep s hs
  obtain ⟨w,hw⟩ := exists_settled h hp hm
  exact ⟨w,hw,card_of_settled_tile hf h hp hm hw⟩

/-- Combining adjacent settled slabs introduces no collisions. -/
theorem stack_tiles {w : Board} {X m : Int} {g : Nat}
    (hm : 0<m)
    (tiles : ∀ Y≥X, ∃ cells : List Point, cells.Nodup ∧
      (∀ p, p∈cells ↔ Y≤linearForm a b p ∧
        linearForm a b p<Y+m ∧ w p=true) ∧ cells.length=g)
    {Y : Int} (hy : X≤Y) (k : Nat) :
    ∃ cells : List Point, cells.Nodup ∧
      (∀ p, p∈cells ↔ Y≤linearForm a b p ∧
        linearForm a b p<Y+(k:Int)*m ∧ w p=true) ∧ cells.length=k*g := by
  induction k with
  | zero =>
    refine ⟨[],List.nodup_nil,?_,by simp⟩
    intro p
    simp only [List.not_mem_nil,Int.natCast_zero,Int.zero_mul,Int.add_zero]
    exact ⟨False.elim,fun h => (Int.not_lt_of_ge h.1) h.2.1⟩
  | succ k ih =>
    obtain ⟨xs,hxs,hx,hlx⟩ := ih
    obtain ⟨ys,hys,hy',hly⟩ := tiles (Y+(k:Int)*m)
      (by have := Int.mul_nonneg (by omega : (0:Int)≤k) (by omega : 0≤m);omega)
    refine ⟨xs++ys,List.nodup_append.2 ⟨hxs,hys,?_⟩,?_,?_⟩
    · intro p hp q hq hep
      subst q
      have e := (hx p).1 hp
      have f := (hy' p).1 hq
      omega
    · intro p
      simp only [List.mem_append,hx,hy',Int.natCast_succ,Int.add_mul,Int.one_mul]
      have hlen : 0≤(k:Int)*m := Int.mul_nonneg (by omega) (by omega)
      constructor
      · rintro (⟨hlo,hhi,hb⟩|⟨hlo,hhi,hb⟩)
        · exact ⟨hlo,by omega,hb⟩
        · exact ⟨by omega,by omega,hb⟩
      · rintro ⟨hlo,hhi,hb⟩
        by_cases hq : linearForm a b p<Y+(k:Int)*m
        · exact .inl ⟨hlo,hq,hb⟩
        · exact .inr ⟨by omega,by omega,hb⟩
    · rw [List.length_append,hlx,hly,Nat.succ_mul]

/-- The standard wake contributes exactly twelve cells per drift-width
slab, or 12*k in a slab of k such widths. -/
theorem standard_wake {s : State} {T : Nat} {v : Point}
    (h : StandardHighwayFrom s T v) (hs : FiniteSupport s.board)
    (hm : 0<linearForm a b v) :
    ∃ w : Board, Settles s w ∧
      ∃ X : Int,
        (∀ p, X≤linearForm a b p → w (addPoint p v)=w p) ∧
        ∀ Y≥X, ∀ k : Nat, ∃ cells : List Point, cells.Nodup ∧
          (∀ p, p∈cells ↔ Y≤linearForm a b p ∧
            linearForm a b p<Y+(k:Int)*linearForm a b v ∧ w p=true) ∧
          cells.length=k*12 := by
  obtain ⟨w,hw,X,hperiod,htile⟩ := finite_wake h.1 hs (by decide) hm
  have hg := (periodic_tail_consistent_at_start hs (by decide) h.1).growth_eq_turn_balance
  have he : (fun i => readColor s (T+i))=certifiedColor :=
    funext (fun i => (h.2 i).trans (standardColor_eq_certifiedColor i))
  have hcount : wordGrowth 104 (fun i => readColor s (T+i))=12 := by
    rw [he,standard_word_growthInt] at hg
    rw [he]
    omega
  rw [hcount] at htile
  exact ⟨w,hw,X,hperiod,fun _ hy k => stack_tiles hm htile hy k⟩

#print axioms card_of_settled_tile
#print axioms finite_wake
#print axioms stack_tiles
#print axioms standard_wake

end LangtonsAnt.Wake
