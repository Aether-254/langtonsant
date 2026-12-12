import BallisticGeneral
import RootTail
import PeriodicGrowthResidue

namespace LangtonsAnt.Wake

/-- The cellwise color has stabilized; no limiting object is assumed. -/
def Settles (s : State) (b : Board) : Prop :=
  ∀ p : Point, ∃ t : Nat, ∀ n≥t, (run s n).board p=b p

theorem add_right_inj {p q v : Point} :
    addPoint p v=addPoint q v ↔ p=q := by
  constructor
  · intro h
    apply Prod.ext
    · have h₁ := congrArg Prod.fst h
      simp only [addPoint] at h₁
      omega
    · have h₂ := congrArg Prod.snd h
      simp only [addPoint] at h₂
      omega
  · exact fun h=>congrArg (fun q => addPoint q v) h

/-- The ant eventually passes every forward level of every linear
coordinate with positive period advance. -/
theorem forward_escape {s : State} {T P : Nat} {v : Point} {a b : Int}
    (h : HighwayFrom s T P v) (hP : 0<P) (hv : 0<linearForm a b v) (B : Int) :
    ∃ t≥T, ∀ n≥t, B<linearForm a b (run s n).pos := by
  let f (n : Nat) := linearForm a b (run s (T+n)).pos
  let m := linearForm a b v
  let F := 0 :: (List.range P).map (fun i => -f i)
  have hnF : F≠[] := by simp [F]
  let k := (B + F.max hnF).toNat+1
  have per (n : Nat) : f (n+P)=f n+m := by
    dsimp [f,m]
    rw [← Nat.add_assoc,(h (T+n) (by omega)).1]
    exact linearForm_add _ _ _ _
  refine ⟨T+P*k,by omega,?_⟩
  intro n hn
  let i := (n-T)%P
  let j := (n-T)/P
  have hi : i<P := Nat.mod_lt _ hP
  have he : i+P*j=n-T := by
    have hh := Nat.div_add_mod (n-T) P
    dsimp [i,j]
    omega
  have hj : k≤j := by
    exact (Nat.le_div_iff_mul_le hP).2 (by rw [Nat.mul_comm];omega)
  have hf : -f i ≤ F.max hnF := by
    apply List.le_max_of_mem
    exact List.mem_cons_of_mem 0 (List.mem_map.2 ⟨i,List.mem_range.2 hi,rfl⟩)
  have hmul : (j:Int) ≤ (j:Int)*m := by
    have hm : 1≤m := by exact hv
    have hh := Int.mul_le_mul_of_nonneg_left hm (by omega : 0≤(j:Int))
    simpa only [Int.mul_one] using hh
  have hshift := RootTail.shift_mul per j i
  rw [he] at hshift
  have he' : T+(n-T)=n := by omega
  simp only [f,he'] at hshift hf
  dsimp [k] at hj
  omega

theorem history_agrees_in_forward_region {s : State} {T P : Nat} {v : Point}
    {a b X : Int} (h : HighwayFrom s T P v)
    (hbase : ∀ p, X≤linearForm a b p →
      (run s (T+P)).board (addPoint p v)=(run s T).board p) :
    ∀ n≥T, ∀ p, X≤linearForm a b p →
      (run s (n+P)).board (addPoint p v)=(run s n).board p := by
  suffices ∀ k, ∀ p, X≤linearForm a b p →
      (run s ((T+k)+P)).board (addPoint p v)=(run s (T+k)).board p by
    intro n hn
    simpa only [Nat.add_sub_of_le hn] using this (n-T)
  intro k
  induction k with
  | zero => simpa only [Nat.add_zero] using hbase
  | succ k ih =>
    intro p hp
    rw [show T+(k+1)+P=T+k+P+1 by omega]
    change flip (run s (T+k+P)).board (run s (T+k+P)).pos (addPoint p v) =
      flip (run s (T+k)).board (run s (T+k)).pos p
    have hpose := (h (T+k) (by omega)).1
    change (run s (T+k+P)).pos=addPoint (run s (T+k)).pos v at hpose
    rw [hpose]
    by_cases he : p=(run s (T+k)).pos
    · subst p
      rw [flip_same,flip_same,ih _ hp]
    · rw [flip_other _ ((not_congr add_right_inj).2 he),flip_other _ he,ih p hp]

theorem frozen_range {s : State} {a b B : Int} {t : Nat}
    (hf : ∀ n≥t, B<linearForm a b (run s n).pos) :
    ∀ n≥t, ∀ p, linearForm a b p≤B → (run s n).board p=(run s t).board p := by
  intro n hn
  induction hn with
  | refl => simp
  | @step n hn ih =>
    intro p hp
    have hne : p≠(run s n).pos := by
      intro he
      rw [he] at hp
      have := hf n hn
      omega
    change flip (run s n).board (run s n).pos p=(run s t).board p
    rw [flip_other _ hne,ih p hp]

theorem exists_settled {s : State} {T P : Nat} {v : Point} {a b : Int}
    (h : HighwayFrom s T P v) (hP : 0<P) (hv : 0<linearForm a b v) :
    ∃ w : Board, Settles s w := by
  classical
  let st (p : Point) := Classical.choose (forward_escape h hP hv (linearForm a b p))
  refine ⟨fun p => (run s (st p)).board p,?_⟩
  intro p
  have he := (Classical.choose_spec (forward_escape h hP hv (linearForm a b p))).2
  exact ⟨st p,fun n hn => frozen_range he n hn p (Int.le_refl _)⟩

theorem settled_unique {s : State} {w z : Board} (hw : Settles s w) (hz : Settles s z) :
    w=z := by
  funext p
  obtain ⟨t,ht⟩ := hw p
  obtain ⟨u,hu⟩ := hz p
  exact (ht (t+u) (by omega)).symm.trans (hu (t+u) (by omega))

private theorem finiteSupport_white_above {s : State} (hs : FiniteSupport s.board) (s1 s2 : Int) :
    exists bound : Int, forall p, bound < linearForm s1 s2 p -> s.board p = false := by
  obtain ⟨cells, hc⟩ := hs
  let values := 0 :: cells.map (linearForm s1 s2)
  have hne : values ≠ [] := by simp [values]
  refine ⟨values.max hne, ?_⟩
  intro p hp
  cases he : s.board p with
  | false => rfl
  | true =>
    have hmem : linearForm s1 s2 p ∈ values :=
      List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨p, hc p he, rfl⟩)
    have hh := List.le_max_of_mem hmem
    omega

theorem support_gives_forward_agreement {s : State} {T P : Nat} {v : Point} (a b : Int)
    (hs : FiniteSupport s.board) :
    ∃ X : Int, ∀ p, X≤linearForm a b p →
      (run s (T+P)).board (addPoint p v)=(run s T).board p := by
  obtain ⟨C,hC⟩ := finiteSupport_white_above (finiteSupport_run s hs T) a b
  obtain ⟨D,hD⟩ := finiteSupport_white_above (finiteSupport_run s hs (T+P)) a b
  refine ⟨1+max C (D-linearForm a b v),?_⟩
  intro p hp
  have h₁ := Int.le_max_left C (D-linearForm a b v)
  have h₂ := Int.le_max_right C (D-linearForm a b v)
  have hsum : linearForm a b (addPoint p v) = linearForm a b p + linearForm a b v :=
    linearForm_add _ _ _ _
  rw [hC p (by omega),hD _ (by omega)]

/-- In the settled board, all sufficiently forward cells repeat by the
period displacement, though the finite initial disturbance need not. -/
theorem settled_eventually_periodic {s : State} {T P : Nat} {v : Point}
    {a b : Int} {w : Board} (h : HighwayFrom s T P v)
    (hs : FiniteSupport s.board) (hw : Settles s w) :
    ∃ X : Int, ∀ p, X≤linearForm a b p → w (addPoint p v)=w p := by
  obtain ⟨X,hX⟩ := support_gives_forward_agreement (T:=T) (P:=P) (v:=v) a b hs
  refine ⟨X,?_⟩
  intro p hp
  obtain ⟨t,ht⟩ := hw p
  obtain ⟨u,hu⟩ := hw (addPoint p v)
  have he := history_agrees_in_forward_region h hX (T+t+u) (by omega) p hp
  rw [ht _ (by omega),hu _ (by omega)] at he
  exact he

#print axioms forward_escape
#print axioms history_agrees_in_forward_region
#print axioms exists_settled
#print axioms settled_eventually_periodic

end LangtonsAnt.Wake
