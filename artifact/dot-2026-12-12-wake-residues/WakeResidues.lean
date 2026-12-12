import WakeTransport

namespace LangtonsAnt.Wake

def scale (v : Point) (k : Int) : Point := (k*v.1,k*v.2)

theorem scale_rank (a b : Int) (v : Point) (k : Int) :
    linearForm a b (scale v k) = k * linearForm a b v := by
  simp only [linearForm,scale,Int.mul_add]
  ac_rfl

/-- Executable full-displacement class test using any advancing rank. -/
def classHit (a b : Int) (v p q : Point) : Bool :=
  let k := (linearForm a b p - linearForm a b q) / linearForm a b v
  decide (addPoint q (scale v k)=p)

theorem classHit_iff {a b : Int} {v p q : Point} (hm : 0<linearForm a b v) :
    classHit a b v p q=true ↔ ∃ k : Int, addPoint q (scale v k)=p := by
  unfold classHit
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨_,h⟩
  · rintro ⟨k,hk⟩
    have hsum : linearForm a b p-linearForm a b q=k*linearForm a b v := by
      have he := linearForm_add a b q (scale v k)
      change linearForm a b (addPoint q (scale v k))=_ at he
      rw [scale_rank,hk] at he
      omega
    rw [hsum,Int.mul_ediv_cancel k (by omega),hk]

def visited (s : State) (p : Point) (n : Nat) : List Nat :=
  (List.range n).filter (fun i => decide ((run s i).pos=p))

theorem visit_color (s : State) (p : Point) (n : Nat) :
    (run s n).board p =
      (if (visited s p n).length%2=1 then !(s.board p) else s.board p) := by
  induction n with
  | zero => simp [visited]
  | succ n ih =>
    have hn : (visited s p (n+1)).length = (visited s p n).length +
        (if (run s n).pos=p then 1 else 0) := by
      unfold visited
      rw [List.range_succ,List.filter_append,List.length_append]
      by_cases h : (run s n).pos=p <;> simp [h]
    change flip (run s n).board (run s n).pos p=_
    rw [hn]
    by_cases hp : (run s n).pos=p
    · simp only [hp,flip_same,ih,ite_true]
      split <;> split <;> simp_all <;> omega
    · simp [flip_other _ (Ne.symm hp),ih,hp]

theorem periodic_pose_scale {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (i k : Nat) :
    (run s (T+(i+P*k))).pos=addPoint (run s (T+i)).pos (scale v k) := by
  have hx (i : Nat) :
      (run s (T+(i+P))).pos.1=(run s (T+i)).pos.1+v.1 := by
    have he := congrArg Prod.fst (h (T+i) (by omega)).1
    simpa only [Nat.add_assoc] using he
  have hy (i : Nat) :
      (run s (T+(i+P))).pos.2=(run s (T+i)).pos.2+v.2 := by
    have he := congrArg Prod.snd (h (T+i) (by omega)).1
    simpa only [Nat.add_assoc] using he
  apply Prod.ext
  · exact RootTail.shift_mul (f:=fun j => (run s (T+j)).pos.1) hx k i
  · exact RootTail.shift_mul (f:=fun j => (run s (T+j)).pos.2) hy k i

private theorem phase_and_lap {T P n : Nat} (h : T≤n) :
    n = T + ((n-T)%P+P*((n-T)/P)) := by
  have := Nat.div_add_mod (n-T) P
  omega

def classPhases (s : State) (T P : Nat) (a b : Int) (v p : Point) : List Nat :=
  (List.range P).filter (fun i => classHit a b v p (run s (T+i)).pos)

private theorem visit_count_eq_phases {s : State} {T P N : Nat} {v p : Point} {a b : Int}
    (h : HighwayFrom s T P v) (hp : 0<P) (hm : 0<linearForm a b v)
    (hclear : ∀ i<T+P, linearForm a b (run s i).pos<linearForm a b p)
    (hpast : ∀ i≥N, linearForm a b p<linearForm a b (run s i).pos) :
    (visited s p N).length=(classPhases s T P a b v p).length := by
  let phase := fun i : Nat => (i-T)%P
  let hits := visited s p N
  let phases := classPhases s T P a b v p
  have hit (i : Nat) : i∈hits ↔ i<N ∧ (run s i).pos=p := by
    simp [hits,visited]
  have nth (i : Nat) (hi : i∈hits) : T≤i := by
    by_cases ht : i<T
    · have hc := hclear i (by omega)
      have he := (hit i).1 hi
      rw [he.2] at hc
      omega
    · omega
  have canon (j : Nat) : j∈phases ↔ j<P ∧
      ∃ k : Int, addPoint (run s (T+j)).pos (scale v k)=p := by
    simp [phases,classPhases,classHit_iff hm]
  have split (i : Nat) (hi : i∈hits) :
      addPoint (run s (T+phase i)).pos (scale v (↑((i-T)/P : Nat)))=p := by
    have hshift := periodic_pose_scale h (phase i) ((i-T)/P)
    rw [← phase_and_lap (nth i hi), (hit i).1 hi |>.2] at hshift
    exact hshift.symm
  have inj (i j : Nat) (hi : i∈hits) (hj : j∈hits) (he : phase i=phase j) : i=j := by
    have si := split i hi
    have sj := split j hj
    rw [he] at si
    have s₁ := linearForm_add a b (run s (T+phase j)).pos (scale v (↑((i-T)/P : Nat)))
    have s₂ := linearForm_add a b (run s (T+phase j)).pos (scale v (↑((j-T)/P : Nat)))
    change linearForm a b (addPoint _ _) = _ at s₁ s₂
    rw [si,scale_rank] at s₁
    rw [sj,scale_rank] at s₂
    have heq : (↑((i-T)/P : Nat) : Int) * linearForm a b v =
        (↑((j-T)/P : Nat) : Int) * linearForm a b v := by omega
    have heq' : (i-T)/P=(j-T)/P := by
      have hh := Int.eq_of_mul_eq_mul_right (by omega : linearForm a b v≠0) heq
      omega
    have ei := phase_and_lap (P:=P) (nth i hi)
    have ej := phase_and_lap (P:=P) (nth j hj)
    change (i-T)%P=(j-T)%P at he
    rw [he,heq'] at ei
    exact ei.trans ej.symm
  have hnd : hits.Nodup := List.nodup_range.filter _
  have hpnd : phases.Nodup := List.nodup_range.filter _
  have hnmap : (hits.map phase).Nodup := by
    change List.Pairwise (fun x y => x≠y) _
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hnd
    intro i j hi hj hne he
    exact hne (inj i j hi hj he)
  rw [← List.length_map (f:=phase)]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup hnmap hpnd).2
  intro j
  constructor
  · rintro hm'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hm'
    exact (canon (phase i)).2 ⟨Nat.mod_lt _ hp,⟨_,split i hi⟩⟩
  · intro hj
    obtain ⟨hjP,k,hk⟩ := (canon j).1 hj
    have hsum := linearForm_add a b (run s (T+j)).pos (scale v k)
    change linearForm a b (addPoint _ _) = _ at hsum
    rw [hk,scale_rank] at hsum
    have hpos : 0≤k := by
      by_cases hk' : k<0
      · have hneg := Int.mul_neg_of_neg_of_pos hk' hm
        have hh := hclear (T+j) (by omega)
        omega
      · omega
    let d := k.toNat
    let i := T+(j+P*d)
    have he : (run s i).pos=p := by
      dsimp only [i]
      rw [periodic_pose_scale h j d]
      have hd : (d:Int)=k := by dsimp [d];omega
      exact hd.symm ▸ hk
    have hi : i<N := by
      by_cases hn : N≤i
      · have hbad := hpast i hn
        rw [he] at hbad
        omega
      · omega
    have hphase : phase i=j := by
      have hsub : i-T=j+P*d := by dsimp [i];omega
      unfold phase
      rw [hsub,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hjP]
    exact List.mem_map.2 ⟨i,(hit i).2 ⟨hi,he⟩,hphase⟩

/-- The exact color of every sufficiently forward settled cell is the
parity of its full displacement class in a single simulated period. -/
theorem settled_color_of_phases {s : State} {T P : Nat} {v : Point} {a b : Int}
    {w : Board} (h : HighwayFrom s T P v) (hp : 0<P) (hm : 0<linearForm a b v)
    (hf : FiniteSupport s.board) (hw : Settles s w) :
    ∃ X : Int, ∀ p, X≤linearForm a b p →
      w p=decide ((classPhases s T P a b v p).length%2=1) := by
  obtain ⟨xs,hxs⟩ := hf
  let all := xs ++ (List.range (T+P)).map (fun i => (run s i).pos)
  let coords := 0 :: all.map (linearForm a b)
  have hnon : coords≠[] := by simp [coords]
  let X := 1+coords.max hnon
  refine ⟨X,?_⟩
  intro p hp'
  have hl (q : Point) (hq : q∈all) : linearForm a b q<linearForm a b p := by
    have hmem : linearForm a b q∈coords :=
      List.mem_cons_of_mem _ (List.mem_map.2 ⟨q,hq,rfl⟩)
    have hh := List.le_max_of_mem hmem
    dsimp [X] at hp'
    omega
  have hinitial : s.board p=false := by
    cases hq : s.board p
    · rfl
    · have hbad := hl p (List.mem_append_left _ (hxs p hq))
      omega
  have hclear : ∀ i<T+P, linearForm a b (run s i).pos<linearForm a b p := by
    intro i hi
    apply hl
    exact List.mem_append_right _ (List.mem_map.2 ⟨i,List.mem_range.2 hi,rfl⟩)
  obtain ⟨U,_,hU⟩ := forward_escape h hp hm (linearForm a b p)
  obtain ⟨V,hV⟩ := hw p
  have he := visit_count_eq_phases h hp hm hclear (N:=U+V) (fun i hi => hU i (by omega))
  have hc := visit_color s p (U+V)
  rw [hV _ (by omega),he,hinitial] at hc
  by_cases hs : (classPhases s T P a b v p).length%2=1 <;> simpa [hs] using hc

#print axioms classHit_iff
#print axioms visit_color
#print axioms periodic_pose_scale
#print axioms settled_color_of_phases

end LangtonsAnt.Wake
