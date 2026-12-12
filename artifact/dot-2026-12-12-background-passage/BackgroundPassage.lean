import FinitePassage

namespace LangtonsAnt.FinitePassage
open EastExcursionReplay DiagonalStrip

/-- Freshness is not needed: the two aligned starting half-planes
only have to carry the same background. -/
theorem finite_background_passage {s : State} {X Y H J : Int} {N : Nat}
    (h₀ : s.pos.1 < X) (hXY : X < Y)
    (hb : Boards 0 (frame X H s).board (frame Y J s).board)
    (hn : Y ≤ (run s N).pos.1) (eq : key X H s N = key Y J s N) :
    ∃ u P : Nat, 0 < P ∧ u+P ≤ N ∧ HighwayFrom s u P (Y-X,J-H-(Y-X)) ∧
      ∀ k, readColor s (u+k+P) = readColor s (u+k) := by
  have aux (Z L : Int) (hz : X ≤ Z) (hz' : Z ≤ Y) :
      ∃ t ≤ N, Pending 0 (frame Z L s).board (key Z L s N) (frame Z L (run s t)) ∧
        ∀ j, t ≤ j → j ≤ N → East Z (run s j) := by
    have hstart : ¬ East 0 (frame Z L s) := by rw [in_frame]; unfold East; omega
    have hend : East 0 (run (frame Z L s) N) := by
      rw [translate_run, in_frame]
      unfold East; omega
    obtain ⟨t,ht,hp,hg⟩ := (finite_trace _ _ hstart N).2 hend
    rw [stack_in_frame, translate_run] at hp
    refine ⟨t,ht,hp,fun j hj hj' => ?_⟩
    have hh := hg j hj hj'
    rwa [translate_run,in_frame] at hh
  obtain ⟨u,hu,pu,gu⟩ := aux X H (by omega) (by omega)
  obtain ⟨v,hv,pv,gv⟩ := aux Y J (by omega) (by omega)
  rw [eq] at pu
  have ha := pu.agrees hb pv
  have huv : u < v := by
    by_cases h : v ≤ u
    · have hp := pu.x
      change -X + (run s u).pos.1 = 0 at hp
      have hx := gv u h hu
      unfold East at hx
      omega
    · omega
  have he := guard_propagates hXY huv ha (fun j hj hj' => gu j hj (by omega))
  have hall (k : Nat) := prefix_agrees ha k (fun i _ => he i)
  refine ⟨u,v-u,by omega,by omega,?_,?_⟩
  · intro n hnu
    let k := n-u
    have hc := hall k
    rw [translate_run, translate_run, ← run_add s u k, ← run_add s v k,
      show u+k=n by dsimp [k]; omega,
      show v+k=n+(v-u) by dsimp [k]; omega] at hc
    obtain ⟨hpos,hdir,_⟩ := hc
    simp only [translate, addPoint, Prod.mk.injEq] at hpos hdir
    refine ⟨?_,hdir.symm⟩
    apply Prod.ext <;> dsimp <;> omega
  · intro k
    have hc := read_of_agrees (hall k) (he k)
    have hrd : readColor (frame X H (run s u)) k = readColor (frame Y J (run s v)) k := hc
    rw [translate_readColor, translate_readColor] at hrd
    have heq' : readColor s (u+k) = readColor s (v+k) := by
      simpa only [readColor, run_add s u k, run_add s v k] using hrd
    rw [show u+k+(v-u)=v+k by omega]
    exact heq'.symm

#print axioms finite_background_passage
theorem key_axial_mem (s : State) (X : Int) (A : List Int)
    (hA : ∀ n, (run s n).pos.2∈A) (n : Nat) :
    ∀ a∈key X X s n, a∈A := by
  induction n with
  | zero => simp [key,stack]
  | succ n ih =>
    by_cases h : (run s n).pos.1<X ∧ X≤(run s (n+1)).pos.1
    · have hc : Crossing X s n := ⟨Int.not_le.2 h.1,h.2⟩
      have hp := (crossing_pose hc).1
      have hy := congrArg Prod.snd hp
      change (run s (n+1)).pos.2=height s n-X at hy
      simp only [key,stack,ite_eq_left h,List.map_cons,List.mem_cons]
      intro a ha
      rcases ha with he|ha
      · rw [he,← hy]
        exact hA (n+1)
      · exact ih a ha
    · simp only [key,stack,ite_eq_right h]
      exact ih

theorem stack_length_eq_entries (X : Int) (s : State) (N : Nat) :
    (stack X s N).length=(eastEntries X s N).length := by
  induction N with
  | zero => simp [stack,eastEntries]
  | succ n ih =>
    simp only [eastEntries] at ih
    by_cases h : (run s n).pos.1 < X ∧ X≤(run s (n+1)).pos.1 <;>
      simp [-run_succ,stack,eastEntries,List.range_succ,List.filter_append,ih,h]

theorem key_stays {s : State} {X H : Int} {T : Nat}
    (h : ∀ n≥T, East X (run s n)) (k : Nat) :
    key X H s (T+k)=key X H s T := by
  unfold key
  congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := h (T+k) (by omega)
    have hn : ¬ ((run s (T+k)).pos.1 < X ∧ X≤(run s (T+k+1)).pos.1) :=
      fun hp => (Int.not_lt_of_ge hh) hp.1
    rw [← Nat.add_assoc,stack,ite_eq_right hn]
    exact ih

/-- A uniformly bounded axial crossing stack in a bounded transverse
alphabet yields a periodic translating tail even in a vertically
varying but east-periodic background. -/
theorem periodic_background_pumping (s : State) (A : List Int) (K q : Nat) (X₀ : Int)
    (h₀ : s.pos.1 < X₀) (hq : 0<q)
    (hperiod : ∀ p : Point, X₀≤p.1 → s.board (addPoint p (q,0))=s.board p)
    (hescape : ∀ X : Int, ∃ T, ∀ n≥T, East X (run s n))
    (hcount : ∀ X T, (eastEntries X s T).length≤K)
    (hA : ∀ n, (run s n).pos.2∈A) :
    ∃ t P : Nat, ∃ m : Int, 0<P ∧ 0<m ∧ HighwayFrom s t P (m,0) := by
  classical
  let cut : Nat→Int := fun i => X₀+(i:Int)*q
  let T : Nat→Nat := fun i => Classical.choose (hescape (cut i))
  have hT (i : Nat) : ∀ n≥T i, East (cut i) (run s n) :=
    Classical.choose_spec (hescape (cut i))
  have hm (i : Nat) : key (cut i) (cut i) s (T i)∈words A K := by
    apply mem_words
    · unfold key
      rw [List.length_map,stack_length_eq_entries]
      exact hcount _ _
    · exact key_axial_mem s _ A hA _
  obtain ⟨i,j,hij,he⟩ := finite_range_collision (words A K)
    (fun i => key (cut i) (cut i) s (T i)) hm
  let X := cut i
  let Y := cut j
  let N := T i+T j
  have hXi : X₀≤X := by
    unfold X cut
    have := Int.mul_nonneg (show (0:Int)≤i by omega) (show (0:Int)≤q by omega)
    omega
  have hXY : X<Y := by
    unfold X Y cut
    exact Int.add_lt_add_left (Int.mul_lt_mul_of_pos_right (by omega : (i:Int)<j)
      (by omega : (0:Int)<q)) _
  have heN : key X X s N=key Y Y s N := by
    have ha := key_stays (H:=X) (hT i) (T j)
    have hb := key_stays (H:=Y) (hT j) (T i)
    change key X X s N=key X X s (T i) at ha
    rw [Nat.add_comm (T j) (T i)] at hb
    exact ha.trans (he.trans hb.symm)
  have hbase (p : Point) (hp : 0≤p.1) (i : Nat) :
      s.board (p.1+cut i,p.2)=s.board (p.1+X₀,p.2) := by
    induction i with
    | zero => simp [cut]
    | succ i ih =>
      have hx : X₀≤p.1+cut i := by
        unfold cut
        have := Int.mul_nonneg (show (0:Int)≤i by omega) (show (0:Int)≤q by omega)
        omega
      have hstep := hperiod (p.1+cut i,p.2) hx
      simp only [addPoint,Int.add_zero] at hstep
      have hshift : p.1+cut (i+1)=p.1+cut i+q := by
        simp only [cut,Int.natCast_succ,Int.add_mul,Int.one_mul]
        omega
      rw [hshift]
      exact hstep.trans ih
  have hb : Boards 0 (frame X X s).board (frame Y Y s).board := by
    intro p hp
    change s.board (p.1-(-X),p.2-(X-X))=s.board (p.1-(-Y),p.2-(Y-Y))
    simp only [Int.sub_neg,Int.sub_self,Int.sub_zero]
    exact (hbase p hp i).trans (hbase p hp j).symm
  obtain ⟨t,P,hP,_,hH,_⟩ := finite_background_passage (H:=X) (J:=Y)
    (by omega : s.pos.1<X) hXY hb (hT j N (by dsimp [N]; omega)) heN
  exact ⟨t,P,Y-X,hP,by omega,by simpa only [Int.sub_self] using hH⟩

#print axioms periodic_background_pumping

end LangtonsAnt.FinitePassage
