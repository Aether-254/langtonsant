import AxialRailDensity
import TwoAxialTraffic

/-!
# Width cost of a two-cell axial highway

The two outer blocks contribute 34 crossings independently of the
width; each additional internal cut contributes two, up to one lost
crossing in the whole middle block. Hence P ≥ 8·width + 68.
-/

namespace LangtonsAnt.AxialRails

open TwoCellAxial Search

theorem traffic_append (P : Nat) (w : Nat → Bool) (y : Int) (i k : Nat) :
    traffic P w y true (i+k) =
      traffic P w y true i + traffic P w (y+i) true k := by
  induction i generalizing y with
  | zero => simp [traffic]
  | succ i ih =>
    rw [Nat.succ_add]
    simp only [traffic,↓reduceIte,ih,Int.natCast_add,Int.natCast_one,Nat.add_assoc]
    rw [show y+1+i=y+((i:Int)+1) by omega]

theorem traffic_reverse (P : Nat) (w : Nat → Bool) (y : Int) (k : Nat) :
    traffic P w (y+k) false k = traffic P w y true k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [traffic,traffic_append P w y k 1]
    simp only [Bool.false_eq_true,↓reduceIte,show y+↑(k+1 : Nat)-1=y+k by omega,ih,
      traffic]
    omega

variable {P : Nat} {w : Nat → Bool}

theorem frame_width_cost (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    {l u : Int} (hlen : u-l ≥ 8) (hl : nCnt P w (l-1) = 0) (hu : nCnt P w u = 0)
    (hp : ∀ y, l ≤ y → y < u → 0 < nCnt P w y) :
    8*(u-l)+68 ≤ (P:Int) := by
  have hmod := (drift_two_zero_mod_eight h hd).1
  have h108 := east_period_ge_108 h hd
  let m : Int := P/8
  have hm : (P:Int) = 8*m+4 := by unfold m; omega
  have hm' : 4 ≤ m := by omega
  have hb := chain_from_bottom h hd hm (y:=l) (n:=5)
      (fun j hj hk => hp j hj (by omega))
  have ht := chain_from_top h hd hm (y:=u) (n:=3)
      (fun j hj hk => hp j (by omega) hk)
  rw [cut_zero h hd m _ hl] at hb
  rw [cut_zero h hd m _ hu] at ht
  have h₁ := traffic_bound hm' Search.bottom hb
  have h₂ := traffic_bound hm' (Stream.close_start Stream.topTwenty) ht
  let k := (u-l-8).toNat
  have hh : u-l=8+(k:Int) := by unfold k; omega
  have h₃ := traffic_density h hd (l+5) k (fun j hj hk => hp j (by omega) (by omega))
  have hall := traffic_le_total h hd l (5+k+3)
    (fun j hj hk => hp j hj (by omega))
  rw [traffic_append,traffic_append P w l 5 k,
      ← traffic_reverse P w (l+↑(5+k : Nat)) 3,
      show l+↑(5+k : Nat)+↑(3:Nat)=u by omega,
      show l+↑(5:Nat)=l+5 by omega] at hall
  omega

/-- There are no zero cuts between two positive cuts. The moment
congruence would then give a proper positive prefix divisible by P/4. -/
theorem positive_between (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    {x y z : Int} (hx : 0 < nCnt P w x) (hz : 0 < nCnt P w z)
    (hxy : x < y) (hyz : y < z) : 0 < nCnt P w y := by
  have := (drift_two_zero_mod_eight h hd).1
  let m : Int := P/8
  have hm : (P:Int) = 8*m+4 := by unfold m; omega
  have lo : minY P w < x := by
    by_cases hl : x ≤ minY P w
    · have := (counts_zero_of_outside h.1 hd (Or.inl hl)).2.2.2.2; omega
    omega
  have hi : z < maxY P w := by
    by_cases hh : maxY P w ≤ z
    · have := (counts_zero_of_outside h.1 hd (Or.inr hh)).2.2.2.2; omega
    omega
  let i := (x-minY P w).toNat
  let j := (y-minY P w).toNat
  let k := (z-minY P w).toNat
  have ei : minY P w+i=x := by unfold i; omega
  have ej : minY P w+j=y := by unfold j; omega
  have ek : minY P w+k=z := by unfold k; omega
  have h₁ := spent_succ P w i
  have h₂ := spent_succ P w k
  rw [ei] at h₁
  rw [ek] at h₂
  have h₃ := spent_le (P:=P) (w:=w) (show i+1 ≤ j+1 by omega)
  have h₄ := spent_le (P:=P) (w:=w) (show j+1 ≤ k by omega)
  have := minY_add_rowCount P w
  have h₅ := spent_le (P:=P) (w:=w) (show k+1 ≤ rowCount P w+1 by omega)
  rw [spent_total h hd] at h₅
  by_cases he : nCnt P w y = 0
  · obtain ⟨t,ht⟩ := cut_moment h hd hm (j+1)
    rw [show minY P w+↑(j+1 : Nat)-1=y by omega,cut_zero h hd m _ he] at ht
    simp [Boundary.moment,Boundary.size,blank] at ht
    by_cases hneg : t ≤ 0
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*m+1 by omega) hneg
      omega
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (show 0 ≤ 2*m+1 by omega)
    rw [Int.mul_one] at this
    omega
  omega

/-- In a full word of drift (2,0), the entire transverse span is
bounded by (P−68)/8. The estimate includes every phase in the period. -/
theorem word_width_cost (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    {i j : Nat} (hi : i < P) (hj : j < P) :
    8*((wordPos w j).2 - (wordPos w i).2)+68 ≤ (P:Int) := by
  obtain ⟨l,u,hs,hl,hu,hp,_⟩ := cut_frame h hd
  have he := frame_width_cost h hd hs hl hu hp
  have hor (y : Int) (hy : 0 < nCnt P w y) : l ≤ y ∧ y < u := by
    have hx := hp l (by omega) (by omega)
    by_cases ha : y < l-1
    · have := positive_between h hd hy hx ha (show l-1<l by omega); omega
    by_cases hb : u < y
    · have := positive_between h hd hx hy (show l<u by omega) hb; omega
    by_cases hc : y = l-1
    · rw [hc] at hy; omega
    by_cases hf : y = u
    · rw [hf] at hy; omega
    omega
  have bound (n : Nat) (hn : n < P) :
      l ≤ (wordPos w n).2 ∧ (wordPos w n).2 ≤ u := by
    let y := (wordPos w n).2
    have hd' : 0 < hCnt P w y := by
      by_cases hq : n%2=0
      · exact List.length_pos_of_mem ((mem_QList hd).2 ⟨hn,rfl,hq⟩)
      rw [← CList_length_eq_hCnt h.1 hd]
      exact List.length_pos_of_mem ((mem_CList hd).2 ⟨hn,rfl,by omega⟩)
    rw [hCnt_eq_nCnt_pred_add_nCnt h.1 hd] at hd'
    change l ≤ y ∧ y ≤ u
    by_cases hz : 0 < nCnt P w y
    · have := hor _ hz; omega
    have := hor (y-1) (by omega)
    omega
  have := bound i hi
  have := bound j hj
  omega

variable {s : State} {T : Nat}

private theorem aligned_cost (hf : FiniteSupport s.board) (hp : 0 < P)
    (hh : HighwayFrom s 0 P (2,0)) (hs : s.dir = .north) (i j : Nat) :
    8*((run s j).pos.2 - (run s i).pos.2)+68 ≤ (P:Int) := by
  let t := translate (negPoint s.pos) s
  have ht : HighwayFrom t 0 P (2,0) := hh.translate _
  have ho : t.pos = (0,0) := by simp [t,translate,negPoint,addPoint] <;> omega
  have hu : t.dir = .north := hs
  have hc : ConsistentWord P (readColor t) := by
    simpa only [Nat.zero_add] using periodic_tail_consistent_at_start
      (finiteSupport_translate hf (negPoint s.pos)) hp ht
  have hcost := word_width_cost hc (ht.word_drift ho hu) (Nat.mod_lt i hp) (Nat.mod_lt j hp)
  have coord (n : Nat) : (wordPos (readColor t) (n%P)).2 = (run s n).pos.2-s.pos.2 := by
    rw [wordPos_reads ho hu]
    have he := congrArg Prod.snd (ht.word_position n)
    simp only [addPoint,scalePoint,Int.mul_zero,Int.add_zero] at he
    rw [← he]
    unfold t
    rw [translate_run]
    simp only [translate,negPoint,addPoint]
    omega
  rw [coord,coord] at hcost
  omega

theorem east_tail_width_cost (hf : FiniteSupport s.board) (hp : 0 < P)
    (hh : HighwayFrom s T P (2,0)) {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    8*((run s j).pos.2 - (run s i).pos.2)+68 ≤ (P:Int) := by
  have hc := periodic_tail_consistent_at_start hf hp hh
  obtain ⟨a,ha,hdir⟩ := UnitDiagonal.ConsistentWord.exists_phase_dir hc hp
    (inverseRotation (run s T).dir)
  have hstart : (run s (T+a)).dir = .north := by
    rw [UnitDiagonal.run_dir_wordTrace,hdir]
    cases (run s T).dir <;> rfl
  have ht : HighwayFrom (run s (T+a)) 0 P (2,0) := by
    intro n _
    simpa only [← run_add,Nat.add_assoc] using hh (T+a+n) (by omega)
  have coord (n : Nat) (hn : T ≤ n) :
      (run (run s (T+a)) (n+P-(T+a))).pos.2 = (run s n).pos.2 := by
    rw [← run_add,show T+a+(n+P-(T+a)) = n+P by omega,(hh n hn).1]
    simp
  have hcst := aligned_cost (finiteSupport_run s hf (T+a)) hp ht hstart
    (i+P-(T+a)) (j+P-(T+a))
  rw [coord i hi,coord j hj] at hcst
  exact hcst

/-- Every pair of times in a two-cell axial periodic tail obeys the
same transverse distance estimate, in all four axial directions. -/
theorem periodic_tail_width_cost (hf : FiniteSupport s.board) (hp : 0 < P)
    {v : Point} (hv : TwoCellAxialDrift v) (hh : HighwayFrom s T P v)
    {i j : Nat} (hi : T ≤ i) (hj : T ≤ j) :
    8*(if v.2=0 then ((run s j).pos.2-(run s i).pos.2).natAbs
      else ((run s j).pos.1-(run s i).pos.1).natAbs)+68 ≤ P := by
  obtain ⟨r,hr⟩ := exists_rotate_of_twoCellAxial hv
  have hrot : HighwayFrom (rotateState (inverseRotation r) s) T P (2,0) := by
    have hx := hh.rotate (inverseRotation r)
    rw [← hr,rotatePoint_inverse] at hx
    exact hx
  have ht := finiteSupport_rotate hf (inverseRotation r)
  have h₁ := east_tail_width_cost ht hp hrot hi hj
  have h₂ := east_tail_width_cost ht hp hrot hj hi
  rw [← hr]
  simp only [rotate_run] at h₁ h₂
  cases r <;> simp [rotateState,inverseRotation,rotatePoint] at h₁ h₂ ⊢ <;> omega

end LangtonsAnt.AxialRails
