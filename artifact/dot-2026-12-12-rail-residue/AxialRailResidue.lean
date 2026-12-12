import AxialRailExtraction

/-!
# A residue carried by every axial cut

Write P = 8m+4, L = P/4. The sum of arrival times minus departure
times on a cut, plus m times its traffic, decreases by exactly the
cut traffic modulo L. Thus a nonempty proper prefix of cuts cannot
carry zero residue.
-/

namespace LangtonsAnt.AxialRails
open TwoCellAxial

def Boundary.moment (a : Boundary) (m : Int) : Int :=
  a.enter.sum - a.leave.sum + m * a.size

private theorem parts (q : Events) :
    (port q true).sum + (port q false).sum = (q.map Prod.fst).sum ∧
    (port q true).length + (port q false).length = q.length := by
  induction q with
  | nil => exact ⟨rfl,rfl⟩
  | cons x q ih =>
    rcases x with ⟨t,d⟩
    unfold port at *
    cases d <;> simp at * <;> omega

private theorem same_clock (q : Events) :
    (alternate q).map Prod.fst = q.map Prod.fst := by
  apply List.ext_getElem (by simp [alternate])
  intro i _ _
  simp [alternate]

private theorem sum_shift (xs : List Int) (z : Int) :
    (xs.map (fun t => t+z)).sum = xs.sum + z * xs.length := by
  induction xs with
  | nil => simp
  | cons i xs ih => rw [List.map_cons,List.sum_cons,ih,List.sum_cons,List.length_cons,
      Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]; omega

variable {m : Int} {a b : Boundary} {q c : Events}

theorem Fits.energy (h : Fits m true a b q c) :
    (q.map Prod.fst).sum - (c.map Prod.fst).sum =
      m * q.length - (2*m+1) * (port (alternate q) false).length := by
  obtain ⟨hu,hv⟩ := parts (alternate q)
  have hw := (parts (alternate c)).1
  rw [same_clock] at hu hw
  have len : (alternate q).length = q.length := by simp [alternate]
  rw [len] at hv
  have e := congrArg List.sum (h.shift true)
  have w := congrArg List.sum (h.shift false)
  rw [sum_shift,show delta m true true = -m by rfl] at e
  rw [sum_shift,show delta m true false = m+1 by rfl] at w
  rw [← hv,Int.natCast_add,Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_assoc]
  rw [Int.add_mul,Int.one_mul] at w
  rw [Int.neg_mul] at e
  omega

theorem Fits.moment_step (h : Fits m true a b q c) (ha : a.leave.length = a.size) :
    ∃ z : Int, b.moment m + b.size = a.moment m + (2*m+1)*z := by
  refine ⟨(b.size : Int) - (port (alternate q) false).length,?_⟩
  obtain ⟨hs,hl⟩ := parts q
  have ht := (parts c).1
  rw [h.qIn,h.qOut] at hs hl
  rw [h.cIn,h.cOut] at ht
  have en := h.energy
  rw [← hl,ha,Int.natCast_add,Int.mul_add] at en
  rw [Int.mul_sub,Int.add_mul,Int.one_mul,Int.mul_assoc]
  unfold Boundary.moment Boundary.size at *
  omega

variable {P : Nat} {w : Nat → Bool}

/-- Traffic in the first k cuts of the canonical padded frame. -/
def spent (P : Nat) (w : Nat → Bool) (k : Nat) : Nat :=
  ((List.range k).map fun i : Nat => nCnt P w (minY P w+i)).sum

theorem spent_succ (P : Nat) (w : Nat → Bool) (k : Nat) :
    spent P w (k+1) = spent P w k + nCnt P w (minY P w+k) := by
  simp [spent,List.range_succ]

theorem spent_le {i j : Nat} (h : i ≤ j) : spent P w i ≤ spent P w j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [spent_succ]; omega

theorem spent_total (h : ConsistentWord P w) (hd : wordDrift P w = (2,0)) :
    spent P w (rowCount P w+1) = P/4 := by
  have ht := sum_nCnt_eq_period_div_four h.1 hd
  simpa only [spent,rowList,List.map_map,Function.comp_def] using ht

theorem cut_moment (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (hm : (P:Int) = 8*m+4) (k : Nat) :
    ∃ z : Int, (cut m P w (minY P w+k-1)).moment m + spent P w k = (2*m+1)*z := by
  induction k with
  | zero =>
    have hz := (counts_zero_of_outside h.1 hd
      (Or.inl (show minY P w+(0:Nat)-1 ≤ minY P w by omega))).2.2.2.2
    refine ⟨0,?_⟩
    rw [cut_zero h hd m _ hz]
    simp [Boundary.moment,blank,Boundary.size,spent]
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨u,hu⟩ := (fits h hd hm (minY P w+k)).moment_step (cut_balance h hd m _)
    rw [cut_size h hd] at hu
    refine ⟨z+u,?_⟩
    rw [show minY P w+↑(k+1 : Nat)-1=minY P w+k by omega,spent_succ,
      Int.natCast_add,Int.mul_add]
    omega

/-- Every internal cut has nonzero moment modulo the total traffic. -/
theorem cut_nonzero (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (hm : (P:Int) = 8*m+4) (y : Int)
    (hp : 0 < nCnt P w (y-1)) (hn : 0 < nCnt P w y) :
    ¬ (2*m+1) ∣ (cut m P w (y-1)).moment m := by
  have lo : minY P w < y-1 := by
    by_cases hl : y-1 ≤ minY P w
    · have := (counts_zero_of_outside h.1 hd (Or.inl hl)).2.2.2.2; omega
    omega
  have hi : y < maxY P w := by
    by_cases hh : maxY P w ≤ y
    · have := (counts_zero_of_outside h.1 hd (Or.inr hh)).2.2.2.2; omega
    omega
  let k := (y-minY P w).toNat
  have hk : minY P w+k=y := by unfold k; omega
  have hpos : 0 < spent P w k := by
    have he := spent_succ P w (k-1)
    rw [show k-1+1=k by omega,show minY P w+↑(k-1 : Nat)=y-1 by omega] at he
    omega
  have hlt : spent P w k < P/4 := by
    have := minY_add_rowCount P w
    have hh := spent_le (P:=P) (w:=w) (show k+1 ≤ rowCount P w+1 by omega)
    rw [spent_total h hd,spent_succ,hk] at hh
    omega
  obtain ⟨z,hz⟩ := cut_moment h hd hm k
  rw [hk] at hz
  rintro ⟨t,ht⟩
  rw [ht] at hz
  have he : (spent P w k : Int) = (2*m+1)*(z-t) := by rw [Int.mul_sub]; omega
  by_cases hdif : z-t ≤ 0
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*m+1 by omega) hdif
    omega
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z-t by omega) (show 0 ≤ 2*m+1 by omega)
  rw [Int.mul_one] at this
  omega

/-- Distinct positive cuts have different moments even modulo the period
traffic. In particular two internal interfaces cannot be copies of one
another after uniformly translating their clocks. -/
theorem cut_moment_separation (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (hm : (P:Int) = 8*m+4) {x y : Int} (hxy : x < y)
    (hx : 0 < nCnt P w x) (hy : 0 < nCnt P w y) :
    ¬ (2*m+1) ∣ (cut m P w x).moment m - (cut m P w y).moment m := by
  have lo : minY P w < x := by
    by_cases hl : x ≤ minY P w
    · have := (counts_zero_of_outside h.1 hd (Or.inl hl)).2.2.2.2; omega
    omega
  have hi : y < maxY P w := by
    by_cases hh : maxY P w ≤ y
    · have := (counts_zero_of_outside h.1 hd (Or.inr hh)).2.2.2.2; omega
    omega
  let i := (x-minY P w).toNat
  let j := (y-minY P w).toNat
  have ei : minY P w+i=x := by unfold i; omega
  have ej : minY P w+j=y := by unfold j; omega
  have h₁ := spent_succ P w i
  have h₂ := spent_succ P w j
  rw [ei] at h₁
  rw [ej] at h₂
  have h₃ := spent_le (P:=P) (w:=w) (show i+1 ≤ j by omega)
  have := minY_add_rowCount P w
  have h₄ := spent_le (P:=P) (w:=w) (show j+1 ≤ rowCount P w+1 by omega)
  rw [spent_total h hd] at h₄
  obtain ⟨a,ha⟩ := cut_moment h hd hm (i+1)
  obtain ⟨b,hb⟩ := cut_moment h hd hm (j+1)
  rw [show minY P w+↑(i+1 : Nat)-1=x by omega] at ha
  rw [show minY P w+↑(j+1 : Nat)-1=y by omega] at hb
  rintro ⟨z,hz⟩
  have he : (spent P w (j+1) : Int) - spent P w (i+1) = (2*m+1)*(z-a+b) := by
    rw [Int.mul_add,Int.mul_sub]; omega
  by_cases hdif : z-a+b ≤ 0
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*m+1 by omega) hdif
    omega
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z-a+b by omega) (show 0 ≤ 2*m+1 by omega)
  rw [Int.mul_one] at this
  omega

def Boundary.slide (a : Boundary) (t : Int) : Boundary :=
  ⟨a.enter.map (fun x => x+t),a.leave.map (fun x => x+t)⟩

theorem Boundary.moment_slide (a : Boundary) (t m : Int) (ha : a.leave.length = a.size) :
    (a.slide t).moment m = a.moment m := by
  simp only [moment,slide,size,sum_shift,List.length_map]
  unfold size at ha
  rw [ha]
  omega

theorem cut_no_slide (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (hm : (P:Int) = 8*m+4) {x y : Int} (hxy : x < y)
    (hx : 0 < nCnt P w x) (hy : 0 < nCnt P w y) (t : Int) :
    (cut m P w x).slide t ≠ cut m P w y := by
  intro he
  apply cut_moment_separation h hd hm hxy hx hy
  rw [← he,Boundary.moment_slide _ _ _ (cut_balance h hd _ _),Int.sub_self]
  exact Int.dvd_zero _

private def alt (k : Nat) (xs : Events) : Events :=
  (xs.zipIdx k).map fun p => (p.1.1,p.1.2 ^^ decide (p.2 % 2 = 1))

private theorem alt_zero (xs : Events) : alt 0 xs = alternate xs := by
  simp only [alt,alternate,List.range_eq_range',← List.zipIdx_eq_zip_range']

private theorem same_tags {k : Nat}
    (he : q.map Prod.snd = c.map Prod.snd)
    (hs : ∀ d, (port (alt k q) d).map (fun t => t + delta m true d) =
      port (alt k c) d) :
    (2*m+1) ∣ (port c true).sum - (port q true).sum + m * (port c true).length := by
  induction q generalizing k c with
  | nil =>
    cases c with
    | nil => simp [port]
    | cons => simp at he
  | cons x q ih =>
    cases c with
    | nil => simp at he
    | cons y c =>
      obtain ⟨s,u⟩ := x
      obtain ⟨t,v⟩ := y
      simp only [List.map_cons,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      let b := u ^^ decide (k % 2 = 1)
      have hs' (d : Bool) :
          (port (alt (k+1) q) d).map (fun t => t + delta m true d) =
            port (alt (k+1) c) d := by
        have hh := hs d
        change (port ((s,b)::alt (k+1) q) d).map _ = port ((t,b)::alt (k+1) c) d at hh
        by_cases h : b=d
        · simp [port,h] at hh
          simpa only [port,List.map_map] using hh.2
        · simp [port,h] at hh
          simpa only [port,List.map_map] using hh
      have heq : s + delta m true b = t := by
        have hh := hs b
        change (port ((s,b)::alt (k+1) q) b).map _ = port ((t,b)::alt (k+1) c) b at hh
        simp [port] at hh
        exact hh.1
      have ht := ih he hs'
      cases u with
      | false =>
        simpa [port] using ht
      | true =>
        have hz : 2*m+1 ∣ t-s+m := by
          cases eb : b <;> rw [eb] at heq
          · simp [delta] at heq
            rw [show t-s+m=2*m+1 by omega]; exact Int.dvd_refl _
          · simp [delta] at heq
            rw [show t-s+m=0 by omega]; exact Int.dvd_zero _
        have hadd := Int.dvd_add hz ht
        simp only [port,List.filter_cons,beq_self_eq_true,↓reduceIte,List.map_cons,List.sum_cons,
          List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one] at hadd ⊢
        obtain ⟨z,hz⟩ := hadd
        exact ⟨z,by omega⟩

theorem Fits.moment_of_equal_tags (h : Fits m true a b q c)
    (he : q.map Prod.snd = c.map Prod.snd) : 2*m+1 ∣ a.moment m := by
  have hh := same_tags (k:=0) (m:=m) he (by
    intro d
    rw [alt_zero,alt_zero]
    exact h.shift _)
  rw [h.cIn,h.qIn] at hh
  exact hh

/-- In every internal row of a two-cell axial word the two tag streams
differ. This conclusion is independent of the size of the row. -/
theorem tags_differ (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (hm : (P:Int) = 8*m+4) (y : Int)
    (hp : 0 < nCnt P w (y-1)) (hn : 0 < nCnt P w y) :
    (vertical m P w y).map Prod.snd ≠ (horizontal m P w y).map Prod.snd :=
  fun he => cut_nonzero h hd hm y hp hn ((fits h hd hm y).moment_of_equal_tags he)

private theorem two_tags (hs : (port q true).length = 1) (ht : (port q false).length = 1) :
    ∃ t u : Int, q = [(t,true),(u,false)] ∨ q = [(t,false),(u,true)] := by
  have hq := (parts q).2
  have he : q.length = 2 := by omega
  cases q with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (show xs.length=1 by
      rw [List.length_cons] at he; omega)
    obtain ⟨s,a⟩ := x
    obtain ⟨t,b⟩ := y
    refine ⟨s,t,?_⟩
    cases a <;> cases b <;> simp [port] at hs ⊢

theorem Fits.tags_of_units (h : Fits m true a b q c)
    (ha : a.size = 1) (hb : b.size = 1)
    (ha' : a.leave.length = a.size) (hb' : b.leave.length = b.size) :
    q.map Prod.snd = c.map Prod.snd := by
  obtain ⟨s,t,hq⟩ := two_tags (q:=q) (by rw [h.qIn,ha',ha]) (by rw [h.qOut]; exact hb)
  obtain ⟨u,v,hc⟩ := two_tags (q:=c) (by rw [h.cIn]; exact ha) (by rw [h.cOut,hb',hb])
  have he := congrArg List.length (h.shift true)
  rcases hq with rfl|rfl <;> rcases hc with rfl|rfl <;> first | rfl | contradiction

/-- Two consecutive positive cuts cannot both be crossed only once in
each direction. This applies at every axial period, not just small ones. -/
theorem no_adjacent_units (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (y : Int) (hp : nCnt P w (y-1) = 1) (hn : nCnt P w y = 1) : False := by
  have := (drift_two_zero_mod_eight h hd).1
  let m : Int := P/8
  have hm : (P:Int) = 8*m+4 := by unfold m; omega
  apply tags_differ h hd hm y (by omega) (by omega)
  exact (fits h hd hm y).tags_of_units ((cut_size h hd _ _).trans hp)
    ((cut_size h hd _ _).trans hn) (cut_balance h hd _ _) (cut_balance h hd _ _)

end LangtonsAnt.AxialRails
