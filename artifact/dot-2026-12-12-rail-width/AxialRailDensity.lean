import AxialRailResidue

namespace LangtonsAnt.AxialRails

open TwoCellAxial

private theorem arity (q : Events) :
    (port q true).length + (port q false).length = q.length := by
  induction q with
  | nil => rfl
  | cons x q ih =>
    rcases x with ⟨t,b⟩
    unfold port at *
    cases b <;> simp at * <;> omega

private theorem shape12 {q : Events} (hu : (port q true).length = 1) (hv : (port q false).length = 2) :
    ∃ s t u : Int, q = [(s,true),(t,false),(u,false)] ∨
      q = [(s,false),(t,true),(u,false)] ∨
      q = [(s,false),(t,false),(u,true)] := by
  have he := arity q
  have hq : q.length = 3 := by omega
  obtain ⟨⟨s,bs⟩,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro h; rw [h] at hq; contradiction)
  rw [List.length_cons] at hq
  obtain ⟨⟨t,bt⟩,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro h; rw [h] at hq; contradiction)
  rw [List.length_cons] at hq
  obtain ⟨⟨u,bu⟩,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro h; rw [h] at hq; contradiction)
  rw [List.length_cons] at hq
  have hnil : q = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro x hx
    have := List.length_pos_of_mem hx
    omega)
  subst q
  refine ⟨s,t,u,?_⟩
  cases bs <;> cases bt <;> cases bu <;> simp [port] at hu ⊢

private theorem shape21 {q : Events} (hu : (port q true).length = 2) (hv : (port q false).length = 1) :
    ∃ s t u : Int, q = [(s,true),(t,true),(u,false)] ∨
      q = [(s,true),(t,false),(u,true)] ∨
      q = [(s,false),(t,true),(u,true)] := by
  have he := arity q
  have hq : q.length = 3 := by omega
  obtain ⟨⟨s,bs⟩,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro h; rw [h] at hq; contradiction)
  rw [List.length_cons] at hq
  obtain ⟨⟨t,bt⟩,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro h; rw [h] at hq; contradiction)
  rw [List.length_cons] at hq
  obtain ⟨⟨u,bu⟩,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro h; rw [h] at hq; contradiction)
  rw [List.length_cons] at hq
  have hnil : q = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro x hx
    have := List.length_pos_of_mem hx
    omega)
  subst q
  refine ⟨s,t,u,?_⟩
  cases bs <;> cases bt <;> cases bu <;> simp [port] at hu ⊢

private theorem shape22 {q : Events} (hu : (port q true).length = 2) (hv : (port q false).length = 2) :
    ∃ s t u v : Int, q = [(s,true),(t,true),(u,false),(v,false)] ∨
      q = [(s,true),(t,false),(u,true),(v,false)] ∨
      q = [(s,false),(t,true),(u,true),(v,false)] ∨
      q = [(s,true),(t,false),(u,false),(v,true)] ∨
      q = [(s,false),(t,true),(u,false),(v,true)] ∨
      q = [(s,false),(t,false),(u,true),(v,true)] := by
  have he := arity q
  have hq : q.length = 4 := by omega
  obtain ⟨⟨s,bs⟩,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro h; rw [h] at hq; contradiction)
  rw [List.length_cons] at hq
  obtain ⟨⟨t,bt⟩,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro h; rw [h] at hq; contradiction)
  rw [List.length_cons] at hq
  obtain ⟨⟨u,bu⟩,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro h; rw [h] at hq; contradiction)
  rw [List.length_cons] at hq
  obtain ⟨⟨v,bv⟩,q,rfl⟩ := List.exists_cons_of_ne_nil (show q ≠ [] by intro h; rw [h] at hq; contradiction)
  rw [List.length_cons] at hq
  have hnil : q = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro x hx
    have := List.length_pos_of_mem hx
    omega)
  subst q
  refine ⟨s,t,u,v,?_⟩
  cases bs <;> cases bt <;> cases bu <;> cases bv <;> simp [port] at hu ⊢

private def Tight (m : Int) (a : Boundary) : Prop :=
  ∃ s t u : Int, s < t ∧ t < u ∧ u < s+2*m+1 ∧
    a.enter = [s,t] ∧ a.leave = [u-m,s+m+1]

variable {m : Int} {a b : Boundary} {q c : Events}

private theorem one_two (h : Fits m true a b q c)
    (hm : 0 ≤ m) (hne : q.map Prod.snd ≠ c.map Prod.snd)
    (ha : a.size = 1) (hb : b.size = 2)
    (ha' : a.leave.length = a.size) (hb' : b.leave.length = b.size) : Tight m b := by
  obtain ⟨s,t,u,hq⟩ := shape12 (q:=q) (by rw [h.qIn,ha',ha]) (by rw [h.qOut]; exact hb)
  obtain ⟨x,y,z,hc⟩ := shape12 (q:=c) (by rw [h.cIn]; exact ha) (by rw [h.cOut,hb',hb])
  have he := h.shift true
  have hw := h.shift false
  have ho := h.qOrder
  have hp := h.cOrder
  have h₁ := h.qOut
  have h₂ := h.cOut
  rcases hq with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;>
    simp [alternate,port,delta,List.range_succ] at hne he hw ho hp h₁ h₂
  · omega
  · refine ⟨s,t,u,by omega,by omega,by omega,h₁.symm,?_⟩
    rw [← h₂]
    simp only [List.cons.injEq]
    exact ⟨by omega,by omega,trivial⟩

set_option maxHeartbeats 1200000 in
private theorem Tight.no1 (ht : Tight m a) (h : Fits m true a b q c)
    (hm : 0 ≤ m) (hne : q.map Prod.snd ≠ c.map Prod.snd)
    (ha : a.size = 2) (hb : b.size = 1)
    (ha' : a.leave.length = a.size) (hb' : b.leave.length = b.size) : False := by
  obtain ⟨p,r,v,hq⟩ := shape21 (q:=q) (by rw [h.qIn,ha',ha]) (by rw [h.qOut]; exact hb)
  obtain ⟨x,y,z,hc⟩ := shape21 (q:=c) (by rw [h.cIn]; exact ha) (by rw [h.cOut,hb',hb])
  obtain ⟨s,t,u,hst,htu,hus,h₁,h₂⟩ := ht
  have he := h.shift true
  have hw := h.shift false
  have ho := h.qOrder
  have hp := h.cOrder
  have hi := h.qIn.trans h₂
  have hj := h.cIn.trans h₁
  clear h ha hb ha' hb' h₁ h₂
  rcases hq with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;>
    simp [alternate,port,delta,List.range_succ] at hne he hw ho hp hi hj <;> omega

set_option maxHeartbeats 1200000 in
private theorem Tight.no2 (ht : Tight m a) (h : Fits m true a b q c)
    (hm : 0 ≤ m) (hne : q.map Prod.snd ≠ c.map Prod.snd)
    (ha : a.size = 2) (hb : b.size = 2)
    (ha' : a.leave.length = a.size) (hb' : b.leave.length = b.size) : False := by
  obtain ⟨p,r,v,w,hq⟩ := shape22 (q:=q) (by rw [h.qIn,ha',ha]) (by rw [h.qOut]; exact hb)
  obtain ⟨x,y,z,o,hc⟩ := shape22 (q:=c) (by rw [h.cIn]; exact ha) (by rw [h.cOut,hb',hb])
  obtain ⟨s,t,u,hst,htu,hus,h₁,h₂⟩ := ht
  have he := h.shift true
  have hw := h.shift false
  have ho := h.qOrder
  have hp := h.cOrder
  have hi := h.qIn.trans h₂
  have hj := h.cIn.trans h₁
  clear h ha hb ha' hb' h₁ h₂
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [alternate,port,delta,List.range_succ] at hne he hw ho hp hi hj <;> omega

variable {P : Nat} {w : Nat → Bool}

/-- A 1,2 run of positive cut multiplicities must be followed by at
least three crossings if a further cut is present. The order matters. -/
theorem one_two_three (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (y : Int) (hx : nCnt P w (y-1) = 1) (hy : nCnt P w y = 2)
    (hz : 0 < nCnt P w (y+1)) : 3 ≤ nCnt P w (y+1) := by
  have := (drift_two_zero_mod_eight h hd).1
  let m : Int := P/8
  have hm : (P:Int) = 8*m+4 := by unfold m; omega
  have hm' : 0 ≤ m := by omega
  have hxy := one_two (fits h hd hm y) hm' (tags_differ h hd hm _ (by omega) (by omega))
    ((cut_size h hd _ _).trans hx) ((cut_size h hd _ _).trans hy)
    (cut_balance h hd _ _) (cut_balance h hd _ _)
  have hf := fits h hd hm (y+1)
  have ht := tags_differ h hd hm (y+1) (by rw [Int.add_sub_cancel]; omega) hz
  rw [Int.add_sub_cancel] at hf
  have he := (cut_size h hd m _).trans hy
  have hl := cut_balance h hd m (y+1)
  have hk := cut_balance h hd m y
  by_cases hd' : 3 ≤ nCnt P w (y+1)
  · exact hd'
  rcases (show nCnt P w (y+1)=1 ∨ nCnt P w (y+1)=2 by omega) with he'|he'
  · exact False.elim (hxy.no1 hf hm' ht he ((cut_size h hd _ _).trans he') hk hl)
  · exact False.elim (hxy.no2 hf hm' ht he ((cut_size h hd _ _).trans he') hk hl)

/-- An arbitrary run of k consecutive positive cuts carries at least
2k−1 northbound crossings. No phase-spread certificate is needed. -/
theorem traffic_density (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (y : Int) (k : Nat) (hp : ∀ z, y ≤ z → z < y+k → 0 < nCnt P w z) :
    2*k ≤ traffic P w y true k + 1 := by
  induction k using Nat.strongRecOn generalizing y with
  | ind k ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h₀ := hp y (by omega) (by omega)
      by_cases h₂ : 2 ≤ nCnt P w y
      · have hh := ih k (by omega) (y+1) (fun z h₁ h₂ => hp z (by omega) (by omega))
        simp only [traffic,↓reduceIte]
        omega
      have he : nCnt P w y = 1 := by omega
      cases k with
      | zero => simp only [traffic,↓reduceIte]; omega
      | succ k =>
        have h₁ := hp (y+1) (by omega) (by omega)
        have hn : nCnt P w (y+1) ≠ 1 :=
          fun he' => no_adjacent_units h hd _ (by rw [Int.add_sub_cancel,he]) he'
        by_cases h₃ : 3 ≤ nCnt P w (y+1)
        · have hh := ih k (by omega) (y+1+1) (fun z h₁ h₂ => hp z (by omega) (by omega))
          simp only [traffic,↓reduceIte]
          omega
        cases k with
        | zero => simp only [traffic,↓reduceIte]; omega
        | succ k =>
          have h₄ := one_two_three h hd (y+1) (by rw [Int.add_sub_cancel,he])
            (by omega) (hp _ (by omega) (by omega))
          have hh := ih k (by omega) (y+1+1+1)
            (fun z h₁ h₂ => hp z (by omega) (by omega))
          simp only [traffic,↓reduceIte]
          omega

theorem spent_add (P : Nat) (w : Nat → Bool) (i k : Nat) :
    spent P w (i+k) = spent P w i + traffic P w (minY P w+i) true k := by
  induction k generalizing i with
  | zero => simp [traffic]
  | succ k ih =>
    rw [show i+(k+1)=i+1+k by omega,ih,spent_succ,traffic]
    simp only [↓reduceIte,Int.natCast_add,Int.natCast_one,Int.add_assoc,Nat.add_assoc]

theorem traffic_le_total (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (y : Int) (k : Nat) (hp : ∀ z, y ≤ z → z < y+k → 0 < nCnt P w z) :
    traffic P w y true k ≤ P/4 := by
  cases k with
  | zero => simp [traffic]
  | succ k =>
    have hu := hp y (by omega) (by omega)
    have hv := hp (y+k) (by omega) (by omega)
    have lo : minY P w < y := by
      by_cases hl : y ≤ minY P w
      · have := (counts_zero_of_outside h.1 hd (Or.inl hl)).2.2.2.2; omega
      omega
    have hi : y+k < maxY P w := by
      by_cases hh : maxY P w ≤ y+k
      · have := (counts_zero_of_outside h.1 hd (Or.inr hh)).2.2.2.2; omega
      omega
    let i := (y-minY P w).toNat
    have hi' : minY P w+i=y := by unfold i; omega
    have := minY_add_rowCount P w
    have he := spent_le (P:=P) (w:=w) (show i+(k+1) ≤ rowCount P w+1 by omega)
    rw [spent_total h hd,spent_add,hi'] at he
    omega

/-- Global density bound expressed as a constraint on the height of
the translation corridor. -/
theorem span_bound (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (y : Int) (k : Nat) (hp : ∀ z, y ≤ z → z < y+k → 0 < nCnt P w z) :
    8*k ≤ P+4 := by
  have := traffic_density h hd y k hp
  have := traffic_le_total h hd y k hp
  omega

end LangtonsAnt.AxialRails
