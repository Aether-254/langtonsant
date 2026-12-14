import PowerDyadic

/-!
# The global price of many consecutive blocks
-/

namespace LangtonsAnt.RangePower

private def left (A : List Point) (u : Int) := (A.filter (fun p => decide (p.1 ≤ u))).length

private theorem left_slab (A : List Point) {u v : Int} (h : u ≤ v) :
    left A u + (slab A u v).length = left A v := by
  unfold left slab
  induction A with
  | nil => rfl
  | cons p A ih =>
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

variable {A : List Point} {p q : Point} {f : Nat → Point} {k S W B : Nat}

/-- Count each half-open slab at most once. -/
theorem Ladder.pack (h : Ladder f (4*2^S*B))
    (ho : ∀ i, i ≤ 4*2^S*B → Offshoot A (f i) (S*2^S)) :
    (B*(S*2^S) : Nat) ≤ weight (f (4*2^S*B)) - weight (f 0) +
      (slab A (f 0).1 (f (4*2^S*B)).1).length := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ] at h ho
    rw [Nat.mul_succ,Nat.succ_mul]
    let m := 4*2^S*B
    let l := 4*2^S
    have hp : Ladder f m :=
      ⟨fun i j hi hj => h.x i j hi (by unfold m at hj; omega),
       fun i j hi hj => h.y i j hi (by unfold m at hj; omega)⟩
    have hpre := ih hp (fun i hi => ho i (by omega))
    let g := fun i => f (m+i)
    have hg : Ladder g l :=
      ⟨fun i j hi hj => h.x _ _ (Nat.add_lt_add_left hi _) (Nat.add_le_add_left hj _),
       fun i j hi hj => h.y _ _ (Nat.add_lt_add_left hi _) (Nat.add_le_add_left hj _)⟩
    have hg' := hg.block (fun i hi => ho (m+i) (Nat.add_le_add_left hi _))
    simp only [g,Nat.add_zero] at hg'
    have h₀ := (h.mono (i:=0) (j:=m) (by omega) (by unfold m; omega)).1
    have h₁ := h.mono (i:=m) (j:=m+l) (by omega) (Nat.le_refl _)
    have h₂ := left_slab A h₀
    have h₃ := left_slab A h₁.1
    have h₄ := left_slab A (Int.le_trans h₀ h₁.1)
    unfold weight at hpre hg' ⊢
    change ↑(B*(S*2^S)+S*2^S) ≤ (f (m+l)).1 + (f (m+l)).2 -
      ((f 0).1+(f 0).2) + ↑(slab A (f 0).1 (f (m+l)).1).length
    change ↑(B*(S*2^S)) ≤ (f m).1 + (f m).2 - ((f 0).1+(f 0).2)
      + ↑(slab A (f 0).1 (f m).1).length at hpre
    change ↑(S*2^S : Nat) ≤ (f (m+l)).1 + (f (m+l)).2 - ((f m).1+(f m).2) ∨
      S*2^S ≤ (slab A (f m).1 (f (m+l)).1).length at hg'
    omega

def Rich (A : List Point) (W : Nat) (p : Point) (k : Nat) :=
  ∃ f : Nat → Point, f 0=p ∧ Ladder f k ∧ ∀ i, i ≤ k → Offshoot A (f i) W

theorem Rich.single (h : Offshoot A p W) : Rich A W p 0 := by
  exact ⟨fun _ => p,rfl,
    ⟨fun i j h₁ h₂ => False.elim (by omega),fun i j h₁ h₂ => False.elim (by omega)⟩,
    fun _ _ => h⟩

theorem Rich.cons (h : Rich A W q k) (hp : Offshoot A p W)
    (hx : p.1 < q.1) (hy : p.2 < q.2) : Rich A W p (k+1) := by
  obtain ⟨f,rfl,hf,ho⟩ := h
  let g := fun i : Nat => match i with | 0 => p | j+1 => f j
  have hstep (i j : Nat) (hi : i < j) (hj : j ≤ k+1) :
      (g i).1 < (g j).1 ∧ (g i).2 < (g j).2 := by
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have hm := hf.mono (i:=0) (j:=j) (by omega) (by omega)
        exact ⟨Int.lt_of_lt_of_le hx hm.1,Int.lt_of_lt_of_le hy hm.2⟩
      | succ i =>
        exact ⟨hf.x i j (by omega) (by omega),hf.y i j (by omega) (by omega)⟩
  refine ⟨g,rfl,⟨fun i j hi hj => (hstep i j hi hj).1,
    fun i j hi hj => (hstep i j hi hj).2⟩,?_⟩
  rintro (_|i) hi
  · exact hp
  · exact ho i (by omega)

theorem Offshoot.mem (h : Offshoot A p W) : p ∈ A := by
  cases h <;> assumption

/-- A ladder beyond the global budget cannot be realized. -/
theorem no_rich (hs : 0 < S)
    (hspan : ∀ a ∈ A, ∀ b ∈ A, weight b - weight a ≤ (2*A.length : Nat)) :
    ¬Rich A (S*2^S) p (4*2^S*(3*A.length/(S*2^S)+1)) := by
  rintro ⟨f,_,hf,ho⟩
  have hp := hf.pack ho
  have hu := hspan _ (ho 0 (Nat.zero_le _)).mem _ (ho _ (Nat.le_refl _)).mem
  have hv : (slab A (f 0).1 (f (4*2^S*(3*A.length/(S*2^S)+1))).1).length ≤ A.length :=
    List.length_filter_le _ _
  have hb : 3*A.length < (3*A.length/(S*2^S)+1)*(S*2^S) :=
    Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.mul_pos hs (Nat.pow_pos (by decide)))
  omega

end LangtonsAnt.RangePower
