import PassagePrefix

/-!
# A weighted integer branching bound

Each member has some integer label z and pays at least 4·max(1,|z|).
If every group using one label has size at most B and the whole bill
is at most N, then the total size r satisfies r²≤BN. Labels need not
be chosen canonically, and this lemma does not use ant dynamics.
-/
namespace LangtonsAnt.FinitePassage.Catalogue

private theorem cover_labels {P : Int → Int → Prop} {B : Nat}
    {xs zs : List Int} (hn : xs.Nodup)
    (hc : ∀ X∈xs, ∃ z∈zs, P z X)
    (hb : ∀ z, ∀ ys : List Int, ys.Nodup → (∀ X∈ys, X∈xs ∧ P z X) → ys.length≤B) :
    xs.length≤zs.length*B := by
  induction zs generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons X xs =>
      obtain ⟨z,hz,_⟩ := hc X (by simp)
      contradiction
  | cons z zs ih =>
    obtain ⟨us,vs,hu,hv,hl,hyes,hno⟩ := split_list xs (P z) hn
    have h1 := hb z us hu hyes
    have h2 := ih hv (by
      intro X hx
      obtain ⟨hx',hp⟩ := hno X hx
      obtain ⟨w,hw,hw'⟩ := hc X hx'
      rcases List.mem_cons.mp hw with rfl | hw
      · contradiction
      exact ⟨w,hw,hw'⟩) (by
        intro w ys hy hh
        refine hb w ys hy ?_
        intro X hx
        obtain ⟨hx',hp⟩ := hh X hx
        exact ⟨(hno X hx').1,hp⟩)
    rw [List.length_cons,Nat.succ_mul]
    omega

private def budget (f : Int → Nat) (d : Nat) (xs : List Int) :=
  (xs.map fun X => min (4*d) (f X)).sum

private def cheap (f : Int → Nat) (d : Nat) (xs : List Int) :=
  xs.filter (fun X => decide (f X<4*(d+1)))

private theorem budget_step (f : Int → Nat) (d : Nat) (xs : List Int) :
    budget f d xs+4*xs.length ≤ budget f (d+1) xs+4*(cheap f d xs).length := by
  induction xs with
  | nil => simp [budget,cheap]
  | cons X xs ih =>
    unfold budget cheap at *
    by_cases h : f X<4*(d+1)
    · simp only [List.length_cons,List.filter_cons,decide_eq_true_eq,h,ite_true,
        List.map_cons,List.sum_cons]
      omega
    · simp only [List.length_cons,List.filter_cons,decide_eq_true_eq,h,ite_false,
        List.map_cons,List.sum_cons]
      omega

private theorem budget_le (f : Int → Nat) (d : Nat) (xs : List Int) :
    budget f d xs ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp [budget]
  | cons X xs ih =>
    simp only [budget,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem first_budget {f : Int → Nat} {xs : List Int} (h : ∀ X∈xs, 4≤f X) :
    4*xs.length≤budget f 1 xs := by
  induction xs with
  | nil => simp [budget]
  | cons X xs ih =>
    have ht := ih (fun Y hy => h Y (List.mem_cons_of_mem X hy))
    have hp := h X (by simp)
    simp only [budget,List.map_cons,List.sum_cons,List.length_cons] at ht ⊢
    omega

theorem weighted_linear {P : Int → Int → Prop} {f : Int → Nat} {B N : Nat}
    {xs : List Int} (hn : xs.Nodup) (hs : (xs.map f).sum≤N)
    (hc : ∀ X∈xs, 4≤f X ∧ ∃ z, P z X ∧ -(f X:Int)≤4*z ∧ 4*z≤(f X:Int))
    (hb : ∀ z, ∀ ys : List Int, ys.Nodup → (∀ X∈ys, X∈xs ∧ P z X) → ys.length≤B)
    {d : Nat} (hd : 0<d) :
    4*d*xs.length+4*B≤N+4*d*d*B := by
  have hlow (k : Nat) : (cheap f k xs).length ≤ (2*k+1)*B := by
    have he : (letters k).length=2*k+1 := by simp [letters]
    rw [←he]
    refine cover_labels (P := P) (List.filter_sublist.nodup hn) ?_ ?_
    · intro X hX
      obtain ⟨hx,hf⟩ := List.mem_filter.mp hX
      have hfee : f X<4*(k+1) := of_decide_eq_true hf
      obtain ⟨_,z,hz,hlo,hhi⟩ := hc X hx
      exact ⟨z,List.mem_map.mpr ⟨(z+k).toNat,List.mem_range.mpr (by omega),by omega⟩,hz⟩
    · intro z ys hy hh
      refine hb z ys hy ?_
      intro X hx
      obtain ⟨hm,hp⟩ := hh X hx
      exact ⟨(List.mem_filter.mp hm).1,hp⟩
  have he : 4*d*xs.length+4*B≤budget f d xs+4*d*d*B := by
    cases d with
    | zero => contradiction
    | succ d =>
      clear hd
      induction d with
      | zero =>
        have ht := first_budget (f := f) (xs := xs) (fun X hX => (hc X hX).1)
        rw [Nat.zero_add];omega
      | succ d ih =>
        have h1 := budget_step f (d+1) xs
        have h2 := hlow (d+1)
        simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
          Nat.mul_assoc] at ih h2 ⊢
        omega
  exact Nat.le_trans he (Nat.add_le_add_right (Nat.le_trans (budget_le _ _ _) hs) _)

end LangtonsAnt.FinitePassage.Catalogue

#print axioms LangtonsAnt.FinitePassage.Catalogue.weighted_linear
