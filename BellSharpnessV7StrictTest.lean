import Mathlib

noncomputable section
open scoped Classical

/- Repository compatibility test derived from locally verified V6. -/



namespace BellSharpnessDraft
open scoped BigOperators Matrix

section Mixing
variable {I Y C D : Type*} [Fintype I] [Fintype Y] [Nonempty I]

/-- Algebraic separation converts an annihilator certificate into signed coefficients. -/
theorem signed_of_annihilator {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : I → V) (q : V)
    (h : ∀ l : V →ₗ[ℝ] ℝ, (∀ i, l (v i) = 0) → l q = 0) :
    ∃ c : I → ℝ, ∑ i, c i • v i = q := by
  classical
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
  by_contra hn
  obtain ⟨l, hl, hk⟩ := Submodule.exists_le_ker_of_notMem hn
  apply hl
  apply h l
  intro i
  exact LinearMap.mem_ker.mp (hk (Submodule.subset_span (Set.mem_range_self i)))

/-- A common perturbation converts all signed representations to positive weights.
    Homogeneous coordinate normalization is expressed by hc. -/
theorem simultaneous_mixing
    (v : I → C → ℝ) (q : C → ℝ) (keep : Y → D → C)
    (c : Y → I → ℝ) (hc : ∀ y, ∑ i, c y i = 1)
    (hq : ∀ y d, ∑ i, c y i * v i (keep y d) = q (keep y d)) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧
      ∃ w : Y → I → ℝ,
        (∀ y i, 0 ≤ w y i) ∧ (∀ y, ∑ i, w y i = 1) ∧
        ∀ y d, ∑ i, w y i * v i (keep y d) =
          (1-e) * ((∑ i, v i (keep y d)) / (Fintype.card I : ℝ)) +
            e * q (keep y d) := by
  classical
  let n : ℝ := Fintype.card I
  let T : ℝ := 1 + ∑ y, ∑ i, |c y i|
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos (α := I)
  have hT : 0 < T := by
    dsimp [T]
    have h0 : 0 ≤ ∑ y, ∑ i, |c y i| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    linarith
  have hb : ∀ y i, |c y i| ≤ T := by
    intro y i
    have h1 : |c y i| ≤ ∑ j, |c y j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (c y j)) (Finset.mem_univ i)
    have h2 : (∑ j, |c y j|) ≤ ∑ z, ∑ j, |c z j| :=
      Finset.single_le_sum
        (fun z _ => Finset.sum_nonneg (fun j _ => abs_nonneg (c z j))) (Finset.mem_univ y)
    dsimp [T]
    linarith
  let den : ℝ := T*n+1
  have hd : 0 < den := by dsimp [den]; positivity
  have hd1 : 1 < den := by dsimp [den]; linarith [mul_pos hT hn]
  let e : ℝ := 1/den
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e < 1 := by dsimp [e]; exact (div_lt_iff₀ hd).2 (by linarith)
  let w : Y → I → ℝ := fun y i => (T+c y i)/den
  refine ⟨e, he, he1, w, ?_, ?_, ?_⟩
  · intro y i
    apply div_nonneg _ hd.le
    linarith [hb y i, neg_abs_le (c y i)]
  · intro y
    change (∑ i, (T+c y i)/den) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, hc y]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (n*T+1)/den = 1
    rw [div_eq_iff hd.ne']
    dsimp [den]
    ring
  · intro y d
    let s : ℝ := ∑ i, v i (keep y d)
    have hsum : (∑ i, (T+c y i)*v i (keep y d)) = T*s+q (keep y d) := by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hq y d, s]
    change (∑ i, (T+c y i)/den*v i (keep y d)) = (1-e)*(s/n)+e*q (keep y d)
    calc
      _ = (∑ i, (T+c y i)*v i (keep y d))/den := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (T*s+q (keep y d))/den := by rw [hsum]
      _ = _ := by
        dsimp [e]
        field_simp [hd.ne', hn.ne']
        dsimp [den]
        ring
end Mixing

section Additive
variable {X A Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq A]

def put (f : X → A) (i : X) (a : A) : X → A := fun j => if j=i then a else f j

def Additive (h : (X → A) → ℝ) : Prop :=
  ∃ (c : ℝ) (u : X → A → ℝ), ∀ f, h f = c + ∑ j, u j (f j)

/-- Change of one coordinate in an additive function. -/
theorem additive_delta (h : (X → A) → ℝ) (c : ℝ) (u : X → A → ℝ)
    (hh : ∀ f, h f = c + ∑ j, u j (f j)) (f : X → A) (i : X) (a : A) :
    h (put f i a) - h f = u i a - u i (f i) := by
  classical
  have hs : (∑ j, u j (put f i a j)) = (∑ j, u j (f j)) + (u i a-u i (f i)) := by
    have hterm : ∀ j, u j (put f i a j) = u j (f j) +
        (if j=i then u i a-u i (f i) else 0) := by
      intro j
      by_cases hji : j=i
      · subst j; simp [put]
      · simp [put, hji]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hh, hh, hs]
  ring

/-- If all coordinate directions are constant, so is the entire additive function. -/
theorem additive_constant (h : (X → A) → ℝ) (c : ℝ) (u : X → A → ℝ)
    (hh : ∀ f, h f = c + ∑ j, u j (f j))
    (hfree : ∀ i, ∃ f : X → A, ∀ a : A, h (put f i a) = h f) :
    ∀ f g, h f = h g := by
  intro f g
  rw [hh, hh]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨s, hs⟩ := hfree i
  have hf := additive_delta h c u hh s i (f i)
  have hg := additive_delta h c u hh s i (g i)
  rw [hs (f i)] at hf
  rw [hs (g i)] at hg
  linarith

/-- Number of mismatched fixed coordinates (as a real number). -/
def distance (J : Finset X) (s f : X → A) : ℝ :=
  ∑ j ∈ J, if f j = s j then 0 else 1

/-- A string with one specified mismatch has distance one. -/
theorem distance_one_put (J : Finset X) (s : X → A) (i : X) (a : A)
    (hi : i ∈ J) (ha : a ≠ s i) : distance J s (put s i a) = 1 := by
  classical
  unfold distance
  calc
    _ = ∑ j ∈ J, (if j=i then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hji : j=i
      · subst j; simp [put, ha]
      · simp [put, hji]
    _ = 1 := by simp [hi]

/-- Changing a free coordinate does not change the mismatch score. -/
theorem distance_put_free (J : Finset X) (s f : X → A) (i : X) (a : A)
    (hi : i ∉ J) : distance J s (put f i a) = distance J s f := by
  unfold distance
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  simp [put, hji]

/-- An additive function vanishing on the distance-one shell is proportional
    to one minus the mismatch distance. This is the key cell lemma. -/
theorem shell_proportional (J : Finset X) (s : X → A)
    (hJ : J.Nonempty) (other : ∀ a : A, ∃ b : A, b ≠ a)
    (h : (X → A) → ℝ) (hadd : Additive h)
    (hz : ∀ f, distance J s f = 1 → h f = 0) :
    ∀ f, h f = h s * (1-distance J s f) := by
  classical
  obtain ⟨c,u,hu⟩ := hadd
  have fixed : ∀ i ∈ J, ∀ a : A,
      u i a - u i (s i) = -(h s) * (if a=s i then 0 else 1) := by
    intro i hi a
    by_cases ha : a=s i
    · simp [ha]
    · have h1 := hz _ (distance_one_put J s i a hi ha)
      have h2 := additive_delta h c u hu s i a
      rw [h1] at h2
      simp [ha]
      linarith
  have free : ∀ i ∉ J, ∀ a : A, u i a-u i (s i) = 0 := by
    intro i hi a
    obtain ⟨j,hj⟩ := hJ
    obtain ⟨b,hb⟩ := other (s j)
    let t := put s j b
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    have ht : distance J s t = 1 := distance_one_put J s j b hj hb
    have ht0 := hz t ht
    have ht1 := hz (put t i a) (by rw [distance_put_free J s t i a hi, ht])
    have h2 := additive_delta h c u hu t i a
    rw [ht0, ht1] at h2
    simpa [t, put, hij] using h2.symm
  intro f
  have hs : h f - h s = ∑ i, (u i (f i)-u i (s i)) := by
    rw [hu, hu, Finset.sum_sub_distrib]
    ring
  have hsum : (∑ i, (u i (f i)-u i (s i))) =
      -(h s) * distance J s f := by
    have hrestrict : (∑ i ∈ J, (u i (f i)-u i (s i))) =
        ∑ i, (u i (f i)-u i (s i)) := by
      apply Finset.sum_subset (Finset.subset_univ J)
      intro i hi hnot
      exact free i hnot (f i)
    rw [← hrestrict]
    unfold distance
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact fixed i hi (f i)
  rw [hsum] at hs
  linarith

/-- Abstract partition annihilator: one free line in every coordinate forces
    the multiplier of every cell to be common. Omitting one cell forces zero.
    The assumptions are explicit combinatorial properties, not the desired conclusion. -/
theorem partition_annihilator
    (J : Y → Finset X) (s : Y → X → A) (cell : (X → A) → Y)
    (hJ : ∀ y, (J y).Nonempty) (other : ∀ a : A, ∃ b : A, b ≠ a)
    (hs : ∀ y, cell (s y) = y)
    (lines : ∀ i, ∃ f : X → A, ∀ a, cell (put f i a) = cell f)
    (u : (X → A) → ℝ) (v : Y → (X → A) → ℝ)
    (hu : Additive u) (hv : ∀ y, Additive (v y))
    (shell : ∀ y f, distance (J y) (s y) f = 1 → v y f = 0)
    (base : ∀ f, u f + v (cell f) (s (cell f)) = 0)
    (deleted : Y) (hdel : ∀ f, v deleted f = 0) :
    (∀ f, u f = 0) ∧ ∀ y f, v y f = 0 := by
  obtain ⟨c,a,ha⟩ := hu
  have hconstant : ∀ f g, u f = u g := by
    apply additive_constant u c a ha
    intro i
    obtain ⟨f,hf⟩ := lines i
    refine ⟨f, ?_⟩
    intro b
    have h1 := base (put f i b)
    have h2 := base f
    rw [hf b] at h1
    linarith
  have hu0 : ∀ f, u f = 0 := by
    intro f
    have h1 := base (s deleted)
    rw [hs deleted, hdel] at h1
    have h2 := hconstant f (s deleted)
    linarith
  refine ⟨hu0, ?_⟩
  intro y f
  have h1 := base (s y)
  rw [hs y, hu0] at h1
  have h2 := shell_proportional (J y) (s y) (hJ y) other (v y) (hv y) (shell y) f
  have hz : v y (s y) = 0 := by linarith
  simpa [hz] using h2
end Additive

section Matrices
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

def P : M2 := !![1,0;0,0]
def Q : M2 := !![9/25,12/25;12/25,16/25]
def E0 : M2 := !![4/5,2/5;2/5,1/5]
def E1 : M2 := !![9/10,-3/10;-3/10,1/10]
def H0 : M2 := P+Q-1
def H1 : M2 := P-Q

theorem projectors : P*P=P ∧ Q*Q=Q ∧ E0*E0=E0 ∧ E1*E1=E1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [P,Q,E0,E1,Matrix.mul_apply,Fin.sum_univ_two]

theorem symmetries : P.transpose=P ∧ Q.transpose=Q ∧ E0.transpose=E0 ∧ E1.transpose=E1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [P,Q,E0,E1,Matrix.transpose_apply]

theorem trace_terms : (H0*E0).trace/2=3/10 ∧ (H1*E1).trace/2=2/5 ∧
    (((1-P)*(1-P)).trace/2)=1/2 ∧ (H1*(1-E1)).trace/2=-(2/5) ∧
    (1-Q).trace/2=1/2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  case refine_4 =>
    rw [mul_sub, mul_one, Matrix.trace_sub]
    have hz : H1.trace = 0 := by
      norm_num [H1,P,Q,Matrix.trace,Fin.sum_univ_two,Matrix.sub_apply]
    have ht : (H1*E1).trace/2 = 2/5 := by
      norm_num [H1,P,Q,E1,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.one_apply,Matrix.add_apply,Matrix.sub_apply] <;>
        norm_num [dotProduct,Fin.sum_univ_two,Matrix.one_apply,Matrix.sub_apply,Matrix.mul_apply]
    linarith
  all_goals
    norm_num [H0,H1,P,Q,E0,E1,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.one_apply,Matrix.add_apply,Matrix.sub_apply] <;>
    norm_num [dotProduct, Fin.sum_univ_two, Matrix.one_apply, Matrix.sub_apply, Matrix.mul_apply]

theorem violation_many : (H0*E0).trace/2 + (H1*E1).trace/2 +
    ((1-P)*(1-P)).trace/2 = 6/5 := by
  obtain ⟨h0,h1,h2,_,_⟩ := trace_terms
  rw [h0,h1,h2]
  norm_num

theorem violation_two : 1-(1-Q).trace/2+(H1*(1-E1)).trace/2-(H0*E0).trace/2 = -(1/5) := by
  obtain ⟨h0,_,_,h1,h2⟩ := trace_terms
  rw [h0,h1,h2]
  norm_num
end Matrices
end BellSharpnessDraft



/- Two Alice settings: explicit row/column annihilator proof. Uncompiled draft. -/
namespace BellSharpnessDraft
open scoped BigOperators

section Two
variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def Rectangular (h : Option R → Option C → ℝ) : Prop :=
  ∀ a b, h a b = h a none + h none b - h none none

/-- An additive coefficient vanishing on the equal-indicator pairs is a
    multiple of the difference between the column and row indicators. -/
theorem pair_coefficient (i : R) (j : C) (h : Option R → Option C → ℝ)
    (hr : Rectangular h)
    (hz : ∀ a b, (a = some i ↔ b = some j) → h a b = 0) :
    ∀ a b, h a b = h none (some j) *
      ((if b = some j then 1 else 0) - (if a = some i then 1 else 0)) := by
  have h00 : h none none = 0 := hz none none (by simp)
  have hij : h (some i) (some j) = 0 := hz _ _ (by simp)
  have hrow : h (some i) none = -h none (some j) := by
    have he := hr (some i) (some j)
    rw [hij,h00] at he
    linarith
  intro a b
  have ha : h a none = if a=some i then -h none (some j) else 0 := by
    by_cases e : a=some i
    · subst a; simp [hrow]
    · rw [if_neg e]
      exact hz _ _ (by simp [e])
  have hb : h none b = if b=some j then h none (some j) else 0 := by
    by_cases e : b=some j
    · subst b; simp
    · rw [if_neg e]
      exact hz _ _ (by simp [e])
  rw [hr a b, ha, hb, h00]
  split_ifs <;> ring

/-- The special star setting has its own two-indicator sum coefficient. -/
theorem star_coefficient (h : Option R → Option C → ℝ)
    (hr : Rectangular h)
    (hzR : ∀ i : R, h (some i) none = 0)
    (hzC : ∀ j : C, h none (some j) = 0) :
    ∀ a b, h a b = -(h none none) *
      ((if a=none then 0 else 1) + (if b=none then 0 else 1) - 1) := by
  intro a b
  cases a <;> cases b <;> rw [hr] <;> simp [hzR,hzC] <;> ring

/-- With the two-setting facet's equality constraints, every pair multiplier
    equals the star multiplier. Omitting any one makes all coefficients zero. -/
theorem two_annihilator
    (u : Option R → Option C → ℝ)
    (v : R → C → Option R → Option C → ℝ)
    (z : Option R → Option C → ℝ)
    (hu : Rectangular u) (hv : ∀ i j, Rectangular (v i j))
    (hz : Rectangular z)
    (tie : ∀ i j a b, (a=some i ↔ b=some j) → v i j a b=0)
    (tieR : ∀ i, z (some i) none=0) (tieC : ∀ j, z none (some j)=0)
    (base00 : u none none + z none none=0)
    (base0j : ∀ j, u none (some j)=0)
    (basei0 : ∀ i, u (some i) none + ∑ k, v i k (some i) none=0)
    (baseij : ∀ i j, u (some i) (some j) + ∑ k, v i k (some i) (some j)=0)
    (deleted : (∀ a b, z a b=0) ∨ ∃ i j, ∀ a b, v i j a b=0) :
    (∀ a b, u a b=0) ∧ (∀ i j a b, v i j a b=0) ∧ (∀ a b, z a b=0) := by
  classical
  let t : R → C → ℝ := fun i j => v i j none (some j)
  have vp : ∀ i j a b, v i j a b = t i j *
      ((if b=some j then 1 else 0)-(if a=some i then 1 else 0)) :=
    fun i j => pair_coefficient i j (v i j) (hv i j) (tie i j)
  have zp := star_coefficient z hz tieR tieC
  have eqt : ∀ i j, t i j = -z none none := by
    intro i j
    have hd : ∀ k, v i k (some i) (some j) = v i k (some i) none +
        (if k=j then t i j else 0) := by
      intro k
      rw [vp i k (some i) (some j), vp i k (some i) none]
      by_cases e : k=j
      · subst k; simp <;> ring
      · have hne : j ≠ k := Ne.symm e
        simp [e,hne]
    have hsum : (∑ k, v i k (some i) (some j)) =
        (∑ k, v i k (some i) none) + t i j := by
      simp [hd, Finset.sum_add_distrib]
    have h1 := baseij i j
    have h2 := basei0 i
    have h3 := hu (some i) (some j)
    rw [hsum] at h1
    rw [base0j] at h3
    linarith [base00]
  have z00 : z none none=0 := by
    rcases deleted with h | ⟨i,j,h⟩
    · exact h none none
    · have h1 := eqt i j
      have h2 : t i j=0 := h none (some j)
      linarith
  have ht : ∀ i j, t i j=0 := by
    intro i j
    rw [eqt, z00, neg_zero]
  have vz : ∀ i j a b, v i j a b=0 := by
    intro i j a b
    rw [vp, ht, zero_mul]
  have zz : ∀ a b, z a b=0 := by
    intro a b
    rw [zp, z00, neg_zero, zero_mul]
  refine ⟨?_,vz,zz⟩
  intro a b
  have u00 : u none none=0 := by linarith [base00]
  have ui0 : ∀ i, u (some i) none=0 := by
    intro i
    have h := basei0 i
    simp [vz] at h
    exact h
  cases a <;> cases b <;> rw [hu] <;> simp [u00,ui0,base0j]
end Two
end BellSharpnessDraft



/- Coordinate-level bridge; combine with BellCore and BellTwo for use.
   This is a draft, not a kernel-verified submission. -/
namespace BellSharpnessDraft
open scoped BigOperators

section Coordinates
variable {X A Y : Type*} [Fintype X] [Fintype A] [Fintype Y]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y]

/-- None represents the homogeneous coordinate or the default outcome. -/
abbrev Coord (X A Y : Type*) := Option Y × Option (X × A)

def aliceEntry (f : X → Option A) : Option (X × A) → ℝ
  | none => 1
  | some (x,a) => if f x=some a then 1 else 0

def bobEntry (g : Y → Bool) : Option Y → ℝ
  | none => 1
  | some y => if g y=true then 1 else 0

def detCoord (f : X → Option A) (g : Y → Bool) : Coord X A Y → ℝ :=
  fun k => bobEntry g k.1 * aliceEntry f k.2

def eraseBlock (y : Y) (p : Coord X A Y → ℝ) : Coord X A Y → ℝ :=
  fun k => if k.1=some y then 0 else p k

/-- Expand an arbitrary real linear functional on a finite coordinate space. -/
theorem linear_coordinate_expansion {D : Type*} [Fintype D] [DecidableEq D]
    (l : (D → ℝ) →ₗ[ℝ] ℝ) (p : D → ℝ) :
    l p = ∑ i, p i * l (Pi.single i (1:ℝ)) := by
  classical
  have hp : (∑ i : D, p i • Pi.single i (1:ℝ)) = p := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hp]
  simp [map_sum, map_smul]

/-- A block is an additive function of Alice's deterministic string. -/
def blockScore (c : Coord X A Y → ℝ) (y : Option Y) (f : X → Option A) : ℝ :=
  c (y,none) + ∑ x, match f x with
    | none => 0
    | some a => c (y,some (x,a))

/-- Sum over the Alice coordinates recovers the block score. -/
theorem block_expansion (c : Coord X A Y → ℝ) (y : Option Y) (f : X → Option A) :
    (∑ k : Option (X × A), aliceEntry f k * c (y,k)) = blockScore c y f := by
  classical
  rw [Fintype.sum_option]
  simp only [aliceEntry, one_mul, blockScore]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x hx
  cases hf : f x with
  | none => simp [hf]
  | some a =>
    simp [hf, ite_mul, Finset.sum_ite_eq', eq_comm]

/-- Vanishing on every string implies that each coefficient in a block is zero. -/
theorem block_injective (c : Coord X A Y → ℝ) (y : Option Y)
    (h : ∀ f : X → Option A, blockScore c y f = 0) :
    ∀ k, c (y,k)=0 := by
  classical
  have h0 : c (y,none)=0 := by simpa [blockScore] using h (fun _ => none)
  intro k
  cases k with
  | none => exact h0
  | some xa =>
    obtain ⟨x,a⟩ := xa
    let f : X → Option A := fun z => if z=x then some a else none
    have he := h f
    have hs : (∑ z : X, match f z with
        | none => 0
        | some b => c (y,some (z,b))) = c (y,some (x,a)) := by
      calc
        _ = ∑ z : X, if z=x then c (y,some (x,a)) else 0 := by
          apply Finset.sum_congr rfl
          intro z hz
          by_cases hzx : z=x
          · subst z; simp [f]
          · simp [f,hzx]
        _ = _ := by simp
    unfold blockScore at he
    rw [h0,hs,zero_add] at he
    exact he

/-- The deterministic score has the familiar baseline plus Bob blocks form. -/
theorem deterministic_expansion (c : Coord X A Y → ℝ)
    (f : X → Option A) (g : Y → Bool) :
    (∑ k, detCoord f g k * c k) = blockScore c none f +
      ∑ y, (if g y=true then (1:ℝ) else 0) * blockScore c (some y) f := by
  classical
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp only [detCoord,bobEntry,one_mul]
  rw [block_expansion]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  rw [← block_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- A functional on deleted coordinates has zero coefficients on that block. -/
def erasedCoefficients (y : Y) (l : (Coord X A Y → ℝ) →ₗ[ℝ] ℝ) :
    Coord X A Y → ℝ :=
  fun k => if k.1=some y then 0 else l (Pi.single k (1:ℝ))

theorem erased_eval (y : Y) (l : (Coord X A Y → ℝ) →ₗ[ℝ] ℝ)
    (p : Coord X A Y → ℝ) :
    l (eraseBlock y p) = ∑ k, p k * erasedCoefficients y l k := by
  rw [linear_coordinate_expansion]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : k.1=some y <;> simp [eraseBlock,erasedCoefficients,h]

/-- Algebraic bridge: if the saturating response patterns annihilate only
    the zero coefficient vector after deletion, every deleted coordinate
    vector has a signed representation by those patterns. -/
theorem signed_deleted_coordinates
    {I : Type*} [Fintype I]
    (f : I → X → Option A) (g : I → Y → Bool) (y : Y)
    (q : Coord X A Y → ℝ)
    (h : ∀ c : Coord X A Y → ℝ,
      (∀ k, c (some y,k)=0) →
      (∀ i, blockScore c none (f i) +
        ∑ z, (if g i z=true then (1:ℝ) else 0) * blockScore c (some z) (f i)=0) →
      ∀ k, c k=0) :
    ∃ w : I → ℝ, (∑ i, w i • eraseBlock y (detCoord (f i) (g i))) = eraseBlock y q := by
  classical
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
  by_contra hn
  obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let c := erasedCoefficients y l
  have hc : ∀ k, c (some y,k)=0 := by intro k; simp [c,erasedCoefficients]
  have hd : ∀ i, blockScore c none (f i) +
      ∑ z, (if g i z=true then (1:ℝ) else 0) * blockScore c (some z) (f i)=0 := by
    intro i
    have hmem : eraseBlock y (detCoord (f i) (g i)) ∈
        Submodule.span ℝ (Set.range (fun i => eraseBlock y (detCoord (f i) (g i)))) :=
      Submodule.subset_span (Set.mem_range_self i)
    have hz := LinearMap.mem_ker.mp (hker hmem)
    rw [erased_eval, deterministic_expansion] at hz
    exact hz
  have hzero := h c hc hd
  apply hl
  rw [erased_eval]
  change (∑ k, q k * c k) = 0
  simp [hzero]
end Coordinates
end BellSharpnessDraft



/- Cardinality and disjointness of the cyclic line partition. Uncompiled draft. -/
namespace BellSharpnessDraft
open scoped BigOperators
section Cyclic
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]

/-- A line has one free coordinate, its predecessor fixed to one, and
    every other coordinate fixed to zero. -/
def line (prev : Equiv.Perm X) (zero one : A) (i : X) (f : X → A) : Prop :=
  ∀ x, x≠i → f x = if x=prev i then one else zero

def lineString (prev : Equiv.Perm X) (zero one : A) (i : X) (a : A) : X → A :=
  fun x => if x=i then a else if x=prev i then one else zero

theorem lineString_mem (prev : Equiv.Perm X) (zero one : A) (i : X) (a : A) :
    line prev zero one i (lineString prev zero one i a) := by
  intro x hx
  simp [lineString,hx]

theorem lineString_eq (prev : Equiv.Perm X) (zero one : A) (i : X) (f : X → A)
    (hf : line prev zero one i f) : lineString prev zero one i (f i)=f := by
  funext x
  by_cases hx : x=i
  · subst x; simp [lineString]
  · simp [lineString,hx,hf x hx]

/-- Distinct lines cannot intersect if the predecessor permutation has
    neither fixed points nor cycles of length two. -/
theorem line_unique (prev : Equiv.Perm X) (zero one : A) (h01 : zero≠one)
    (hfix : ∀ i, prev i≠i) (htwo : ∀ i, prev (prev i)≠i)
    (f : X → A) (i j : X) (hi : line prev zero one i f) (hj : line prev zero one j f) : i=j := by
  by_contra hij
  have hp : prev i≠prev j := fun e => hij (prev.injective e)
  have h1 : prev i=j := by
    by_contra hn
    have a := hi (prev i) (hfix i)
    have b := hj (prev i) hn
    simp [hp] at a b
    exact h01 (b.symm.trans a)
  have h2 : prev j=i := by
    by_contra hn
    have a := hj (prev j) (hfix j)
    have b := hi (prev j) hn
    simp [Ne.symm hp] at a b
    exact h01 (b.symm.trans a)
  apply htwo i
  rw [h1,h2]

/-- The set of strings on one of the cyclic lines is in bijection with
    the product of the coordinate type and the outcome type. -/
abbrev Covered (prev : Equiv.Perm X) (zero one : A) :=
  {f : X → A // ∃ i, line prev zero one i f}

abbrev Uncovered (prev : Equiv.Perm X) (zero one : A) :=
  {f : X → A // ¬ ∃ i, line prev zero one i f}

noncomputable instance (prev : Equiv.Perm X) (zero one : A) :
    Fintype (Covered prev zero one) := Fintype.ofFinite _
noncomputable instance (prev : Equiv.Perm X) (zero one : A) :
    Fintype (Uncovered prev zero one) := Fintype.ofFinite _

def lineEquiv (prev : Equiv.Perm X) (zero one : A) (h01 : zero≠one)
    (hfix : ∀ i, prev i≠i) (htwo : ∀ i, prev (prev i)≠i) :
    X × A ≃ Covered prev zero one := by
  classical
  apply Equiv.ofBijective (fun ia : X × A =>
    ⟨lineString prev zero one ia.1 ia.2, ⟨ia.1,lineString_mem prev zero one ia.1 ia.2⟩⟩)
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    have he : lineString prev zero one i a = lineString prev zero one j b :=
      congrArg Subtype.val h
    have hij := line_unique prev zero one h01 hfix htwo (lineString prev zero one i a) i j
      (lineString_mem prev zero one i a) (he.symm ▸ lineString_mem prev zero one j b)
    subst j
    have hab := congrFun he i
    have hab' : a=b := by simpa [lineString] using hab
    subst b
    rfl
  · intro f
    obtain ⟨i,hi⟩ := f.property
    refine ⟨(i,f.val i),?_⟩
    apply Subtype.ext
    exact lineString_eq prev zero one i f.val hi

/-- Counting lines as one setting apiece and uncovered strings as singleton
    settings yields exactly the claimed bound. -/
theorem partition_card (prev : Equiv.Perm X) (zero one : A) (h01 : zero≠one)
    (hfix : ∀ i, prev i≠i) (htwo : ∀ i, prev (prev i)≠i) :
    Fintype.card (X ⊕ Uncovered prev zero one) =
      Fintype.card A ^ Fintype.card X - Fintype.card X * (Fintype.card A - 1) := by
  classical
  have hc := Fintype.card_congr (lineEquiv prev zero one h01 hfix htwo)
  rw [Fintype.card_prod] at hc
  have hall := Fintype.card_congr (Equiv.sumCompl (fun f : X → A => ∃ i, line prev zero one i f))
  change Fintype.card (Covered prev zero one ⊕ Uncovered prev zero one) = _ at hall
  rw [Fintype.card_sum, Fintype.card_fun] at hall
  rw [← hc] at hall
  rw [Fintype.card_sum]
  have hA : 1 ≤ Fintype.card A := by
    haveI : Nonempty A := ⟨zero⟩
    exact Fintype.card_pos
  have hmul : Fintype.card X * Fintype.card A =
      Fintype.card X * (Fintype.card A-1) + Fintype.card X := by
    have h : Fintype.card A = (Fintype.card A-1)+1 := by omega
    conv_lhs => rw [h]
    rw [Nat.mul_add,Nat.mul_one]
  rw [hmul] at hall
  omega
end Cyclic
end BellSharpnessDraft

/- Integration layer: uncompiled. -/
namespace BellSharpnessDraft
open scoped BigOperators Matrix ComplexOrder Kronecker

section PartitionIntegration
variable {X A Y : Type*} [Fintype X] [Fintype A] [Fintype Y]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y]

/-- The score of a deterministic response on the partition inequality. -/
def partScore (J : Y → Finset X) (s : Y → X → A)
    (f : X → A) (g : Y → Bool) : ℝ :=
  ∑ y, if g y = true then 1 - distance (J y) (s y) f else 0

theorem distance_nonneg (J : Finset X) (s f : X → A) : 0 ≤ distance J s f := by
  unfold distance
  exact Finset.sum_nonneg (fun i hi => by split_ifs <;> norm_num)

theorem distance_eq_zero_iff (J : Finset X) (s f : X → A) :
    distance J s f = 0 ↔ ∀ i ∈ J, f i = s i := by
  constructor
  · intro h i hi
    by_contra hn
    have hle : (if f i = s i then (0:ℝ) else 1) ≤ distance J s f := by
      unfold distance
      exact Finset.single_le_sum (f := fun j : X => if f j = s j then (0:ℝ) else 1)
        (fun j hj => by split_ifs <;> norm_num) hi
    simp [hn,h] at hle <;> norm_num at hle
  · intro h
    unfold distance
    exact Finset.sum_eq_zero (fun i hi => by simp [h i hi])

theorem distance_one_le (J : Finset X) (s f : X → A)
    (h : distance J s f ≠ 0) : 1 ≤ distance J s f := by
  classical
  have hn : ¬ ∀ i ∈ J, f i = s i := fun e => h ((distance_eq_zero_iff J s f).2 e)
  push_neg at hn
  obtain ⟨i,hi,he⟩ := hn
  have hle : (if f i = s i then (0:ℝ) else 1) ≤ distance J s f := by
    unfold distance
    exact Finset.single_le_sum (f := fun j : X => if f j = s j then (0:ℝ) else 1)
      (fun j hj => by split_ifs <;> norm_num) hi
  simpa [he] using hle

/-- The partition property alone establishes classical validity. -/
theorem partScore_le_one (J : Y → Finset X) (s : Y → X → A)
    (cell : (X → A) → Y)
    (hc : ∀ f y, distance (J y) (s y) f = 0 ↔ y = cell f)
    (f : X → A) (g : Y → Bool) : partScore J s f g ≤ 1 := by
  unfold partScore
  calc
    _ ≤ ∑ y : Y, if y = cell f then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro y hy
      by_cases h : y = cell f
      · have hd := (hc f y).2 h
        simp only [hd, if_pos h, sub_zero]
        split_ifs <;> norm_num
      · have hd := distance_one_le (J y) (s y) f (fun e => h ((hc f y).1 e))
        rw [if_neg h]
        split_ifs <;> linarith
    _ = 1 := by simp

def partBase (cell : (X → A) → Y) (f : X → A) : Y → Bool :=
  fun y => decide (y = cell f)

def partToggle (cell : (X → A) → Y) (f : X → A) (t : Y) : Y → Bool :=
  fun y => decide (y = cell f ∨ y = t)

theorem partBase_saturates (J : Y → Finset X) (s : Y → X → A)
    (cell : (X → A) → Y)
    (hc : ∀ f y, distance (J y) (s y) f = 0 ↔ y = cell f) (f : X → A) :
    partScore J s f (partBase cell f) = 1 := by
  unfold partScore partBase
  simp [hc, (hc f (cell f)).2 rfl]

theorem partToggle_saturates (J : Y → Finset X) (s : Y → X → A)
    (cell : (X → A) → Y)
    (hc : ∀ f y, distance (J y) (s y) f = 0 ↔ y = cell f)
    (f : X → A) (t : Y) (ht : distance (J t) (s t) f = 1) :
    partScore J s f (partToggle cell f t) = 1 := by
  unfold partScore partToggle
  have h : t ≠ cell f := by
    intro e
    have h0 := (hc f t).2 e
    linarith
  calc
    _ = ∑ y : Y, if y = cell f then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h1 : y = cell f
      · subst y; simp [(hc f (cell f)).2 rfl]
      · by_cases h2 : y = t
        · subst y; simp [h1,ht]
        · simp [h1,h2]
    _ = 1 := by simp

/-- From actual saturating strategies, derive the hypotheses of the earlier
    shell/partition annihilator (rather than assuming those hypotheses). -/
theorem part_annihilator_from_strategies
    (J : Y → Finset X) (s : Y → X → A) (cell : (X → A) → Y)
    (hc : ∀ f y, distance (J y) (s y) f = 0 ↔ y = cell f)
    (hJ : ∀ y, (J y).Nonempty) (other : ∀ a : A, ∃ b : A, b ≠ a)
    (lines : ∀ i, ∃ f : X → A, ∀ a, cell (put f i a) = cell f)
    (u : (X → A) → ℝ) (v : Y → (X → A) → ℝ)
    (hu : Additive u) (hv : ∀ y, Additive (v y))
    (deleted : Y) (hdel : ∀ f, v deleted f = 0)
    (hvan : ∀ f g, partScore J s f g = 1 →
      u f + ∑ y, (if g y = true then (1:ℝ) else 0) * v y f = 0) :
    (∀ f, u f = 0) ∧ ∀ y f, v y f = 0 := by
  classical
  have hb : ∀ f, u f + v (cell f) f = 0 := by
    intro f
    have hh := hvan f (partBase cell f) (partBase_saturates J s cell hc f)
    simpa [partBase,ite_mul] using hh
  have shell : ∀ y f, distance (J y) (s y) f = 1 → v y f = 0 := by
    intro y f hy
    have hn : y ≠ cell f := by
      intro e
      have h0 := (hc f y).2 e
      linarith
    have hh := hvan f (partToggle cell f y) (partToggle_saturates J s cell hc f y hy)
    have hsum : (∑ t, (if partToggle cell f y t = true then (1:ℝ) else 0) * v t f) =
        v (cell f) f + v y f := by
      calc
        _ = ∑ t : Y, ((if t=cell f then v t f else 0) + (if t=y then v t f else 0)) := by
          apply Finset.sum_congr rfl
          intro t ht
          by_cases h1 : t=cell f
          · subst t; simp [partToggle,Ne.symm hn]
          · by_cases h2 : t=y <;> simp [partToggle,h1,h2,hn]
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [hsum] at hh
    linarith [hb f]
  have hs : ∀ y, cell (s y) = y := by
    intro y
    symm
    apply (hc (s y) y).1
    simp [distance]
  have hb' : ∀ f, u f + v (cell f) (s (cell f)) = 0 := by
    intro f
    have hp := shell_proportional (J (cell f)) (s (cell f)) (hJ (cell f)) other
      (v (cell f)) (hv (cell f)) (shell (cell f)) f
    rw [(hc f (cell f)).2 rfl, sub_zero, mul_one] at hp
    linarith [hb f]
  exact partition_annihilator J s cell hJ other hs lines u v hu hv shell hb' deleted hdel
end PartitionIntegration

section ConcretePartition
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]
variable (prev : Equiv.Perm X) (zero one : A)

abbrev Cell := X ⊕ Uncovered prev zero one

def fixedCoordinates : Cell prev zero one → Finset X
  | Sum.inl i => Finset.univ.erase i
  | Sum.inr _ => Finset.univ

def representative : Cell prev zero one → X → A
  | Sum.inl i => lineString prev zero one i zero
  | Sum.inr f => f.val

def cellOf (f : X → A) : Cell prev zero one := by
  classical
  exact if h : ∃ i, line prev zero one i f then Sum.inl (Classical.choose h) else Sum.inr ⟨f,h⟩

theorem cellOf_line (h01 : zero ≠ one) (hfix : ∀ i, prev i ≠ i)
    (htwo : ∀ i, prev (prev i) ≠ i) (f : X → A) (i : X)
    (hi : line prev zero one i f) : cellOf prev zero one f = Sum.inl i := by
  classical
  unfold cellOf
  rw [dif_pos ⟨i,hi⟩]
  congr 1
  exact line_unique prev zero one h01 hfix htwo f _ i (Classical.choose_spec (show ∃ j, line prev zero one j f from ⟨i,hi⟩)) hi

theorem cellOf_uncovered (f : Uncovered prev zero one) :
    cellOf prev zero one f.val = Sum.inr f := by
  classical
  unfold cellOf
  rw [dif_neg f.property]

theorem concrete_cell_property (h01 : zero ≠ one) (hfix : ∀ i, prev i ≠ i)
    (htwo : ∀ i, prev (prev i) ≠ i) (f : X → A) (y : Cell prev zero one) :
    distance (fixedCoordinates prev zero one y) (representative prev zero one y) f = 0 ↔
      y = cellOf prev zero one f := by
  classical
  rw [distance_eq_zero_iff]
  cases y with
  | inl i =>
    have hline : (∀ j ∈ fixedCoordinates prev zero one (Sum.inl i),
        f j = representative prev zero one (Sum.inl i) j) ↔ line prev zero one i f := by
      simp only [fixedCoordinates,Finset.mem_erase,Finset.mem_univ,and_true,representative,line]
      constructor <;> intro h j hj <;> simpa [lineString,hj] using h j hj
    rw [hline]
    constructor
    · intro h; exact (cellOf_line prev zero one h01 hfix htwo f i h).symm
    · intro h
      unfold cellOf at h
      split at h
      next he =>
        have hh : i = Classical.choose he := Sum.inl.inj h
        rw [hh]; exact Classical.choose_spec he
      next he => contradiction
  | inr v =>
    constructor
    · intro h
      have he : f = v.val := funext (fun j => h j (Finset.mem_univ j))
      rw [he,cellOf_uncovered]
    · intro h
      have he : f = v.val := by
        unfold cellOf at h
        split at h
        next hh => contradiction
        next hh => exact (congrArg Subtype.val (Sum.inr.inj h)).symm
      subst f
      simp [representative]

theorem concrete_lines (h01 : zero ≠ one) (hfix : ∀ i, prev i ≠ i)
    (htwo : ∀ i, prev (prev i) ≠ i) :
    ∀ i, ∃ f : X → A, ∀ a, cellOf prev zero one (put f i a) = cellOf prev zero one f := by
  intro i
  let f := lineString prev zero one i zero
  refine ⟨f,?_⟩
  intro a
  have hf : line prev zero one i f := lineString_mem prev zero one i zero
  have hp : line prev zero one i (put f i a) := by
    intro j hj
    simpa [put,hj] using hf j hj
  rw [cellOf_line prev zero one h01 hfix htwo _ i hp,cellOf_line prev zero one h01 hfix htwo _ i hf]

theorem concrete_fixed_nonempty (hfix : ∀ i, prev i ≠ i) [Nonempty X] :
    ∀ y : Cell prev zero one, (fixedCoordinates prev zero one y).Nonempty := by
  intro y
  cases y with
  | inl i => exact ⟨prev i, by simp [fixedCoordinates,hfix i]⟩
  | inr f => exact ⟨Classical.choice inferInstance,Finset.mem_univ _⟩
end ConcretePartition

section CoordinateIntegration
variable {X A Y : Type*} [Fintype X] [Fintype A] [Fintype Y]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y]

theorem block_additive (c : Coord X A Y → ℝ) (y : Option Y) :
    Additive (blockScore c y) := by
  refine ⟨c (y,none),fun x a => match a with | none => 0 | some b => c (y,some (x,b)),?_⟩
  intro f; rfl

/-- The reduced coordinate vectors of the actual equality strategies span
    every deleted block space in the partition construction. -/
theorem part_signed
    (J : Y → Finset X) (s : Y → X → Option A) (cell : (X → Option A) → Y)
    (hc : ∀ f y, distance (J y) (s y) f = 0 ↔ y = cell f)
    (hJ : ∀ y, (J y).Nonempty) (other : ∀ a : Option A, ∃ b : Option A, b ≠ a)
    (lines : ∀ i, ∃ f : X → Option A, ∀ a, cell (put f i a) = cell f)
    (y : Y) (q : Coord X A Y → ℝ) :
    let I := {fg : (X → Option A) × (Y → Bool) // partScore J s fg.1 fg.2 = 1}
    ∃ w : I → ℝ, (∑ i, w i • eraseBlock y (detCoord i.val.1 i.val.2)) = eraseBlock y q := by
  classical
  dsimp only
  apply signed_deleted_coordinates
  intro c hdel hv
  have h := part_annihilator_from_strategies J s cell hc hJ other lines
    (blockScore c none) (fun t => blockScore c (some t))
    (block_additive c none) (fun t => block_additive c (some t)) y
    (by intro f; simp only [blockScore,hdel,zero_add]; apply Finset.sum_eq_zero; intro x hx; cases f x <;> simp)
    (fun f g hfg => hv ⟨(f,g),hfg⟩)
  intro k
  rcases k with ⟨t,k⟩
  cases t with
  | none => exact block_injective c none h.1 k
  | some t => exact block_injective c (some t) (h.2 t) k
end CoordinateIntegration
end BellSharpnessDraft

namespace BellSharpnessDraft
open scoped BigOperators
section TwoIntegration
variable {A : Type*} [Fintype A] [DecidableEq A]
abbrev TwoY (A : Type*) := Option (A × A)

def twoString (a b : Option A) : Fin 2 → Option A := ![a,b]

def indSome (a : Option A) : ℝ := if a = none then 0 else 1

def twoAlice (a b : Option A) : ℝ :=
  1 + ((Fintype.card A : ℝ)-1)*indSome a-indSome b

def twoCoeff (a b : Option A) : TwoY A → ℝ
  | none => indSome a + indSome b - 1
  | some (i,j) => (if b=some j then 1 else 0) - (if a=some i then 1 else 0)

def twoBase (a b : Option A) : TwoY A → Bool
  | none => decide (a=none ∧ b=none)
  | some (i,j) => decide (a=some i)

def twoScore (a b : Option A) (g : TwoY A → Bool) : ℝ :=
  twoAlice a b + ∑ y, (if g y=true then (1:ℝ) else 0) * twoCoeff a b y

/-- Each base response minimizes the score separately at every Bob setting. -/
theorem twoBase_min (a b : Option A) (g : TwoY A → Bool) (y : TwoY A) :
    (if twoBase a b y=true then (1:ℝ) else 0)*twoCoeff a b y ≤
      (if g y=true then (1:ℝ) else 0)*twoCoeff a b y := by
  cases y with
  | none => cases a <;> cases b <;> cases h : g none <;>
      simp [twoBase,twoCoeff,indSome,h]
  | some ij =>
    rcases ij with ⟨i,j⟩
    by_cases ha : a=some i <;> by_cases hb : b=some j <;>
      cases hg : g (some (i,j)) <;> norm_num [twoBase,twoCoeff,ha,hb,hg]

theorem twoBase_saturates (a b : Option A) : twoScore a b (twoBase a b) = 0 := by
  classical
  unfold twoScore
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  cases a with
  | none => cases b <;> simp [twoAlice,twoBase,twoCoeff,indSome]
  | some i =>
    cases b with
    | none =>
      simp [twoAlice,twoBase,twoCoeff,indSome,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]
      <;> ring
    | some j =>
      have hs : (∑ k : A, ((if (some j : Option A) = some k then (1:ℝ) else 0) - 1)) =
          1 - (Fintype.card A : ℝ) := by
        rw [Finset.sum_sub_distrib]
        simp
      have hr : (∑ l : A, ∑ k : A,
          (if twoBase (some i) (some j) (some (l,k)) = true then (1:ℝ) else 0) *
            twoCoeff (some i) (some j) (some (l,k))) = 1 - (Fintype.card A : ℝ) := by
        calc
          _ = ∑ l : A, if l=i then ∑ k : A, ((if (some j : Option A)=some k then (1:ℝ) else 0)-1) else 0 := by
            apply Finset.sum_congr rfl
            intro l hl
            by_cases he : l=i
            · subst l; simp [twoBase,twoCoeff]
            · simp [twoBase,twoCoeff,Ne.symm he,he]
          _ = _ := by simp [hs]
      rw [hr]
      simp [twoAlice,twoBase,twoCoeff,indSome]
      <;> ring

theorem twoScore_nonneg (a b : Option A) (g : TwoY A → Bool) : 0 ≤ twoScore a b g := by
  have h := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => twoBase_min a b g y)
  have he := twoBase_saturates a b
  unfold twoScore at he ⊢
  linarith

/-- A flip in a zero-coefficient setting does not change the objective. -/
def flipAt {Y : Type*} [DecidableEq Y] (g : Y → Bool) (y : Y) : Y → Bool :=
  fun t => if t=y then !g t else g t

theorem sum_flip_delta {Y : Type*} [Fintype Y] [DecidableEq Y]
    (g : Y → Bool) (v : Y → ℝ) (y : Y) :
    (∑ t, (if flipAt g y t=true then (1:ℝ) else 0)*v t) -
      (∑ t, (if g t=true then (1:ℝ) else 0)*v t) =
      (if g y=true then -v y else v y) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ t : Y, if t=y then (if g y=true then -v y else v y) else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases h : t=y
      · subst t; cases he : g y <;> simp [flipAt,he]
      · simp [flipAt,h]
    _ = _ := by simp

theorem twoFlip_saturates (a b : Option A) (y : TwoY A) (h : twoCoeff a b y = 0) :
    twoScore a b (flipAt (twoBase a b) y) = 0 := by
  have hd := sum_flip_delta (twoBase a b) (twoCoeff a b) y
  rw [h] at hd
  have hd0 : (if twoBase a b y = true then -(0:ℝ) else 0) = 0 := by split_ifs <;> norm_num
  rw [hd0] at hd
  have hb := twoBase_saturates a b
  unfold twoScore at hb ⊢
  linarith

theorem block_rectangular (c : Coord (Fin 2) A (TwoY A) → ℝ) (y : Option (TwoY A)) :
    Rectangular (fun a b => blockScore c y (twoString a b)) := by
  intro a b
  cases a <;> cases b <;> simp [blockScore,twoString,Fin.sum_univ_two] <;> ring

/-- Annihilator conditions for the two-setting family, derived from the
    base and tie-flip strategies rather than assumed. -/
theorem two_signed (y : TwoY A) (q : Coord (Fin 2) A (TwoY A) → ℝ) :
    let I := {fg : (Fin 2 → Option A) × (TwoY A → Bool) // twoScore (fg.1 0) (fg.1 1) fg.2 = 0}
    ∃ w : I → ℝ, (∑ i, w i • eraseBlock y (detCoord i.val.1 i.val.2)) = eraseBlock y q := by
  classical
  dsimp only
  apply signed_deleted_coordinates
  intro c hdel hv
  let u := fun a b => blockScore c none (twoString a b)
  let v := fun (i j : A) a b => blockScore c (some (some (i,j))) (twoString a b)
  let z := fun a b => blockScore c (some none) (twoString a b)
  let V := fun a b (t : TwoY A) => blockScore c (some t) (twoString a b)
  have hb : ∀ a b, u a b + ∑ t, (if twoBase a b t=true then (1:ℝ) else 0)*V a b t = 0 := by
    intro a b
    have he : twoScore (twoString a b 0) (twoString a b 1) (twoBase a b) = 0 := by
      simpa [twoString] using twoBase_saturates a b
    exact hv ⟨(twoString a b,twoBase a b),he⟩
  have ht : ∀ a b t, twoCoeff a b t=0 → V a b t=0 := by
    intro a b t ht
    have he : twoScore (twoString a b 0) (twoString a b 1) (flipAt (twoBase a b) t) = 0 := by
      simpa [twoString] using twoFlip_saturates a b t ht
    have hnew : u a b + ∑ k, (if flipAt (twoBase a b) t k=true then (1:ℝ) else 0)*V a b k = 0 :=
      hv ⟨(twoString a b,flipAt (twoBase a b) t),he⟩
    have hd := sum_flip_delta (twoBase a b) (V a b) t
    have hh := hb a b
    split_ifs at hd <;> linarith
  have hpair : ∀ i j a b, (a=some i ↔ b=some j) → v i j a b=0 := by
    intro i j a b h
    apply ht a b (some (i,j))
    by_cases ha : a=some i
    · simp [twoCoeff,ha,h.mp ha]
    · have hn : b≠some j := fun hb => ha (h.mpr hb)
      simp [twoCoeff,ha,hn]
  have hzR : ∀ i, z (some i) none=0 := by
    intro i; apply ht _ _ none; simp [twoCoeff,indSome]
  have hzC : ∀ j, z none (some j)=0 := by
    intro j; apply ht _ _ none; simp [twoCoeff,indSome]
  have h00 : u none none + z none none=0 := by
    simpa [Fintype.sum_option,Fintype.sum_prod_type,twoBase,V,z] using hb none none
  have h0j : ∀ j, u none (some j)=0 := by
    intro j
    simpa [Fintype.sum_option,Fintype.sum_prod_type,twoBase,V] using hb none (some j)
  have hrow : ∀ i b, u (some i) b + ∑ k, v i k (some i) b=0 := by
    intro i b
    have he := hb (some i) b
    rw [Fintype.sum_option,Fintype.sum_prod_type] at he
    simp only [twoBase,Option.some_ne_none,false_and,decide_false,Bool.false_eq_true,
      if_false,zero_mul,zero_add,Option.some.injEq] at he
    have hs : (∑ l : A, ∑ k : A, (if l=i then (1:ℝ) else 0)*V (some i) b (some (l,k))) =
        ∑ k, v i k (some i) b := by
      calc
        _ = ∑ l : A, if l=i then ∑ k : A, v i k (some i) b else 0 := by
          apply Finset.sum_congr rfl
          intro l hl
          by_cases h : l=i
          · subst l; simp [V,v]
          · simp [h]
        _ = _ := by simp
    have hh : (∑ l : A, ∑ k : A, (if i=l then (1:ℝ) else 0)*V (some i) b (some (l,k))) =
        ∑ k, v i k (some i) b := by simpa [eq_comm] using hs
    simp only [decide_eq_true_eq] at he
    rw [hh] at he
    exact he
  have hdeleted : (∀ a b, z a b=0) ∨ ∃ i j, ∀ a b, v i j a b=0 := by
    cases y with
    | none => left; intro a b; unfold z blockScore; simp only [hdel,zero_add]; apply Finset.sum_eq_zero; intro x hx; cases twoString a b x <;> simp
    | some ij => right; refine ⟨ij.1,ij.2,?_⟩; intro a b; unfold v blockScore; simp only [Prod.eta,hdel,zero_add]; apply Finset.sum_eq_zero; intro x hx; cases twoString a b x <;> simp
  have h := two_annihilator u v z (block_rectangular c none)
    (fun i j => block_rectangular c (some (some (i,j)))) (block_rectangular c (some none))
    hpair hzR hzC h00 h0j (fun i => hrow i none) (fun i j => hrow i (some j)) hdeleted
  have hstr : ∀ f : Fin 2 → Option A, twoString (f 0) (f 1)=f := by
    intro f; funext i; fin_cases i <;> simp [twoString]
  intro k
  rcases k with ⟨t,k⟩
  apply block_injective c t _ k
  intro f
  rw [← hstr f]
  cases t with
  | none => exact h.1 _ _
  | some t => cases t with
    | none => exact h.2.2 _ _
    | some ij => exact h.2.1 ij.1 ij.2 _ _
end TwoIntegration
end BellSharpnessDraft

namespace BellSharpnessDraft
open scoped BigOperators Matrix ComplexOrder Kronecker
section Decode
variable {X A Y : Type*} [Fintype X] [Fintype A] [Fintype Y]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y]

abbrev GenBehavior (X A Y B : Type*) := A → B → X → Y → ℝ

def aWeight (x : X) (a : Option A) (k : Option (X × A)) : ℝ :=
  match a with
  | some v => if k=some (x,v) then 1 else 0
  | none => if k=none then 1 else if ∃ v : A, k=some (x,v) then -1 else 0

def bWeight (y : Y) (b : Bool) (t : Option Y) : ℝ :=
  if b then (if t=some y then 1 else 0)
  else (if t=none then 1 else if t=some y then -1 else 0)

/-- Linear decoding of all joint probabilities, including default outcomes. -/
def decode (p : Coord X A Y → ℝ) : GenBehavior X (Option A) Y Bool :=
  fun a b x y => ∑ t : Option Y, ∑ k : Option (X × A),
    bWeight y b t * aWeight x a k * p (t,k)

theorem decode_add (p q : Coord X A Y → ℝ) : decode (p+q) = decode p+decode q := by
  funext a b x y
  simp [decode,mul_add,Finset.sum_add_distrib]

theorem decode_smul (r : ℝ) (p : Coord X A Y → ℝ) : decode (r • p) = r • decode p := by
  funext a b x y
  simp only [decode,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro k hk
  ring

def decodeLinear : (Coord X A Y → ℝ) →ₗ[ℝ] GenBehavior X (Option A) Y Bool where
  toFun := decode
  map_add' := decode_add
  map_smul' := decode_smul

theorem decode_erased (p : Coord X A Y → ℝ) (y t : Y) (h : t≠y)
    (a : Option A) (b : Bool) (x : X) :
    decode (eraseBlock y p) a b x t = decode p a b x t := by
  unfold decode
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  by_cases he : k=some y
  · subst k
    have hb : bWeight t b (some y)=0 := by cases b <;> simp [bWeight,Ne.symm h]
    simp [hb]
  · simp [eraseBlock,he]

theorem alice_weight_eval (f : X → Option A) (a : Option A) (x : X) :
    (∑ k : Option (X × A), aWeight x a k * aliceEntry f k) =
      if f x=a then 1 else 0 := by
  classical
  cases a with
  | some a => simp [aWeight,aliceEntry,ite_mul,Finset.sum_ite_eq',eq_comm]
  | none =>
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    have hs : (∑ z : X, ∑ v : A, aWeight x none (some (z,v))*aliceEntry f (some (z,v))) =
        -(if f x=none then (0:ℝ) else 1) := by
      have he : (∑ v : A, if f x=some v then (1:ℝ) else 0) = if f x=none then 0 else 1 := by
        cases h : f x <;> simp [h,eq_comm]
      calc
        _ = ∑ z : X, if z=x then -(∑ v : A, if f x=some v then (1:ℝ) else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro z hz
          by_cases h : z=x
          · subst z; cases hf : f x <;> simp [aWeight,aliceEntry,hf]
          · simp [aWeight,aliceEntry,h]
        _ = _ := by simp [he]
    rw [hs]
    simp [aWeight,aliceEntry]
    split_ifs <;> norm_num

theorem bob_weight_eval (g : Y → Bool) (b : Bool) (y : Y) :
    (∑ t : Option Y, bWeight y b t * bobEntry g t) = if g y=b then 1 else 0 := by
  classical
  rw [Fintype.sum_option]
  have hs (r : ℝ) : (∑ i : Y, if g i=true then (if i=y then r else 0) else 0) =
      if g y=true then r else 0 := by
    calc
      _ = ∑ i : Y, if i=y then (if g y=true then r else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : i=y
        · subst i; simp
        · simp [h]
      _ = _ := by simp
  cases b <;> cases h : g y <;>
    simp [bWeight,bobEntry,hs,h]

theorem decode_det (f : X → Option A) (g : Y → Bool) (a : Option A) (b : Bool) (x : X) (y : Y) :
    decode (detCoord f g) a b x y =
      (if f x=a then (1:ℝ) else 0)*(if g y=b then 1 else 0) := by
  unfold decode
  calc
    _ = ∑ t : Option Y, (bWeight y b t*bobEntry g t)*
          (∑ k : Option (X × A), aWeight x a k*aliceEntry f k) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      unfold detCoord
      ring
    _ = _ := by
      rw [alice_weight_eval,← Finset.sum_mul,bob_weight_eval]
      ring

/-- Exact local model using finite strategy labels, not yet grouped by responses. -/
def LocalIndexed (S : Finset Y) (p : GenBehavior X (Option A) Y Bool) : Prop :=
  ∃ w : (X → Option A) → (S → Bool) → ℝ,
    (∀ f g, 0 ≤ w f g) ∧ (∑ f, ∑ g, w f g = 1) ∧
    ∀ a b x (y : S), p a b x y.val =
      ∑ f, ∑ g, w f g*(if f x=a then 1 else 0)*(if g y=b then 1 else 0)

/-- Push a finite labeled distribution forward to the precise deterministic
    response functions in the locality definition. -/
theorem local_of_labels {I : Type*} [Fintype I]
    (S : Finset Y) (p : GenBehavior X (Option A) Y Bool)
    (f : I → X → Option A) (g : I → Y → Bool) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i=1)
    (hp : ∀ a b x (y : S), p a b x y.val =
      ∑ i, w i*(if f i x=a then 1 else 0)*(if g i y.val=b then 1 else 0)) :
    LocalIndexed S p := by
  classical
  let gS : I → S → Bool := fun i y => g i y.val
  let W : (X → Option A) → (S → Bool) → ℝ :=
    fun F G => ∑ i, if f i=F ∧ gS i=G then w i else 0
  have push : ∀ H : (X → Option A) → (S → Bool) → ℝ,
      (∑ F, ∑ G, W F G * H F G) = ∑ i, w i*H (f i) (gS i) := by
    intro H
    simp only [W,Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ G, ∑ i, ∑ F, (if f i=F ∧ gS i=G then w i else 0)*H F G := by
        apply Finset.sum_congr rfl
        intro G hG
        rw [Finset.sum_comm]
      _ = ∑ i, ∑ G, ∑ F, (if f i=F ∧ gS i=G then w i else 0)*H F G := by rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [ite_and,ite_mul,Finset.sum_ite_eq',eq_comm]
  refine ⟨W,?_,?_,?_⟩
  · intro F G
    exact Finset.sum_nonneg (fun i hi => by split_ifs <;> simp_all)
  · simpa using (push (fun _ _ => 1)).trans (by simpa using hn)
  · intro a b x y
    rw [hp]
    have h := push (fun F G => (if F x=a then 1 else 0)*(if G y=b then 1 else 0))
    simpa [gS,mul_assoc] using h.symm

/-- A single epsilon, all deletion models, and an inequality violation.
    This is the exact finite-dimensional substitute for relative interior. -/
theorem mix_from_signed {I : Type*} [Fintype I] [Nonempty I]
    (f : I → X → Option A) (g : I → Y → Bool)
    (q : Coord X A Y → ℝ) (hq : q (none,none)=1)
    (L : (Coord X A Y → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ i, L (detCoord (f i) (g i))=0) (hviol : L q<0)
    (hs : ∀ y, ∃ c : I → ℝ,
      (∑ i, c i • eraseBlock y (detCoord (f i) (g i))) = eraseBlock y q) :
    ∃ e : ℝ, 0<e ∧ e<1 ∧
      let r : Coord X A Y → ℝ := (Fintype.card I : ℝ)⁻¹ • (∑ i, detCoord (f i) (g i))
      let p := (1-e) • r + e • q
      L p < 0 ∧ ∀ y, LocalIndexed (Finset.univ.erase y) (decode p) := by
  classical
  choose c hc using hs
  have csum : ∀ y, ∑ i, c y i=1 := by
    intro y
    have h := congrFun (hc y) (none,none)
    simpa [eraseBlock,detCoord,bobEntry,aliceEntry,hq,Finset.sum_apply] using h
  let D (y : Y) := {k : Coord X A Y // k.1≠some y}
  -- Use a common index D = all coordinates and zero the erased block.
  let V : I → Coord X A Y → ℝ := fun i => detCoord (f i) (g i)
  let T : ℝ := 1 + ∑ y, ∑ i, |c y i|
  let n : ℝ := Fintype.card I
  have hn : 0<n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := I)
  have hT : 0<T := by
    dsimp [T]
    linarith [Finset.sum_nonneg (fun y (_ : y ∈ Finset.univ) =>
      Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (c y i)))]
  let e : ℝ := 1/(T*n+1)
  have hd : 0<T*n+1 := by positivity
  have he : 0<e := by dsimp [e]; positivity
  have he1 : e<1 := by
    dsimp [e]
    exact (div_lt_iff₀ hd).2 (by linarith [mul_pos hT hn])
  let r : Coord X A Y → ℝ := n⁻¹ • (∑ i, V i)
  let p : Coord X A Y → ℝ := (1-e) • r+e • q
  let w : Y → I → ℝ := fun y i => (T+c y i)/(T*n+1)
  have hw : ∀ y i, 0≤w y i := by
    intro y i
    have h1 : |c y i| ≤ ∑ j, |c y j| :=
      Finset.single_le_sum (fun j hj => abs_nonneg (c y j)) (Finset.mem_univ i)
    have h2 : (∑ j, |c y j|) ≤ ∑ z, ∑ j, |c z j| :=
      Finset.single_le_sum (fun z hz => Finset.sum_nonneg (fun j hj => abs_nonneg (c z j))) (Finset.mem_univ y)
    change 0≤(T+c y i)/(T*n+1)
    apply div_nonneg _ hd.le
    dsimp [T]; linarith [neg_abs_le (c y i)]
  have hws : ∀ y, ∑ i, w y i=1 := by
    intro y
    change (∑ i, (T+c y i)/(T*n+1))=1
    rw [← Finset.sum_div,Finset.sum_add_distrib,csum]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (n*T+1)/(T*n+1)=1
    rw [div_eq_iff hd.ne']; ring
  have hrep : ∀ y, eraseBlock y p = ∑ i, w y i • eraseBlock y (V i) := by
    intro y
    funext k
    by_cases hk : k.1=some y
    · simp [eraseBlock,hk,Finset.sum_apply]
    · have hh := congrFun (hc y) k
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eraseBlock,if_neg hk] at hh
      have hsum : (∑ i, (T+c y i)*V i k)=T*(∑ i,V i k)+q k := by
        simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
        congr 1
        -- The preceding congr tactic closes the coefficient equality.
      simp only [eraseBlock,if_neg hk,p,r,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
      calc
        _ = (T*(∑ i,V i k)+q k)/(T*n+1) := by
          dsimp [e]
          field_simp [hn.ne',hd.ne'] <;> ring
        _ = _ := by
          rw [← hsum,Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [w]
          ring
  refine ⟨e,he,he1,?_,?_⟩
  · change L p < 0
    have hzero : L r=0 := by simp [r,V,map_sum,hL]
    simp only [p,map_add,map_smul,smul_eq_mul,hzero,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg he hviol
  · intro y
    apply local_of_labels (Finset.univ.erase y) (decode p) f g (w y) (hw y) (hws y)
    intro a b x t
    have hty : t.val≠y := (Finset.mem_erase.mp t.property).1
    calc
      _ = decode (eraseBlock y p) a b x t.val := (decode_erased p y t.val hty a b x).symm
      _ = decode (∑ i, w y i • eraseBlock y (V i)) a b x t.val := by rw [hrep]
      _ = _ := by
        change decodeLinear (∑ i, w y i • eraseBlock y (V i)) a b x t.val = _
        rw [map_sum]
        simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i hi
        change w y i * decode (eraseBlock y (V i)) a b x t.val = _
        rw [decode_erased _ _ _ hty,decode_det]
        ring
end Decode
end BellSharpnessDraft

namespace BellSharpnessDraft
open scoped BigOperators Matrix ComplexOrder Kronecker
section QuantumIntegration
-- Only ordinary Matrix multiplication is used in this section.
instance (priority := 2000) ordinaryMatrixHMul {l m n : Type*} [Fintype m] :
    HMul (Matrix l m ℂ) (Matrix m n ℂ) (Matrix l n ℂ) :=
  Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {X A Y B U V I : Type*}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

/-- Abstract finite index types; later reindex with Fintype.equivFin. -/
structure Realization (p : A → B → X → Y → ℝ) where
  rho : Matrix (U × V) (U × V) ℂ
  M : X → A → Matrix U U ℂ
  N : Y → B → Matrix V V ℂ
  rho_pos : rho.PosSemidef
  rho_trace : rho.trace = 1
  M_pos : ∀ x a, (M x a).PosSemidef
  N_pos : ∀ y b, (N y b).PosSemidef
  M_sum : ∀ x, ∑ a, M x a = 1
  N_sum : ∀ y, ∑ b, N y b = 1
  born : ∀ a b x y, (p a b x y : ℂ) = (rho * (M x a ⊗ₖ N y b)).trace

/-- Include an individual block into a register tensor a Hilbert space. -/
def inc (i : I) : Matrix (I × U) U ℂ :=
  fun r c => if r.1=i ∧ r.2=c then 1 else 0

theorem inc_orthogonal (i j : I) :
    (inc (U:=U) i).conjTranspose * inc (U:=U) j = if i=j then 1 else 0 := by
  classical
  ext a b
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,inc]
  by_cases hij : i=j
  · subst j
    by_cases hab : a=b <;> simp [hab,Matrix.one_apply,ite_and,eq_comm]
  · simp [Matrix.zero_apply,hij,ite_and,eq_comm]

theorem inc_complete : (∑ i : I, inc (U:=U) i * (inc (U:=U) i).conjTranspose) = 1 := by
  classical
  ext a b
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,inc]
  by_cases hij : i=j
  · subst j
    by_cases hab : a=b <;> simp [hab,Matrix.one_apply,ite_and,eq_comm,Prod.ext_iff]
  · simp [Matrix.one_apply,hij,ite_and,eq_comm,Prod.ext_iff]

def liftBlock (i : I) (M : Matrix U U ℂ) : Matrix (I × U) (I × U) ℂ :=
  inc (U:=U) i * M * (inc (U:=U) i).conjTranspose

def allBlocks (M : I → Matrix U U ℂ) : Matrix (I × U) (I × U) ℂ :=
  ∑ i, liftBlock i (M i)

theorem liftBlock_pos (i : I) (M : Matrix U U ℂ) (h : M.PosSemidef) :
    (liftBlock i M).PosSemidef := h.mul_mul_conjTranspose_same (inc (U:=U) i)

theorem allBlocks_pos (M : I → Matrix U U ℂ) (h : ∀ i, (M i).PosSemidef) :
    (allBlocks M).PosSemidef := by
  exact Matrix.posSemidef_sum Finset.univ (fun i hi => liftBlock_pos i (M i) (h i))

set_option maxHeartbeats 1000000 in
theorem allBlocks_sum (M : I → A → Matrix U U ℂ) (h : ∀ i, ∑ a, M i a = 1) :
    (∑ a, allBlocks (fun i => M i a)) = 1 := by
  unfold allBlocks liftBlock
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : I, inc (U:=U) i * (∑ a : A, M i a) * (inc (U:=U) i).conjTranspose := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = ∑ i : I, inc (U:=U) i * (inc (U:=U) i).conjTranspose := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [h i, Matrix.mul_one]
    _ = _ := inc_complete

theorem compress_allBlocks (M : I → Matrix U U ℂ) (i : I) :
    (inc (U:=U) i).conjTranspose * allBlocks M * inc (U:=U) i = M i := by
  classical
  unfold allBlocks liftBlock
  rw [Matrix.mul_sum,Matrix.sum_mul]
  calc
    _ = ∑ j : I, ((inc (U:=U) i).conjTranspose * inc (U:=U) j)*M j*((inc (U:=U) j).conjTranspose*inc (U:=U) i) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Matrix.mul_assoc]
    _ = _ := by simp [inc_orthogonal]

/-- Inclusion of the joint block where the two classical registers agree. -/
def jointInc (i : I) : Matrix ((I × U) × (I × V)) (U × V) ℂ :=
  inc (U:=U) i ⊗ₖ inc (U:=V) i

theorem jointInc_isometry (i : I) : (jointInc (U:=U) (V:=V) i).conjTranspose * jointInc (U:=U) (V:=V) i = 1 := by
  unfold jointInc
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  simp [inc_orthogonal,Matrix.one_kronecker_one]

def mixRho (w : I → ℝ) (rho : I → Matrix (U × V) (U × V) ℂ) :
    Matrix ((I × U) × (I × V)) ((I × U) × (I × V)) ℂ :=
  ∑ i, w i • (jointInc (U:=U) (V:=V) i * rho i * (jointInc (U:=U) (V:=V) i).conjTranspose)

theorem mixRho_pos (w : I → ℝ) (rho : I → Matrix (U × V) (U × V) ℂ)
    (hw : ∀ i, 0≤w i) (hr : ∀ i, (rho i).PosSemidef) : (mixRho w rho).PosSemidef := by
  unfold mixRho
  apply Matrix.posSemidef_sum
  intro i hi
  exact ((hr i).mul_mul_conjTranspose_same (jointInc (U:=U) (V:=V) i)).smul (hw i)

theorem trace_joint_lift (i : I) (rho : Matrix (U × V) (U × V) ℂ) :
    (jointInc (U:=U) (V:=V) i * rho * (jointInc (U:=U) (V:=V) i).conjTranspose).trace = rho.trace := by
  rw [Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc,jointInc_isometry,one_mul]

theorem mixRho_trace (w : I → ℝ) (rho : I → Matrix (U × V) (U × V) ℂ)
    (hw : ∑ i, w i=1) (hr : ∀ i, (rho i).trace=1) : (mixRho w rho).trace=1 := by
  unfold mixRho
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_smul,trace_joint_lift,hr,Complex.real_smul, mul_one]
  exact_mod_cast hw

theorem joint_compress (i : I) (M : I → Matrix U U ℂ) (N : I → Matrix V V ℂ) :
    (jointInc (U:=U) (V:=V) i).conjTranspose * (allBlocks M ⊗ₖ allBlocks N) * jointInc (U:=U) (V:=V) i = M i ⊗ₖ N i := by
  unfold jointInc
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  rw [compress_allBlocks,compress_allBlocks]

theorem trace_joint_observable (i : I) (rho : Matrix (U × V) (U × V) ℂ)
    (M : I → Matrix U U ℂ) (N : I → Matrix V V ℂ) :
    (jointInc (U:=U) (V:=V) i * rho * (jointInc (U:=U) (V:=V) i).conjTranspose * (allBlocks M ⊗ₖ allBlocks N)).trace =
    (rho * (M i ⊗ₖ N i)).trace := by
  calc
    _ = (jointInc (U:=U) (V:=V) i * (rho * ((jointInc (U:=U) (V:=V) i).conjTranspose * (allBlocks M ⊗ₖ allBlocks N)))).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((rho * ((jointInc (U:=U) (V:=V) i).conjTranspose * (allBlocks M ⊗ₖ allBlocks N))) * jointInc (U:=U) (V:=V) i).trace := by
      rw [Matrix.trace_mul_comm]
    _ = _ := by
      rw [Matrix.mul_assoc,joint_compress]

/-- Finite convex mixtures at fixed base dimension. This suffices: local
    deterministic vertices are realized with the same dimensions as q. -/
def mixRealization (p : I → A → B → X → Y → ℝ)
    (R : ∀ i, Realization (U:=U) (V:=V) (p i))
    (w : I → ℝ) (hw : ∀ i, 0≤w i) (hs : ∑ i, w i=1) :
    Realization (U:=I×U) (V:=I×V) (fun a b x y => ∑ i, w i*p i a b x y) where
  rho := mixRho w (fun i => (R i).rho)
  M := fun x a => allBlocks (fun i => (R i).M x a)
  N := fun y b => allBlocks (fun i => (R i).N y b)
  rho_pos := mixRho_pos w _ hw (fun i => (R i).rho_pos)
  rho_trace := mixRho_trace w _ hs (fun i => (R i).rho_trace)
  M_pos := fun x a => allBlocks_pos _ (fun i => (R i).M_pos x a)
  N_pos := fun y b => allBlocks_pos _ (fun i => (R i).N_pos y b)
  M_sum := fun x => allBlocks_sum _ (fun i => (R i).M_sum x)
  N_sum := fun y => allBlocks_sum _ (fun i => (R i).N_sum y)
  born := by
    intro a b x y
    unfold mixRho
    rw [Matrix.sum_mul,Matrix.trace_sum]
    simp only [Matrix.smul_mul,Matrix.trace_smul,trace_joint_observable,← (R _).born,Complex.real_smul]
    push_cast
    rfl

/-- A deterministic local strategy with any common trace-one state. -/
def detRealization [DecidableEq A] [DecidableEq B]
    (rho : Matrix (U × V) (U × V) ℂ) (hr : rho.PosSemidef) (ht : rho.trace=1)
    (f : X → A) (g : Y → B) :
    Realization (U:=U) (V:=V) (fun a b x y =>
      (if f x=a then (1:ℝ) else 0)*(if g y=b then 1 else 0)) where
  rho := rho
  M := fun x a => if f x=a then 1 else 0
  N := fun y b => if g y=b then 1 else 0
  rho_pos := hr
  rho_trace := ht
  M_pos := by intro x a; split_ifs <;> first | exact Matrix.PosSemidef.one | exact Matrix.PosSemidef.zero
  N_pos := by intro y b; split_ifs <;> first | exact Matrix.PosSemidef.one | exact Matrix.PosSemidef.zero
  M_sum := by intro x; simp [eq_comm]
  N_sum := by intro y; simp [eq_comm]
  born := by
    intro a b x y
    by_cases ha : f x=a <;> by_cases hb : g y=b <;>
      simp [ha,hb,ht,Matrix.one_kronecker_one]
end QuantumIntegration
end BellSharpnessDraft

namespace BellSharpnessDraft
open scoped BigOperators Matrix ComplexOrder Kronecker
section Witness

abbrev C2 := Matrix (Fin 2) (Fin 2) ℂ

def complexify (M : M2) : C2 := fun i j => (M i j : ℂ)

theorem complexify_one : complexify (1 : M2) = 1 := by
  ext i j; by_cases h : i=j <;> simp [complexify,Matrix.one_apply,h]

theorem complexify_zero : complexify (0 : M2) = 0 := by ext i j; simp [complexify]

theorem complexify_sub (M N : M2) : complexify (M-N)=complexify M-complexify N := by
  ext i j; simp [complexify]

theorem complexify_projector_pos (M : M2) (hs : M.transpose=M) (hp : M*M=M) :
    (complexify M).PosSemidef := by
  have hH : (complexify M).conjTranspose=complexify M := by
    ext i j
    have h := congrFun (congrFun hs i) j
    simpa [complexify,Matrix.conjTranspose_apply,Matrix.transpose_apply] using congrArg Complex.ofReal h
  have hP : complexify M*complexify M=complexify M := by
    ext i j
    have h := congrFun (congrFun hp i) j
    simpa [complexify,Matrix.mul_apply] using congrArg Complex.ofReal h
  have h := Matrix.posSemidef_conjTranspose_mul_self (complexify M)
  rwa [hH,hP] at h

theorem complement_projector (M : M2) (hs : M.transpose=M) (hp : M*M=M) :
    (1-M).transpose=1-M ∧ (1-M)*(1-M)=1-M := by
  constructor
  · simp [Matrix.transpose_sub,hs]
  · rw [sub_mul,mul_sub,mul_sub,one_mul,mul_one,hp]
    simp only [one_mul] <;> abel

def phiRow : Matrix Unit (Fin 2 × Fin 2) ℂ := fun _ i => if i.1=i.2 then 1 else 0

def phiRho : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1/2:ℝ) • (phiRow.conjTranspose*phiRow)

theorem phiRho_pos : phiRho.PosSemidef := by
  exact (Matrix.posSemidef_conjTranspose_mul_self phiRow).smul (by norm_num : (0:ℝ)≤1/2)

theorem phiRho_trace : phiRho.trace=1 := by
  norm_num [phiRho,phiRow,Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two,Complex.real_smul]

def pairTrace (M N : M2) : ℝ := (M*N).trace/2

theorem pairTrace_one : pairTrace (1:M2) 1=1 := by
  norm_num [pairTrace,Matrix.trace,Fin.sum_univ_two]

theorem phi_born (M N : M2) (hN : N.transpose=N) :
    (pairTrace M N : ℂ) = (phiRho*(complexify M ⊗ₖ complexify N)).trace := by
  have h01 : N 0 1=N 1 0 := by
    have hh := congrFun (congrFun hN 1) 0
    simpa [Matrix.transpose_apply] using hh
  norm_num [phiRho,phiRow,pairTrace,complexify,Matrix.trace,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.kronecker_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two,Complex.real_smul,Matrix.smul_apply]
  push_cast
  rw [h01]
  ring

theorem pairTrace_sum_left {D : Type*} [Fintype D] (M : D → M2) (N : M2) :
    pairTrace (∑ i, M i) N = ∑ i, pairTrace (M i) N := by
  unfold pairTrace
  rw [Matrix.sum_mul,Matrix.trace_sum,Finset.sum_div]

theorem pairTrace_sum_right {D : Type*} [Fintype D] (M : M2) (N : D → M2) :
    pairTrace M (∑ i, N i) = ∑ i, pairTrace M (N i) := by
  unfold pairTrace
  rw [Matrix.mul_sum,Matrix.trace_sum,Finset.sum_div]

theorem pairTrace_smul_left (r : ℝ) (M N : M2) :
    pairTrace (r • M) N = r*pairTrace M N := by
  simp [pairTrace,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,mul_div_assoc]

theorem pairTrace_smul_right (r : ℝ) (M N : M2) :
    pairTrace M (r • N) = r*pairTrace M N := by
  simp [pairTrace,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_div_assoc]

section Families
variable {X A Y : Type*} [Fintype X] [Fintype A] [Fintype Y]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y]

/-- The only nondefault Alice outcome used by the witness is some a1. -/
def witnessAlice (x0 x1 : X) (a1 : A) (x : X) (a : Option A) : M2 :=
  let T := if x=x0 then P else if x=x1 then Q else 1
  match a with
  | none => T
  | some a => if a=a1 then 1-T else 0

def witnessBob (E : Y → M2) (y : Y) (b : Bool) : M2 := if b then E y else 1-E y

theorem witnessAlice_sum (x0 x1 : X) (a1 : A) (x : X) :
    ∑ a : Option A, witnessAlice x0 x1 a1 x a = 1 := by
  rw [Fintype.sum_option]
  simp [witnessAlice]

theorem witnessBob_sum (E : Y → M2) (y : Y) : ∑ b : Bool, witnessBob E y b=1 := by
  simp [witnessBob,Fintype.sum_bool] <;> abel

theorem witnessAlice_pos (x0 x1 : X) (a1 : A) (x : X) (a : Option A) :
    (complexify (witnessAlice x0 x1 a1 x a)).PosSemidef := by
  apply complexify_projector_pos <;>
    cases a <;> simp only [witnessAlice] <;> split_ifs <;>
    first | exact symmetries.1 | exact symmetries.2.1 | exact projectors.1 |
      exact projectors.2.1 | exact (complement_projector P symmetries.1 projectors.1).1 |
      exact (complement_projector P symmetries.1 projectors.1).2 |
      exact (complement_projector Q symmetries.2.1 projectors.2.1).1 |
      exact (complement_projector Q symmetries.2.1 projectors.2.1).2 | simp

theorem witnessBob_pos (E : Y → M2) (hS : ∀ y, (E y).transpose=E y)
    (hP : ∀ y, E y*E y=E y) (y : Y) (b : Bool) :
    (complexify (witnessBob E y b)).PosSemidef := by
  cases b
  · apply complexify_projector_pos
    · exact (complement_projector (E y) (hS y) (hP y)).1
    · exact (complement_projector (E y) (hS y) (hP y)).2
  · exact complexify_projector_pos (E y) (hS y) (hP y)

def effectCoord (M : X → Option A → M2) (E : Y → M2) : Coord X A Y → ℝ :=
  fun k => pairTrace (match k.2 with | none => 1 | some (x,a) => M x (some a))
    (match k.1 with | none => 1 | some y => E y)

theorem effectCoord_norm (M : X → Option A → M2) (E : Y → M2) : effectCoord M E (none,none)=1 := pairTrace_one

theorem alice_weight_matrix (M : X → Option A → M2) (hM : ∀ x, ∑ a, M x a=1)
    (x : X) (a : Option A) :
    (∑ k : Option (X × A), aWeight x a k • (match k with | none => (1:M2) | some (z,v) => M z (some v)))=M x a := by
  classical
  cases a with
  | some a => simp [aWeight,ite_smul,Finset.sum_ite_eq',eq_comm]
  | none =>
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    have he := hM x
    rw [Fintype.sum_option] at he
    have hs : (∑ z : X, ∑ v : A, aWeight x none (some (z,v)) • M z (some v)) =
        -(∑ v : A, M x (some v)) := by
      calc
        _ = ∑ z : X, if z=x then -(∑ v : A, M x (some v)) else 0 := by
          apply Finset.sum_congr rfl
          intro z hz
          by_cases h : z=x
          · subst z; simp [aWeight,← Finset.sum_neg_distrib]
          · simp [aWeight,h]
        _ = _ := by simp
    rw [hs]
    simp [aWeight]
    rw [← he]
    abel

theorem bob_weight_matrix (E : Y → M2) (y : Y) (b : Bool) :
    (∑ t : Option Y, bWeight y b t • (match t with | none => (1:M2) | some z => E z))=witnessBob E y b := by
  classical
  rw [Fintype.sum_option]
  cases b <;> simp [bWeight,witnessBob,ite_smul,Finset.sum_ite_eq',eq_comm,sub_eq_add_neg]

theorem decode_effectCoord (M : X → Option A → M2) (hM : ∀ x, ∑ a, M x a=1)
    (E : Y → M2) (a : Option A) (b : Bool) (x : X) (y : Y) :
    decode (effectCoord M E) a b x y = pairTrace (M x a) (witnessBob E y b) := by
  rw [← alice_weight_matrix M hM x a,← bob_weight_matrix E y b]
  simp only [pairTrace_sum_left,pairTrace_sum_right,pairTrace_smul_left,pairTrace_smul_right]
  simp only [Finset.mul_sum]
  unfold decode effectCoord
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro k hk
  ring

def witnessRealization (x0 x1 : X) (a1 : A) (E : Y → M2)
    (hS : ∀ y, (E y).transpose=E y) (hP : ∀ y, E y*E y=E y) :
    Realization (U:=Fin 2) (V:=Fin 2) (decode (effectCoord (witnessAlice x0 x1 a1) E)) where
  rho := phiRho
  M := fun x a => complexify (witnessAlice x0 x1 a1 x a)
  N := fun y b => complexify (witnessBob E y b)
  rho_pos := phiRho_pos
  rho_trace := phiRho_trace
  M_pos := witnessAlice_pos x0 x1 a1
  N_pos := witnessBob_pos E hS hP
  M_sum := by
    intro x
    ext i j
    have h := congrFun (congrFun (witnessAlice_sum x0 x1 a1 x) i) j
    by_cases hij : i=j <;> simpa [complexify,Matrix.sum_apply,Matrix.one_apply,hij] using congrArg Complex.ofReal h
  N_sum := by
    intro y
    ext i j
    have h := congrFun (congrFun (witnessBob_sum E y) i) j
    by_cases hij : i=j <;> simpa [complexify,Matrix.sum_apply,Matrix.one_apply,hij] using congrArg Complex.ofReal h
  born := by
    intro a b x y
    rw [decode_effectCoord _ (witnessAlice_sum x0 x1 a1)]
    apply phi_born
    cases b <;> simp [witnessBob,hS]
end Families
end Witness
end BellSharpnessDraft

namespace BellSharpnessDraft
open scoped BigOperators Matrix ComplexOrder Kronecker
section DecodeInjective
variable {X A Y : Type*} [Fintype X] [Fintype A] [Fintype Y]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y]
  [Nonempty X] [Nonempty Y]

theorem aWeight_sum (x : X) (k : Option (X × A)) : ∑ a : Option A, aWeight x a k = if k=none then 1 else 0 := by
  classical
  rw [Fintype.sum_option]
  cases k with
  | none => simp [aWeight]
  | some xa =>
    rcases xa with ⟨z,v⟩
    by_cases h : z=x
    · subst z; simp [aWeight,eq_comm]
    · simp [aWeight,h,Ne.symm h]

theorem bWeight_sum (y : Y) (t : Option Y) : ∑ b : Bool, bWeight y b t = if t=none then 1 else 0 := by
  cases t with
  | none => simp [bWeight,Fintype.sum_bool]
  | some t => by_cases h : t=y <;> simp [bWeight,Fintype.sum_bool,h]

theorem decode_joint (p : Coord X A Y → ℝ) (x : X) (a : A) (y : Y) :
    decode p (some a) true x y = p (some y,some (x,a)) := by
  classical
  simp [decode,aWeight,bWeight,ite_mul,Finset.sum_ite_eq',eq_comm]

theorem decode_alice_marginal (p : Coord X A Y → ℝ) (x : X) (a : A) (y : Y) :
    (∑ b : Bool, decode p (some a) b x y) = p (none,some (x,a)) := by
  classical
  have h : ∀ b, decode p (some a) b x y = ∑ t : Option Y, bWeight y b t*p (t,some (x,a)) := by
    intro b
    unfold decode
    apply Finset.sum_congr rfl
    intro t ht
    simp [aWeight,ite_mul,mul_ite,Finset.sum_ite_eq',eq_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,bWeight_sum]
  simp

theorem decode_bob_marginal (p : Coord X A Y → ℝ) (x : X) (y : Y) :
    (∑ a : Option A, decode p a true x y) = p (some y,none) := by
  classical
  have h : ∀ a, decode p a true x y = ∑ k : Option (X × A), aWeight x a k*p (some y,k) := by
    intro a
    simp [decode,bWeight,ite_mul,Finset.sum_ite_eq',eq_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,aWeight_sum]
  simp

theorem decode_total (p : Coord X A Y → ℝ) (x : X) (y : Y) :
    (∑ b : Bool, ∑ a : Option A, decode p a b x y)=p (none,none) := by
  classical
  have h : ∀ b, (∑ a : Option A, decode p a b x y)=∑ t : Option Y, bWeight y b t*p (t,none) := by
    intro b
    unfold decode
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.sum_comm]
    calc
      _ = ∑ k : Option (X × A), (bWeight y b t*p (t,k)) * ∑ a : Option A, aWeight x a k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = _ := by simp only [aWeight_sum]; simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,bWeight_sum]
  simp

theorem decode_injective : Function.Injective (decode (X:=X) (A:=A) (Y:=Y)) := by
  intro p q h
  funext k
  rcases k with ⟨t,k⟩
  let x0 : X := Classical.choice inferInstance
  let y0 : Y := Classical.choice inferInstance
  cases t with
  | none =>
    cases k with
    | none => rw [← decode_total p x0 y0,← decode_total q x0 y0,h]
    | some xa => rw [← decode_alice_marginal p xa.1 xa.2 y0,← decode_alice_marginal q xa.1 xa.2 y0,h]
  | some t =>
    cases k with
    | none => rw [← decode_bob_marginal p x0 t,← decode_bob_marginal q x0 t,h]
    | some xa => rw [← decode_joint p xa.1 xa.2 t,← decode_joint q xa.1 xa.2 t,h]

theorem nonlocal_of_violation (p : Coord X A Y → ℝ)
    (L : (Coord X A Y → ℝ) →ₗ[ℝ] ℝ)
    (hvalid : ∀ f g, 0≤L (detCoord f g)) (hv : L p<0) :
    ¬ LocalIndexed Finset.univ (decode p) := by
  classical
  rintro ⟨w,hw,hs,hp⟩
  let S : Finset Y := Finset.univ
  let I := (X → Option A) × (S → Bool)
  let g : I → Y → Bool := fun i y => i.2 ⟨y,Finset.mem_univ y⟩
  let r : Coord X A Y → ℝ := ∑ i : I, w i.1 i.2 • detCoord i.1 (g i)
  have hr : decode p=decode r := by
    funext a b x y
    have he := hp a b x ⟨y,Finset.mem_univ y⟩
    change decode p a b x y = decodeLinear r a b x y
    unfold r
    rw [map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,decodeLinear,
      LinearMap.coe_mk,AddHom.coe_mk,decode_det]
    rw [Fintype.sum_prod_type]
    simpa [g,mul_assoc] using he
  have he := decode_injective hr
  have hnon : 0≤L r := by
    unfold r
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i.1 i.2) (hvalid i.1 (g i)))
  rw [← he] at hnon
  linarith
end DecodeInjective

section CertificateAssembly
variable {X A Y I : Type*} [Fintype X] [Fintype A] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y] [DecidableEq I]
  [Nonempty X] [Nonempty Y] [Nonempty I]

/-- A fully quantum mixture of the equality vertices and the witness. -/
theorem realization_of_perturbation
    (f : I → X → Option A) (g : I → Y → Bool)
    (q : Coord X A Y → ℝ) (R : Realization (U:=Fin 2) (V:=Fin 2) (decode q))
    (e : ℝ) (he : 0≤e) (he1 : e≤1) :
    ∃ _ : Realization (U:=Option I × Fin 2) (V:=Option I × Fin 2)
      (decode ((1-e) • ((Fintype.card I : ℝ)⁻¹ • (∑ i, detCoord (f i) (g i)))+e • q)), True := by
  classical
  let n : ℝ := Fintype.card I
  have hn : 0<n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α:=I)
  let v : Option I → Coord X A Y → ℝ
    | none => q
    | some i => detCoord (f i) (g i)
  let w : Option I → ℝ
    | none => e
    | some i => (1-e)/n
  have hw : ∀ t, 0≤w t := by intro t; cases t <;> simp [w,he,div_nonneg,hn.le,sub_nonneg.mpr he1]
  have hs : ∑ t, w t=1 := by
    rw [Fintype.sum_option]
    simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change e+n*((1-e)/n)=1
    field_simp [hn.ne'] <;> ring
  let R' : ∀ t : Option I, Realization (U:=Fin 2) (V:=Fin 2) (decode (v t)) := by
    intro t
    cases t with
    | none => exact R
    | some i =>
      have h : decode (v (some i)) = fun a b x y => (if f i x=a then (1:ℝ) else 0)*(if g i y=b then 1 else 0) := by
        funext a b x y; exact decode_det _ _ _ _ _ _
      rw [h]
      exact detRealization R.rho R.rho_pos R.rho_trace (f i) (g i)
  let p := (1-e) • (n⁻¹ • (∑ i, detCoord (f i) (g i)))+e • q
  have hmix : (fun a b x y => ∑ t, w t*decode (v t) a b x y)=decode p := by
    funext a b x y
    rw [Fintype.sum_option]
    change _ = decodeLinear p a b x y
    unfold p
    simp only [map_add,map_smul,map_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    simp only [w,v,← Finset.mul_sum]
    change e*decode q a b x y + ((1-e)/n)*(∑ i, decode (detCoord (f i) (g i)) a b x y) = _
    rw [div_eq_mul_inv]
    change _ = (1-e)*(n⁻¹*(∑ i, decode (detCoord (f i) (g i)) a b x y))+e*decode q a b x y
    ring
  have hR := mixRealization (fun t => decode (v t)) R' w hw hs
  rw [hmix] at hR
  exact ⟨hR,trivial⟩

/-- Abstract end-to-end assembly. The hypotheses are concrete linear
    certificates, not quantum locality assertions. -/
theorem solve_from_certificate
    (f : I → X → Option A) (g : I → Y → Bool)
    (q : Coord X A Y → ℝ) (R : Realization (U:=Fin 2) (V:=Fin 2) (decode q))
    (hq : q (none,none)=1) (L : (Coord X A Y → ℝ) →ₗ[ℝ] ℝ)
    (hvalid : ∀ f g, 0≤L (detCoord f g))
    (hL : ∀ i, L (detCoord (f i) (g i))=0) (hviol : L q<0)
    (hs : ∀ y, ∃ c : I → ℝ,
      (∑ i, c i • eraseBlock y (detCoord (f i) (g i)))=eraseBlock y q) :
    ∃ p : GenBehavior X (Option A) Y Bool,
      (∃ _ : Realization (U:=Option I × Fin 2) (V:=Option I × Fin 2) p, True) ∧
      ¬ LocalIndexed Finset.univ p ∧ ∀ y, LocalIndexed (Finset.univ.erase y) p := by
  obtain ⟨e,he,he1,h⟩ := mix_from_signed f g q hq L hL hviol hs
  dsimp only at h
  let p := (1-e) • ((Fintype.card I : ℝ)⁻¹ • (∑ i, detCoord (f i) (g i)))+e • q
  refine ⟨decode p,realization_of_perturbation f g q R e he.le he1.le,?_,h.2⟩
  exact nonlocal_of_violation p L hvalid h.1
end CertificateAssembly

/-- Transport a realization between different presentations of the same finite
    index types. Finitype and DecidableEq are subsingleton data; no mathematical
    property of the realization is changed. -/
def realization_change_instances {X A Y B U V : Type*}
    {fu fu' : Fintype U} {fv fv' : Fintype V}
    {du du' : DecidableEq U} {dv dv' : DecidableEq V}
    {fa fa' : Fintype A} {fb fb' : Fintype B}
    {p : A → B → X → Y → ℝ}
    (R : @Realization X A Y B U V fu du fv dv fa fb p) :
    @Realization X A Y B U V fu' du' fv' dv' fa' fb' p := by
  have hu : fu = fu' := Subsingleton.elim _ _
  have hv : fv = fv' := Subsingleton.elim _ _
  have ha : fa = fa' := Subsingleton.elim _ _
  have hb : fb = fb' := Subsingleton.elim _ _
  have hdu : du = du' := by
    funext a b
    exact Subsingleton.elim _ _
  have hdv : dv = dv' := by
    funext a b
    exact Subsingleton.elim _ _
  cases hu
  cases hv
  cases ha
  cases hb
  cases hdu
  cases hdv
  exact R
end BellSharpnessDraft

namespace BellSharpnessDraft
open scoped BigOperators Matrix
section BellFunctionals
variable {X A Y : Type*} [Fintype X] [Fintype A] [Fintype Y]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y]
abbrev BellMap (X A Y : Type*) := (Coord X A Y → ℝ) →ₗ[ℝ] ℝ

def readCoord (k : Coord X A Y) : BellMap X A Y where
  toFun := fun p => p k
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def matchMap (t : Option Y) (x : X) (a : Option A) : BellMap X A Y :=
  match a with
  | none => readCoord (t,none) - ∑ v : A, readCoord (t,some (x,v))
  | some a => readCoord (t,some (x,a))

theorem readCoord_apply (k : Coord X A Y) (p : Coord X A Y → ℝ) : readCoord k p=p k := rfl

theorem matchMap_det (f : X → Option A) (g : Y → Bool) (t : Option Y) (x : X) (a : Option A) :
    matchMap t x a (detCoord f g)=bobEntry g t*(if f x=a then 1 else 0) := by
  classical
  cases a with
  | some a => rfl
  | none =>
    simp only [matchMap,LinearMap.sub_apply,LinearMap.sum_apply,readCoord_apply,detCoord,aliceEntry, mul_one,← Finset.mul_sum]
    cases h : f x <;> simp [h,eq_comm] <;> ring

def partBlock (J : Y → Finset X) (s : Y → X → Option A) (y : Y) : BellMap X A Y :=
  readCoord (some y,none) - ∑ j ∈ J y, (readCoord (some y,none)-matchMap (some y) j (s y j))

def partBell (J : Y → Finset X) (s : Y → X → Option A) : BellMap X A Y :=
  readCoord (none,none) - ∑ y, partBlock J s y

theorem partBell_det (J : Y → Finset X) (s : Y → X → Option A) (f : X → Option A) (g : Y → Bool) :
    partBell J s (detCoord f g)=1-partScore J s f g := by
  classical
  simp only [partBell,LinearMap.sub_apply,LinearMap.sum_apply,readCoord_apply,detCoord,bobEntry,aliceEntry,mul_one]
  congr 1
  unfold partScore
  apply Finset.sum_congr rfl
  intro y hy
  have h : partBlock J s y (detCoord f g) = (if g y=true then (1:ℝ) else 0)*(1-distance (J y) (s y) f) := by
    unfold partBlock
    simp only [LinearMap.sub_apply,LinearMap.sum_apply,readCoord_apply,matchMap_det,detCoord,aliceEntry,mul_one]
    have hh : (∑ j ∈ J y, (bobEntry g (some y) - bobEntry g (some y)*(if f j=s y j then (1:ℝ) else 0))) =
        bobEntry g (some y)*distance (J y) (s y) f := by
      unfold distance
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases he : f j=s y j <;> simp [he]
    rw [hh]
    simp only [bobEntry]
    ring
  rw [h]
  split_ifs <;> simp

theorem matchMap_effect (M : X → Option A → M2) (hM : ∀ x, ∑ a, M x a=1)
    (E : Y → M2) (t : Option Y) (x : X) (a : Option A) :
    matchMap t x a (effectCoord M E) = pairTrace (M x a) (match t with | none => 1 | some y => E y) := by
  cases a with
  | some a => rfl
  | none =>
    let N : M2 := match t with | none => 1 | some y => E y
    have h := hM x
    rw [Fintype.sum_option] at h
    have hsum : pairTrace (M x none) N + ∑ v : A, pairTrace (M x (some v)) N = pairTrace 1 N := by
      rw [← pairTrace_sum_left]
      unfold pairTrace
      rw [← add_div,← Matrix.trace_add,← add_mul,h]
    simp only [matchMap,LinearMap.sub_apply,LinearMap.sum_apply,readCoord_apply,effectCoord]
    change pairTrace 1 N - (∑ v : A, pairTrace (M x (some v)) N) = pairTrace (M x none) N
    linarith

theorem pairTrace_sub_left (M N T : M2) : pairTrace (M-N) T=pairTrace M T-pairTrace N T := by
  simp [pairTrace,sub_mul,Matrix.trace_sub,sub_div]

theorem partBlock_effect (J : Y → Finset X) (s : Y → X → Option A)
    (M : X → Option A → M2) (hM : ∀ x, ∑ a, M x a=1) (E : Y → M2) (y : Y) :
    partBlock J s y (effectCoord M E) =
      pairTrace (1-∑ j ∈ J y, (1-M j (s y j))) (E y) := by
  unfold partBlock
  simp only [LinearMap.sub_apply,LinearMap.sum_apply,readCoord_apply,matchMap_effect M hM E,effectCoord]
  rw [pairTrace_sub_left]
  congr 1
  -- PairTrace distributes over a restricted finite sum.
  rw [show pairTrace (∑ j ∈ J y, (1-M j (s y j))) (E y) =
      ∑ j ∈ J y, pairTrace (1-M j (s y j)) (E y) from by
        unfold pairTrace; rw [Matrix.sum_mul,Matrix.trace_sum,Finset.sum_div]]
  simp [pairTrace_sub_left]

/-- Two-setting Bell inequality as an actual linear functional. -/
def twoBell : BellMap (Fin 2) A (TwoY A) :=
  readCoord (none,none) + ((Fintype.card A : ℝ)-1) • (∑ a : A, readCoord (none,some (0,a))) -
  (∑ a : A, readCoord (none,some (1,a))) +
  (∑ i : A, ∑ j : A, (readCoord (some (some (i,j)),some (1,j)) - readCoord (some (some (i,j)),some (0,i)))) +
  (∑ a : A, readCoord (some none,some (0,a))) + (∑ a : A, readCoord (some none,some (1,a))) - readCoord (some none,none)

theorem twoBell_det (f : Fin 2 → Option A) (g : TwoY A → Bool) :
    twoBell (detCoord f g)=twoScore (f 0) (f 1) g := by
  classical
  have hsum : ∀ x : Fin 2, (∑ a : A, if f x=some a then (1:ℝ) else 0)=indSome (f x) := by
    intro x; cases h : f x <;> simp [indSome,h,eq_comm]
  unfold twoBell twoScore twoAlice
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    readCoord_apply,detCoord,bobEntry,aliceEntry,one_mul,mul_one,smul_eq_mul,twoCoeff]
  simp only [← Finset.mul_sum,hsum]
  have h : (∑ i : A, ∑ j : A,
      ((if g (some (i,j))=true then (1:ℝ) else 0)*(if f 1=some j then 1 else 0)-
      (if g (some (i,j))=true then (1:ℝ) else 0)*(if f 0=some i then 1 else 0))) =
      ∑ i : A, ∑ j : A, (if g (some (i,j))=true then (1:ℝ) else 0)*
        ((if f 1=some j then 1 else 0)-(if f 0=some i then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h]
  ring
end BellFunctionals
end BellSharpnessDraft

namespace BellSharpnessDraft
open scoped BigOperators Matrix ComplexOrder Kronecker
section TwoConcrete
variable {A : Type*} [Fintype A] [DecidableEq A]

def twoE (a1 : A) : TwoY A → M2
  | none => E0
  | some (i,j) => if i=a1 then if j=a1 then 1-E1 else 1 else 0

theorem twoE_sym (a1 : A) (y : TwoY A) : (twoE a1 y).transpose=twoE a1 y := by
  cases y with
  | none => exact symmetries.2.2.1
  | some ij =>
    rcases ij with ⟨i,j⟩
    simp only [twoE]
    split_ifs <;> simp [symmetries.2.2.2]

theorem twoE_proj (a1 : A) (y : TwoY A) : twoE a1 y*twoE a1 y=twoE a1 y := by
  cases y with
  | none => exact projectors.2.2.1
  | some ij =>
    rcases ij with ⟨i,j⟩
    simp only [twoE]
    split_ifs <;> first | exact (complement_projector E1 symmetries.2.2.2 projectors.2.2.2).2 | simp

theorem pairTrace_zero_left (N : M2) : pairTrace 0 N=0 := by simp [pairTrace]
theorem pairTrace_zero_right (M : M2) : pairTrace M 0=0 := by simp [pairTrace]

theorem pairTrace_complementP : pairTrace (1-P) 1=1/2 := by
  norm_num [pairTrace,P,Matrix.trace,Fin.sum_univ_two,Matrix.one_apply]

theorem pairTrace_complementQ : pairTrace (1-Q) 1=1/2 := by
  norm_num [pairTrace,Q,Matrix.trace,Fin.sum_univ_two,Matrix.one_apply]

theorem twoBell_witness (a1 : A) :
    twoBell (effectCoord (witnessAlice (0:Fin 2) 1 a1) (twoE a1))= -(1/5) := by
  classical
  let M := witnessAlice (0:Fin 2) 1 a1
  let E := twoE a1
  have hM0 : ∀ a, M 0 (some a) = if a=a1 then 1-P else 0 := by intro a; simp [M,witnessAlice]
  have hM1 : ∀ a, M 1 (some a) = if a=a1 then 1-Q else 0 := by intro a; simp [M,witnessAlice]
  have h0 : ∀ N : M2, (∑ a : A, pairTrace (M 0 (some a)) N)=pairTrace (1-P) N := by
    intro N
    calc
      _ = ∑ a : A, if a=a1 then pairTrace (1-P) N else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hM0]
        by_cases h : a=a1 <;> simp [h,pairTrace_zero_left]
      _ = _ := by simp
  have h1 : ∀ N : M2, (∑ a : A, pairTrace (M 1 (some a)) N)=pairTrace (1-Q) N := by
    intro N
    calc
      _ = ∑ a : A, if a=a1 then pairTrace (1-Q) N else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hM1]
        by_cases h : a=a1 <;> simp [h,pairTrace_zero_left]
      _ = _ := by simp
  have hpairs : (∑ i : A, ∑ j : A, (pairTrace (M 1 (some j)) (E (some (i,j)))-pairTrace (M 0 (some i)) (E (some (i,j))))) =
      pairTrace H1 (1-E1) - ((Fintype.card A : ℝ)-1)*pairTrace (1-P) 1 := by
    have hr : ∀ i : A, (∑ j : A, (pairTrace (M 1 (some j)) (E (some (i,j)))-pairTrace (M 0 (some i)) (E (some (i,j))))) =
        if i=a1 then pairTrace H1 (1-E1)-((Fintype.card A : ℝ)-1)*pairTrace (1-P) 1 else 0 := by
      intro i
      by_cases hi : i=a1
      · subst i
        rw [if_pos rfl]
        have he : ∀ j : A, pairTrace (M 1 (some j)) (E (some (a1,j)))-pairTrace (M 0 (some a1)) (E (some (a1,j))) =
            -pairTrace (1-P) 1 + (if j=a1 then pairTrace H1 (1-E1)+pairTrace (1-P) 1 else 0) := by
          intro j
          by_cases hj : j=a1
          · subst j
            simp only [hM0,hM1,E,twoE,eq_self,ite_true]
            have hH : (1-Q)-(1-P)=H1 := by unfold H1; abel
            rw [← pairTrace_sub_left,hH]
            ring
          · simp [hM0,hM1,E,twoE,hj,pairTrace_zero_left]
        simp_rw [he]
        simp [Finset.sum_add_distrib,Finset.sum_ite_eq',eq_comm]
        ring
      · simp [E,twoE,hi,pairTrace_zero_right]
    simp [hr]
  change twoBell (effectCoord M E)=_
  unfold twoBell
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    readCoord_apply,effectCoord,smul_eq_mul]
  rw [pairTrace_one,h0,h1,hpairs,h0,h1]
  change _ + pairTrace (1-P) E0 + pairTrace (1-Q) E0 - pairTrace 1 E0 = _
  have hstar : pairTrace (1-P) E0+pairTrace (1-Q) E0-pairTrace 1 E0 = -pairTrace H0 E0 := by
    simp only [H0,pairTrace,sub_mul,Matrix.add_mul,Matrix.trace_add,Matrix.trace_sub,add_div,sub_div]
    ring
  -- E none has already reduced to E0.
  have hval := violation_two
  have hval' : 1-pairTrace (1-Q) 1+pairTrace H1 (1-E1)-pairTrace H0 E0=-(1/5) := by
    simpa only [pairTrace, mul_one] using hval
  clear hval
  linarith

/-- Full two-Alice-setting construction at arbitrary outcome cardinality. -/
theorem solve_two (a1 : A) :
    let I := {fg : (Fin 2 → Option A) × (TwoY A → Bool) // twoScore (fg.1 0) (fg.1 1) fg.2=0}
    ∃ p : GenBehavior (Fin 2) (Option A) (TwoY A) Bool,
      (∃ _ : Realization (U:=Option I × Fin 2) (V:=Option I × Fin 2) p, True) ∧
      ¬ LocalIndexed Finset.univ p ∧ ∀ y, LocalIndexed (Finset.univ.erase y) p := by
  classical
  dsimp only
  let I := {fg : (Fin 2 → Option A) × (TwoY A → Bool) // twoScore (fg.1 0) (fg.1 1) fg.2=0}
  letI : DecidableEq I := fun a b => Classical.propDecidable (a=b)
  let f : I → Fin 2 → Option A := fun i => i.val.1
  let g : I → TwoY A → Bool := fun i => i.val.2
  haveI : Nonempty I := ⟨⟨(twoString none none,twoBase none none),by simpa [twoString] using twoBase_saturates (A:=A) none none⟩⟩
  let q := effectCoord (witnessAlice (0:Fin 2) 1 a1) (twoE a1)
  let R := witnessRealization (0:Fin 2) 1 a1 (twoE a1) (twoE_sym a1) (twoE_proj a1)
  have hv : ∀ (F : Fin 2 → Option A) (G : TwoY A → Bool),
      0 ≤ twoBell (A:=A) (detCoord F G) := by
    intro F G
    rw [twoBell_det]
    exact twoScore_nonneg (F 0) (F 1) G
  have hL : ∀ i : I, twoBell (detCoord (f i) (g i)) = 0 := by
    intro i; rw [twoBell_det]; exact i.property
  have hviol : twoBell q < 0 := by
    rw [show twoBell q=-(1/5) from twoBell_witness a1]; norm_num
  have hs : ∀ y, ∃ c : I → ℝ,
      (∑ i, c i • eraseBlock y (detCoord (f i) (g i))) = eraseBlock y q := by
    intro y; exact two_signed y q
  obtain ⟨p,⟨Rp,_⟩,hn,hl⟩ :=
    solve_from_certificate (I:=I) f g q R (effectCoord_norm _ _) twoBell hv hL hviol hs
  refine ⟨p,⟨?_,trivial⟩,hn,hl⟩
  first | exact Rp | exact realization_change_instances Rp
end TwoConcrete

section ManyConcrete
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]
variable (prev : Equiv.Perm X) (a1 : A)

abbrev ManyY := Cell prev (none : Option A) (some a1)

def manyJ : ManyY prev a1 → Finset X := fixedCoordinates prev none (some a1)
def manyS : ManyY prev a1 → X → Option A := representative prev none (some a1)

def zeroCell (hfix : ∀ i, prev i≠i) : ManyY prev a1 := Sum.inr ⟨fun _ => none,by
  rintro ⟨i,hi⟩
  have he := hi (prev i) (hfix i)
  simp at he⟩

def manyE (hfix : ∀ i, prev i≠i) (x1 x2 : X) (y : ManyY prev a1) : M2 :=
  if y=zeroCell prev a1 hfix then E0 else if y=Sum.inl x2 then E1 else if y=Sum.inl x1 then 1-P else 0

theorem manyE_sym (hfix : ∀ i, prev i≠i) (x1 x2 : X) (y : ManyY prev a1) :
    (manyE prev a1 hfix x1 x2 y).transpose=manyE prev a1 hfix x1 x2 y := by
  unfold manyE
  split_ifs <;> first | exact symmetries.2.2.1 | exact symmetries.2.2.2 |
    exact (complement_projector P symmetries.1 projectors.1).1 | simp

theorem manyE_proj (hfix : ∀ i, prev i≠i) (x1 x2 : X) (y : ManyY prev a1) :
    manyE prev a1 hfix x1 x2 y*manyE prev a1 hfix x1 x2 y=manyE prev a1 hfix x1 x2 y := by
  unfold manyE
  split_ifs <;> first | exact projectors.2.2.1 | exact projectors.2.2.2 |
    exact (complement_projector P symmetries.1 projectors.1).2 | simp

/-- Exact reductions of the three active cell operators. -/
theorem many_operators (hfix : ∀ i, prev i≠i) (x0 x1 x2 : X)
    (h01 : x0≠x1) (h02 : x0≠x2) (h12 : x1≠x2)
    (hprev1 : prev x1=x0) (hprev2 : prev x2=x1) :
    let M := witnessAlice x0 x1 a1
    let T := fun y => (1:M2)-∑ j ∈ manyJ prev a1 y, (1-M j (manyS prev a1 y j))
    T (zeroCell prev a1 hfix)=H0 ∧ T (Sum.inl x2)=H1 ∧ T (Sum.inl x1)=1-P := by
  classical
  dsimp only
  let M := witnessAlice x0 x1 a1
  have hzero : ∀ j, 1-M j (manyS prev a1 (zeroCell prev a1 hfix) j) =
      (if j=x0 then 1-P else 0)+(if j=x1 then 1-Q else 0) := by
    intro j
    by_cases h0 : j=x0
    · subst j; simp [M,manyS,zeroCell,representative,witnessAlice,h01]
    · by_cases h1 : j=x1
      · subst j; simp [M,manyS,zeroCell,representative,witnessAlice,Ne.symm h01]
      · simp [M,manyS,zeroCell,representative,witnessAlice,h0,h1]
  have hline1 : ∀ j ∈ (Finset.univ.erase x1), 1-M j (manyS prev a1 (Sum.inl x1) j) = if j=x0 then P else 0 := by
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    by_cases h0 : j=x0
    · subst j; simp [M,manyS,representative,lineString,hprev1,witnessAlice,h01] <;> abel
    · simp [M,manyS,representative,lineString,hprev1,witnessAlice,h0,hn]
  have hline2 : ∀ j ∈ (Finset.univ.erase x2), 1-M j (manyS prev a1 (Sum.inl x2) j) =
      (if j=x0 then 1-P else 0)+(if j=x1 then Q else 0) := by
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    by_cases h0 : j=x0
    · subst j; simp [M,manyS,representative,lineString,hprev2,witnessAlice,h01,h02]
    · by_cases h1 : j=x1
      · subst j; simp [M,manyS,representative,lineString,hprev2,witnessAlice,Ne.symm h01,h12] <;> abel
      · simp [M,manyS,representative,lineString,hprev2,witnessAlice,h0,h1,hn]
  constructor
  · change (1:M2)-(∑ j : X, (1-M j (manyS prev a1 (zeroCell prev a1 hfix) j)))=H0
    simp only [hzero,Finset.sum_add_distrib]
    simp [H0]
    abel
  · constructor
    · change (1:M2)-(∑ j ∈ Finset.univ.erase x2, (1-M j (manyS prev a1 (Sum.inl x2) j)))=H1
      rw [Finset.sum_congr rfl hline2,Finset.sum_add_distrib]
      simp [H1,h02,h12]
      abel
    · change (1:M2)-(∑ j ∈ Finset.univ.erase x1, (1-M j (manyS prev a1 (Sum.inl x1) j)))=1-P
      rw [Finset.sum_congr rfl hline1]
      simp [h01]

theorem manyBell_witness (hfix : ∀ i, prev i≠i) (x0 x1 x2 : X)
    (h01 : x0≠x1) (h02 : x0≠x2) (h12 : x1≠x2)
    (hp1 : prev x1=x0) (hp2 : prev x2=x1) :
    partBell (manyJ prev a1) (manyS prev a1) (effectCoord (witnessAlice x0 x1 a1) (manyE prev a1 hfix x1 x2))= -(1/5) := by
  classical
  let M := witnessAlice x0 x1 a1
  let E := manyE prev a1 hfix x1 x2
  let J := manyJ prev a1
  let s := manyS prev a1
  let y0 := zeroCell prev a1 hfix
  obtain ⟨h0,h1,h2⟩ := many_operators prev a1 hfix x0 x1 x2 h01 h02 h12 hp1 hp2
  dsimp only at h0 h1 h2
  have he : ∀ y : ManyY prev a1, partBlock J s y (effectCoord M E) =
      (if y=y0 then pairTrace H0 E0 else 0)+(if y=Sum.inl x2 then pairTrace H1 E1 else 0)+
      (if y=Sum.inl x1 then pairTrace (1-P) (1-P) else 0) := by
    intro y
    rw [partBlock_effect J s M (witnessAlice_sum x0 x1 a1) E]
    by_cases hy0 : y=y0
    · subst y; simp only [J,s,M]; rw [show y0 = zeroCell prev a1 hfix from rfl, h0]; simp [y0,E,manyE,zeroCell,J,s,M,h0]
    · by_cases hy2 : y=Sum.inl x2
      · subst y; simp only [J,s,M]; rw [h1]; simp [hy0,y0,E,manyE,zeroCell,J,s,M,h1,Ne.symm h12]
      · by_cases hy1 : y=Sum.inl x1
        · subst y; simp only [J,s,M]; rw [h2]; simp [hy0,hy2,y0,E,manyE,zeroCell,J,s,M,h2,h12]
        · simp [hy0,hy2,hy1,E,manyE,y0,pairTrace_zero_right]
  change partBell J s (effectCoord M E)=_
  unfold partBell
  simp only [LinearMap.sub_apply,LinearMap.sum_apply,readCoord_apply,effectCoord_norm,he,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hv := violation_many
  change pairTrace H0 E0+pairTrace H1 E1+pairTrace (1-P) (1-P)=6/5 at hv
  linarith

theorem solve_many (hfix : ∀ i, prev i≠i) (htwo : ∀ i, prev (prev i)≠i)
    (x0 x1 x2 : X) (h01 : x0≠x1) (h02 : x0≠x2) (h12 : x1≠x2)
    (hp1 : prev x1=x0) (hp2 : prev x2=x1) :
    let I := {fg : (X → Option A) × (ManyY prev a1 → Bool) // partScore (manyJ prev a1) (manyS prev a1) fg.1 fg.2=1}
    ∃ p : GenBehavior X (Option A) (ManyY prev a1) Bool,
      (∃ _ : Realization (U:=Option I × Fin 2) (V:=Option I × Fin 2) p, True) ∧
      ¬ LocalIndexed Finset.univ p ∧ ∀ y, LocalIndexed (Finset.univ.erase y) p := by
  classical
  dsimp only
  let J := manyJ prev a1
  let s := manyS prev a1
  let cell := cellOf prev (none : Option A) (some a1)
  let I := {fg : (X → Option A) × (ManyY prev a1 → Bool) // partScore J s fg.1 fg.2=1}
  letI : DecidableEq I := fun a b => Classical.propDecidable (a=b)
  let f : I → X → Option A := fun i => i.val.1
  let g : I → ManyY prev a1 → Bool := fun i => i.val.2
  have hzero : (none : Option A)≠some a1 := by simp
  have hc := concrete_cell_property prev none (some a1) hzero hfix htwo
  haveI : Nonempty X := ⟨x0⟩
  haveI : Nonempty (ManyY prev a1) := ⟨Sum.inl x0⟩
  haveI : Nonempty I := ⟨⟨(fun _ => none,partBase cell (fun _ => none)),partBase_saturates J s cell hc _⟩⟩
  let q := effectCoord (witnessAlice x0 x1 a1) (manyE prev a1 hfix x1 x2)
  let R := witnessRealization x0 x1 a1 (manyE prev a1 hfix x1 x2) (manyE_sym prev a1 hfix x1 x2) (manyE_proj prev a1 hfix x1 x2)
  have hv : ∀ F G, 0 ≤ partBell J s (detCoord F G) := by
    intro F G; rw [partBell_det]; linarith [partScore_le_one J s cell hc F G]
  have hL : ∀ i : I, partBell J s (detCoord (f i) (g i)) = 0 := by
    intro i; rw [partBell_det,i.property,sub_self]
  have hviol : partBell J s q < 0 := by
    rw [show partBell J s q=-(1/5) from manyBell_witness prev a1 hfix x0 x1 x2 h01 h02 h12 hp1 hp2]; norm_num
  have hs : ∀ y, ∃ c : I → ℝ,
      (∑ i, c i • eraseBlock y (detCoord (f i) (g i))) = eraseBlock y q := by
    intro y
    apply part_signed J s cell hc (concrete_fixed_nonempty prev none (some a1) hfix) _
      (concrete_lines prev none (some a1) hzero hfix htwo)
    intro a
    cases a with
    | none => exact ⟨some a1,by simp⟩
    | some a => exact ⟨none,by simp⟩
  obtain ⟨p,⟨Rp,_⟩,hn,hl⟩ :=
    solve_from_certificate (I:=I) f g q R (effectCoord_norm _ _) (partBell J s) hv hL hviol hs
  refine ⟨p,⟨?_,trivial⟩,hn,hl⟩
  first | exact Rp | exact realization_change_instances Rp
end ManyConcrete
end BellSharpnessDraft

namespace BellSharpnessDraft
open scoped BigOperators Matrix ComplexOrder Kronecker
section Relabel
variable {U V U' V' X A Y B X' A' Y' B' : Type*}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype U'] [DecidableEq U'] [Fintype V'] [DecidableEq V']
  [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

def relabMat {D D' : Type*} (e : D' ≃ D) (M : Matrix D D ℂ) : Matrix D' D' ℂ :=
  M.submatrix e e

theorem relabMat_mul {D D' : Type*} [Fintype D] [Fintype D']
    (e : D' ≃ D) (M N : Matrix D D ℂ) : relabMat e (M*N)=relabMat e M*relabMat e N := by
  ext i j
  simp only [relabMat,Matrix.submatrix_apply,Matrix.mul_apply]
  exact (Equiv.sum_comp e (fun k => M (e i) k*N k (e j))).symm

theorem relabMat_trace {D D' : Type*} [Fintype D] [Fintype D']
    (e : D' ≃ D) (M : Matrix D D ℂ) : (relabMat e M).trace=M.trace := by
  unfold relabMat Matrix.trace
  exact Equiv.sum_comp e (fun k => M k k)

theorem relabMat_one {D D' : Type*} [DecidableEq D] [DecidableEq D']
    (e : D' ≃ D) : relabMat e (1:Matrix D D ℂ)=1 := by
  ext i j; simp [relabMat,Matrix.one_apply]

theorem relabMat_kronecker (e : U' ≃ U) (f : V' ≃ V) (M : Matrix U U ℂ) (N : Matrix V V ℂ) :
    relabMat (e.prodCongr f) (M ⊗ₖ N)=relabMat e M ⊗ₖ relabMat f N := by
  ext i j; rfl

def relabelHilbert (p : A → B → X → Y → ℝ) (R : Realization (U:=U) (V:=V) p)
    (e : U' ≃ U) (f : V' ≃ V) : Realization (U:=U') (V:=V') p where
  rho := relabMat (e.prodCongr f) R.rho
  M := fun x a => relabMat e (R.M x a)
  N := fun y b => relabMat f (R.N y b)
  rho_pos := R.rho_pos.submatrix _
  rho_trace := (relabMat_trace _ _).trans R.rho_trace
  M_pos := fun x a => (R.M_pos x a).submatrix e
  N_pos := fun y b => (R.N_pos y b).submatrix f
  M_sum := by
    intro x
    rw [← relabMat_one e,← R.M_sum x]
    ext i j; simp [relabMat,Matrix.sum_apply]
  N_sum := by
    intro y
    rw [← relabMat_one f,← R.N_sum y]
    ext i j; simp [relabMat,Matrix.sum_apply]
  born := by
    intro a b x y
    rw [← relabMat_kronecker e f,← relabMat_mul,relabMat_trace]
    exact R.born a b x y

/-- Bob's two outcomes injected into any finite outcome type. -/
def paddedBehavior [DecidableEq B'] (p : A → Bool → X → Y → ℝ) (b0 b1 : B') : A → B' → X → Y → ℝ :=
  fun a b x y => if b=b0 then p a false x y else if b=b1 then p a true x y else 0

def padRealization [DecidableEq B'] (p : A → Bool → X → Y → ℝ)
    (R : Realization (U:=U) (V:=V) p) (b0 b1 : B') (hne : b0≠b1) :
    Realization (U:=U) (V:=V) (paddedBehavior p b0 b1) where
  rho := R.rho
  M := R.M
  N := fun y b => if b=b0 then R.N y false else if b=b1 then R.N y true else 0
  rho_pos := R.rho_pos
  rho_trace := R.rho_trace
  M_pos := R.M_pos
  N_pos := by intro y b; split_ifs <;> first | apply R.N_pos | exact Matrix.PosSemidef.zero
  M_sum := R.M_sum
  N_sum := by
    intro y
    have he : ∀ b : B', (if b=b0 then R.N y false else if b=b1 then R.N y true else 0)=
      (if b=b0 then R.N y false else 0)+(if b=b1 then R.N y true else 0) := by
      intro b; by_cases h0 : b=b0 <;> by_cases h1 : b=b1 <;> simp_all
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simpa [Fintype.sum_bool,add_comm] using R.N_sum y
  born := by
    intro a b x y
    by_cases h0 : b=b0 <;> by_cases h1 : b=b1 <;> simp_all [paddedBehavior,R.born]

def relabelInputs (p : A → B → X → Y → ℝ) (R : Realization (U:=U) (V:=V) p)
    (ex : X' ≃ X) (ea : A' ≃ A) (ey : Y' ≃ Y) (eb : B' ≃ B) :
    Realization (U:=U) (V:=V) (fun a b x y => p (ea a) (eb b) (ex x) (ey y)) where
  rho := R.rho
  M := fun x a => R.M (ex x) (ea a)
  N := fun y b => R.N (ey y) (eb b)
  rho_pos := R.rho_pos
  rho_trace := R.rho_trace
  M_pos := fun x a => R.M_pos _ _
  N_pos := fun y b => R.N_pos _ _
  M_sum := fun x => (Equiv.sum_comp ea (R.M (ex x))).trans (R.M_sum (ex x))
  N_sum := fun y => (Equiv.sum_comp eb (R.N (ey y))).trans (R.N_sum (ey y))
  born := fun a b x y => R.born _ _ _ _
end Relabel

section GenericLocality
variable {X A Y B : Type*} [Fintype X] [Fintype A] [Fintype Y] [Fintype B]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y] [DecidableEq B]

def GenLocal (S : Finset Y) (p : A → B → X → Y → ℝ) : Prop :=
  ∃ w : (X → A) → (S → B) → ℝ,
    (∀ f g, 0 ≤ w f g) ∧ (∑ f, ∑ g, w f g=1) ∧
    ∀ a b x (y : S), p a b x y.val=
      ∑ f, ∑ g, w f g*(if f x=a then 1 else 0)*(if g y=b then 1 else 0)

theorem genLocal_of_labels {I : Type*} [Fintype I]
    (S : Finset Y) (p : A → B → X → Y → ℝ)
    (f : I → X → A) (g : I → S → B) (w : I → ℝ)
    (hw : ∀ i, 0≤w i) (hn : ∑ i,w i=1)
    (hp : ∀ a b x (y : S), p a b x y.val =
      ∑ i,w i*(if f i x=a then 1 else 0)*(if g i y=b then 1 else 0)) : GenLocal S p := by
  classical
  let W : (X → A) → (S → B) → ℝ := fun F G => ∑ i, if f i=F ∧ g i=G then w i else 0
  have push : ∀ H : (X → A) → (S → B) → ℝ,
      (∑ F, ∑ G, W F G*H F G) = ∑ i, w i*H (f i) (g i) := by
    intro H
    simp only [W,Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ G, ∑ i, ∑ F, (if f i=F ∧ g i=G then w i else 0)*H F G := by
        apply Finset.sum_congr rfl
        intro G hG; rw [Finset.sum_comm]
      _ = ∑ i, ∑ G, ∑ F, (if f i=F ∧ g i=G then w i else 0)*H F G := by rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [ite_and,ite_mul,Finset.sum_ite_eq',eq_comm]
  refine ⟨W,?_,?_,?_⟩
  · intro F G
    exact Finset.sum_nonneg (fun i hi => by split_ifs <;> simp_all)
  · simpa using (push (fun _ _ => 1)).trans (by simpa using hn)
  · intro a b x y
    rw [hp]
    simpa [mul_assoc] using (push (fun F G => (if F x=a then 1 else 0)*(if G y=b then 1 else 0))).symm

variable {X' A' Y' B' : Type*} [Fintype X'] [Fintype A'] [Fintype Y'] [Fintype B']
  [DecidableEq X'] [DecidableEq A'] [DecidableEq Y'] [DecidableEq B']

/-- Transfer locality between setting/outcome relabelings, via pushforward. -/
theorem relabel_local (ex : X' ≃ X) (ea : A' ≃ A) (ey : Y' ≃ Y) (eb : B' ≃ B)
    (S : Finset Y) (T : Finset Y') (hST : ∀ y, y∈T → ey y∈S)
    (p : A → B → X → Y → ℝ) (hp : GenLocal S p) :
    GenLocal T (fun a b x y => p (ea a) (eb b) (ex x) (ey y)) := by
  classical
  obtain ⟨w,hw,hs,hrep⟩ := hp
  let I := (X → A) × (S → B)
  let F : I → X' → A' := fun i x => ea.symm (i.1 (ex x))
  let G : I → T → B' := fun i y => eb.symm (i.2 ⟨ey y.val,hST y.val y.property⟩)
  refine genLocal_of_labels T _ F G (fun i => w i.1 i.2) (fun i => hw _ _) (by rw [Fintype.sum_prod_type]; exact hs) ?_
  · intro a b x y
    rw [Fintype.sum_prod_type]
    have he := hrep (ea a) (eb b) (ex x) ⟨ey y.val,hST y.val y.property⟩
    simpa [F,G,Equiv.symm_apply_eq] using he

/-- Padding outcomes preserves locality on any subset. -/
theorem pad_local (S : Finset Y) (p : A → Bool → X → Y → ℝ) (hp : GenLocal S p)
    (b0 b1 : B') (hne : b0≠b1) : GenLocal S (paddedBehavior p b0 b1) := by
  classical
  obtain ⟨w,hw,hs,hrep⟩ := hp
  let I := (X → A) × (S → Bool)
  let G : I → S → B' := fun i y => if i.2 y then b1 else b0
  refine genLocal_of_labels S _ (fun i : I => i.1) G (fun i => w i.1 i.2) (fun i => hw _ _) (by rw [Fintype.sum_prod_type]; exact hs) ?_
  · intro a b x y
    rw [Fintype.sum_prod_type]
    by_cases h0 : b=b0
    · subst b
      rw [show paddedBehavior p b0 b1 a b0 x y.val=p a false x y.val from by simp [paddedBehavior]]
      rw [hrep]
      apply Finset.sum_congr rfl; intro f hf
      apply Finset.sum_congr rfl; intro g hg
      cases h : g y <;> simp [G,h,hne,Ne.symm hne]
    · by_cases h1 : b=b1
      · subst b
        rw [show paddedBehavior p b0 b1 a b1 x y.val=p a true x y.val from by simp [paddedBehavior,h0]]
        rw [hrep]
        apply Finset.sum_congr rfl; intro f hf
        apply Finset.sum_congr rfl; intro g hg
        cases h : g y <;> simp [G,h,hne,Ne.symm hne]
      · simp only [paddedBehavior,h0,h1,if_false]
        symm
        apply Finset.sum_eq_zero; intro f hf
        apply Finset.sum_eq_zero; intro g hg
        cases h : g y <;> simp [G,h,Ne.symm h0,Ne.symm h1]

/-- Conversely, a local padded distribution gives a local binary distribution
    by summing all outcomes other than b1 into the false outcome. -/
theorem unpad_local (S : Finset Y) (p : A → Bool → X → Y → ℝ)
    (b0 b1 : B') (hne : b0≠b1) (hp : GenLocal S (paddedBehavior p b0 b1)) : GenLocal S p := by
  classical
  obtain ⟨w,hw,hs,hrep⟩ := hp
  let I := (X → A) × (S → B')
  let G : I → S → Bool := fun i y => decide (i.2 y=b1)
  refine genLocal_of_labels S p (fun i : I => i.1) G (fun i => w i.1 i.2) (fun i => hw _ _) (by rw [Fintype.sum_prod_type]; exact hs) ?_
  · intro a b x y
    rw [Fintype.sum_prod_type]
    have he : (∑ c : B', if decide (c=b1)=b then paddedBehavior p b0 b1 a c x y.val else 0)=p a b x y.val := by
      have hterm : ∀ c : B', (if decide (c=b1)=b then paddedBehavior p b0 b1 a c x y.val else 0)=
          (if c=b0 then if b=false then p a false x y.val else 0 else 0)+
          (if c=b1 then if b=true then p a true x y.val else 0 else 0) := by
        intro c
        by_cases h0 : c=b0 <;> by_cases h1 : c=b1 <;> cases b <;> simp_all [paddedBehavior]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      cases b <;> simp
    rw [← he]
    simp_rw [hrep]
    have hd : ∀ c : B', (if decide (c=b1)=b then
        (∑ f : X → A, ∑ g : S → B', w f g*(if f x=a then (1:ℝ) else 0)*(if g y=c then 1 else 0)) else 0) =
        ∑ f : X → A, ∑ g : S → B', if decide (c=b1)=b then
          w f g*(if f x=a then (1:ℝ) else 0)*(if g y=c then 1 else 0) else 0 := by
      intro c
      by_cases h : decide (c=b1)=b <;> simp [h]
    simp_rw [hd]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro f hf
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro g hg
    calc
      _ = ∑ c : B', if c=g y then w f g*(if f x=a then (1:ℝ) else 0)*(if decide (c=b1)=b then 1 else 0) else 0 := by
        apply Finset.sum_congr rfl; intro c hc
        by_cases h : c=g y <;> by_cases hb : decide (c=b1)=b <;> simp [h,hb,eq_comm]
      _ = _ := by simp [G]
end GenericLocality
end BellSharpnessDraft

namespace BellSharpnessDraft
open scoped BigOperators Matrix ComplexOrder Kronecker
section FinalTransport
variable {X A Y U V : Type*} [Fintype X] [Fintype A] [Fintype Y] [Fintype U] [Fintype V]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y] [DecidableEq U] [DecidableEq V]
  [Nonempty U] [Nonempty V]

/-- All required padding, finite-index conversion and setting transport. -/
theorem transport_solution {nx na ny nb : ℕ}
    (ex : Fin nx ≃ X) (ea : Fin na ≃ Option A) (ey : Fin ny ≃ Y)
    (b0 b1 : Fin nb) (hne : b0≠b1)
    (p : GenBehavior X (Option A) Y Bool)
    (R : Realization (U:=U) (V:=V) p)
    (hn : ¬ LocalIndexed Finset.univ p) (hl : ∀ y, LocalIndexed (Finset.univ.erase y) p) :
    ∃ p' : Fin na → Fin nb → Fin nx → Fin ny → ℝ,
      (∃ (du dv : ℕ), 0<du ∧ 0<dv ∧ Nonempty (Realization (U:=Fin du) (V:=Fin dv) p')) ∧
      ¬ GenLocal Finset.univ p' ∧ ∀ y, GenLocal (Finset.univ.erase y) p' := by
  classical
  let p0 := paddedBehavior p b0 b1
  let p' := fun a b x y => p0 (ea a) b (ex x) (ey y)
  let R0 := padRealization p R b0 b1 hne
  let R1 := relabelInputs p0 R0 ex ea ey (Equiv.refl _)
  let eU := (Fintype.equivFin U).symm
  let eV := (Fintype.equivFin V).symm
  refine ⟨p',⟨Fintype.card U,Fintype.card V,Fintype.card_pos,Fintype.card_pos,⟨relabelHilbert p' R1 eU eV⟩⟩,?_,?_⟩
  · intro h
    have hp0 : GenLocal Finset.univ p0 := by
      have hh := relabel_local ex.symm ea.symm ey.symm (Equiv.refl (Fin nb))
        Finset.univ Finset.univ (fun _ _ => Finset.mem_univ _) p' h
      simpa [p'] using hh
    exact hn (unpad_local Finset.univ p b0 b1 hne hp0)
  · intro y
    have hh : GenLocal (Finset.univ.erase (ey y)) p0 := pad_local _ p (hl (ey y)) b0 b1 hne
    exact relabel_local ex ea ey (Equiv.refl (Fin nb)) _ _ (by
      intro z hz; simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hz ⊢
      exact fun he => hz (ey.injective he)) p0 hh
end FinalTransport

section RotateFacts
open Fin

theorem rotate_no_fixed (n : ℕ) : ∀ i : Fin (n+3), finRotate (n+3) i≠i := by
  intro i h
  have hh := congrArg Fin.val h
  rw [coe_finRotate] at hh
  split_ifs at hh with hi
  · have he := congrArg Fin.val hi
    simp at he
    omega
  · omega

theorem rotate_no_two (n : ℕ) : ∀ i : Fin (n+3), finRotate (n+3) (finRotate (n+3) i)≠i := by
  intro i h
  have hh := congrArg Fin.val h
  have hval (j : Fin (n+3)) : (finRotate (n+3) j).val=if j.val=n+2 then 0 else j.val+1 := by
    rw [coe_finRotate]
    have he : j = Fin.last (n+2) ↔ j.val=n+2 := by simp [Fin.ext_iff]
    by_cases hj : j.val=n+2 <;> simp [he,hj]
  rw [hval,hval] at hh
  split_ifs at hh <;> omega

theorem rotate_first (n : ℕ) : finRotate (n+3) (0:Fin (n+3))=1 := by
  apply Fin.ext
  rw [coe_finRotate]
  simp [Fin.ext_iff,Fin.val_one]

theorem rotate_second (n : ℕ) : finRotate (n+3) (1:Fin (n+3))=2 := by
  apply Fin.ext
  rw [coe_finRotate]
  simp [Fin.ext_iff,Fin.val_one,Fin.val_two, Nat.mod_eq_of_lt (show 2 < n+3 by omega)]
end RotateFacts
end BellSharpnessDraft

/- Verbatim mathematical target definitions from the statement proposal,
   with the candidate proof of main below. This is a scratch file, not a PR. -/
namespace OMA.Physics.sharp_quantum_bell_setting_bound
open scoped BigOperators ComplexOrder Matrix Kronecker
open BellSharpnessDraft

def settingBound (X A : ℕ) : ℕ := A ^ X - X * (A - 1)
abbrev Behavior (X A Y B : ℕ) := Fin A → Fin B → Fin X → Fin Y → ℝ

def IsDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

def IsPOVM {d O : ℕ} (E : Fin O → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ o, (E o).PosSemidef) ∧ ∑ o : Fin O, E o = 1

def IsQuantum {X A Y B : ℕ} (p : Behavior X A Y B) : Prop :=
  ∃ (dA dB : ℕ), 0 < dA ∧ 0 < dB ∧
    ∃ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Fin Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      IsDensityMatrix ρ ∧
      (∀ x, IsPOVM (M x)) ∧
      (∀ y, IsPOVM (N y)) ∧
      ∀ a b x y, (p a b x y : ℂ) = (ρ * (M x a ⊗ₖ N y b)).trace

def IsLocalOn {X A Y B : ℕ} (S : Finset (Fin Y)) (p : Behavior X A Y B) : Prop :=
  ∃ w : (Fin X → Fin A) → (S → Fin B) → ℝ,
    (∀ f g, 0 ≤ w f g) ∧
    (∑ f : Fin X → Fin A, ∑ g : S → Fin B, w f g = 1) ∧
    ∀ (a : Fin A) (b : Fin B) (x : Fin X) (y : S),
      p a b x y.1 =
        ∑ f : Fin X → Fin A, ∑ g : S → Fin B,
          w f g * (if f x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)

theorem realization_quantum {X A Y B : ℕ} (p : Behavior X A Y B)
    (h : ∃ du dv : ℕ, 0<du ∧ 0<dv ∧ Nonempty (Realization (U:=Fin du) (V:=Fin dv) p)) : IsQuantum p := by
  obtain ⟨du,dv,hu,hv,⟨R⟩⟩ := h
  exact ⟨du,dv,hu,hv,R.rho,R.M,R.N,⟨R.rho_pos,R.rho_trace⟩,
    fun x => ⟨R.M_pos x,R.M_sum x⟩,fun y => ⟨R.N_pos y,R.N_sum y⟩,R.born⟩

theorem two_count (n : ℕ) : Fintype.card (TwoY (Fin (n+1)))=settingBound 2 (n+2) := by
  simp only [TwoY,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,settingBound]
  have he : (n+2)^2 = (n+1)*(n+1)+1+2*(n+1) := by ring
  have hs : n+2-1=n+1 := by omega
  rw [hs,he]
  omega

theorem many_count (n m : ℕ) (a1 : Fin (m+1)) :
    Fintype.card (ManyY (finRotate (n+3)) a1)=settingBound (n+3) (m+2) := by
  have h := partition_card (finRotate (n+3)) (none : Option (Fin (m+1))) (some a1)
    (by simp) (rotate_no_fixed n) (rotate_no_two n)
  simpa [ManyY,Cell,Fintype.card_option,Fintype.card_fin,settingBound,Nat.add_assoc] using h

/-- Universal sharpness of the Bell locality setting bound. -/
theorem main :
    ∀ (X A B : ℕ), 2 ≤ X → 2 ≤ A → 2 ≤ B →
      ∃ p : Behavior X A (settingBound X A) B,
        IsQuantum p ∧
        ¬ IsLocalOn Finset.univ p ∧
        ∀ y₀ : Fin (settingBound X A), IsLocalOn (Finset.univ.erase y₀) p := by
  classical
  intro X A B hX hA hB
  obtain ⟨m,rfl⟩ : ∃ m, A=m+2 := ⟨A-2,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, B=k+2 := ⟨B-2,by omega⟩
  let a1 : Fin (m+1) := 0
  let ea : Fin (m+2) ≃ Option (Fin (m+1)) := finSuccEquiv (m+1)
  let b0 : Fin (k+2) := 0
  let b1 : Fin (k+2) := 1
  have hb : b0≠b1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [b0,b1,Fin.val_one] at hv
  by_cases hx : X=2
  · subst X
    let ey : Fin (settingBound 2 (m+2)) ≃ TwoY (Fin (m+1)) :=
      (finCongr (two_count m).symm).trans (Fintype.equivFin _).symm
    obtain ⟨p,⟨R,_⟩,hn,hl⟩ := solve_two a1
    obtain ⟨p',hQ,hN,hL⟩ := transport_solution (Equiv.refl (Fin 2)) ea ey b0 b1 hb p R hn hl
    exact ⟨p',realization_quantum p' hQ,hN,hL⟩
  · obtain ⟨n,rfl⟩ : ∃ n, X=n+3 := ⟨X-3,by omega⟩
    let prev := finRotate (n+3)
    let x0 : Fin (n+3) := 2
    let x1 : Fin (n+3) := 1
    let x2 : Fin (n+3) := 0
    have h01 : x0≠x1 := by
      intro h; have hv := congrArg Fin.val h; simp [x0,x1,Fin.val_two,Fin.val_one,Nat.mod_eq_of_lt (show 2 < n+3 by omega)] at hv
    have h02 : x0≠x2 := by
      intro h; have hv := congrArg Fin.val h; simp [x0,x2,Fin.val_two,Nat.mod_eq_of_lt (show 2 < n+3 by omega)] at hv
    have h12 : x1≠x2 := by
      intro h; have hv := congrArg Fin.val h; simp [x1,x2,Fin.val_one] at hv
    let ey : Fin (settingBound (n+3) (m+2)) ≃ ManyY prev a1 :=
      (finCongr (many_count n m a1).symm).trans (Fintype.equivFin _).symm
    obtain ⟨p,⟨R,_⟩,hn,hl⟩ := solve_many prev a1 (rotate_no_fixed n) (rotate_no_two n)
      x0 x1 x2 h01 h02 h12 (rotate_second n) (rotate_first n)
    obtain ⟨p',hQ,hN,hL⟩ := transport_solution (Equiv.refl (Fin (n+3))) ea ey b0 b1 hb p R hn hl
    exact ⟨p',realization_quantum p' hQ,hN,hL⟩
end OMA.Physics.sharp_quantum_bell_setting_bound

end

#print axioms BellSharpnessDraft.solve_two
#print axioms BellSharpnessDraft.solve_many
#print axioms OMA.Physics.sharp_quantum_bell_setting_bound.main
