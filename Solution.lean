module

public import JointSmoothness

/-! # Proofs of the advertised statements -/

open Finset Real Filter
open scoped Classical Topology ContDiff
noncomputable section
namespace JointSmoothness
@[expose] public section
variable {α β γ Ω ι V : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype Ω]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] {s k : ℕ}

/-- Each distinct named colour contributes one falling-factorial index.
No division is needed, including when there are too few objects. -/
theorem Results.colours  (k : ℕ) (t : Finset (Fin s)) :
    s^t.card * total k t=s^k * k.descFactorial t.card :=
  JointSmoothness.colours k t

/-- Lemma 3.2 for arbitrary real damping, including too few objects. -/
theorem Results.occupancy  (θ : ℝ) (hs : 0<s) (k : ℕ) :
    (∑ a : Fin k → Fin s,weight θ a)=(s:ℝ)^k*q θ s k :=
  JointSmoothness.occupancy θ hs k

/-- Lower bound for a full palette when all colours can be present. -/
theorem Results.occupancy_lower {θ : ℝ} (hs : 0<s) (hk : s≤k) (hθ : 0≤θ) :
    exp (-(s:ℝ))*θ^(k-s) ≤ q θ s k :=
  JointSmoothness.occupancy_lower hs hk hθ

/-- Making all colours active recovers the original marking rule. -/
theorem Results.thin_full  (θ : ℝ) (a : Fin k → Fin s) : thinned θ univ a=weight θ a :=
  JointSmoothness.thin_full θ a

/-- Exact sum when only a subset of active colours is marked. -/
theorem Results.subset_average  (θ : ℝ) {t u : Finset (Fin s)} (hu : u⊆t) (k : ℕ) :
    aggregate θ t u k=falling (s-(1-θ)*t.card) k u.card :=
  JointSmoothness.subset_average θ hu k

/-- The occupancy penalty with inactive colours, before division by the sample size. -/
theorem Results.thin_mean  (θ : ℝ) (hs : 0<s) (t : Finset (Fin s)) (k : ℕ) :
    (∑ a : Fin k → Fin s,thinned θ t a) =
      (s:ℝ)^k*penalty θ s t.card k :=
  JointSmoothness.thin_mean θ hs t k

/-- The unnormalized thinned weight lies between zero and one. -/
theorem Results.thin_range {θ : ℝ} (hθ : 0≤θ) (hθ' : θ≤1/2) (t : Finset (Fin s)) (a : Fin k → Fin s) :
    0 ≤ thinned θ t a ∧ thinned θ t a ≤ 1 :=
  JointSmoothness.thin_range hθ hθ' t a

/-- Restricting a single random map to disjoint summands gives independent
maps there. The ambient type can contain arbitrary unused objects. -/
theorem Results.separated {δ : Type} [DecidableEq α] [DecidableEq β] (e : α ⊕ β ⊕ γ ≃ δ)
    [Fintype δ] (hs : 0<s) (f : (α → Fin s) → ℝ) (g : (β → Fin s) → ℝ) :
    uniformMean (fun a : δ → Fin s => f (fun i => a (e (.inl i))) *
      g (fun i => a (e (.inr (.inl i))))) = uniformMean f*uniformMean g :=
  JointSmoothness.separated e hs f g

/-- The two-site law allows different numbers of prime factors on the
two sides, a common inactive palette and an arbitrary unused remainder. -/
theorem Results.paired {δ : Type} {l : ℕ} (θ : ℝ) (hs : 0<s) (t : Finset (Fin s))
    (e : Fin k ⊕ Fin l ⊕ γ ≃ δ) [Fintype δ] :
    uniformMean (fun a : δ → Fin s =>
      thinned θ t (fun i => a (e (.inl i))) *
      thinned θ t (fun j => a (e (.inr (.inl j))))) =
      penalty θ s t.card k * penalty θ s t.card l :=
  JointSmoothness.paired θ hs t e

/-- The uniform thinned average is exactly the penalty. -/
theorem Results.expected  (θ : ℝ) (hs : 0<s) (t : Finset (Fin s)) (k : ℕ) :
    uniformMean (fun a : Fin k → Fin s => thinned θ t a) = penalty θ s t.card k :=
  JointSmoothness.expected θ hs t k

/-- A single colouring on the union, with all other labels retained.
There is no independence assumption between two copies of the colouring. -/
theorem Results.two_sets  (θ : ℝ) (hs : 0<s) (t : Finset (Fin s))
    {X Y : Finset α} (h : Disjoint X Y) :
    uniformMean (fun a : α → Fin s => picked θ t X a*picked θ t Y a) =
      penalty θ s t.card X.card * penalty θ s t.card Y.card :=
  JointSmoothness.two_sets θ hs t h

/-- It suffices to exclude divisors of the total from the two blocks.
The pair itself need not be primitive. -/
theorem Results.reflected_disjoint  {p : α → ℕ} {u v : ℕ}
    (hp : ∀ i,¬p i ∣ u+v) : Disjoint (objects p u) (objects p v) :=
  JointSmoothness.reflected_disjoint hp

/-- Multiplication by a number avoiding the block preserves all occupied positions. -/
theorem Results.objects_scale  {p : α → ℕ} (hp : ∀ i,(p i).Prime) {d : ℕ}
    (hd : ∀ i, ¬p i∣d) (n : ℕ) : objects p (d*n)=objects p n :=
  JointSmoothness.objects_scale hp hd n

/-- The pair expectation factors for block primes avoiding the total. -/
theorem Results.reflected_mean  {p : α → ℕ} {u v : ℕ} (hp : ∀ i,¬p i ∣ u+v)
    (θ : ℝ) (hs : 0<s) (t : Finset (Fin s)) :
    uniformMean (fun a : α → Fin s => picked θ t (objects p u) a*picked θ t (objects p v) a) =
      penalty θ s t.card (objects p u).card * penalty θ s t.card (objects p v).card :=
  JointSmoothness.reflected_mean hp θ hs t

/-- The two-block identity extends (3.6) to inactive colours and
all reflected pairs, with no squarefree condition on the numbers.
Here the occupancy formula uses distinct objects. -/
theorem Results.blocks {z : ℕ} {p : α → ℕ} {q' : β → ℕ} {u v : ℕ}
    (hp : ∀ i,¬p i∣u+v) (hq : ∀ j,¬q' j∣u+v)
    (θ : ℝ) (hs : 0<s) (hz : 0<z) (t : Finset (Fin s)) (r : Finset (Fin z)) :
    uniformMean (fun a : (α → Fin s) × (β → Fin z) =>
      doubleWeight θ t p u v a.1 * doubleWeight θ r q' u v a.2) =
    doubleMean θ t p u v * doubleMean θ r q' u v :=
  JointSmoothness.blocks hp hq θ hs hz t r

/-- A product of two unnormalized weights is between zero and one. -/
theorem Results.block_range  {θ : ℝ} (hθ : 0≤θ) (hθ' : θ≤1/2)
    (p : α → ℕ) (u v : ℕ) (t : Finset (Fin s)) (a : α → Fin s) :
    0 ≤ doubleWeight θ t p u v a ∧ doubleWeight θ t p u v a ≤ 1 :=
  JointSmoothness.block_range hθ hθ' p u v t a

/-- Exact deweighting on retained points. Exceptional points are
charged with the actual mean discrepancy. -/
theorem Results.remove_average  [Nonempty Ω] (P : Finset ι)
    (f : ι → ℝ) (w : Ω → ι → ℝ) (r : ι → ℝ)
    {E M : ℝ} (hE : 0≤E) (bad : Finset Ω)
    (good : ∀ a, a∉bad → |∑ i∈P,w a i|≤E)
    (all : ∀ a, |∑ i∈P,w a i|≤M)
    (cost : ∀ i∈P,|f i-uniformMean (fun a => w a i)|≤r i) :
    |∑ i∈P,f i| ≤ E+bad.card/(Fintype.card Ω:ℝ)*M+∑ i∈P,r i :=
  JointSmoothness.remove_average P f w r hE bad good all cost

/-- A one-sided integral bound for a falling factorial, with no
logarithmic remainder even if all the objects are needed. -/
theorem Results.falling_log {m : ℕ} (h : m≤k) :
    (k:ℝ)*log k-(k-m:ℝ)*log (k-m:ℝ)-m ≤ log (k.descFactorial m) :=
  JointSmoothness.falling_log h

/-- The cancellation of all powers of the total palette size. -/
theorem Results.normalized  (hs : 0<s) (m k : ℕ) (H θ : ℝ) :
    (H/s)^m/penalty θ s m k=expense H (damping θ s m) m k :=
  JointSmoothness.normalized hs m k H θ

/-- Finite cost controlled by the limiting rate with no logarithmic error. -/
theorem Results.log_expense {m : ℕ} {H D : ℝ} (hH : 0<H) (hD : 0<D) (h : m<k) :
    log (expense H D m k) ≤ H * rate D (k/H) (m/H) :=
  JointSmoothness.log_expense hH hD h

/-- The optimum in Proposition 3.5 follows from the entropy inequality. -/
theorem Results.optimum {D : ℝ} (hD : 0<D) {z : ℝ} (hz : z<1) : 1-D ≤ rate D 1 z :=
  JointSmoothness.optimum hD hz

/-- Equality at the optimal full-palette ratio. -/
theorem Results.optimum_at {D : ℝ} (hD : 0<D) : rate D 1 (1-D)=1-D :=
  JointSmoothness.optimum_at hD

/-- The full-palette logarithmic exponent in Proposition 3.5. -/
theorem Results.full_exponent  : 2*(9/100+7/100)*rate (1/256) 1 (255/256)=51/160 :=
  JointSmoothness.full_exponent

/-- A quadratic stability bound with an explicit linear term. This
controls arbitrary moving bands without a uniform Stirling estimate. -/
theorem Results.stability {D : ℝ} {x z a : ℝ} (hx : 0<x) (hz : z<x) (ha : 0<a) (hD : 0<D) :
    rate D x z ≤ 1-a+(x-z)*log (a/D)+(x-z-a)^2/a :=
  JointSmoothness.stability hx hz ha hD

/-- Finite, quadratic excess at the stationary choice z=1-D.
The reciprocal cost in a square-root band is within a fixed factor. -/
theorem Results.stationary {m : ℕ} {H D : ℝ} (hH : 0<H) (hD : 0<D) (h : m<k) :
    log (expense H D m k) ≤ (1-D)*H+((k:ℝ)-m-D*H)^2/(D*H) :=
  JointSmoothness.stationary hH hD h

/-- The proposed exponent from a thinned palette, including both sites. -/
theorem Results.new_exponent  :
    2*(9/100+7/100)*rate (1-(1-1/256)/4) 1 (1/2)=limitCost :=
  JointSmoothness.new_exponent

/-- A rational enclosure obtained from the odd series for the logarithm. -/
theorem Results.cost_window  : 0.094917384 < limitCost ∧ limitCost < 0.094917385 :=
  JointSmoothness.cost_window

/-- A finite supply of slack for the lower mass requirement. -/
theorem Results.mass_window {m : ℕ} (hm : 8≤m) {H : ℝ} (h₁ : 2*m-3 ≤ H) (h₂ : H≤2*m+1) :
    1/2 + 1/(4*m-8:ℝ) ≤ H/(4*m-8:ℝ) ∧ H/(4*m-8:ℝ) ≤ 1 :=
  JointSmoothness.mass_window hm h₁ h₂

/-- Exact damping after rounding the total number of colours. -/
theorem Results.effective {m : ℕ} (hm : 8≤m) :
    damping (1/256) (4*m-8) m = 769/1024-(255/128)/(4*m-8:ℝ) :=
  JointSmoothness.effective hm

/-- Explicit effect of the palette rounding on the limit. -/
theorem Results.band_control {m : ℕ} {H : ℝ} (hb : band H m) :
    0<H ∧ m≤palette m ∧ 1/2≤thinD m ∧ H*|769/1024-thinD m|≤2 :=
  JointSmoothness.band_control hb

/-- Exact logarithmic penalty for one block of one summand, including
the rounding of both the active and total palette sizes. -/
theorem Results.thin_cost {m : ℕ} {H : ℝ} {v : ℝ} (hb : band H m) (hk : central H m k v) (hv : v≤1/2) :
    log (expense H (thinD m) m k) ≤ H*(25/8*limitCost+2*v)+4 :=
  JointSmoothness.thin_cost hb hk hv

/-- With at most four matched colours per unit of active mass in
the full palette, the two-site normalization pays less than one tenth
of a logarithmic power on sufficiently narrow bands. -/
theorem Results.four_cost {m : ℕ} {H : ℝ} {l n p r : ℕ} {G v L : ℝ} (hb : band H m) (hg : band G n)
    (hk : central H m k v) (hl : central H m l v)
    (hp : central G n p v) (hr : central G n r v)
    (ht : H+G≤4/25*L+1) (hv : v≤1/2) :
    pairPrice H m k l * pairPrice G n p r ≤
      exp ((limitCost+16/25*v)*L+20) :=
  JointSmoothness.four_cost hb hg hk hl hp hr ht hv

/-- Meeting the integer group constraints by rounding upwards. -/
theorem Results.admissible_palette {m : ℕ} {x : ℝ} (hx : 16≤x) (hm : m=⌈x/2⌉₊) :
    (x/2≤(m:ℝ) ∧ (m:ℝ)≤x) ∧ band (x+1/4) m :=
  JointSmoothness.admissible_palette hx hm

/-- A single deterministic tolerance fits any fixed strict gain. -/
theorem Results.margin  {β : ℝ} (h : limitCost<β) :
    ∃ v : ℝ,0<v ∧ v≤1/2 ∧ limitCost+16/25*v<β :=
  JointSmoothness.margin h

/-- Exact reindexing by the gcd and the reduced representative. -/
theorem Results.sum_divisor_layers  {A : Type*} [AddCommMonoid A] (N : ℕ)
    (W : ℕ → ℕ → ℕ → A) :
    (∑ n ∈ Finset.Ioo 0 N, W (n.gcd N) (N / n.gcd N) (n / n.gcd N)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T, W (N / T) T u :=
  JointSmoothness.sum_divisor_layers N W

/-- Exact reduction of arbitrary reflected functions to divisor layers. -/
theorem Results.reflected_sum_layers  {A : Type*} [AddCommMonoid A] (N : ℕ) (F : ℕ → ℕ → A) :
    (∑ n ∈ Finset.Ioo 0 N, F n (N - n)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T,
        F ((N / T) * u) ((N / T) * (T - u)) :=
  JointSmoothness.reflected_sum_layers N F

/-- The completely multiplicative reflected Liouville splice. -/
theorem Results.liouville_reflection_layers  (N : ℕ) :
    (∑ n ∈ Finset.Ioo 0 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (N - n)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T, ArithmeticFunction.liouville u * ArithmeticFunction.liouville (T - u) :=
  JointSmoothness.liouville_reflection_layers N

/-- Möbius reflection retains an exact coprimality mask on both factors. -/
theorem Results.moebius_reflection_layers  (N : ℕ) :
    (∑ n ∈ Finset.Ioo 0 N, ArithmeticFunction.moebius n * ArithmeticFunction.moebius (N - n)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T,
        if (N / T).Coprime (u * (T - u)) then
          ArithmeticFunction.moebius (N / T) ^ 2 * (ArithmeticFunction.moebius u * ArithmeticFunction.moebius (T - u)) else 0 :=
  JointSmoothness.moebius_reflection_layers N

/-- The mixed reflection retains the mask on the Möbius argument. -/
theorem Results.mixed_reflection_layers  (N : ℕ) :
    (∑ n ∈ Finset.Ioo 0 N, ArithmeticFunction.liouville n * ArithmeticFunction.moebius (N - n)) =
      ∑ T ∈ N.divisors, ∑ u ∈ primitiveResidues T,
        if (N / T).Coprime (T - u) then
          (ArithmeticFunction.liouville (N / T) * ArithmeticFunction.moebius (N / T)) * (ArithmeticFunction.liouville u * ArithmeticFunction.moebius (T - u)) else 0 :=
  JointSmoothness.mixed_reflection_layers N

/-- The affine sum is the ordinary reflected sum on a divisibility class. -/
theorem Results.affine_reflection_reduce  {a : ℕ} (ha : 0 < a) (N : ℕ) :
    (∑ n ∈ (Finset.Ioo 0 N).filter (fun n => a * n < N), ArithmeticFunction.liouville n * ArithmeticFunction.liouville (N - a * n)) =
      ArithmeticFunction.liouville a * ∑ m ∈ (Finset.Ioo 0 N).filter (fun m => a ∣ m), ArithmeticFunction.liouville m * ArithmeticFunction.liouville (N - m) :=
  JointSmoothness.affine_reflection_reduce ha N

/-- In the layer with common divisor `g`, the affine mask has modulus `a / gcd a g`. -/
theorem Results.affine_divisor_mask  {a : ℕ} (ha : 0 < a) (g u : ℕ) :
    a ∣ g * u ↔ a / a.gcd g ∣ u :=
  JointSmoothness.affine_divisor_mask ha g u

/-- The exact algebraic four-symbol identity, before applying any analytic estimates. -/
theorem Results.four_symbol_identity  (N : ℕ) (σ τ : ℤ) (hσ : σ = -1 ∨ σ = 1)
    (hτ : τ = -1 ∨ τ = 1) :
    4 * (((Finset.Ioo 0 N).filter (fun n => ArithmeticFunction.liouville n = σ ∧ ArithmeticFunction.liouville (N - n) = τ)).card : ℤ) =
      ((N - 1 : ℕ) : ℤ) + (σ + τ) * (∑ n ∈ Finset.Ioo 0 N, ArithmeticFunction.liouville n) +
        (σ * τ) * ∑ n ∈ Finset.Ioo 0 N, ArithmeticFunction.liouville n * ArithmeticFunction.liouville (N - n) :=
  JointSmoothness.four_symbol_identity N σ τ hσ hτ

/-- Number of admissible residues at one prime square. -/
theorem Results.square_count {p : ℕ} (N : ℕ) (hp : p.Prime) :
    resHits (p^2) (passes N p)=p^2-forbidden N p :=
  JointSmoothness.square_count N hp

/-- Exact density by the Chinese remainder theorem for every finite set of primes. -/
theorem Results.period_fraction {S : Finset ℕ} (N : ℕ) (h : ∀ p∈S,p.Prime) :
    (resHits (period S) (safe N S):ℝ)/period S = ∏ p∈S,factor N p :=
  JointSmoothness.period_fraction N h

/-- Relative tail bound for the reflected squarefree Euler product. -/
theorem Results.product_bounds {z : ℕ} (N : ℕ) (hz : 0<z) :
    density N z * (1-2/(z:ℝ)) ≤ singular N ∧ singular N ≤ density N z :=
  JointSmoothness.product_bounds N hz

/-- Absolute tail bound uniform in the total. -/
theorem Results.product_error {z : ℕ} (N : ℕ) (hz : 0<z) :
    |density N z - singular N| ≤ 2/(z:ℝ) :=
  JointSmoothness.product_error N hz

/-- A positive absolute lower bound valid even when no small prime square divides N. -/
theorem Results.product_positive  (N : ℕ) : 7/54 ≤ singular N ∧ singular N ≤ 1 :=
  JointSmoothness.product_positive N

/-- Convergence of finite prime products to the stated density. -/
theorem Results.product_limit  (N : ℕ) : Tendsto (density N) atTop (𝓝 (singular N)) :=
  JointSmoothness.product_limit N

/-- Total cost of discarding numbers with a large square divisor. -/
theorem Results.square_bound {z : ℕ} (hz : 0<z) (N : ℕ) : (#(squareTail N z):ℝ) ≤ N/(z:ℝ) :=
  JointSmoothness.square_bound hz N

/-- Difference between a periodic approximation and the true squarefree count. -/
theorem Results.excess {N z X : ℕ} (hx : X≤N) (hz : 2≤z) :
    |(resHits X (safe N z.primesLE):ℝ) - resHits X (pairFree N)| ≤ 2*N/(z:ℝ) :=
  JointSmoothness.excess hx hz

/-- Discrepancy for the actual squarefree test, uniformly in both endpoints and the total. -/
theorem Results.prefix_error {N z X : ℕ} (h : X≤N) (hz : 2≤z) :
    |(resHits X (pairFree N):ℝ)-X*singular N| ≤ (period z.primesLE:ℝ)+2+4*N/(z:ℝ) :=
  JointSmoothness.prefix_error h hz

/-- The same uniform prefix bound for the actual Möbius weights. -/
theorem Results.prefix_weight {N z X : ℕ} (h : X≤N) (hz : 2≤z) :
    |∑ n∈range X, ((ArithmeticFunction.moebius n:ℝ)^2*
        (ArithmeticFunction.moebius (N-n):ℝ)^2-singular N)| ≤ (period z.primesLE:ℝ)+2+4*N/(z:ℝ) :=
  JointSmoothness.prefix_weight h hz

/-- Explicit Lipschitz error for the left Riemann sum. -/
theorem Results.grid_integral {N : ℕ} {K : NNReal} {f : ℝ → ℝ} (hn : 0<N) (hf : LipschitzOnWith K f (Set.Icc 0 1)) :
    |(∫ t in (0:ℝ)..1, f t) - (∑ i∈range N, f (i/N))/N| ≤ (K:ℝ)/N :=
  JointSmoothness.grid_integral hn hf

/-- A discrepancy bound controls integration against a Lipschitz weight. -/
theorem Results.abel_weight {N : ℕ} {K : NNReal} {f : ℝ → ℝ} {D : ℝ} (hn : 0<N) (hf : LipschitzOnWith K f (Set.Icc 0 1)) (g : ℕ → ℝ)
    (h : ∀ x≤N, |∑ i∈range x,g i| ≤ D) :
    |∑ i∈range N, f (i/N)*g i| ≤ (|f 0|+2*K)*D :=
  JointSmoothness.abel_weight hn hf g h

/-- A bound uniform in the total, cutoff and Lipschitz test. -/
theorem Results.effective_squarefree {N z : ℕ} {K : NNReal} {f : ℝ → ℝ} (hn : 0<N) (hz : 2≤z) (hf : LipschitzOnWith K f (Set.Icc 0 1)) :
    |weightedError f N| ≤ ((|f 0|+2*K)*((period z.primesLE:ℝ)+2)+K)/N +
      (4*(|f 0|+2*K))/(z:ℝ) :=
  JointSmoothness.effective_squarefree hn hz hf

/-- Lemma 8.2 with the compact support and differentiability assumptions removed. -/
theorem Results.lipschitz_squarefree {K : NNReal} {f : ℝ → ℝ} (hf : LipschitzOnWith K f (Set.Icc 0 1)) :
    Tendsto (weightedError f) atTop (𝓝 0) :=
  JointSmoothness.lipschitz_squarefree hf

/-- Weighted squarefree density of two reflected summands, for every C¹ weight. -/
theorem Results.squarefree_total {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    Tendsto (weightedError f) atTop (𝓝 0) :=
  JointSmoothness.squarefree_total hf

/-- Multiplication of short-prime parts without a coprimality requirement. -/
theorem Results.small_mul {n m : ℕ} (hn : 0<n) (hm : 0<m) (B : ℝ) :
    small B (n*m) = small B n * small B m :=
  JointSmoothness.small_mul hn hm B

/-- All multiplicities are retained below the cutoff. -/
theorem Results.small_pow {p : ℕ} (hp : p.Prime) (k : ℕ) (B : ℝ) :
    small B (p^k) = if (p:ℝ)≤B then p^k else 1 :=
  JointSmoothness.small_pow hp k B

/-- A sufficiently small multiplier is wholly visible. -/
theorem Results.small_fixed {n : ℕ} {B : ℝ} (hn : 0<n) (hB : (n:ℝ) ≤ B) : small B n=n :=
  JointSmoothness.small_fixed hn hB

/-- The exceptional set can be specified just by the large primes dividing this integer. -/
theorem Results.local_correction {n : ℕ} {u : ℕ → ℤ} {B : ℝ} (hu : ordinary u) (hn : 0<n)
    (hg : ∀ p : ℕ,p.Prime → B < (p:ℝ) → p∣n → u p = -1 ∧ ¬p^2∣n) :
    u n = corrected u B n :=
  JointSmoothness.local_correction hu hn hg

/-- Local correction can fail only on a large square or a prime deviation. -/
theorem Results.error_cover {u : ℕ → ℤ} {B : ℝ} (hu : ordinary u) (hB : 0≤B) (N : ℕ) :
    errors u B N ⊆ strikes N (badPrimes u B N) id ∪ squareTail N ⌊B⌋₊ :=
  JointSmoothness.error_cover hu hB N

/-- Finite-range strengthening of Lemma 8.4. No bound on the prime powers or on the signs is needed. -/
theorem Results.error_budget {N : ℕ} {u : ℕ → ℤ} {B b C : ℝ} (hu : ordinary u) (hB : 1≤B) (hb : b≤1)
    (hc : ∑ p∈badPrimes u B N,(p:ℝ)^(-b) ≤ C) :
    (#(errors u B N):ℝ) ≤ N*(C*B^(b-1)+1/(⌊B⌋₊:ℝ)) :=
  JointSmoothness.error_budget hu hB hb hc

/-- The published bound with a real cutoff and the exception count on the open interval. -/
theorem Results.prime_budget {N : ℕ} {u : ℕ → ℤ} {B b C : ℝ} (hu : ordinary u) (hB : 1<B) (hb : b<1)
    (hc : ∑ p∈N.primesLE with u p ≠ -1,(p:ℝ)^(-b) ≤ C) :
    (#{n∈Ioo 0 N | u n ≠ corrected u B n}:ℝ) ≤ N*(C*B^(b-1)+1/(B-1)) :=
  JointSmoothness.prime_budget hu hB hb hc

/-- Interpolate the error of a multiple count between one and its entire main term. -/
theorem Results.rankin_floor {N m : ℕ} {t : ℝ} (hn : 0<N) (hm : 0<m) (ht : 0≤t) (ht' : t≤1) :
    |(↑(N/m:ℕ):ℝ)/N-1/(m:ℝ)| ≤ (m:ℝ)^t/m/(N:ℝ)^t :=
  JointSmoothness.rankin_floor hn hm ht ht'

/-- Simultaneous control of all squarefree divisors, including those larger than the sample. -/
theorem Results.rankin_sum {N : ℕ} {P : Finset ℕ} {a t : ℝ} (hn : 0<N) (hp : ∀ p∈P,p.Prime) (ha : 0≤a) (ht : 0≤t) (ht' : t≤1) :
    ∑ D∈P.powerset,a^#D * |(↑(N/modulus D:ℕ):ℝ)/N-1/(modulus D:ℝ)| ≤
      exp (a*tilted P t)/(N:ℝ)^t :=
  JointSmoothness.rankin_sum hn hp ha ht ht'

/-- Cost of tilting in terms of a harmonic mass. -/
theorem Results.tilted_le {P : Finset ℕ} {t C : ℝ} (hm : ∀ p∈P,t*log p≤C) (hp : ∀ p∈P,p.Prime) :
    tilted P t ≤ exp C * reciprocalMass P :=
  JointSmoothness.tilted_le hm hp

/-- Exact finite-difference expansion of every test. -/
theorem Results.recover_test  (F : Finset ℕ → ℝ) (D : Finset ℕ) :
    ∑ E∈D.powerset,difference F E = F D :=
  JointSmoothness.recover_test F D

/-- The exact empirical mean of any test on the visible set of prime divisors. -/
theorem Results.input_expansion {P : Finset ℕ} (F : Finset ℕ → ℝ) (N : ℕ) (hp : ∀ p∈P,p.Prime) :
    (∑ n∈Ioc 0 N,F (supportAt P n))/N =
      ∑ D∈P.powerset,difference F D*((↑(N/modulus D:ℕ):ℝ)/N) :=
  JointSmoothness.input_expansion F N hp

/-- Inclusion probability of any prescribed set in the product model. -/
theorem Results.bernoulli_moment {P D : Finset ℕ} (hd : D⊆P) :
    ∑ S∈P.powerset,(if D⊆S then bernoulli P S else 0)=1/(modulus D:ℝ) :=
  JointSmoothness.bernoulli_moment hd

/-- The same finite differences evaluate the independent expectation. -/
theorem Results.expected_expansion  (F : Finset ℕ → ℝ) (P : Finset ℕ) :
    ∑ S∈P.powerset,bernoulli P S * F S =
      ∑ D∈P.powerset,difference F D * (1/(modulus D:ℝ)) :=
  JointSmoothness.expected_expansion F P

/-- Any bounded test on all small prime indicators, with one error independent of the test.
The proof interpolates the floor remainder for every divisor, without truncating the sieve. -/
theorem Results.cube_bound {N : ℕ} {P : Finset ℕ} {t : ℝ} (hn : 0<N) (hp : ∀ p∈P,p.Prime) (ht : 0≤t) (ht' : t≤1)
    (F : Finset ℕ → ℝ) (hf : ∀ D⊆P, |F D|≤1) :
    |(∑ n∈Ioc 0 N,F (supportAt P n))/N - (∑ S∈P.powerset,bernoulli P S * F S)| ≤
      exp (2*tilted P t)/(N:ℝ)^t :=
  JointSmoothness.cube_bound hn hp ht ht' F hf

/-- Uniform total error with only a harmonic mass and largest-prime constraint. -/
theorem Results.cube_mass {N : ℕ} {P : Finset ℕ} {t : ℝ} (hn : 0<N) (hp : ∀ p∈P,p.Prime) (ht : 0≤t) (ht' : t≤1)
    (hm : ∀ p∈P,t*log p≤1) (F : Finset ℕ → ℝ) (hf : ∀ D⊆P, |F D|≤1) :
    |(∑ n∈Ioc 0 N,F (supportAt P n))/N - (∑ S∈P.powerset,bernoulli P S * F S)| ≤
      exp (2*exp 1*reciprocalMass P - t*log N) :=
  JointSmoothness.cube_mass hn hp ht ht' hm F hf

/-- The generating function in the independent model for arbitrary real marks. -/
theorem Results.generating  (P : Finset ℕ) (a : ℝ) :
    ∑ D∈P.powerset,bernoulli P D * a^#D = ∏ p∈P,(1+(a-1)/(p:ℝ)) :=
  JointSmoothness.generating P a

/-- Exponential tail estimate in either direction, based on the entire divisor cube. -/
theorem Results.count_tail {N : ℕ} {P : Finset ℕ} {a b t : ℝ} (hn : 0<N) (hp : ∀ p∈P,p.Prime) (ht : 0≤t) (ht' : t≤1)
    (hm : ∀ p∈P,t*log p≤1) (ha : 0<a) (E : ℕ → Prop)
    (he : ∀ k : ℕ,E k → b≤k*log a) :
    frequency N P E ≤ exp ((a-1)*reciprocalMass P-b) +
      exp (2*exp 1*reciprocalMass P-t*log N) :=
  JointSmoothness.count_tail hn hp ht ht' hm ha E he

/-- Rigorous numerical inequalities for both exponential tails. -/
theorem Results.tail_rates  :
    (0.0012009:ℝ) < 0.18*log (9/8)-0.02 ∧
    (0.00239:ℝ) < 0.07*(1/4-3/4*log (4/3)) :=
  JointSmoothness.tail_rates

/-- Upper tail for the union of the two prime blocks. -/
theorem Results.upper_count {N : ℕ} {P : Finset ℕ} {t : ℝ} {L : ℝ} (hl : 0≤L) (hn : 0<N) (hp : ∀ p∈P,p.Prime)
    (ht : 0≤t) (ht' : t≤1) (hm : ∀ p∈P,t*log p≤1)
    (hv : reciprocalMass P ≤ 0.16*L+1) :
    frequency N P (fun k => 0.18*L<(k:ℝ)) ≤ exp (1/8-0.0012009*L)+
      exp (2*exp 1*reciprocalMass P-t*log N) :=
  JointSmoothness.upper_count hl hn hp ht ht' hm hv

/-- Lower tail for either block with the same numerical exponent. -/
theorem Results.lower_count {N : ℕ} {P : Finset ℕ} {t : ℝ} {L w : ℝ} (hl : 0≤L) (hw : 0.07≤w) (hn : 0<N)
    (hp : ∀ p∈P,p.Prime) (ht : 0≤t) (ht' : t≤1) (hm : ∀ p∈P,t*log p≤1)
    (hv : w*L-1≤reciprocalMass P) :
    frequency N P (fun k => (k:ℝ)<3/4*w*L) ≤ exp (1/4-0.00239*L)+
      exp (2*exp 1*reciprocalMass P-t*log N) :=
  JointSmoothness.lower_count hl hw hn hp ht ht' hm hv

/-- Source decomposition of twice a state indicator minus its constant term. -/
theorem Results.source_decomposition  (i σ x a : Bool) (r : ℝ) :
    2*state i σ x a - chance i r = ∑ l,leftCoeff i σ l * source r x a l :=
  JointSmoothness.source_decomposition i σ x a r

/-- Terminal decomposition of twice a state indicator. -/
theorem Results.target_decomposition  (j τ y b : Bool) :
    2*state j τ y b = ∑ l,rightCoeff j τ l * target y b l :=
  JointSmoothness.target_decomposition j τ y b

/-- Error from the three centred tests on a single site. -/
theorem Results.one_site {U : Finset ι} {x a : ι → Bool} {w : ι → ℝ} {r E : ℝ} (i σ : Bool)
    (h : ∀ l, |∑ n∈U,w n*source r (x n) (a n) l|≤E) :
    |2*(∑ n∈U,w n*state i σ (x n) (a n)) - chance i r*(∑ n∈U,w n)| ≤ 3*E :=
  JointSmoothness.one_site i σ h

/-- A finite version of Lemma 8.1, allowing different smoothness densities at the two sites. -/
theorem Results.sixteen {U : Finset ι} {x a y b : ι → Bool} {w : ι → ℝ} {r u E : ℝ} (h : moments U w x a y b r u E) (hr : r∈Set.Icc (0:ℝ) 1)
    (i σ j τ : Bool) :
    |(∑ n∈U,w n * state i σ (x n) (a n) * state j τ (y n) (b n)) -
      chance i r * chance j u / 4 * (∑ n∈U,w n)| ≤ 15/4*E :=
  JointSmoothness.sixteen h hr i σ j τ

/-- Uniform convergence for the whole finite law, with arbitrary changing real weights
and two moving target parameters. -/
theorem Results.masked_limit  {U : ℕ → Finset ι} {w : ℕ → ι → ℝ}
    {x a y b : ℕ → ι → Bool} {r u E : ℕ → ℝ}
    (h : ∀ᶠ N in atTop,moments (U N) (w N) (x N) (a N) (y N) (b N) (r N) (u N) (E N))
    (hr : ∀ᶠ N in atTop, r N∈Set.Icc (0:ℝ) 1) (he : Tendsto E atTop (𝓝 0))
    (i σ j τ : ℕ → Bool) :
    Tendsto (fun N => (∑ n∈U N,w N n * state (i N) (σ N) (x N n) (a N n) *
      state (j N) (τ N) (y N n) (b N n)) - chance (i N) (r N) * chance (j N) (u N) / 4 *
        (∑ n∈U N,w N n)) atTop (𝓝 0) :=
  JointSmoothness.masked_limit h hr he i σ j τ

/-- A finite collection of lower tests with area loss at most four mesh widths. -/
theorem Results.finite_tests {K : ℕ} (hk : 0<K) :
    ∃ g : (Fin (K+1) × Fin (K+1)) → ℝ → ℝ,
      (∀ j,interiorTest (g j)) ∧
      ∀ a b I,between a b I → ∃ j,0≤g j ∧ g j ≤ I.indicator 1 ∧
        b-a-4/(K:ℝ) ≤ area (g j) ∧ area (g j)≤b-a :=
  JointSmoothness.finite_tests hk

/-- Endpoint-inclusive grid bound for an arbitrary interval. -/
theorem Results.discrete_upper {N : ℕ} {a b : ℝ} {I : Set ℝ} (hn : 0<N) (hi : between a b I) :
    discrete N (I.indicator 1) ≤ b-a+1/(N:ℝ) :=
  JointSmoothness.discrete_upper hn hi

/-- Convergence for compactly supported smooth interior weights. -/
theorem Results.discrete_limit {f : ℝ → ℝ} (hf : interiorTest f) :
    Tendsto (fun N => discrete N f) atTop (𝓝 (area f)) :=
  JointSmoothness.discrete_limit hf

/-- Error of replacing one interval by a smooth minorant. -/
theorem Results.sample_error {N : ℕ} {a b δ ε C : ℝ} {f : ℝ → ℝ} {I : Set ℝ} {h : ℕ → V} {v : V} (hn : 0<N) (hi : between a b I)
    (hh : ∀ n∈Ioo 0 N, ‖h n‖≤C) (hv : ‖v‖≤C) (hf : f≤I.indicator 1)
    (h₁ : b-a-δ≤area f) (h₂ : area f≤b-a) (h₃ : area f-ε≤discrete N f)
    (h₄ : dist (sample N h f) (area f • v) ≤ ε) :
    dist (sample N h (I.indicator 1)) ((b-a) • v) ≤ ε+(2*δ+ε+1/(N:ℝ))*C :=
  JointSmoothness.sample_error hn hi hh hv hf h₁ h₂ h₃ h₄

/-- A fixed collection of at most (K+1)² tests gives an eventual absolute tolerance. -/
theorem Results.interval_mesh {K : ℕ} {C : ℝ} {h : ℕ → ι → ℕ → V} {v : ℕ → ι → V}
    (hh : ∀ᶠ N in atTop,∀ j, (∀ n∈Ioo 0 N, ‖h N j n‖ ≤ C) ∧ ‖v N j‖ ≤ C)
    (hs : smoothArrays h v) (hk : 0<K) :
    ∀ᶠ N in atTop,∀ j a b I,between a b I →
      dist (sample N (h N j) (I.indicator 1)) ((b-a) • v N j) ≤ (1+10*C)/K :=
  JointSmoothness.interval_mesh hh hs hk

/-- Lemma 4.3 for real normed vector spaces, in particular complex arrays. The bound is
eventual, the parameters are arbitrary, and the error is simultaneous over all intervals. -/
theorem Results.intervals {C : ℝ} {h : ℕ → ι → ℕ → V} {v : ℕ → ι → V}
    (hh : ∀ᶠ N in atTop,∀ j, (∀ n∈Ioo 0 N, ‖h N j n‖ ≤ C) ∧ ‖v N j‖ ≤ C)
    (hs : smoothArrays h v) : intervalArrays h v :=
  JointSmoothness.intervals hh hs

/-- Complete multiplicativity of the example of Section 9. -/
theorem Results.unit_product  (n m : ℕ) : unitSign (n*m)=unitSign n*unitSign m :=
  JointSmoothness.unit_product n m

/-- Adding a trailing ternary digit contributes one exactly when that digit is one. -/
theorem Results.digits  (n : ℕ) :
    ones (3*n)=ones n ∧ ones (3*n+1)=ones n+1 ∧ ones (3*n+2)=ones n :=
  JointSmoothness.digits n

/-- Nonnegative partial sums bounded by the number of ternary digits. -/
theorem Results.digit_bound {n m : ℕ} (h : n<3^m) : 0≤ones n ∧ ones n≤m :=
  JointSmoothness.digit_bound h

/-- The unit signs of a pair with sum a power of three are exactly opposite. -/
theorem Results.opposite {n m : ℕ} (hn : 0<n) (h : n<3^m) :
    unitSign n * unitSign (3^m-n)= -1 :=
  JointSmoothness.opposite hn h

/-- Exact identity for every integer sequence, including nonzero endpoints. -/
theorem Results.cesaro_identity  (f : ℕ → ℤ) (x : ℕ) :
    cesaro f (x+1)=convolution (initialSum f) (initialSum f) x :=
  JointSmoothness.cesaro_identity f x

/-- The exact negative convolution at each power of three. -/
theorem Results.power_reflection  (m : ℕ) :
    convolution unitSign unitSign (3^m) = 1-(3:ℤ)^m :=
  JointSmoothness.power_reflection m

/-- Upper bound for the linearly weighted convolution in terms of the digit count. -/
theorem Results.cesaro_bound {n m : ℕ} (h : n<3^m) :
    0≤cesaro unitSign (n+1) ∧ cesaro unitSign (n+1) ≤ (n+1:ℤ)*m^2 :=
  JointSmoothness.cesaro_bound h

/-- Ternary complementation preserves the count of ones. -/
theorem Results.complement {n m : ℕ} (h : n<3^m) : ones (3^m-1-n)=ones n :=
  JointSmoothness.complement h

/-- First digit moment on a complete ternary interval. -/
theorem Results.first_digit_moment  (m : ℕ) :
    3*(∑ n∈range (3^m),ones n) = (3:ℤ)^m*m :=
  JointSmoothness.first_digit_moment m

/-- Exact second moment on a complete ternary interval. -/
theorem Results.second_digit_moment  (m : ℕ) :
    9*(∑ n∈range (3^m),ones n^2) = (3:ℤ)^m*m*(m+2) :=
  JointSmoothness.second_digit_moment m

/-- The upper order in Section 9 is attained. This is the exact integer Cesàro sum. -/
theorem Results.sharp_cesaro  (m : ℕ) :
    9*cesaro unitSign (3^m) = (3:ℤ)^m*m*(m+2) :=
  JointSmoothness.sharp_cesaro m

end
end JointSmoothness
end
