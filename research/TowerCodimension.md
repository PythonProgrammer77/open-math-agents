# Eventual Tor independence in bounded codimension

For [MathOverflow 243113, question 2](https://mathoverflow.net/questions/243113) and H1 of [reduction R3](https://github.com/lefttosolve2/open-math-agents/pull/380630). By Codex for @PythonProgrammer77.

Let $R=\varprojlim R_i$ be a countable tower of Noetherian regular local rings with surjective transition maps. The individual rings can be incomplete. Fix finite modules $M_i$ over the respective stages with $M_{i+1}\otimes R_i\cong M_i$. No bound on the numbers of relations is required. Examples include evaluations of an arbitrary finitely presented module over the limit, and quotients of a fixed finite free module by the images of an arbitrary submodule over the limit.

**Theorem.** Fix a natural number $h$. On a tail, for *every* $j\ge i$ in that tail and *every* prime $p$ of $R_i$ of height at most $h$,
$$
\operatorname{Tor}^{R_j}_s(M_j,R_i)_p=0\qquad(s>0).
$$
In fact one may use the same tail for every $p$ such that the projective dimension of $(M_i)_p$ is at most $h$, counting the zero module as allowed. At the inverse image of each such $p$ the kernel parameters are a regular sequence on the localized $M_j$ if that module is nonzero. A minimal free resolution there specializes to a minimal free resolution at $p$.

In particular, for any fixed finite matrix over the inverse limit, the projections of the kernels at $j$ generate the entire kernel at $i$ after localizing at any such $p$, taking $M$ to be the cokernel. For a finite row $(b,-a_1,\ldots,-a_n)$ we get the same conclusion for the projections of $(a_1,\ldots,a_n):b$. The tail is uniform over all the indicated primes, all upper stages, and all solutions.

## Proof

Refine the tower so the nontrivial transitions have the form $B\to A=B/(t)$ for a regular parameter $t$, extending the modules by base change. Indeed lift a basis of the cotangent space of the target and extend by kernel elements to a regular system of parameters in the source. The quotient by the extra parameters is a regular local domain of the same dimension as the target and hence maps isomorphically to it. Isomorphisms cause no problem. We use the dimension formula for regular local rings, in particular the height of the inverse image of a prime increases by one under a single cut.

For a finite module $M$ over a Noetherian regular local ring $B$ put
$$
c_r(M)=\sum_{\operatorname{ht} P=r}\operatorname{length}_{B_P}
  H^0_{PB_P}(M_P).
$$
Here $H^0$ denotes elements killed by a power of the maximal ideal. Only associated primes contribute, so these are nonnegative integers. Write $D_rM$ for the largest submodule supported in heights at least $r$. At each prime of height $r$ this localizes to exactly the finite length submodule just used. For instance this follows by primary decomposition, or by clearing denominators on a finite set of generators of a power of the prime.

We prove by induction on $r$ that eventually every single transition has $t$ injective on $M$ after localization at the inverse image of each prime of $A$ of height at most $r$. Write $M$ for the upper module and $M_0=M/tM$ for the lower one. By induction discard an initial segment so that $T=H^0_{(t)}(M)$ is supported in heights at least $r+1$ in $B$. This is automatic at $r=0$, since $t$ is nonzero in a domain. Thus $T/tT$ is supported in heights at least $r$ in $A$. Put $L=M/T$. Multiplication by $t$ on $L$ is injective, giving
$$
0\longrightarrow T/tT\longrightarrow M_0\longrightarrow L/tL\longrightarrow 0 .
$$
At primes of height $r$ the left term has finite length. Consequently
$$
c_r(M_0)=c_r(T/tT)+c_r(L/tL).
$$
Indeed every lift of a finite length element in the right term is killed by a further power of the local maximal ideal.

Now $N=D_rL$ satisfies $N\cap tL=tN$, since $L/N$ has no $t$-torsion. To see this, if $tx\in N$ then $x$ vanishes in heights below $r$ by injectivity of $t$. Also $N/tN$ is supported in heights at least $r$ over $A$ because $t$ misses the minimal primes of $N$. Hence
$$
c_r(L/tL)\ \ge\ c_r(N/tN)\ \ge\ c_r(L)=c_r(M).
$$
For the second inequality, at a prime of $B$ of height $r+1$ containing $t$ compute the length of $N/tN$ there. It is the sum, over the enclosed height $r$ primes $P$ supporting $N$, of the length of $N_P$ times the local length of $B/(P,t)$ at the given prime. One proof takes a prime filtration after localization and uses additivity of the difference between the lengths of the cokernel and kernel of multiplication by $t$. Factors supported at the closed point contribute zero. The kernel on $N$ itself is zero. Every contributing $P$ has at least one specialization of height $r+1$ over $t$ by the principal ideal theorem and catenarity. The last equality holds because $T$ vanishes in heights at most $r$.

Going up the tower $c_r$ is thus eventually nonincreasing. After it stabilizes $c_r(T/tT)=0$ at each transition. As $T/tT$ is supported in heights at least $r$, Nakayama gives the desired vanishing of $T$ over primes of height at most $r$ downstairs. This finishes the induction.

## Long projections

There is a subtlety here. Under repeated inverse images a prime of small height can acquire arbitrarily large height. To handle it, take the tail just obtained for $r=h$. We claim that any prime $p$ of the lower ring $A$ where $(M_0)_p$ has projective dimension at most $h$ also has $T$ zero at its inverse image. Otherwise the injection $T/tT\hookrightarrow M_0$ and Nakayama give an associated prime of $M_0$ contained in $p$ of height greater than $h$. Localizing again at that prime gives depth zero and thus projective dimension greater than $h$ by Auslander–Buchsbaum. This is impossible.

At the inverse image, reduction modulo $t$ now preserves the minimal free resolution, since $t$ acts injectively and the reduction is local. If the lower localization vanishes, the upper one does too by Nakayama. Thus the same projective dimension bound holds at the next prime, and we may iterate. All primes of height at most $h$ have the required bound by regularity. This proves the theorem. The assertion on matrices follows by tensoring a free resolution starting with the given presentation, and the colon assertion by projecting the initial coordinate of a relation.

## What the theorem gives toward H1

For fixed $i$ on this tail let $K_i$ denote the kernel at $i$ of the given matrix. The locus $Z_i$ where the cokernel has projective dimension greater than $h$ is closed by the local freeness criterion for a syzygy. It has codimension greater than $h$. The support of every $K_i/\operatorname{im}(K_j)$ with $j\ge i$ is contained in $Z_i$. Thus if $p$ has height at most $h$, there is a **single** $u_i\notin p$ such that for each $j\ge i$ some power $u_i^{e(i,j)}$ carries the entire kernel at $i$ into the image from $j$. Choose any element outside $p$ vanishing on $Z_i$, and use finite generation.

The argument allows the exponent to depend on the upper stage. In [the recursive example](TowerCounterexample.md), on a fixed early stage the obstruction involves unbounded powers of $t$. Even if one controls the powers for every fixed pair of stages, compatibility to infinity still needs proof. H1 asks for an element of the inverse limit outside the specified prime and an actual compatible lift after scaling.

## Detecting a given finite-height prime by a single path

Here is a further application, using the complete tower argument in [TowerCuts](TowerCuts.md) and the prime lifting construction in [R3](https://github.com/lefttosolve2/open-math-agents/pull/380630). It does not require H1.

**Proposition.** Let $Q$ be a prime of height $h<\infty$ in $R$. There exist primes $q_i$ of $R_i$ on a tail with the following properties.

* Their heights are at most $h$.
* The image of $q_{i+1}$ is contained in $q_i$.
* An element of $R$ belongs to $Q$ exactly when its images belong to every $q_i$ of that tail. Thus each element outside $Q$ avoids all sufficiently late $q_i$.

In particular every prime of finite height is closed for the inverse limit topology, including for incomplete stages.

**Proof.** Write $S_i$ for the completion of $R_i$ and $S$ for the limit of the completions. We first explain precisely the input from the other arguments. There is a proper ideal $J$ in $S$ cut by a regular sequence of length $r\le h$, and a minimal prime $P$ over $J$ contracting to $Q$. Indeed in Relations.liftExact of R3, take the construction only up to $h+1$ cuts. Throughout, every prime containing the contraction of the saturation of the current ideal has height at least the number of cuts, and $Q$ contains this contraction. Thus before the last cut there must be a chosen minimal prime of the current ideal contracting exactly to $Q$. This is the witness produced in the prime avoidance step. The contraction input is Relations.contractAt. It uses the product lifting argument and flat local maps at the finite stages. The requisite cover and denominator facts for the complete tower follow from TowerCuts, or for the denominator from [TowerDenominator](TowerDenominator.lean) and regularity upstairs. This use of the lifting construction is independent of solving the colon problem.

There are only finitely many minimal primes of $J$. For example the injection into a finite product of Artinian rings in TowerCuts gives a finite list of minimal primes with intersection the radical, which suffices by primality. For the empty cut use the domain itself. Choose $d$ outside $P$ belonging to all the other minimal primes of $J$. For each $x\in P$ we have $dx\in\sqrt J$.

On a tail the ideals $J_i$ of $S_i$ are complete intersections of codimension $r$. Here are details on the specialization being used. In the coordinate argument of TowerCuts each prepared determinant retains its distinguished order at every sufficiently late stage, since it is detected after setting the remaining variables to zero. At each step the basis of the finite free cokernel stays a basis by tensoring its polynomial presentation modulo the distinguished polynomial. The last nonzero determinant remains nonzero on a tail, so its square presentation stays injective there. All changes of generators are elementary operations on the list of equations. In the ramified case the prepended equation is a regular parameter at every stage, so the codimension in the quotient drops by one. This proves the assertion, with the empty list immediate. Also $J$ is closed by solvability of finite systems over the complete stages, as in [TowerMembership](TowerMembership.lean).

Apply the calculation of $c_r$ to these complete intersections. We can work again with one parameter per step, since intermediate quotients between two regular cuts of the same expected codimension have that codimension too, by the principal ideal theorem. Each of the rings $S_i/J_i$ is Cohen–Macaulay and all its associated primes have height $r$ in $S_i$. In a single step, every upper minimal prime specializes to at least one lower minimal prime, and every lower minimal prime occurs this way. The latter assertion follows by choosing an upper minimal prime under its inverse image and using the height calculation. In fact the kernel parameter is regular on the upper quotient by the expected codimension. In the length formula in the proof above there is now equality before summing over the specializations, with each specialization contributing its positive intersection length times the upper generic length.

The nonnegative integers $c_r$ thus eventually stabilize. At that point each upper minimal prime specializes to exactly one lower minimal prime with intersection length one. The number of minimal primes is now nondecreasing going up and bounded by $c_r$, so after further truncation the maps on these finite sets are bijections. Returning to the original tower, the minimal primes on the tail constitute a finite list of paths. Each path gives a prime $L$ of $S$ by requiring membership along the whole path. Indeed nonmembership persists upwards, giving the prime property.

The intersection of these path primes equals $\sqrt J$. If $y$ belongs to all of them then at each stage the common bound $c_r$ on all generic lengths gives $y_i^{c_r}\in J_i$ after localization at every minimal prime over $J_i$. There are no embedded primes, so this membership holds before localization. Closedness gives $y^{c_r}\in J$. The converse is immediate.

Some path prime must equal $P$, by minimality and the finite intersection just proved. Equivalently one can single out such a path using $d$. Its stage primes then avoid $d_i$ on a tail and contain the images of every member of $P$, since $dx\in\sqrt J$ for $x\in P$. Contract its primes to $R_i$. Heights cannot increase by flat going down. The path is still compatible by naturality of completion, and the prime detected on $R$ is exactly $Q$, as asserted.

## Consequence for actual compatible solutions with local denominators

For any fixed matrix take the tail from the theorem for this value of $h$, and the path from the proposition. Fix $i$ on their common tail. For $j\ge i$ let $B_j$ be the localization of $R_j$ at the inverse image of $q_i$. These rings form a surjective tower of local rings. Every solution of the homogeneous equation over $B_i$ lifts to a **compatible** solution over the entire tower of the $B_j$. Indeed projective dimension stays bounded by $h$ along these inverse images, so the kernel maps for every adjacent pair are surjective. The same holds for colons by including witnesses as additional coordinates.

All these denominators come from elements outside $Q$, since an element whose image at $i$ avoids $q_i$ cannot be in $Q$. The theorem allows them to vary with $j$. Passing from this localized inverse limit to a solution in the original inverse limit with one common multiplier is the remaining issue. Localization need not commute with inverse limits.

## A dichotomy and a case of the original question

For every tower of finite modules as above, either the projective dimensions tend to infinity, or there is a tail on which **all** the minimal resolutions specialize exactly, with constant Betti numbers and constant projective dimension. Indeed if infinitely many stages have projective dimension bounded by a fixed $h$, take one such stage after the threshold in the theorem and use its maximal ideal. Every higher stage then has the same projective dimension. The zero module case follows from Nakayama.

Consequently H1 holds with multiplier $1$ for any row whose cyclic cokernels have bounded projective dimension on an infinite subsequence. The theorem gives surjectivity of every successive kernel map on a tail. For any prescribed relation far enough out, lift it successively, and use ordinary projection below it. For a colon, include a witness to membership to obtain such a relation, and take the first coordinate of the resulting thread. The unscaled counterexample therefore forces projective dimensions tending to infinity.

Here is also a sufficient condition involving only projections of primes, without making a hypothesis on all the rows. For a finite-height prime $Q$ of $R$, suppose that for **each** prime $H\subseteq Q$, the cyclic modules $R_i/H_i$ have projective dimensions bounded on some infinite subsequence, where $H_i$ denotes the image of $H$ under the surjection to $R_i$. The bounds and subsequences can depend on $H$. Then $R_Q$ is Noetherian regular.

To see this, every such $H$ has finite height and is closed by the path proposition. On a tail the cyclic quotients admit compatible finite free resolutions of the same shape. Start with the given quotient maps and choose minimal generators of the first kernel at the first stage. Base change of the kernel to the lower stage gives the lower kernel since all positive Tor groups of the cyclic module vanish for each transition. Thus the generators can be lifted successively, and each lifted list is minimal by Nakayama and equality of residue fields. The same argument applies to each successive kernel by dimension shifting. After the common projective dimension the construction stops. Taking limits gives an exact finite free resolution of $R/H$. In detail, the maps on the kernels just constructed are surjective, so compatible elements in the images lift to compatible elements in the sources by adjusting each new lift by a lifted kernel element. This also gives surjectivity onto the limit of the cyclic modules, with kernel $H$ by closedness.

In particular all the primes contained in $Q$ are finitely generated. By prime correspondence and Cohen's criterion $R_Q$ is Noetherian. The resolution for $H=Q$ localizes to a finite free resolution of the residue field, giving regularity by the Auslander–Buchsbaum–Serre criterion. The dimension assertion is the definition of the height of $Q$.

This leaves a precise necessary feature of any negative example to the original question. There must be a prime $H$ of finite height for which the projective dimensions of $R_i/H_i$ tend to infinity. The recursive row examples use ideals for which no such primality assertion has been made.
